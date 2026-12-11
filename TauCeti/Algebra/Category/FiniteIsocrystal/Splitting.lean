/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import TauCeti.Algebra.Category.FiniteIsocrystal.Abelian
import TauCeti.Algebra.Category.FiniteIsocrystal.InternalHom
import TauCeti.GroupTheory.FixedSubgroup.Lang
import TauCeti.LinearAlgebra.Exact

/-!
# Splitting finite isocrystal epimorphisms

If every scalar difference polynomial with a nonzero coefficient acts surjectively, the
identity on the target of an epimorphism has a lift fixed by Frobenius conjugation.
This lift is a Frobenius-equivariant section, so every short exact sequence of finite
isocrystals splits under the same hypothesis.
-/

public section

open CategoryTheory Function

namespace TauCeti.FiniteIsocrystal

universe u

variable {E L : Type*} [CommRing E] [Field L] [Algebra E L]
  {σ : L ≃ₐ[E] L} {D D' : FiniteIsocrystal.{u} σ}

local instance : RingHomInvPair (σ : L →+* L) (σ.symm : L →+* L) :=
  RingHomInvPair.of_ringEquiv σ.toRingEquiv

local instance : RingHomInvPair (σ.symm : L →+* L) (σ : L →+* L) :=
  RingHomInvPair.of_ringEquiv_symm σ.toRingEquiv

/-- Every epimorphism of finite isocrystals splits if every scalar difference polynomial in
`σ` with at least one nonzero coefficient acts surjectively on the coefficient field. -/
theorem isSplitEpi_of_surjective_sum_mul_iterate
    (hσ : ∀ (s : Finset ℕ) (a : ℕ → L), (∃ i ∈ s, a i ≠ 0) →
      Surjective (fun x : L => ∑ i ∈ s, a i * σ.toRingEquiv^[i] x))
    (g : D ⟶ D') [Epi g] : IsSplitEpi g := by
  let K := D.sub g.hom.ker (fun _ => frobenius_mem_ker g)
  let action (A : FiniteIsocrystal.{u} σ) : (D' →ₗ[L] A) →+ (D' →ₗ[L] A) :=
    (homFrobenius D' A).toAddMonoidHom
  let post := (g.hom.compRight L (M := D')).toAddMonoidHom
  let incl := (g.hom.ker.subtype.compRight L (M := D')).toAddMonoidHom
  have hpost (t : D' →ₗ[L] D) : post (action D t) = action D' (post t) := by
    ext x
    simp [action, post, homFrobenius_apply]
  have hincl (t : D' →ₗ[L] K) : action D (incl t) = incl (action K t) := by
    ext x
    simp only [action, incl, LinearMap.toAddMonoidHom_coe, LinearMap.compRight_apply,
      LinearMap.comp_apply]
    -- Rewrite conjugation before reducing the kernel's induced Frobenius.
    erw [homFrobenius_apply, homFrobenius_apply]
    simpa only [subι_hom, LinearMap.comp_apply] using
      ((D.subι _ (fun _ => frobenius_mem_ker g)).hom_frobenius
        (t (D'.frobeniusEquiv.symm x))).symm
  obtain ⟨s, hfix, hsection⟩ := post.exists_fixed_lift_of_surjective_sub_id incl
    ((LinearMap.exact_subtype_ker_map g.hom).compRight_of_injective (T := L) D'
      g.hom.ker.injective_subtype) (action K) (action D) (action D') hpost hincl
    ((homFrobenius D' K).surjective_sub_id_of_surjective_sum_mul_iterate
      σ.toRingEquiv hσ)
    (y := LinearMap.id) (by
      obtain ⟨t, ht⟩ := ((epi_iff_surjective g).mp inferInstance).surjective_linearMapComp_left
        (LinearMap.id (R := L) (M := D'))
      exact ⟨t, by simpa only [post, LinearMap.toAddMonoidHom_coe, LinearMap.compRight_apply]
        using ht⟩)
    ((homFrobenius_eq_self_iff D' D' LinearMap.id).mpr fun _ => rfl)
  refine IsSplitEpi.mk' ⟨ofHom s ((homFrobenius_eq_self_iff D' D s).mp ?_), hom_ext ?_⟩
  · simpa only [action, LinearMap.toAddMonoidHom_coe] using hfix
  · simpa only [post, hom_comp, hom_ofHom, hom_id, LinearMap.toAddMonoidHom_coe,
      LinearMap.compRight_apply] using hsection

/-- A short exact sequence of finite isocrystals splits if every scalar difference polynomial in
`σ` with at least one nonzero coefficient acts surjectively on the coefficient field. -/
noncomputable def splittingOfShortExactOfSurjectiveSumMulIterate
    (hσ : ∀ (s : Finset ℕ) (a : ℕ → L), (∃ i ∈ s, a i ≠ 0) →
      Surjective (fun x : L => ∑ i ∈ s, a i * σ.toRingEquiv^[i] x))
    (S : ShortComplex (FiniteIsocrystal.{u} σ)) (hS : S.ShortExact) : S.Splitting := by
  letI := hS.epi_g
  letI := isSplitEpi_of_surjective_sum_mul_iterate hσ S.g
  exact ShortComplex.Splitting.ofExactOfSection S hS.exact (section_ S.g)
    (IsSplitEpi.id _) hS.mono_f

end TauCeti.FiniteIsocrystal
