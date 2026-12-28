/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Invertible
public import TauCeti.AlgebraicGeometry.IdealSheaf.Tensor.Sequence
public import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.LocalEquation
import TauCeti.AlgebraicGeometry.IdealSheaf.Tensor.Annihilator
import TauCeti.AlgebraicGeometry.IdealSheaf.Tensor.Restriction
import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus.Pullback

/-!
# Sections of a line bundle vanishing along a closed subscheme

Let `M` be a line bundle on a scheme `X` with a global section `s₀` without zeros on `V(I)`, for an
ideal sheaf `I` such that every global function on `V(I)` lifts to `X`. Then `H¹(X, M ⊗ I)` injects
into `H¹(X, M)`, so it vanishes if `H¹(X, M)` does. If `I` is also effective Cartier, every global
section of `M` has a section of `M ⊗ I` with the same nonvanishing locus outside that of `s₀`.

## Main results, in the namespace `AlgebraicGeometry.Scheme.IdealSheafData`

* `nonvanishingLocus_tensorSheafι_app`: where the image in `E` of a section of `E ⊗ I` vanishes.
* `cohomologyMap_tensorSheafι_one_injective_of_support_subset`,
  `subsingleton_cohomology_one_tensor_of_support_subset` and
  `IsEffectiveCartier.subsingleton_cohomology_one_of_support_subset`: the claims on `H¹`.
* `IsEffectiveCartier.exists_forall_notMem_imp_mem_nonvanishingLocus_iff`: the claim on sections.

## References

* R. Hartshorne, *Algebraic Geometry*, Chapter II, Proposition 5.9, and Chapter III, §1,
  Theorem 1.1A: the sequence `0 → I → 𝒪_X → 𝒪_{V(I)} → 0` and the long exact cohomology sequence.
-/

public section

open CategoryTheory MonoidalCategory Opposite TopologicalSpace AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {X : Scheme.{u}} (I : X.IdealSheafData)

/-- For `E` and `I` invertible, the nonvanishing locus of the image in `E` of a section `t` of
`E ⊗ I` over `U` is the part of the nonvanishing locus of `t` outside the support of `I`. -/
@[simp]
theorem nonvanishingLocus_tensorSheafι_app (E : X.Modules)
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X E]
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X I.sheaf] {U : X.Opens}
    (t : Γ(E ⊗ I.sheaf, U)) : E.nonvanishingLocus ((I.tensorSheafι E).app U t) =
      (E ⊗ I.sheaf).nonvanishingLocus t ⊓ I.support.compl := by
  -- On the part `W` of `U` off the support, `1` is a basis of `I`, so that `t = e ⊗ 1` there.
  let W := U ⊓ I.support.compl
  let i : W ⟶ U := homOfLE inf_le_left
  have hone := I.nonvanishingLocus_sectionMk_one
    ((I.one_mem_sections_iff_le_support_compl W).mpr inf_le_right)
  obtain ⟨e, he⟩ := (bijective_tmulRight E _ (bijective_smul_of_nonvanishingLocus_eq hone)).2
    ((E ⊗ I.sheaf).presheaf.map i.op t)
  have hφ : E.presheaf.map i.op ((I.tensorSheafι E).app U t) = e := by
    rw [← Scheme.Modules.Hom.naturality_apply, ← he, tensorSheafι_app_tmulRight,
      coe_sheafSectionsEquiv_apply, sheafι_app_sectionMk, one_smul]
  have h := congrArg (E ⊗ I.sheaf).nonvanishingLocus he
  rw [nonvanishingLocus_tmulRight, hone, inf_eq_left.mpr (nonvanishingLocus_le e), ← hφ,
    nonvanishingLocus_map, nonvanishingLocus_map] at h
  -- The image of `t` restricts to zero on `V(I)`, so it vanishes at the points of the support.
  have hsupp : E.nonvanishingLocus ((I.tensorSheafι E).app U t) ≤ I.support.compl := by
    have h := I.subschemeι.nonvanishingLocus_pullbackSections (M := E) ((I.tensorSheafι E).app U t)
    rw [pullbackSections_subschemeι_tensorSheafι_app, nonvanishingLocus_zero, eq_comm,
      Scheme.Hom.preimage_eq_bot_iff_disjoint_range, I.range_subschemeι] at h
    exact Set.disjoint_right.mp h
  have hW {A : X.Opens} (hA : A ≤ U) : A ⊓ I.support.compl = W ⊓ A := by
    rw [inf_right_comm, inf_eq_right.mpr hA]
  rw [← inf_eq_left.mpr hsupp, hW (nonvanishingLocus_le _), hW (nonvanishingLocus_le _), h]

/-- Let `M` be a line bundle with a global section `s₀` that vanishes at no point of `V(I)`. If
every global function on `V(I)` lifts to `X`, then `H¹(X, M ⊗ I) → H¹(X, M)` is injective. -/
theorem cohomologyMap_tensorSheafι_one_injective_of_support_subset (M : InvertibleSheaf X)
    (hI : Function.Surjective I.subschemeι.appTop) {s₀ : Γ(M.obj, ⊤)}
    (hs₀ : (I.support : Set X) ⊆ M.obj.nonvanishingLocus s₀) :
    Function.Injective (cohomologyMap (I.tensorSheafι M.obj) 1) :=
  I.cohomologyMap_tensorSheafι_one_injective M.obj fun g ↦
    (I.subschemeι.exists_pullbackSections_smul_eq M.obj hI (Set.inter_subset_left.trans
      (I.range_subschemeι.trans_subset hs₀)) g).imp' (· • s₀) fun _ hc ↦ hc

/-- Let `M` be a line bundle with a global section `s₀` that vanishes at no point of `V(I)`. If
every global function on `V(I)` lifts to `X` and `H¹(X, M) = 0`, then `H¹(X, M ⊗ I) = 0`. -/
theorem subsingleton_cohomology_one_tensor_of_support_subset (M : InvertibleSheaf X)
    (hI : Function.Surjective I.subschemeι.appTop) {s₀ : Γ(M.obj, ⊤)}
    (hs₀ : (I.support : Set X) ⊆ M.obj.nonvanishingLocus s₀)
    (_ : Subsingleton (Cohomology M.obj 1)) : Subsingleton (Cohomology (M.obj ⊗ I.sheaf) 1) :=
  (I.cohomologyMap_tensorSheafι_one_injective_of_support_subset M hI hs₀).subsingleton

variable {I} {L M : InvertibleSheaf X}

/-- Let `I` be an effective Cartier ideal and `L` a line bundle in the class of `M ⊗ I`. For every
section `s` of `M` over `U` whose restriction to `V(I)` is zero there is a section `u` of `L` over
`U` such that the nonvanishing locus of `s` is the part of that of `u` outside `V(I)`. -/
theorem IsEffectiveCartier.exists_nonvanishingLocus_inf_eq (hI : I.IsEffectiveCartier)
    (hL : LineBundleClass.mk L = LineBundleClass.mk M * LineBundleClass.mk hI.toInvertibleSheaf)
    {U : X.Opens} {s : Γ(M.obj, U)} (hs : I.subschemeι.pullbackSections M.obj U s = 0) :
    ∃ u : Γ(L.obj, U), L.obj.nonvanishingLocus u ⊓ I.support.compl = M.obj.nonvanishingLocus s := by
  have := hI.isInvertible_sheaf
  obtain ⟨e⟩ := LineBundleClass.mk_eq_mul_iff.mp hL
  rw [hI.toInvertibleSheaf_obj] at e
  obtain ⟨t, rfl⟩ := (I.exists_tensorSheafι_app_eq_iff M.obj s).mpr hs
  exact ⟨e.hom.app U t, by rw [nonvanishingLocus_hom_app, nonvanishingLocus_tensorSheafι_app]⟩

/-- **Correcting sections of `M` to sections of `L ≅ M ⊗ I`.** Let `I` be an effective Cartier ideal
such that functions on `V(I) ∩ U` lift to `U`, `L` a line bundle in the class of `M ⊗ I`, and `s₀` a
section of `M` over `U` that vanishes at no point of `V(I) ∩ U`. Every section of `M` over `U` has a
section of `L` over `U` with the same nonvanishing locus outside that of `s₀`. -/
theorem IsEffectiveCartier.exists_forall_notMem_imp_mem_nonvanishingLocus_iff
    (hI : I.IsEffectiveCartier)
    (hL : LineBundleClass.mk L = LineBundleClass.mk M * LineBundleClass.mk hI.toInvertibleSheaf)
    {U : X.Opens} (hsurj : Function.Surjective (I.subschemeι.app U)) {s₀ : Γ(M.obj, U)}
    (hs₀ : (I.support : Set X) ∩ U ⊆ M.obj.nonvanishingLocus s₀) (t : Γ(M.obj, U)) :
    ∃ u : Γ(L.obj, U), ∀ z, z ∉ M.obj.nonvanishingLocus s₀ →
      (z ∈ L.obj.nonvanishingLocus u ↔ z ∈ M.obj.nonvanishingLocus t) := by
  obtain ⟨c, hc⟩ := I.subschemeι.exists_pullbackSections_sub_smul_eq_zero M.obj hsurj
    (by rwa [I.range_subschemeι]) t
  obtain ⟨u, hu⟩ := hI.exists_nonvanishingLocus_inf_eq hL hc
  refine ⟨u, fun z hz₀ ↦ Iff.trans ⟨fun h ↦ hu.le ⟨h, fun hz ↦
    hz₀ (hs₀ ⟨hz, nonvanishingLocus_le _ h⟩)⟩, fun h ↦ (hu.ge h).1⟩ ?_⟩
  -- Subtracting a multiple of `s₀` does not matter at a zero of `s₀`.
  have hsmul (a : Γ(X, U)) : z ∉ M.obj.nonvanishingLocus (a • s₀) :=
    fun h ↦ hz₀ ((nonvanishingLocus_smul a s₀).le h).2
  exact ⟨fun h ↦ by simpa only [neg_smul, sub_neg_eq_add, sub_add_cancel] using
    mem_nonvanishingLocus_sub h (hsmul (-c)), fun h ↦ mem_nonvanishingLocus_sub h (hsmul c)⟩

/-- Let `I` be an effective Cartier ideal such that every global function on `V(I)` is the
restriction of one on `X`, and `L` a line bundle in the class of `M ⊗ I`. If `H¹(X, M) = 0` and some
global section of `M` vanishes at no point of `V(I)`, then `H¹(X, L) = 0`. -/
theorem IsEffectiveCartier.subsingleton_cohomology_one_of_support_subset (hI : I.IsEffectiveCartier)
    (hL : LineBundleClass.mk L = LineBundleClass.mk M * LineBundleClass.mk hI.toInvertibleSheaf)
    (hsurj : Function.Surjective I.subschemeι.appTop) {s₀ : Γ(M.obj, ⊤)}
    (hs₀ : (I.support : Set X) ⊆ M.obj.nonvanishingLocus s₀)
    (hM : Subsingleton (Cohomology M.obj 1)) : Subsingleton (Cohomology L.obj 1) := by
  obtain ⟨e⟩ := LineBundleClass.mk_eq_mul_iff.mp hL
  rw [hI.toInvertibleSheaf_obj] at e
  rw [← subsingleton_cohomology_congr e 1]
  exact I.subsingleton_cohomology_one_tensor_of_support_subset M hsurj hs₀ hM

end AlgebraicGeometry.Scheme.IdealSheafData
