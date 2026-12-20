/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.CategoryTheory.Preadditive.Endomorphism
public import TauCeti.Algebra.Category.FrobeniusModuleCat.Abelian
public import TauCeti.LinearAlgebra.End.SemilinearCentralizer

/-!
# Endomorphisms, automorphisms, and fixed-ring linearity of Frobenius modules

For a commutative ring `S` with endomorphism `σ : S →+* S`, scaling horizontal morphisms by
elements of the fixed subring `σ.eqLocus (RingHom.id S)` preserves the intertwining square, making
`FrobeniusModuleCat σ` linear over `σ.eqLocus (RingHom.id S)` and giving `End M` an algebra
structure over it.

When `S` is a `k`-algebra fixed by `σ` and `M.carrier` carries a compatible `k`-module structure,
`End M` is ring-isomorphic to `TauCeti.semilinearCentralizer k σ hσ M.frobenius` and `Aut M` to
its unit group. For `M` finite-dimensional over a field `K`, suppose the image of `F` is exactly
the fixed field of `σ`. Then `TauCeti.FrobeniusModuleCat.span_range_frobenius` yields the
Lawrence–Venkatesh bound `dim_F B ≤ (dim_K M)²` for every realization `B ≃+* End M` respecting
the action of `F`, without requiring an inverse for `σ` or an ambient `Module F M.carrier`.

## References

* K. S. Kedlaya and R. Liu, *Relative p-adic Hodge theory: foundations*, Astérisque 371 (2015),
  Convention 1.5.1.
* B. Lawrence and A. Venkatesh, *Diophantine problems and p-adic period mappings*,
  Invent. Math. 221 (2020), §2.1, Lemma 2.1.
* J.-P. Ramis, J. Sauloy and C. Zhang, *Local analytic classification of q-difference equations*,
  Astérisque 355 (2013), §3.1.2 and Appendix A.5.
-/

public section

open CategoryTheory

universe u

namespace TauCeti.FrobeniusModuleCat

section HomSubmodule

variable (k : Type*) {S : Type u} [CommSemiring k] [CommRing S] [Algebra k S] {σ : S →+* S}
  (hσ : ∀ a : k, σ (algebraMap k S a) = algebraMap k S a)

/-- For `N = M`, `homSubmodule` is the underlying submodule of `semilinearCentralizer`. -/
@[simp]
theorem homSubmodule_self (M : FrobeniusModuleCat σ)
    [Module k M.carrier] [IsScalarTower k S M.carrier] :
    homSubmodule k hσ M M = (semilinearCentralizer k σ hσ M.frobenius).toSubmodule := by
  ext f
  simp [mem_homSubmodule_iff, mem_semilinearCentralizer_iff (hσ := hσ)]

private theorem forget_end_apply (M : FrobeniusModuleCat σ) (f : End M) :
    ((ModuleCat.endRingEquiv M.carrier).toRingHom.comp ((forget σ).mapEndRingHom M)) f =
      f.asHom.hom.f.hom := by
  refine (RingHom.comp_apply (ModuleCat.endRingEquiv M.carrier).toRingHom
    ((forget σ).mapEndRingHom M) f).trans ?_
  refine (ModuleCat.endRingEquiv_apply M.carrier (((forget σ).mapEndRingHom M) f)).trans ?_
  rw [Functor.mapEndRingHom_apply_asHom, forget_map]

/-- Ring isomorphism between `End M` and the semilinear centralizer of `M.frobenius`. -/
noncomputable def endRingEquivSemilinearCentralizer (M : FrobeniusModuleCat σ)
    [Module k M.carrier] [IsScalarTower k S M.carrier] :
    End M ≃+* semilinearCentralizer k σ hσ M.frobenius where
  __ := ((ModuleCat.endRingEquiv M.carrier).toRingHom.comp
    ((forget σ).mapEndRingHom M)).codRestrict (semilinearCentralizer k σ hσ M.frobenius)
      (fun f ↦ by
        apply (mem_semilinearCentralizer_iff (hσ := hσ)).mpr
        rw [forget_end_apply]
        exact map_frobenius f.asHom)
  invFun g := End.of (homMkOfFrobenius (ModuleCat.ofHom g.val)
    ((mem_semilinearCentralizer_iff (hσ := hσ)).mp g.property))
  left_inv f := End.ext (hom_ext (by
    simp [-RingEquiv.toRingHom_eq_coe, forget_end_apply]))
  right_inv g := Subtype.ext (by
    simp [-RingEquiv.toRingHom_eq_coe, forget_end_apply])

@[simp]
theorem coe_endRingEquivSemilinearCentralizer_apply {M : FrobeniusModuleCat σ}
    [Module k M.carrier] [IsScalarTower k S M.carrier] (f : End M) :
    (endRingEquivSemilinearCentralizer k hσ M f : Module.End S M.carrier) = f.asHom.hom.f.hom :=
  by simp [-RingEquiv.toRingHom_eq_coe, endRingEquivSemilinearCentralizer, forget_end_apply]

@[simp]
theorem endRingEquivSemilinearCentralizer_symm_apply_asHom_hom_f {M : FrobeniusModuleCat σ}
    [Module k M.carrier] [IsScalarTower k S M.carrier]
    (g : semilinearCentralizer k σ hσ M.frobenius) :
    ((endRingEquivSemilinearCentralizer k hσ M).symm g).asHom.hom.f = ModuleCat.ofHom g.val := by
  exact homMkOfFrobenius_hom_f _ _

/-- Compatibility of `endRingEquivSemilinearCentralizer` with scalars from `k`. -/
theorem endRingEquivSemilinearCentralizer_symm_algebraMap_asHom_hom_f {M : FrobeniusModuleCat σ}
    [Module k M.carrier] [IsScalarTower k S M.carrier] (a : k) :
    ((endRingEquivSemilinearCentralizer k hσ M).symm
      (algebraMap k (semilinearCentralizer k σ hσ M.frobenius) a)).asHom.hom.f =
      algebraMap k S a • 𝟙 M.carrier := by
  apply ModuleCat.hom_ext
  ext m
  simp only [endRingEquivSemilinearCentralizer_symm_apply_asHom_hom_f, ModuleCat.hom_ofHom,
    Subalgebra.coe_algebraMap, Module.algebraMap_end_apply, ModuleCat.hom_smul,
    ModuleCat.hom_id, LinearMap.smul_apply, LinearMap.id_apply, algebraMap_smul]

/-- Algebra isomorphism over the fixed subring `σ.eqLocus (RingHom.id S)` between `End M` and the
semilinear centralizer of `M.frobenius`. -/
noncomputable def endAlgEquivSemilinearCentralizer (M : FrobeniusModuleCat σ) :
    End M ≃ₐ[σ.eqLocus (RingHom.id S)]
      semilinearCentralizer (σ.eqLocus (RingHom.id S)) σ
        (fun a : σ.eqLocus (RingHom.id S) ↦ (a.property : σ (a : S) = (a : S))) M.frobenius := by
  let hfix : ∀ a : σ.eqLocus (RingHom.id S),
      σ (algebraMap (σ.eqLocus (RingHom.id S)) S a) =
        algebraMap (σ.eqLocus (RingHom.id S)) S a := fun a ↦ a.property
  refine AlgEquiv.ofCommutes
    (endRingEquivSemilinearCentralizer (σ.eqLocus (RingHom.id S)) hfix M) fun a ↦
      ((endRingEquivSemilinearCentralizer _ hfix M).eq_symm_apply).mp (End.ext (hom_ext (by
        rw [endRingEquivSemilinearCentralizer_symm_algebraMap_asHom_hom_f,
          Algebra.algebraMap_eq_smul_one]
        rw [End.smul_asHom, End.one_asHom, smul_hom_f, id_hom_f,
          Algebra.algebraMap_ofSubsemiring_apply])))

@[simp] theorem coe_endAlgEquivSemilinearCentralizer_apply (M : FrobeniusModuleCat σ)
    (f : End M) :
    (endAlgEquivSemilinearCentralizer M f : Module.End S M.carrier) = f.asHom.hom.f.hom :=
  coe_endRingEquivSemilinearCentralizer_apply _ _ f

@[simp] theorem endAlgEquivSemilinearCentralizer_symm_apply_asHom_hom_f (M : FrobeniusModuleCat σ)
    (g : semilinearCentralizer (σ.eqLocus (RingHom.id S)) σ
      (fun a : σ.eqLocus (RingHom.id S) ↦ (a.property : σ (a : S) = (a : S))) M.frobenius) :
    ((endAlgEquivSemilinearCentralizer M).symm g).asHom.hom.f = ModuleCat.ofHom g.val :=
  endRingEquivSemilinearCentralizer_symm_apply_asHom_hom_f _ _ _

/-- Group isomorphism between `Aut M` and the units of the semilinear centralizer of
`M.frobenius`. -/
noncomputable def autMulEquivUnitsSemilinearCentralizer (M : FrobeniusModuleCat σ)
    [Module k M.carrier] [IsScalarTower k S M.carrier] :
    Aut M ≃* (semilinearCentralizer k σ hσ M.frobenius)ˣ :=
  (Aut.unitsEndEquivAut (X := M)).symm.trans
    (Units.mapEquiv (endRingEquivSemilinearCentralizer k hσ M).toMulEquiv)

@[simp]
theorem coe_autMulEquivUnitsSemilinearCentralizer_apply {M : FrobeniusModuleCat σ}
    [Module k M.carrier] [IsScalarTower k S M.carrier] (e : Aut M) :
    ((autMulEquivUnitsSemilinearCentralizer k hσ M e :
        semilinearCentralizer k σ hσ M.frobenius) : Module.End S M.carrier) =
      e.asIso.hom.hom.f.hom := by
  simp [autMulEquivUnitsSemilinearCentralizer]

@[simp] theorem autMulEquivUnitsSemilinearCentralizer_symm_apply_hom_f
    {M : FrobeniusModuleCat σ} [Module k M.carrier] [IsScalarTower k S M.carrier]
    (u : (semilinearCentralizer k σ hσ M.frobenius)ˣ) :
    ((autMulEquivUnitsSemilinearCentralizer k hσ M).symm u).asIso.hom.hom.f =
      ModuleCat.ofHom u.val.val :=
  endRingEquivSemilinearCentralizer_symm_apply_asHom_hom_f k hσ _

end HomSubmodule

section Descent

variable {F : Type*} {K : Type u} [CommRing F] [Field K] [Algebra F K] {σ : K →+* K}
  (hσ : ∀ a : F, σ (algebraMap F K a) = algebraMap F K a)

/-- **Descent of linear independence for horizontal morphisms.** If every `σ`-fixed element of `K`
lies in the image of `F`, any `F`-linearly independent family of horizontal maps `M → N` remains
`K`-linearly independent in `M.carrier →ₗ[K] N.carrier`. No invertibility of `σ` is assumed. -/
theorem linearIndependent_homSubmodule
    (hfix : ∀ x : K, σ x = x → x ∈ (algebraMap F K).range)
    {M N : FrobeniusModuleCat σ} [Module F N.carrier] [IsScalarTower F K N.carrier]
    {ι : Type*} {f : ι → homSubmodule F hσ M N} (hf : LinearIndependent F f) :
    LinearIndependent K fun i ↦ (f i : M.carrier →ₗ[K] N.carrier) := by
  exact linearIndependent_of_intertwining hfix M.span_range_frobenius (ψ := N.frobenius)
    (fun i ↦ (mem_homSubmodule_iff F hσ M N).mp (f i).property)
      (hf.map' (homSubmodule F hσ M N).subtype (Submodule.ker_subtype _))

/-- If every `σ`-fixed element of `K` lies in the image of `F`, then
`rank_F Hom(M, N) ≤ dim_K M · dim_K N` for any finite-dimensional `M, N`. -/
theorem rank_homSubmodule_le
    (hfix : ∀ x : K, σ x = x → x ∈ (algebraMap F K).range)
    (M N : FrobeniusModuleCat σ) [Module F N.carrier] [IsScalarTower F K N.carrier]
    [FiniteDimensional K M.carrier] [FiniteDimensional K N.carrier] :
    Module.rank F (homSubmodule F hσ M N) ≤
      (Module.finrank K M.carrier * Module.finrank K N.carrier : ℕ) := by
  exact rank_le_of_intertwining hfix M.span_range_frobenius (ψ := N.frobenius) fun _ ↦
    (mem_homSubmodule_iff F hσ M N).mp

end Descent

section Dimension

variable {F : Type*} {K : Type u} [CommRing F] [Field K] [Algebra F K] {σ : K →+* K}

/-- Cardinal rank bound `rank_F B ≤ (dim_K M)²` for any `F`-algebra realizing `End M` compatibly
with `F`. Assume `M` is finite-dimensional over `K` and the image of `F` equals the fixed field
of `σ`. No ambient `Module F M.carrier` instance is required. -/
theorem rank_le_of_ringEquiv_end
    (hσ : ∀ a : F, σ (algebraMap F K a) = algebraMap F K a)
    (hfix : ∀ x : K, σ x = x → x ∈ (algebraMap F K).range)
    (M : FrobeniusModuleCat σ) [FiniteDimensional K M.carrier]
    {B : Type*} [Ring B] [Algebra F B] (e : B ≃+* End M)
    (he : ∀ a : F, (e (algebraMap F B a)).asHom.hom.f = algebraMap F K a • 𝟙 M.carrier) :
    Module.rank F B ≤ (Module.finrank K M.carrier ^ 2 : ℕ) := by
  let _ : Module F M.carrier := Module.compHom M.carrier (algebraMap F K)
  have : IsScalarTower F K M.carrier := IsScalarTower.of_compHom F K M.carrier
  let eAlg : B ≃ₐ[F] semilinearCentralizer F σ hσ M.frobenius :=
    AlgEquiv.ofCommutes (e.trans (endRingEquivSemilinearCentralizer F hσ M)) fun a ↦
      ((endRingEquivSemilinearCentralizer F hσ M).eq_symm_apply).mp (End.ext (hom_ext (by
        erw [he, endRingEquivSemilinearCentralizer_symm_algebraMap_asHom_hom_f])))
  have h := rank_semilinearCentralizer_le (hσ := hσ) hfix M.span_range_frobenius
  apply Cardinal.lift_le.{u}.mp
  simpa only [Cardinal.lift_natCast] using
    eAlg.toLinearEquiv.lift_rank_eq.trans_le (Cardinal.lift_le.mpr h)

variable {F : Type*} [Field F] [Algebra F K] in
/-- Any `F`-algebra realizing `End M` compatibly with `F` is finite-dimensional over `F` when `M`
is finite-dimensional over `K` and `K^{σ = 1} ⊆ range (algebraMap F K)`. No ambient
`Module F M.carrier` instance is required. -/
theorem finiteDimensional_of_ringEquiv_end
    (hσ : ∀ a : F, σ (algebraMap F K a) = algebraMap F K a)
    (hfix : ∀ x : K, σ x = x → x ∈ (algebraMap F K).range)
    (M : FrobeniusModuleCat σ) [FiniteDimensional K M.carrier]
    {B : Type*} [Ring B] [Algebra F B] (e : B ≃+* End M)
    (he : ∀ a : F, (e (algebraMap F B a)).asHom.hom.f = algebraMap F K a • 𝟙 M.carrier) :
    FiniteDimensional F B :=
  Module.rank_lt_aleph0_iff.1
    ((rank_le_of_ringEquiv_end hσ hfix M e he).trans_lt Cardinal.natCast_lt_aleph0)

/-- Dimension bound `dim_F B ≤ (dim_K M)²` for any `F`-algebra realizing `End M` compatibly with
`F`. Assume `M` is finite-dimensional over `K` and the image of `F` equals the fixed field
of `σ`. No ambient `Module F M.carrier` instance is required. -/
theorem finrank_le_of_ringEquiv_end
    (hσ : ∀ a : F, σ (algebraMap F K a) = algebraMap F K a)
    (hfix : ∀ x : K, σ x = x → x ∈ (algebraMap F K).range)
    (M : FrobeniusModuleCat σ) [FiniteDimensional K M.carrier]
    {B : Type*} [Ring B] [Algebra F B] (e : B ≃+* End M)
    (he : ∀ a : F, (e (algebraMap F B a)).asHom.hom.f = algebraMap F K a • 𝟙 M.carrier) :
    Module.finrank F B ≤ Module.finrank K M.carrier ^ 2 :=
  Module.finrank_le_of_rank_le (rank_le_of_ringEquiv_end hσ hfix M e he)

end Dimension

end TauCeti.FrobeniusModuleCat
