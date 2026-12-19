/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.FlatBaseChange
public import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.TwistingSheaf
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Pullback
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.HigherCohomology
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Scalar extension of the cohomology of projective twisting sheaves

The map on global sections of a nonnegative twist is extension of scalars on
homogeneous forms. In particular the canonical comparison in degree zero is an
isomorphism for an arbitrary coefficient algebra. Positive-degree comparisons
are also isomorphisms in the vanishing ranges for twists.

## References

* [Stacks Project, Lemma 30.8.1](https://stacks.math.columbia.edu/tag/01XT).
-/

public section

open AlgebraicGeometry CategoryTheory TensorProduct
open TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open scoped TensorProduct

namespace TauCeti.SymmetricAlgebra

universe u

noncomputable section

variable (R S M : Type u) [CommRing R] [CommRing S] [Algebra R S]
  [AddCommMonoid M] [Module R M]

local notation "𝒜" => homogeneousSubmodule R M
local notation "ℬ" => homogeneousSubmodule S (S ⊗[R] M)
local notation "f" => Iso.hom (Proj.symmetricAlgebraScalarTensorIso R S M) ≫
  Proj.baseChangeProjection 𝒜 S

private theorem app_top_twistComparison (j : ℕ) (r : 𝒜 j) :
    (Proj.pullbackTwistingSheafSymmetricBaseChangeIso R S M j).hom.app ⊤
      ((f).pullbackSectionsLE (Proj.twistingSheaf 𝒜 j) ⊤ ⊤ (f).preimage_top.ge
        (Proj.toTwistingSheaf 𝒜 (rfl : (j : ℤ) = j) ⊤ r)) =
    Proj.toTwistingSheaf ℬ (rfl : (j : ℤ) = j) ⊤
      ((homogeneousSubmoduleEquivBaseChange j).symm (1 ⊗ₜ[R] r)) := by
  rw [Proj.pullbackTwistingSheafSymmetricBaseChangeIso_hom,
    Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
    Scheme.Hom.pullbackSectionsLE_congr]
  let graded : 𝒜 →+*ᵍ ℬ := scalarTensorGradedAlgHom.toGradedRingHom.comp
    (TauCeti.GradedAlgebra.baseChangeMap S 𝒜)
  let hgraded := HomogeneousIdeal.irrelevant_le_map_comp
    (HomogeneousIdeal.irrelevant_le_map_baseChangeMap S 𝒜)
    (HomogeneousIdeal.irrelevant_le_map_of_surjective
      (scalarTensorGradedAlgHom (R := R) (S := S) (M := M)).toGradedRingHom
      (by
        -- The graded ring map has the underlying function of the graded algebra map.
        change Function.Surjective (scalarTensorGradedAlgHom (R := R) (S := S) (M := M))
        exact scalarTensorGradedAlgHom_rightInverse.surjective))
  have hform : (⟨graded r, Graded.map_mem graded r.property⟩ : ℬ j) =
      (homogeneousSubmoduleEquivBaseChange j).symm (1 ⊗ₜ[R] r) := by
    apply Subtype.ext
    rw [coe_homogeneousSubmoduleEquivBaseChange_symm_apply]
    simp only [graded, GradedRingHom.comp_apply, TauCeti.GradedAlgebra.baseChangeMap_apply,
      LinearMap.baseChange_tmul, Submodule.subtype_apply]
    exact TensorProduct.scalarTensorGradedAlgHom_apply _
  rw [Scheme.Hom.pullbackSectionsLE_top]
  exact (Proj.pullbackTwistingSheafMap_app_pullbackSections graded hgraded j ⊤ _).trans
    ((Proj.comap_toTwistingSheaf graded hgraded Set.Subset.rfl rfl r).trans
      (congrArg (Proj.toTwistingSheaf ℬ rfl ⊤) hform))

/-- The canonical base-change map on global sections of a twisting sheaf is
bijective over any coefficient algebra when the module has at least two basis elements. -/
theorem bijective_cohomologyBaseChange_zero_twistingSheaf {κ : Type u} [Nontrivial κ]
    (b : Module.Basis κ R M) (m : ℤ) :
    Function.Bijective
      (cohomologyBaseChange (R := R) (R' := S) (g := f)
        (by
          simpa only [← over_eq_projToSpec] using Proj.isPullback_symmetricAlgebra_baseChange R S M)
        (Proj.twistingSheaf 𝒜 m) 0) := by
  let e := Proj.pullbackTwistingSheafSymmetricBaseChangeIso R S M m
  let c := cohomologyBaseChange (R := R) (R' := S) (g := f)
    (by simpa only [← over_eq_projToSpec] using Proj.isPullback_symmetricAlgebra_baseChange R S M)
    (Proj.twistingSheaf 𝒜 m) 0
  by_cases hm : m < 0
  · have := subsingleton_cohomology_zero_twistingSheaf_of_neg hm b
    have h := subsingleton_cohomology_zero_twistingSheaf_of_neg hm (b.baseChange S)
    have := (cohomologyBaseLinearEquivOfIso S e 0).toEquiv.subsingleton_congr.mpr h
    exact Function.bijective_of_subsingleton' c
  obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le (le_of_not_gt hm)
  let eR := cohomologyZeroTwistingSheafLinearEquiv j b
  let eS := cohomologyZeroTwistingSheafLinearEquiv j (b.baseChange S)
  let eForm : S ⊗[R] 𝒜 j ≃ₗ[S] ℬ j := (homogeneousSubmoduleEquivBaseChange j).symm
  let target := (cohomologyBaseLinearEquivOfIso S e 0).trans eS
  have hcomp : target.toLinearMap.comp c =
      eForm.toLinearMap.comp (eR.baseChange R S _ _).toLinearMap := by
    let lhs := target.toLinearMap.comp c
    let rhs := eForm.toLinearMap.comp (eR.baseChange R S _ _).toLinearMap
    have hunit (x : Cohomology (Proj.twistingSheaf 𝒜 j) 0) :
        lhs (1 ⊗ₜ[R] x) = rhs (1 ⊗ₜ[R] x) := by
      obtain ⟨r, rfl⟩ := eR.symm.surjective x
      simp only [lhs, rhs, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        LinearEquiv.baseChange_tmul, LinearEquiv.apply_symm_apply]
      apply eS.symm.injective
      simp only [target, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
      apply (cohomologyZeroBaseLinearEquiv S _ _).injective
      simp only [c, cohomologyBaseChange_tmul, one_smul, cohomologyBaseLinearEquivOfIso_apply,
        cohomologyZeroBaseLinearEquiv_naturality, eR, eS,
        cohomologyZeroTwistingSheafLinearEquiv_symm_apply,
        LinearEquiv.apply_symm_apply]
      rw [cohomologyZeroBaseLinearEquiv_apply, Scheme.Hom.cohomologyZeroEquiv_cohomologyPullback,
        ← cohomologyZeroBaseLinearEquiv_apply R (Proj 𝒜), LinearEquiv.apply_symm_apply]
      exact (Scheme.Hom.pullbackSectionsLE_top _ _ _ ▸ app_top_twistComparison R S M j r)
    refine LinearMap.ext fun a ↦ ?_
    induction a using TensorProduct.inductionOn with
    | tmul s x =>
      have hs : s • (1 ⊗ₜ[R] x) = s ⊗ₜ[R] x := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [← hs, lhs.map_smul, rhs.map_smul, hunit]
    | add x y hx hy => rw [lhs.map_add, rhs.map_add, hx, hy]
  have hfun : target ∘ c = eForm ∘ eR.baseChange R S _ _ :=
    congrArg DFunLike.coe hcomp
  exact (Function.Bijective.of_comp_iff' target.bijective c).mp
    (hfun.symm ▸ eForm.bijective.comp (eR.baseChange R S _ _).bijective)

/-- Extension of scalars identifies the global sections of the twist with those
of the same twist on the projective scheme over the new coefficient ring. -/
def cohomologyBaseChangeZeroTwistingSheafLinearEquiv {κ : Type u} [Nontrivial κ]
    (b : Module.Basis κ R M) (m : ℤ) :
    S ⊗[R] Cohomology (Proj.twistingSheaf 𝒜 m) 0 ≃ₗ[S]
      Cohomology (Proj.twistingSheaf ℬ m) 0 :=
  (LinearEquiv.ofBijective _ (bijective_cohomologyBaseChange_zero_twistingSheaf R S M b m)).trans
    (cohomologyBaseLinearEquivOfIso S (Proj.pullbackTwistingSheafSymmetricBaseChangeIso R S M m) 0)

/-- On a pure tensor the global-section comparison is the coefficient times
the pulled-back class under the comparison of twisting sheaves. -/
@[simp]
theorem cohomologyBaseChangeZeroTwistingSheafLinearEquiv_tmul {κ : Type u} [Nontrivial κ]
    (b : Module.Basis κ R M) (m : ℤ) (s : S) (x : Cohomology (Proj.twistingSheaf 𝒜 m) 0) :
    cohomologyBaseChangeZeroTwistingSheafLinearEquiv R S M b m (s ⊗ₜ[R] x) =
      s • cohomologyMapBaseLinear S (Proj ℬ)
        (Proj.pullbackTwistingSheafSymmetricBaseChangeIso R S M m).hom 0
        ((f).cohomologyPullback _ 0 x) := by
  simp only [cohomologyBaseChangeZeroTwistingSheafLinearEquiv, LinearEquiv.trans_apply,
    LinearEquiv.ofBijective_apply, cohomologyBaseChange_tmul, LinearEquiv.map_smul,
    cohomologyBaseLinearEquivOfIso_apply]

/-- For a twist whose positive-degree cohomology vanishes by the twist bound or
the intermediate-degree bound, the canonical comparison is bijective along any
coefficient extension. -/
theorem bijective_cohomologyBaseChange_twistingSheaf_of_vanishing_range {κ : Type u} [Fintype κ]
    (b : Module.Basis κ R M) (m : ℤ) {q : ℕ} (hq : 0 < q)
    (h : q + 1 < Fintype.card κ ∨ -(Fintype.card κ : ℤ) < m) :
    Function.Bijective
      (cohomologyBaseChange (R := R) (R' := S) (g := f)
        (by
          simpa only [← over_eq_projToSpec] using Proj.isPullback_symmetricAlgebra_baseChange R S M)
        (Proj.twistingSheaf 𝒜 m) q) := by
  have vanishes {A N : Type u} [CommRing A] [AddCommMonoid N] [Module A N]
      (basis : Module.Basis κ A N) :
      Subsingleton (Cohomology (Proj.twistingSheaf (homogeneousSubmodule A N) m) q) :=
    h.elim (basis.subsingleton_cohomology_twistingSheaf_of_lt_card m hq)
      (fun hm ↦ basis.subsingleton_cohomology_twistingSheaf_of_neg_card_lt hm hq)
  have := vanishes b
  have := (cohomologyBaseLinearEquivOfIso S
    (Proj.pullbackTwistingSheafSymmetricBaseChangeIso R S M m) q).toEquiv.subsingleton_congr.mpr
      (vanishes (b.baseChange S))
  exact Function.bijective_of_subsingleton' _

end

end TauCeti.SymmetricAlgebra
