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
import TauCeti.AlgebraicGeometry.Cohomology.Cech.BaseChange.Ordered

/-!
# Scalar extension of the cohomology of projective twisting sheaves

On the projective spectrum of the symmetric algebra of a free module with at
least two basis elements, the canonical comparison in degree zero is an
isomorphism for every coefficient algebra. For a nonnegative twist, this
isomorphism agrees with extension of scalars on homogeneous forms
(`cohomologyBaseChangeZeroTwistingSheafLinearEquiv_homogeneous`). Positive-degree
comparisons are also isomorphisms in the vanishing ranges for twists of finite
free modules. For a finite spanning family of `M`, arbitrary coefficient extension
commutes with quasi-coherent cohomology on `Proj (Sym M)` in degrees at least the
family cardinality minus one, by the associated standard open cover.
Together these results give scalar extension in every degree for any finite free module
(`bijective_cohomologyBaseChange_twistingSheaf`).

## References

* [Stacks Project, Lemma 30.8.1](https://stacks.math.columbia.edu/tag/01XT), for the
  cohomology calculation for `𝒪(m)` on projective space.
* [Stacks Project, Lemma 30.8.2](https://stacks.math.columbia.edu/tag/01XV), for compatibility
  with extension of the coefficient ring.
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
local notation "H" => IsPullback.toCommSq (Proj.isPullback_symmetricAlgebra_baseChange R S M :
  CategoryTheory.IsPullback f (Proj ℬ ↘ Spec (CommRingCat.of S))
    (Proj 𝒜 ↘ Spec (CommRingCat.of R))
    (Spec.map (CommRingCat.ofHom (algebraMap R S))))

private theorem cohomologyZeroBaseLinearEquiv_baseChange_one_tmul (m : ℤ)
    (x : Cohomology (Proj.twistingSheaf 𝒜 m) 0) :
    cohomologyZeroBaseLinearEquiv S (Proj ℬ) (Proj.twistingSheaf ℬ m)
      (cohomologyBaseLinearEquivOfIso S
        (Proj.pullbackTwistingSheafSymmetricBaseChangeIso R S M m) 0
        (cohomologyBaseChange (R := R) (R' := S) (g := f) H
          (Proj.twistingSheaf 𝒜 m) 0 (1 ⊗ₜ[R] x))) =
    (Proj.pullbackTwistingSheafSymmetricBaseChangeIso R S M m).hom.app ⊤
      ((f).pullbackSections (Proj.twistingSheaf 𝒜 m) ⊤
        (cohomologyZeroBaseLinearEquiv R (Proj 𝒜) _ x)) := by
  simp only [cohomologyBaseLinearEquivOfIso_apply, cohomologyZeroBaseLinearEquiv_naturality]
  refine congrArg
    (fun z ↦ (Proj.pullbackTwistingSheafSymmetricBaseChangeIso R S M m).hom.app ⊤ z) ?_
  have ht := cohomologyBaseChange_tmul (R := R) (R' := S) (g := f) H
    (Proj.twistingSheaf 𝒜 m) 0 1 x
  exact (congrArg (cohomologyZeroBaseLinearEquiv S (Proj ℬ) _) (ht.trans (one_smul S _))).trans
    ((f).cohomologyZeroBaseLinearEquiv_cohomologyPullback (R := R) (R' := S) _ x)

/-- In coordinates given by homogeneous forms, the canonical comparison for a nonnegative twist
is the scalar extension of the corresponding homogeneous submodule. -/
private theorem cohomologyBaseChange_zero_twistingSheaf_homogeneous {κ : Type*} [Nontrivial κ]
    (b : Module.Basis κ R M) (j : ℕ) (y : S ⊗[R] Cohomology (Proj.twistingSheaf 𝒜 j) 0) :
    cohomologyZeroTwistingSheafLinearEquiv j (b.baseChange S)
      (cohomologyBaseLinearEquivOfIso S
        (Proj.pullbackTwistingSheafSymmetricBaseChangeIso R S M j) 0
        (cohomologyBaseChange (R := R) (R' := S) (g := f) H
          (Proj.twistingSheaf 𝒜 j) 0 y)) =
    (homogeneousSubmoduleEquivBaseChange j).symm
      ((cohomologyZeroTwistingSheafLinearEquiv j b).baseChange R S _ _ y) := by
  let e := Proj.pullbackTwistingSheafSymmetricBaseChangeIso R S M j
  let c := cohomologyBaseChange (R := R) (R' := S) (g := f) H (Proj.twistingSheaf 𝒜 j) 0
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
      simp only [c, e, cohomologyZeroBaseLinearEquiv_baseChange_one_tmul, eR, eS,
        cohomologyZeroTwistingSheafLinearEquiv_symm_apply,
        LinearEquiv.apply_symm_apply]
      exact
        Proj.pullbackTwistingSheafSymmetricBaseChangeIso_hom_app_pullbackSections_toTwistingSheaf
          R S M j r
    refine LinearMap.ext fun a ↦ ?_
    induction a using TensorProduct.inductionOn with
    | tmul s x =>
      have hs : s • (1 ⊗ₜ[R] x) = s ⊗ₜ[R] x := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [← hs, lhs.map_smul, rhs.map_smul, hunit]
    | add x y hx hy => rw [lhs.map_add, rhs.map_add, hx, hy]
  exact DFunLike.congr_fun hcomp y

/-- The canonical base-change map on global sections of a twisting sheaf is
bijective over any coefficient algebra when the free module has at least two basis elements. -/
theorem bijective_cohomologyBaseChange_zero_twistingSheaf {κ : Type*} [Nontrivial κ]
    (b : Module.Basis κ R M) (m : ℤ) :
    Function.Bijective
      (cohomologyBaseChange (R := R) (R' := S) (g := f) H (Proj.twistingSheaf 𝒜 m) 0) := by
  let e := Proj.pullbackTwistingSheafSymmetricBaseChangeIso R S M m
  let c := cohomologyBaseChange (R := R) (R' := S) (g := f) H (Proj.twistingSheaf 𝒜 m) 0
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
  have hfun : target ∘ c = eForm ∘ eR.baseChange R S _ _ :=
    funext (cohomologyBaseChange_zero_twistingSheaf_homogeneous R S M b j)
  apply (Function.Bijective.of_comp_iff' target.bijective c).mp
  rw [hfun]
  exact eForm.bijective.comp (eR.baseChange R S _ _).bijective

/-- Extension of scalars identifies the global sections of the twist with those
of the same twist on the projective scheme over the new coefficient ring. -/
def cohomologyBaseChangeZeroTwistingSheafLinearEquiv {κ : Type*} [Nontrivial κ]
    (b : Module.Basis κ R M) (m : ℤ) :
    S ⊗[R] Cohomology (Proj.twistingSheaf 𝒜 m) 0 ≃ₗ[S]
      Cohomology (Proj.twistingSheaf ℬ m) 0 :=
  (LinearEquiv.ofBijective _ (bijective_cohomologyBaseChange_zero_twistingSheaf R S M b m)).trans
    (cohomologyBaseLinearEquivOfIso S (Proj.pullbackTwistingSheafSymmetricBaseChangeIso R S M m) 0)

/-- The degree-zero equivalence is the canonical cohomology comparison followed by the
identification of the pulled-back twisting sheaf with the scalar-extended twisting sheaf. -/
theorem cohomologyBaseChangeZeroTwistingSheafLinearEquiv_apply {κ : Type*} [Nontrivial κ]
    (b : Module.Basis κ R M) (m : ℤ) (y : S ⊗[R] Cohomology (Proj.twistingSheaf 𝒜 m) 0) :
    cohomologyBaseChangeZeroTwistingSheafLinearEquiv R S M b m y =
      cohomologyBaseLinearEquivOfIso S
        (Proj.pullbackTwistingSheafSymmetricBaseChangeIso R S M m) 0
        (cohomologyBaseChange H (Proj.twistingSheaf 𝒜 m) 0 y) := by
  rw [cohomologyBaseChangeZeroTwistingSheafLinearEquiv, LinearEquiv.trans_apply,
    LinearEquiv.ofBijective_apply]

/-- The degree-zero base-change equivalence for a nonnegative twist is extension of scalars in
homogeneous-form coordinates. -/
theorem cohomologyBaseChangeZeroTwistingSheafLinearEquiv_homogeneous {κ : Type*} [Nontrivial κ]
    (b : Module.Basis κ R M) (j : ℕ) (y : S ⊗[R] Cohomology (Proj.twistingSheaf 𝒜 j) 0) :
    cohomologyZeroTwistingSheafLinearEquiv j (b.baseChange S)
      (cohomologyBaseChangeZeroTwistingSheafLinearEquiv R S M b j y) =
    (homogeneousSubmoduleEquivBaseChange j).symm
      ((cohomologyZeroTwistingSheafLinearEquiv j b).baseChange R S _ _ y) := by
  rw [cohomologyBaseChangeZeroTwistingSheafLinearEquiv_apply]
  exact cohomologyBaseChange_zero_twistingSheaf_homogeneous R S M b j y

/-- In homogeneous-form coordinates a pure tensor extends its homogeneous form with the given
coefficient. -/
@[simp]
theorem cohomologyBaseChangeZeroTwistingSheafLinearEquiv_homogeneous_tmul {κ : Type*}
    [Nontrivial κ] (b : Module.Basis κ R M) (j : ℕ) (s : S)
    (x : Cohomology (Proj.twistingSheaf 𝒜 j) 0) :
    cohomologyZeroTwistingSheafLinearEquiv j (b.baseChange S)
      (cohomologyBaseChangeZeroTwistingSheafLinearEquiv R S M b j (s ⊗ₜ[R] x)) =
    (homogeneousSubmoduleEquivBaseChange j).symm
      (s ⊗ₜ[R] cohomologyZeroTwistingSheafLinearEquiv j b x) := by
  rw [cohomologyBaseChangeZeroTwistingSheafLinearEquiv_homogeneous, LinearEquiv.baseChange_tmul]

/-- On a pure tensor the global-section comparison is the coefficient times
the pulled-back class under the comparison of twisting sheaves.
Use the homogeneous-coordinate simp lemma for homogeneous forms. -/
theorem cohomologyBaseChangeZeroTwistingSheafLinearEquiv_tmul {κ : Type*} [Nontrivial κ]
    (b : Module.Basis κ R M) (m : ℤ) (s : S) (x : Cohomology (Proj.twistingSheaf 𝒜 m) 0) :
    cohomologyBaseChangeZeroTwistingSheafLinearEquiv R S M b m (s ⊗ₜ[R] x) =
      s • cohomologyMapBaseLinear S (Proj ℬ)
        (Proj.pullbackTwistingSheafSymmetricBaseChangeIso R S M m).hom 0
        ((f).cohomologyPullback _ 0 x) := by
  rw [cohomologyBaseChangeZeroTwistingSheafLinearEquiv_apply]
  let e := cohomologyBaseLinearEquivOfIso S
    (Proj.pullbackTwistingSheafSymmetricBaseChangeIso R S M m) 0
  have ht := cohomologyBaseChange_tmul (R := R) (R' := S) (g := f) H
    (Proj.twistingSheaf 𝒜 m) 0 s x
  simpa only [e, cohomologyBaseLinearEquivOfIso_apply] using
    (congrArg e ht).trans (e.map_smul s _)

/-- On the projective spectrum of a symmetric algebra with a finite spanning family, the
cohomology of any quasi-coherent module commutes with arbitrary coefficient extension once
the degree is at least the number of generators minus one. -/
theorem bijective_cohomologyBaseChange_of_span_eq_top {κ : Type*} [Finite κ]
    (v : κ → M) (hv : Submodule.span R (Set.range v) = ⊤)
    (F : (Proj 𝒜).Modules) [F.IsQuasicoherent] {q : ℕ} (hq : Nat.card κ ≤ q + 1) :
    Function.Bijective
      (cohomologyBaseChange (R := R) (R' := S) (g := f) H F q) :=
  bijective_cohomologyBaseChange_of_card_le (Proj.isPullback_symmetricAlgebra_baseChange R S M)
    (fun i ↦ Proj.basicOpen 𝒜 (_root_.SymmetricAlgebra.ι R M (v i))) F
    (isAffineOpen_finset_inf_basicOpen_ι R M v) (iSup_basicOpen_ι_eq_top R M v hv) hq

/-- The canonical comparison is bijective in positive-degree vanishing ranges: intermediate
degrees and twists above the negative basis-cardinality bound.
For degrees at least the basis cardinality minus one, use
`bijective_cohomologyBaseChange_of_span_eq_top` with the basis as a spanning family. -/
theorem bijective_cohomologyBaseChange_twistingSheaf_of_vanishing_range {κ : Type*} [Fintype κ]
    (b : Module.Basis κ R M) (m : ℤ) {q : ℕ} (hq : 0 < q)
    (h : q + 1 < Fintype.card κ ∨ -(Fintype.card κ : ℤ) < m) :
    Function.Bijective
      (cohomologyBaseChange (R := R) (R' := S) (g := f) H (Proj.twistingSheaf 𝒜 m) q) := by
  have vanishes {A N : Type u} [CommRing A] [AddCommMonoid N] [Module A N]
      (basis : Module.Basis κ A N) :
      Subsingleton (Cohomology (Proj.twistingSheaf (homogeneousSubmodule A N) m) q) := by
    rcases h with hlt | hm
    · exact basis.subsingleton_cohomology_twistingSheaf_of_lt_card m hq hlt
    · exact basis.subsingleton_cohomology_twistingSheaf_of_neg_card_lt hm hq
  have := vanishes b
  have := (cohomologyBaseLinearEquivOfIso S
    (Proj.pullbackTwistingSheafSymmetricBaseChangeIso R S M m) q).toEquiv.subsingleton_congr.mpr
      (vanishes (b.baseChange S))
  exact Function.bijective_of_subsingleton' _

/-- Cohomology of a twisting sheaf on the projective spectrum of a finite free module
commutes with arbitrary coefficient extension in every degree. -/
theorem bijective_cohomologyBaseChange_twistingSheaf {κ : Type*} [Finite κ]
    (b : Module.Basis κ R M) (m : ℤ) (q : ℕ) :
    Function.Bijective
      (cohomologyBaseChange (R := R) (R' := S) (g := f) H (Proj.twistingSheaf 𝒜 m) q) := by
  by_cases h : Nat.card κ ≤ q + 1
  · exact bijective_cohomologyBaseChange_of_span_eq_top R S M b b.span_eq
      (Proj.twistingSheaf 𝒜 m) h
  · have hlt := lt_of_not_ge h
    let : Nontrivial κ := Finite.one_lt_card_iff_nontrivial.mp
      (lt_of_le_of_lt (Nat.succ_le_succ (Nat.zero_le q)) hlt)
    cases q with
    | zero => exact bijective_cohomologyBaseChange_zero_twistingSheaf R S M b m
    | succ q =>
      let := Fintype.ofFinite κ
      exact bijective_cohomologyBaseChange_twistingSheaf_of_vanishing_range R S M b m
        (Nat.succ_pos _) (Or.inl (by simpa only [Nat.card_eq_fintype_card] using hlt))

end

end TauCeti.SymmetricAlgebra
