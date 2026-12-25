/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Polynomial.Stabilizer
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.HopfIdealPoints.IdentityComponent
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Polynomial.Substitution
public import TauCeti.Algebra.AlgebraicGroup.Representation.Stabilizer

/-!
# Stabilizers of closed subsets of projective space as closed subgroups of `GLₙ`

Let `Z` be a subset of polynomial projective space in `n` variables over a field `K`. The forms of
degree `d` vanishing on `Z` form a subspace of the polynomials, on which `GLₙ` acts by the
substitution of standard vectors (`TauCeti.GeneralLinear.polynomialActionComodule`). The
stabilizer Hopf ideal of that subspace, `Set.vanishingFormsStabilizerHopfIdeal`, cuts out a closed
subgroup of `GLₙ` whose rational points are the invertible matrices preserving those forms.

When `Z` is closed and `d` is large, these are exactly the matrices whose projective coordinate
homeomorphism `Matrix.GeneralLinearGroup.polynomialProjHomeomorph` maps `Z` onto itself, by the
detection of setwise stabilizers on the forms of one large degree
(`IsClosed.exists_forall_image_polynomialProjHomeomorph_eq_iff_map_vanishingForms_eq`). Hence the
setwise stabilizer `Set.polynomialProjStabilizer` of a closed subset of projective space is the
group of rational points of a closed subgroup scheme of `GLₙ`, of finite type over `K`. In
particular the rational points of its identity component form a subgroup of finite index in the
setwise stabilizer, over every field.

## Main declarations

* `Submodule.mem_hopfIdealPointsSubgroup_stabilizerHopfIdeal_map_subtype_iff`: for any subspace
  `W` of the forms of degree `d`, the rational points of the closed subgroup cut out by the
  stabilizer Hopf ideal of `W` are the matrices whose representation on forms preserves `W`.
* `Set.vanishingFormsStabilizerHopfIdeal`: the Hopf ideal of the stabilizer of the forms of a
  given degree vanishing on a subset of projective space.
* `Set.mem_hopfIdealPointsSubgroup_vanishingFormsStabilizerHopfIdeal_iff`: its rational points
  are the matrices whose representation on forms preserves the vanishing forms.
* `IsClosed.exists_forall_hopfIdealPointsSubgroup_vanishingFormsStabilizerHopfIdeal_eq`: for a
  closed subset and every large degree, the closed subgroup cut out by that Hopf ideal has the
  setwise stabilizer as its group of rational points.
* `IsClosed.exists_forall_isFiniteRelIndex_identityComponent_polynomialProjStabilizer`: the
  rational points of the identity component of that closed subgroup have finite index in the
  setwise stabilizer.

## References

* M. Rosenlicht, *Automorphisms of function fields*, Trans. Amer. Math. Soc. 79 (1955),
  1–11, Section 2, second lemma.
* J. S. Milne, *Algebraic Groups* (2017), §§1.d and 4.a.
-/

public section

open MvPolynomial TauCeti TauCeti.GeneralLinear Matrix.GeneralLinearGroup

attribute [local instance] MvPolynomial.gradedAlgebra

namespace Submodule

variable {K : Type*} [Field K] {n d : ℕ}

/-- **The rational points of the stabilizer of a subspace of forms.** For a subspace `W` of the
forms of degree `d`, an invertible matrix lies in the closed subgroup cut out by the stabilizer
Hopf ideal of `W`, for the action of `GLₙ` by the substitution of standard vectors, exactly when
its representation on forms of degree `d` preserves `W`. -/
theorem mem_hopfIdealPointsSubgroup_stabilizerHopfIdeal_map_subtype_iff
    (W : Submodule K (homogeneousSubmodule (Fin n) K d)) (g : GL (Fin n) K) :
    letI := polynomialActionComodule K n
    g ∈ hopfIdealPointsSubgroup n
        ((W.map (homogeneousSubmodule (Fin n) K d).subtype).stabilizerHopfIdeal
          (coordinateHopfAlgebra K n)) K ↔
      W.map (polynomialRep (Fin n) K d g) = W := by
  let _ := polynomialActionComodule K n
  obtain ⟨q, rfl⟩ := (pointsMulEquiv (R := K) (A := K) n).surjective g
  -- On forms of degree `d`, the substitution of standard vectors is `polynomialRep`.
  have hcomp : (polynomialAction (pointsMulEquiv n q : Matrix (Fin n) (Fin n) K)).toLinearMap ∘ₗ
      (homogeneousSubmodule (Fin n) K d).subtype =
        (homogeneousSubmodule (Fin n) K d).subtype ∘ₗ
          polynomialRep (Fin n) K d (pointsMulEquiv n q) :=
    LinearMap.ext fun p ↦ (coe_polynomialRep_apply _ p).symm
  have hrep : Comodule.basePointsRepresentation (H := coordinateHopfAlgebra K n)
      (MvPolynomial (Fin n) K) q =
        (polynomialAction (pointsMulEquiv n q : Matrix (Fin n) (Fin n) K)).toLinearMap :=
    LinearMap.ext (basePointsRepresentation_polynomialActionComodule q)
  rw [pointsMulEquiv_mem_hopfIdealPointsSubgroup_iff,
    Submodule.mem_quotientPointsSubgroup_stabilizerHopfIdeal_iff, hrep, ← Submodule.map_comp,
    hcomp, Submodule.map_comp]
  exact (Submodule.map_injective_of_injective (Submodule.injective_subtype _)).eq_iff

end Submodule

namespace Set

variable {K : Type*} [Field K] {n : ℕ}

/-- The Hopf ideal of the stabilizer of the forms of degree `d` vanishing on a subset `Z` of
polynomial projective space, for the action of `GLₙ` by the substitution of standard vectors.
It cuts out the closed subgroup of `GLₙ` preserving these forms. -/
noncomputable def vanishingFormsStabilizerHopfIdeal
    (Z : Set (ProjectiveSpectrum (homogeneousSubmodule (Fin n) K))) (d : ℕ) :
    HopfIdeal K (coordinateHopfAlgebra K n) :=
  letI := polynomialActionComodule K n
  ((Z.vanishingForms d).map (homogeneousSubmodule (Fin n) K d).subtype).stabilizerHopfIdeal
    (coordinateHopfAlgebra K n)

/-- The stabilizer Hopf ideal of the vanishing forms is `Submodule.stabilizerHopfIdeal` of the
forms of degree `d` vanishing on `Z`, in the comodule `polynomialActionComodule`. -/
theorem vanishingFormsStabilizerHopfIdeal_def
    (Z : Set (ProjectiveSpectrum (homogeneousSubmodule (Fin n) K))) (d : ℕ) :
    letI := polynomialActionComodule K n
    Z.vanishingFormsStabilizerHopfIdeal d =
      ((Z.vanishingForms d).map (homogeneousSubmodule (Fin n) K d).subtype).stabilizerHopfIdeal
        (coordinateHopfAlgebra K n) :=
  (rfl)

/-- **The rational points of the stabilizer of the vanishing forms.** An invertible matrix lies in
the closed subgroup cut out by `Set.vanishingFormsStabilizerHopfIdeal` exactly when its
representation on forms of degree `d` preserves the forms vanishing on `Z`. -/
theorem mem_hopfIdealPointsSubgroup_vanishingFormsStabilizerHopfIdeal_iff
    (Z : Set (ProjectiveSpectrum (homogeneousSubmodule (Fin n) K))) (d : ℕ) (g : GL (Fin n) K) :
    g ∈ hopfIdealPointsSubgroup n (Z.vanishingFormsStabilizerHopfIdeal d) K ↔
      (Z.vanishingForms d).map (polynomialRep (Fin n) K d g) = Z.vanishingForms d := by
  rw [vanishingFormsStabilizerHopfIdeal_def]
  exact (Z.vanishingForms d).mem_hopfIdealPointsSubgroup_stabilizerHopfIdeal_map_subtype_iff g

end Set

namespace IsClosed

variable {K : Type*} [Field K] {n : ℕ}
  {Z : Set (ProjectiveSpectrum (homogeneousSubmodule (Fin n) K))}

/-- **The setwise stabilizer of a closed subset of projective space is a closed subgroup of
`GLₙ`.** For every sufficiently large degree `d`, the closed subgroup cut out by the stabilizer
Hopf ideal of the forms of degree `d` vanishing on `Z` has the setwise stabilizer of `Z` as its
group of rational points. -/
theorem exists_forall_hopfIdealPointsSubgroup_vanishingFormsStabilizerHopfIdeal_eq
    (hZ : IsClosed Z) :
    ∃ N : ℕ, ∀ d ≥ N,
      hopfIdealPointsSubgroup n (Z.vanishingFormsStabilizerHopfIdeal d) K =
        Z.polynomialProjStabilizer := by
  obtain ⟨N, hN⟩ := hZ.exists_forall_image_polynomialProjHomeomorph_eq_iff_map_vanishingForms_eq
  refine ⟨N, fun d hd ↦ Subgroup.ext fun g ↦ ?_⟩
  rw [Set.mem_hopfIdealPointsSubgroup_vanishingFormsStabilizerHopfIdeal_iff,
    Set.mem_polynomialProjStabilizer, hN d hd g]

/-- **The identity component of the stabilizer has finite index.** For every sufficiently large
degree `d`, the rational points of the identity component of the closed subgroup cut out by
`Set.vanishingFormsStabilizerHopfIdeal` form a subgroup of finite index in the setwise
stabilizer of the closed subset `Z`. -/
theorem exists_forall_isFiniteRelIndex_identityComponent_polynomialProjStabilizer
    (hZ : IsClosed Z) :
    ∃ N : ℕ, ∀ d ≥ N,
      (hopfIdealPointsSubgroup n
        ((Z.vanishingFormsStabilizerHopfIdeal d).identityComponent
          (H := FiniteTypeCommHopfAlgCat.of K (coordinateHopfAlgebra K n))) K).IsFiniteRelIndex
        Z.polynomialProjStabilizer := by
  obtain ⟨N, hN⟩ := hZ.exists_forall_hopfIdealPointsSubgroup_vanishingFormsStabilizerHopfIdeal_eq
  exact ⟨N, fun d hd ↦ hN d hd ▸ inferInstance⟩

end IsClosed
