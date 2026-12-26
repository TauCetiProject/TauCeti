/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.HopfIdealPoints.IdentityComponent
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.StandardComodule.PolynomialAction
public import TauCeti.Algebra.AlgebraicGroup.Representation.Stabilizer
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Polynomial.Stabilizer

/-!
# Stabilizers of closed subsets of projective space in `GLₙ`

Polynomials in `n` variables form a comodule over the coordinate Hopf algebra `O(GLₙ)`
(`TauCeti.GeneralLinear.polynomialActionComodule`), on which an invertible matrix `g` acts by the
substitution of standard vectors `TauCeti.polynomialAction g`, `X j ↦ ∑ i, gᵢⱼ X i`. This is the
action whose projective shadow is `Matrix.GeneralLinearGroup.polynomialProjHomeomorph`.

For a set `Z` of points of projective space over a field and a degree `d`, the stabilizer of the
forms of degree `d` vanishing on `Z` is therefore a closed subgroup of `GLₙ`, cut out by the Hopf
ideal `Set.vanishingFormsStabilizerHopfIdeal`. Its rational points are the invertible matrices
carrying these forms onto themselves. When these forms cut out `Z`, they are exactly the invertible
matrices whose projective transformation carries `Z` onto itself. Every closed subset of
projective space is cut out by its forms of all sufficiently large degrees, so the setwise
stabilizer of a closed subset of projective space is the group of rational points of a closed
subgroup of `GLₙ`. No reducedness is claimed: the subgroup is the stabilizer of a space of
equations, and only its rational points are identified.

In Rosenlicht's proof that a curve of genus at least two has finitely many automorphisms, this
subgroup is the preimage in `GLₙ` of the algebraic group of projective transformations preserving
a projective model of the curve. It contains the scalar matrices, which act trivially on
projective space, so it is not itself that group of projective transformations: the finiteness
argument must show that its identity component acts trivially on the model, not that this
identity component is trivial. Its Hopf ideal is an ideal of the coordinate Hopf algebra of `GLₙ`,
which is of finite type (`TauCeti.GeneralLinear.finiteTypeCoordinateHopfAlgebra`), so the rational
points of the identity component of the subgroup have finite index in its rational points
(`TauCeti.GeneralLinear.isFiniteRelIndex_hopfIdealPointsSubgroup_identityComponent`). Read as
groups of invertible matrices, these rational points are the setwise stabilizer
`Set.polynomialProjStabilizer`.

## Main declarations

* `Set.vanishingFormsStabilizerHopfIdeal`: the Hopf ideal of the stabilizer of the degree-`d`
  forms vanishing on a set of projective points.
* `Set.mem_quotientPointsSubgroup_vanishingFormsStabilizerHopfIdeal_iff_map_vanishingForms_eq`:
  its rational points are the matrices carrying these forms onto themselves.
* `Set.mem_quotientPointsSubgroup_vanishingFormsStabilizerHopfIdeal_iff`: when these forms cut out
  the set, its rational points are the matrices preserving the set.
* `IsClosed.exists_forall_mem_quotientPointsSubgroup_vanishingFormsStabilizerHopfIdeal_iff`: for a
  closed set this holds in every sufficiently large degree.
* `Submodule.mem_hopfIdealPointsSubgroup_stabilizerHopfIdeal_map_subtype_iff`: for any subspace
  `W` of the forms of degree `d`, the invertible matrices in the closed subgroup cut out by the
  stabilizer Hopf ideal of `W` are those whose representation on forms preserves `W`.
* `Set.mem_hopfIdealPointsSubgroup_vanishingFormsStabilizerHopfIdeal_iff`: the same description of
  the stabilizer of the vanishing forms, as a group of invertible matrices.
* `IsClosed.exists_forall_hopfIdealPointsSubgroup_vanishingFormsStabilizerHopfIdeal_eq`: for a
  closed set and every large degree, this group of invertible matrices is the setwise stabilizer.
* `IsClosed.exists_forall_isFiniteRelIndex_identityComponent_polynomialProjStabilizer`: the
  rational points of the identity component of that closed subgroup have finite index in the
  setwise stabilizer.

## References

* M. Rosenlicht, *Automorphisms of function fields*, Trans. Amer. Math. Soc. 79 (1955), 1–11,
  Section 2, second lemma.
* J. S. Milne, *Algebraic Groups* (2017), §1.d, Chapter 4 and Theorem 4.27.
-/

public section

open MvPolynomial TauCeti

universe u

noncomputable section

attribute [local instance] MvPolynomial.gradedAlgebra

namespace Submodule

open TauCeti.GeneralLinear

variable {k : Type u} [Field k] {n d : ℕ}

/-- **The rational points of the stabilizer of a subspace of forms.** For a subspace `W` of the
forms of degree `d`, an invertible matrix lies in the closed subgroup cut out by the stabilizer
Hopf ideal of `W`, for the action of `GLₙ` by the substitution of standard vectors, exactly when
its representation on forms of degree `d` preserves `W`. -/
theorem mem_hopfIdealPointsSubgroup_stabilizerHopfIdeal_map_subtype_iff
    (W : Submodule k (homogeneousSubmodule (Fin n) k d)) (g : GL (Fin n) k) :
    letI := polynomialActionComodule k n
    g ∈ hopfIdealPointsSubgroup n
        ((W.map (homogeneousSubmodule (Fin n) k d).subtype).stabilizerHopfIdeal
          (coordinateHopfAlgebra k n)) k ↔
      W.map (polynomialRep (Fin n) k d g) = W := by
  let _ := polynomialActionComodule k n
  let ι := (homogeneousSubmodule (Fin n) k d).subtype
  obtain ⟨q, rfl⟩ := (pointsMulEquiv (R := k) (A := k) n).surjective g
  -- On forms of degree `d`, the point acts by the substitution `TauCeti.polynomialRep`.
  have hcomm : Comodule.basePointsRepresentation (H := coordinateHopfAlgebra k n)
      (MvPolynomial (Fin n) k) q ∘ₗ ι = ι ∘ₗ polynomialRep (Fin n) k d (pointsMulEquiv n q) :=
    LinearMap.ext fun p ↦ by
      simp [ι, pointsMulEquiv_apply]
  rw [pointsMulEquiv_mem_hopfIdealPointsSubgroup_iff,
    Submodule.mem_quotientPointsSubgroup_stabilizerHopfIdeal_iff, ← Submodule.map_comp, hcomm,
    Submodule.map_comp]
  exact (Submodule.map_injective_of_injective (Submodule.injective_subtype _)).eq_iff

end Submodule

namespace Set

open AlgebraicGeometry Matrix.GeneralLinearGroup TauCeti.GeneralLinear

variable {k : Type u} [Field k] {n : ℕ}

/-- The **stabilizer of the degree-`d` equations** of a set `Z` of points of projective space over
a field `k`, as a Hopf ideal of the coordinate Hopf algebra of `GLₙ`. It cuts out the closed
subgroup whose points carry the forms of degree `d` vanishing on `Z` onto themselves, for the
action of `GLₙ` on polynomials by substitution of standard vectors
(`TauCeti.GeneralLinear.polynomialActionComodule`). -/
def vanishingFormsStabilizerHopfIdeal
    (Z : Set (ProjectiveSpectrum (homogeneousSubmodule (Fin n) k))) (d : ℕ) :
    HopfIdeal k (coordinateHopfAlgebra k n) :=
  letI := polynomialActionComodule k n
  ((Z.vanishingForms d).map (homogeneousSubmodule (Fin n) k d).subtype).stabilizerHopfIdeal
    (coordinateHopfAlgebra k n)

/-- The stabilizer Hopf ideal of the degree-`d` equations of `Z` is the stabilizer Hopf ideal of
the subspace of polynomials formed by these equations. -/
theorem vanishingFormsStabilizerHopfIdeal_def
    (Z : Set (ProjectiveSpectrum (homogeneousSubmodule (Fin n) k))) (d : ℕ) :
    letI := polynomialActionComodule k n
    Z.vanishingFormsStabilizerHopfIdeal d =
      ((Z.vanishingForms d).map (homogeneousSubmodule (Fin n) k d).subtype).stabilizerHopfIdeal
        (coordinateHopfAlgebra k n) := (rfl)

/-- **Rational points of the stabilizer of the equations of a projective set.** A rational point
of `GLₙ` lies in the closed subgroup cut out by `Z.vanishingFormsStabilizerHopfIdeal d` exactly when
its substitution of standard vectors carries the forms of degree `d` vanishing on `Z` onto
themselves. -/
theorem mem_quotientPointsSubgroup_vanishingFormsStabilizerHopfIdeal_iff_map_vanishingForms_eq
    (Z : Set (ProjectiveSpectrum (homogeneousSubmodule (Fin n) k))) (d : ℕ)
    (g : WithConv (coordinateHopfAlgebra k n →ₐ[k] k)) :
    g ∈ CommHopfAlgCat.quotientPointsSubgroup (coordinateHopfAlgebra k n)
        (Z.vanishingFormsStabilizerHopfIdeal d) (CommAlgCat.of k k) ↔
      (Z.vanishingForms d).map (polynomialRep (Fin n) k d (pointToGeneralLinear n g)) =
        Z.vanishingForms d := by
  let _ := polynomialActionComodule k n
  let ι := (homogeneousSubmodule (Fin n) k d).subtype
  -- On forms of degree `d`, the point acts by the substitution `TauCeti.polynomialRep`.
  have hcomm : Comodule.basePointsRepresentation (H := coordinateHopfAlgebra k n)
      (MvPolynomial (Fin n) k) g ∘ₗ ι = ι ∘ₗ polynomialRep (Fin n) k d (pointToGeneralLinear n g) :=
    LinearMap.ext fun p ↦ by
      simp [ι]
  rw [vanishingFormsStabilizerHopfIdeal_def,
    Submodule.mem_quotientPointsSubgroup_stabilizerHopfIdeal_iff, ← Submodule.map_comp, hcomm,
    Submodule.map_comp]
  exact (Submodule.map_injective_of_injective (Submodule.injective_subtype _)).eq_iff

/-- **Rational points of the stabilizer of the equations of a projective set.** If the forms of
degree `d` vanishing on `Z` cut out `Z`, a rational point of `GLₙ` lies in the closed subgroup cut
out by `Z.vanishingFormsStabilizerHopfIdeal d` exactly when its projective transformation carries
`Z` onto itself. -/
theorem mem_quotientPointsSubgroup_vanishingFormsStabilizerHopfIdeal_iff
    (Z : Set (ProjectiveSpectrum (homogeneousSubmodule (Fin n) k))) (d : ℕ)
    (hcut : ProjectiveSpectrum.zeroLocus (homogeneousSubmodule (Fin n) k)
      {p ∈ ProjectiveSpectrum.vanishingIdeal Z | p.IsHomogeneous d} = Z)
    (g : WithConv (coordinateHopfAlgebra k n →ₐ[k] k)) :
    g ∈ CommHopfAlgCat.quotientPointsSubgroup (coordinateHopfAlgebra k n)
        (Z.vanishingFormsStabilizerHopfIdeal d) (CommAlgCat.of k k) ↔
      polynomialProjHomeomorph (pointToGeneralLinear n g) '' Z = Z := by
  rw [Z.image_polynomialProjHomeomorph_eq_iff_map_vanishingForms_eq d hcut,
    mem_quotientPointsSubgroup_vanishingFormsStabilizerHopfIdeal_iff_map_vanishingForms_eq]

/-- **The rational points of the stabilizer of the vanishing forms.** An invertible matrix lies in
the closed subgroup cut out by `Set.vanishingFormsStabilizerHopfIdeal` exactly when its
representation on forms of degree `d` preserves the forms vanishing on `Z`. -/
theorem mem_hopfIdealPointsSubgroup_vanishingFormsStabilizerHopfIdeal_iff
    (Z : Set (ProjectiveSpectrum (homogeneousSubmodule (Fin n) k))) (d : ℕ) (g : GL (Fin n) k) :
    g ∈ hopfIdealPointsSubgroup n (Z.vanishingFormsStabilizerHopfIdeal d) k ↔
      (Z.vanishingForms d).map (polynomialRep (Fin n) k d g) = Z.vanishingForms d := by
  rw [vanishingFormsStabilizerHopfIdeal_def]
  exact (Z.vanishingForms d).mem_hopfIdealPointsSubgroup_stabilizerHopfIdeal_map_subtype_iff g

end Set

open Matrix.GeneralLinearGroup TauCeti.GeneralLinear in
/-- **The stabilizer of a closed projective set is algebraic.** For a closed subset `Z` of
projective space over a field, in every sufficiently large degree `d` the rational points of the
closed subgroup of `GLₙ` cut out by `Z.vanishingFormsStabilizerHopfIdeal d` are exactly the points
whose projective transformation carries `Z` onto itself. -/
theorem IsClosed.exists_forall_mem_quotientPointsSubgroup_vanishingFormsStabilizerHopfIdeal_iff
    {k : Type u} [Field k] {n : ℕ}
    {Z : Set (ProjectiveSpectrum (homogeneousSubmodule (Fin n) k))} (hZ : IsClosed Z) :
    ∃ N : ℕ, ∀ d ≥ N, ∀ g : WithConv (coordinateHopfAlgebra k n →ₐ[k] k),
      g ∈ CommHopfAlgCat.quotientPointsSubgroup (coordinateHopfAlgebra k n)
          (Z.vanishingFormsStabilizerHopfIdeal d) (CommAlgCat.of k k) ↔
        polynomialProjHomeomorph (pointToGeneralLinear n g) '' Z = Z := by
  obtain ⟨N, hN⟩ := hZ.exists_forall_projectiveSpectrum_zeroLocus_eq
  exact ⟨N, fun d hd ↦
    Z.mem_quotientPointsSubgroup_vanishingFormsStabilizerHopfIdeal_iff d (hN d hd)⟩

namespace IsClosed

open Matrix.GeneralLinearGroup TauCeti.GeneralLinear

variable {k : Type u} [Field k] {n : ℕ}
  {Z : Set (ProjectiveSpectrum (homogeneousSubmodule (Fin n) k))}

/-- **The setwise stabilizer of a closed subset of projective space is a closed subgroup of
`GLₙ`.** For every sufficiently large degree `d`, the closed subgroup cut out by the stabilizer
Hopf ideal of the forms of degree `d` vanishing on `Z` has the setwise stabilizer of `Z` as its
group of rational points. -/
theorem exists_forall_hopfIdealPointsSubgroup_vanishingFormsStabilizerHopfIdeal_eq
    (hZ : IsClosed Z) :
    ∃ N : ℕ, ∀ d ≥ N,
      hopfIdealPointsSubgroup n (Z.vanishingFormsStabilizerHopfIdeal d) k =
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
          (H := FiniteTypeCommHopfAlgCat.of k (coordinateHopfAlgebra k n))) k).IsFiniteRelIndex
        Z.polynomialProjStabilizer := by
  obtain ⟨N, hN⟩ := hZ.exists_forall_hopfIdealPointsSubgroup_vanishingFormsStabilizerHopfIdeal_eq
  exact ⟨N, fun d hd ↦ hN d hd ▸ inferInstance⟩

end IsClosed
