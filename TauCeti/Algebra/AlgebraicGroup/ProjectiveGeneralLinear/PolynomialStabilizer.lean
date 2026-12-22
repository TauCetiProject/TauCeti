/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Polynomial.Stabilizer
public import TauCeti.Algebra.AlgebraicGroup.ProjectiveGeneralLinear.Conjugation
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Image.Points

/-!
# Closed projective stabilizers of polynomial subspaces

The closed image in `PGLₙ` of the general-linear stabilizer of a polynomial subspace is an
affine group scheme of finite type. Over an algebraically closed field its points are exactly
the projective transformations admitting a representative preserving that subspace.

For a space of homogeneous forms of a single degree, every scalar matrix preserves the space,
so preservation is independent of the chosen representative. Consequently the inverse image of
the closed projective group's rational points in `GLₙ(k)` is the original stabilizer. These
closed groups apply to the equations of a projective variety in a fixed degree.

The construction retains the closed image scheme structure. Its geometric-point description
does not assert that it represents the stabilizer functor over every value algebra.

## References

* M. Rosenlicht, *Automorphisms of function fields*, Trans. Amer. Math. Soc. 79 (1955),
  §2, second lemma.
* J. S. Milne, *Algebraic Groups* (2017), Chapter 5.
-/

public noncomputable section

open CategoryTheory WithConv

namespace TauCeti.ProjectiveGeneralLinear

open _root_.AlgebraicGeometry

universe u

variable {k : Type u} [Field k] (n : ℕ)

/-- The Hopf ideal of the closed image in `PGLₙ` of the linear stabilizer of `W`. For homogeneous
forms of a fixed degree, its geometric points are the projective stabilizer of `W`. -/
def polynomialStabilizerHopfIdeal (W : Submodule k (MvPolynomial (Fin n) k)) :
    HopfIdeal k (coordinateHopfAlgebra n k) :=
  HopfIdeal.ker (conjugationMap n k ≫
    (GeneralLinear.coordinateHopfAlgebra k n).mkQuotient
      (GeneralLinear.polynomialStabilizerHopfIdeal n W)).hom

/-- The closed projective image of the general-linear stabilizer of `W`, as an affine group
scheme over `k`. -/
abbrev polynomialStabilizer (W : Submodule k (MvPolynomial (Fin n) k)) :=
  CommHopfAlgCat.quotientSpec (coordinateHopfAlgebra n k) (polynomialStabilizerHopfIdeal n W)

/-- The closed projective stabilizer is affine. -/
instance isAffine_polynomialStabilizer (W : Submodule k (MvPolynomial (Fin n) k)) :
    IsAffine (polynomialStabilizer n W).X.left :=
  CommHopfAlgCat.isAffine_quotientSpec _ _

/-- The closed projective stabilizer is locally of finite type over its ground field. -/
instance locallyOfFiniteType_polynomialStabilizer (W : Submodule k (MvPolynomial (Fin n) k)) :
    LocallyOfFiniteType (polynomialStabilizer n W).X.hom :=
  CommHopfAlgCat.locallyOfFiniteType_quotientSpec _ _

/-- The closed group-scheme inclusion of the projective stabilizer into `PGLₙ`. -/
def polynomialStabilizerι (W : Submodule k (MvPolynomial (Fin n) k)) :
    polynomialStabilizer n W ⟶ groupScheme n k :=
  CommHopfAlgCat.quotientSpecι (coordinateHopfAlgebra n k) (polynomialStabilizerHopfIdeal n W)

/-- The projective stabilizer inclusion is the spectrum of its coordinate quotient map. -/
theorem polynomialStabilizerι_def (W : Submodule k (MvPolynomial (Fin n) k)) :
    polynomialStabilizerι n W =
      CommHopfAlgCat.quotientSpecι (coordinateHopfAlgebra n k)
        (polynomialStabilizerHopfIdeal n W) := (rfl)

/-- The projective stabilizer is a closed subgroup scheme of `PGLₙ`. -/
instance isClosedImmersion_polynomialStabilizerι (W : Submodule k (MvPolynomial (Fin n) k)) :
    IsClosedImmersion (polynomialStabilizerι n W).hom.hom.left :=
  CommHopfAlgCat.isClosedImmersion_quotientSpecι _ _

/-- On geometric points, the projective stabilizer is the image of the linear stabilizer.
This holds without reducedness assumptions on either closed group. -/
theorem polynomialStabilizer_points_eq_map
    (W : Submodule k (MvPolynomial (Fin n) k)) (L : Type*)
    [Field L] [Algebra k L] [IsAlgClosed L] :
    CommHopfAlgCat.quotientPointsSubgroup (coordinateHopfAlgebra n k)
        (polynomialStabilizerHopfIdeal n W) (CommAlgCat.of k L) =
      (CommHopfAlgCat.quotientPointsSubgroup (GeneralLinear.coordinateHopfAlgebra k n)
        (GeneralLinear.polynomialStabilizerHopfIdeal n W) (CommAlgCat.of k L)).map
          (BialgHom.mapDomain (conjugationMap n k).hom) := by
  rw [polynomialStabilizerHopfIdeal]
  exact CommHopfAlgCat.quotientPointsSubgroup_ker_comp_mkQuotient_eq_map _ _ L

/-- Scalar matrices belong to the linear stabilizer of homogeneous forms, so the kernel of
`GLₙ(k) → PGLₙ(k)` is contained in that stabilizer. -/
theorem ker_conjugationMap_le_polynomialStabilizer_points
    (W : Submodule k (MvPolynomial (Fin n) k)) {d : ℕ}
    (hW : ∀ f ∈ W, f.IsHomogeneous d) :
    (BialgHom.mapDomain (A := k) (conjugationMap n k).hom).ker ≤
      CommHopfAlgCat.quotientPointsSubgroup (GeneralLinear.coordinateHopfAlgebra k n)
        (GeneralLinear.polynomialStabilizerHopfIdeal n W) (CommAlgCat.of k k) := by
  intro g hg
  have hc : GeneralLinear.pointsMulEquiv n g ∈
      Subgroup.center (Matrix.GeneralLinearGroup (Fin n) k) := by
    apply (Matrix.GeneralLinearGroup.innerAut_eq_one_iff _).mp
    rw [MonoidHom.mem_ker] at hg
    rw [← pointsMulEquiv_conjugationMap n k (CommAlgCat.of k k) g]
    rw [← BialgHom.mapDomain_apply, hg, map_one]
  rw [Matrix.GeneralLinearGroup.center_eq_range_scalar] at hc
  obtain ⟨a, ha⟩ := hc
  have hg' : g = GeneralLinear.generalLinearToPoint n
      (Matrix.GeneralLinearGroup.scalar (Fin n) a) := by
    apply (GeneralLinear.pointsMulEquiv n).injective
    simpa only [GeneralLinear.pointsMulEquiv_apply,
      GeneralLinear.pointToGeneralLinear_generalLinearToPoint] using ha.symm
  rw [hg']
  exact GeneralLinear.generalLinearToPoint_scalar_mem_polynomialStabilizer n W hW a

/-- Over an algebraically closed field, any representative of a projective transformation
preserves a space of homogeneous forms exactly when its projective class lies in the closed
projective stabilizer. -/
@[simp]
theorem conjugationMap_mem_polynomialStabilizer_points_iff [IsAlgClosed k]
    (W : Submodule k (MvPolynomial (Fin n) k)) {d : ℕ}
    (hW : ∀ f ∈ W, f.IsHomogeneous d)
    (g : WithConv (GeneralLinear.coordinateHopfAlgebra k n →ₐ[k] k)) :
    toConv (g.ofConv.comp (conjugationMap n k).hom.toAlgHom) ∈
        CommHopfAlgCat.quotientPointsSubgroup (coordinateHopfAlgebra n k)
          (polynomialStabilizerHopfIdeal n W) (CommAlgCat.of k k) ↔
      W.map (MvPolynomial.linearSubst
        ((GeneralLinear.pointsMulEquiv n g)⁻¹).val).toLinearMap = W := by
  rw [← BialgHom.mapDomain_apply, polynomialStabilizer_points_eq_map n W k]
  have he := Subgroup.comap_map_eq_self
    (ker_conjugationMap_le_polynomialStabilizer_points n W hW)
  rw [← Subgroup.mem_comap, he]
  exact GeneralLinear.mem_polynomialStabilizerHopfIdeal_points_iff n W g

end TauCeti.ProjectiveGeneralLinear
