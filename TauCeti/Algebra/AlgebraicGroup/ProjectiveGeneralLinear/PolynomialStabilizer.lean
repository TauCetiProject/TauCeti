/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.StandardComodule.Polynomial
public import TauCeti.Algebra.AlgebraicGroup.ProjectiveGeneralLinear.Conjugation
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Image.Points
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Closed projective stabilizers of polynomial subspaces

The closed image in `PGLₙ` of the general-linear stabilizer of a polynomial subspace is an
affine group scheme of finite type. Over an algebraically closed field its points are exactly
the projective transformations admitting a representative preserving that subspace.

For a space of homogeneous forms of a single degree, every scalar matrix preserves the space,
so preservation is independent of the chosen representative. Consequently, for every field
extension `L` of `k`, the inverse image in `GLₙ(L)` of the closed projective group's `L`-points is
the linear stabilizer; for `L = k` these are the matrices preserving the space. These closed
groups apply to the equations of a projective variety in a fixed degree.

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
  (GeneralLinear.polynomialStabilizerHopfIdeal n W).comap (conjugationMap n k).hom

/-- The projective stabilizer ideal is the pullback of the linear stabilizer ideal. -/
theorem polynomialStabilizerHopfIdeal_def (W : Submodule k (MvPolynomial (Fin n) k)) :
    polynomialStabilizerHopfIdeal n W =
      (GeneralLinear.polynomialStabilizerHopfIdeal n W).comap (conjugationMap n k).hom := (rfl)

/-- A projective coordinate lies in the stabilizer ideal exactly when its pullback lies
in the linear stabilizer ideal. -/
@[simp]
theorem mem_polynomialStabilizerHopfIdeal_iff (W : Submodule k (MvPolynomial (Fin n) k))
    (x : coordinateHopfAlgebra n k) :
    x ∈ polynomialStabilizerHopfIdeal n W ↔
      (conjugationMap n k).hom x ∈ GeneralLinear.polynomialStabilizerHopfIdeal n W := by
  rw [polynomialStabilizerHopfIdeal_def, HopfIdeal.mem_comap]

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
theorem quotientPointsSubgroup_polynomialStabilizerHopfIdeal_eq_map
    (W : Submodule k (MvPolynomial (Fin n) k)) (L : Type*)
    [Field L] [Algebra k L] [IsAlgClosed L] :
    CommHopfAlgCat.quotientPointsSubgroup (coordinateHopfAlgebra n k)
        (polynomialStabilizerHopfIdeal n W) (CommAlgCat.of k L) =
      (CommHopfAlgCat.quotientPointsSubgroup (GeneralLinear.coordinateHopfAlgebra k n)
        (GeneralLinear.polynomialStabilizerHopfIdeal n W) (CommAlgCat.of k L)).map
          (BialgHom.mapDomain (conjugationMap n k).hom) := by
  rw [polynomialStabilizerHopfIdeal_def]
  exact _root_.CommHopfAlgCat.Hom.quotientPointsSubgroup_comap_eq_map_of_isAlgClosed _ _ L

open GeneralLinear in
/-- Scalar matrices belong to the linear stabilizer of homogeneous forms, so the kernel of
`GLₙ(L) → PGLₙ(L)` is contained in that stabilizer. -/
theorem ker_mapDomain_conjugationMap_le_quotientPointsSubgroup_polynomialStabilizerHopfIdeal
    (W : Submodule k (MvPolynomial (Fin n) k)) {d : ℕ}
    (hW : ∀ f ∈ W, f.IsHomogeneous d) (L : Type*) [CommRing L] [Algebra k L] :
    (BialgHom.mapDomain (A := L) (conjugationMap n k).hom).ker ≤
      CommHopfAlgCat.quotientPointsSubgroup (GeneralLinear.coordinateHopfAlgebra k n)
        (GeneralLinear.polynomialStabilizerHopfIdeal n W) (CommAlgCat.of k L) := by
  intro g hg
  have hc : GeneralLinear.pointsMulEquiv n g ∈
      Subgroup.center (Matrix.GeneralLinearGroup (Fin n) L) := by
    apply (mem_quotientPointsSubgroup_kernelHopfIdeal_conjugationMap_iff n
      (CommAlgCat.of k L) g).mp
    apply (CommHopfAlgCat.mapPointsFunctor_app_eq_one_iff
      (conjugationMap n k) (CommAlgCat.of k L) g).mp
    simpa only [MonoidHom.mem_ker, BialgHom.mapDomain_apply] using hg
  rw [Matrix.GeneralLinearGroup.center_eq_range_scalar] at hc
  obtain ⟨a, ha⟩ := hc
  have hg' : g = GeneralLinear.generalLinearToPoint (R := k) n
      (Matrix.GeneralLinearGroup.scalar (Fin n) a) := by
    apply (GeneralLinear.pointsMulEquiv n).injective
    simpa only [GeneralLinear.pointsMulEquiv_apply,
      GeneralLinear.pointToGeneralLinear_generalLinearToPoint] using ha.symm
  rw [hg']
  exact generalLinearToPoint_scalar_mem_quotientPointsSubgroup_polynomialStabilizerHopfIdeal
    n W hW a

/-- Over any field extension `L` of `k`, an `L`-point of `GLₙ` lies in the linear stabilizer of
a space of homogeneous forms exactly when its projective class lies in the closed projective
stabilizer. -/
theorem mapDomain_conjugationMap_mem_quotientPointsSubgroup_polynomialStabilizerHopfIdeal_iff
    (W : Submodule k (MvPolynomial (Fin n) k)) {d : ℕ}
    (hW : ∀ f ∈ W, f.IsHomogeneous d) (L : Type*) [Field L] [Algebra k L]
    (g : WithConv (GeneralLinear.coordinateHopfAlgebra k n →ₐ[k] L)) :
    BialgHom.mapDomain (conjugationMap n k).hom g ∈
        CommHopfAlgCat.quotientPointsSubgroup (coordinateHopfAlgebra n k)
          (polynomialStabilizerHopfIdeal n W) (CommAlgCat.of k L) ↔
      g ∈ CommHopfAlgCat.quotientPointsSubgroup (GeneralLinear.coordinateHopfAlgebra k n)
        (GeneralLinear.polynomialStabilizerHopfIdeal n W) (CommAlgCat.of k L) := by
  let χ : L →ₐ[k] AlgebraicClosure L := IsScalarTower.toAlgHom k L (AlgebraicClosure L)
  rw [← CommHopfAlgCat.mapValue_mem_quotientPointsSubgroup_iff _ _ χ.injective
      (BialgHom.mapDomain (conjugationMap n k).hom g),
    ← CommHopfAlgCat.mapValue_mem_quotientPointsSubgroup_iff _ _ χ.injective g]
  have hnat := DFunLike.congr_fun
    (BialgHom.mapValue_mapDomain (conjugationMap n k).hom χ) g
  rw [MonoidHom.comp_apply, MonoidHom.comp_apply] at hnat
  rw [← hnat, quotientPointsSubgroup_polynomialStabilizerHopfIdeal_eq_map n W (AlgebraicClosure L)]
  have he := Subgroup.comap_map_eq_self
    (ker_mapDomain_conjugationMap_le_quotientPointsSubgroup_polynomialStabilizerHopfIdeal
      n W hW (AlgebraicClosure L))
  rw [← Subgroup.mem_comap, he]

/-- Over any field, a representative of a projective transformation preserves a space of
homogeneous forms exactly when its projective class lies in the closed projective stabilizer. -/
@[simp]
theorem comp_conjugationMap_mem_quotientPointsSubgroup_polynomialStabilizerHopfIdeal_iff
    (W : Submodule k (MvPolynomial (Fin n) k)) {d : ℕ}
    (hW : ∀ f ∈ W, f.IsHomogeneous d)
    (g : WithConv (GeneralLinear.coordinateHopfAlgebra k n →ₐ[k] k)) :
    toConv (g.ofConv.comp (conjugationMap n k).hom.toAlgHom) ∈
        CommHopfAlgCat.quotientPointsSubgroup (coordinateHopfAlgebra n k)
          (polynomialStabilizerHopfIdeal n W) (CommAlgCat.of k k) ↔
      W.map (MvPolynomial.linearSubst
        ((GeneralLinear.pointsMulEquiv n g)⁻¹).val).toLinearMap = W := by
  rw [← GeneralLinear.mem_quotientPointsSubgroup_polynomialStabilizerHopfIdeal_iff n W g,
    ← BialgHom.mapDomain_apply]
  exact mapDomain_conjugationMap_mem_quotientPointsSubgroup_polynomialStabilizerHopfIdeal_iff
    n W hW k g

end TauCeti.ProjectiveGeneralLinear
