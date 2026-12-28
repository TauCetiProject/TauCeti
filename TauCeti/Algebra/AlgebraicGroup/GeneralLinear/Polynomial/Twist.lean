/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Coordinate.Polynomial
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Determinant.Basic
public import TauCeti.Algebra.AlgebraicGroup.MatrixMonoid.Homogeneous
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.GroupLikeLine
public import TauCeti.Algebra.Coalgebra.Pi
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Basic

/-!
# Homogeneous polynomials times a power of the determinant

Let `P_d` be the finite free coalgebra of homogeneous polynomials of degree `d` in the entries of
an `n × n` matrix. Since the determinant is group-like, `p ↦ p · det ^ m` is a map of coalgebras
from `P_d` to the coordinate ring of `GLₙ`, for every integer `m`. This file constructs these maps
and shows that they exhaust the coordinate ring: for a fixed exponent `m`, the map from the finite
product of the `P_d` with `d ≤ N` is injective, and every finitely generated submodule of the
coordinate ring lies in its image for some `N` and some `m = -k` with `k` a natural number. The
base is an arbitrary commutative ring.

## Main definitions

* `TauCeti.GeneralLinear.twistedPolynomialCoalgHom`: the coalgebra map `p ↦ p · det ^ m`.
* `TauCeti.GeneralLinear.twistedPolynomialComodule`: the representation of `GLₙ` on `P_d` obtained
  from this map, that is, right translation of polynomials times the character `det ^ m`.
* `TauCeti.GeneralLinear.twistedPolynomialComoduleTensorIso`: its tensor product with the character
  `det ^ k` is the same representation with `m + k` in place of `m`.

## Main results

* `TauCeti.GeneralLinear.coalgHomDesc_twistedPolynomialCoalgHom_injective`: polynomials of
  degrees at most `N` inject after multiplication by `det ^ m`.
* `TauCeti.GeneralLinear.exists_le_range_coalgHomDesc_twistedPolynomialCoalgHom`: finitely many
  coordinate functions have bounded degree and a common determinant denominator.

## References

* J. A. Green, *Polynomial Representations of GLₙ*, §§1–2.
* J. C. Jantzen, *Representations of Algebraic Groups*, Part I, §2.2, and Part II, Appendix A.
-/

public section

open CategoryTheory MonoidalCategory MvPolynomial
open scoped TensorProduct

namespace TauCeti.GeneralLinear

universe u

variable (R : Type u) [CommRing R] (n : ℕ)

/-- Multiplication by the `m`-th power of the determinant, as a coalgebra map from the homogeneous
polynomials of degree `d` in the matrix entries to the coordinate ring of `GLₙ`. -/
noncomputable def twistedPolynomialCoalgHom (d : ℕ) (m : ℤ) :
    (MatrixMonoid.homogeneousSubcoalgebra R (Fin n) d).toSubmodule →ₗc[R]
      coordinateHopfAlgebra R n :=
  (determinantGroupLike R n ^ m).isGroupLikeElem_val.mulRightCoalgHom.comp
    ((polynomialCoordinateBialgHom R n).toCoalgHom.comp
      (MatrixMonoid.homogeneousSubcoalgebraInclusion R (Fin n) d))

/-- The twisted inclusion sends a homogeneous polynomial `p` to `p · det ^ m`. -/
theorem twistedPolynomialCoalgHom_apply (d : ℕ) (m : ℤ)
    (p : (MatrixMonoid.homogeneousSubcoalgebra R (Fin n) d).toSubmodule) :
    twistedPolynomialCoalgHom R n d m p = polynomialCoordinateBialgHom R n p *
      (determinantGroupLike R n ^ m : GroupLike R (coordinateHopfAlgebra R n)) := by
  simp [twistedPolynomialCoalgHom]

/-- Without a twist, the map is the inclusion of the homogeneous polynomials. -/
@[simp]
theorem twistedPolynomialCoalgHom_zero (d : ℕ) :
    twistedPolynomialCoalgHom R n d 0 = (polynomialCoordinateBialgHom R n).toCoalgHom.comp
      (MatrixMonoid.homogeneousSubcoalgebraInclusion R (Fin n) d) :=
  CoalgHom.ext fun p ↦ by simp [twistedPolynomialCoalgHom_apply]

/-- On a family of homogeneous polynomials of degrees at most `N`, the twisted inclusions add up to
the sum of the family times `det ^ m`. -/
theorem coalgHomDesc_twistedPolynomialCoalgHom_apply (N : ℕ) (m : ℤ)
    (p : ∀ d : Fin (N + 1), (MatrixMonoid.homogeneousSubcoalgebra R (Fin n) (d : ℕ)).toSubmodule) :
    Pi.coalgHomDesc (fun d : Fin (N + 1) ↦ twistedPolynomialCoalgHom R n d m) p =
      polynomialCoordinateBialgHom R n (∑ d, (p d : MatrixMonoid.coordinateBialgebra R (Fin n))) *
        (determinantGroupLike R n ^ m : GroupLike R (coordinateHopfAlgebra R n)) := by
  simp [twistedPolynomialCoalgHom_apply, Finset.sum_mul]

/-- For a fixed power of the determinant, the twisted inclusions of the homogeneous polynomials of
degrees at most `N` are jointly injective. -/
theorem coalgHomDesc_twistedPolynomialCoalgHom_injective (N : ℕ) (m : ℤ) :
    Function.Injective
      (Pi.coalgHomDesc fun d : Fin (N + 1) ↦ twistedPolynomialCoalgHom R n d m) := by
  refine (injective_iff_map_eq_zero _).mpr fun p hp ↦ funext fun e ↦ Subtype.ext ?_
  have hu : IsUnit ((determinantGroupLike R n ^ m : GroupLike R (coordinateHopfAlgebra R n)) :
      coordinateHopfAlgebra R n) := (GroupLike.toUnits R (determinantGroupLike R n ^ m)).isUnit
  rw [coalgHomDesc_twistedPolynomialCoalgHom_apply, hu.mul_left_eq_zero,
    map_eq_zero_iff _ (polynomialCoordinateBialgHom_injective R n)] at hp
  -- Compare the components of degree `e` in the polynomial ring.
  let φ := (MatrixMonoid.coordinateBialgebraAlgEquiv R (Fin n)).symm
  have hφ (d : Fin (N + 1)) : φ (p d) ∈ homogeneousSubmodule (Fin n × Fin n) R d := by
    rw [mem_homogeneousSubmodule, ← MatrixMonoid.mem_homogeneousSubcoalgebra,
      AlgEquiv.apply_symm_apply]
    exact (p d).property
  have h := congrArg (fun x ↦ homogeneousComponent (e : ℕ) (φ x)) hp
  simp only [map_sum, map_zero, homogeneousComponent_of_mem (hφ _), Fin.val_inj] at h
  simpa [φ] using h

/-- Every finitely generated submodule of the coordinate ring of `GLₙ` consists of functions
`p · det ^ (-k)`, with `p` a polynomial of degree at most `N`, for some `N` and `k`. -/
theorem exists_le_range_coalgHomDesc_twistedPolynomialCoalgHom
    {P : Submodule R (coordinateHopfAlgebra R n)} (hP : P.FG) :
    ∃ N k : ℕ, P ≤ LinearMap.range (Pi.coalgHomDesc fun d : Fin (N + 1) ↦
      twistedPolynomialCoalgHom R n d (-k)).toLinearMap := by
  classical
  obtain ⟨s, rfl⟩ := hP
  let := polynomialCoordinateAlgebra R n
  have := isLocalization_away_polynomialCoordinateAlgebra R n
  -- A power of the determinant is a common denominator of the generators.
  obtain ⟨⟨_, k, rfl⟩, hk⟩ := IsLocalization.exist_integer_multiples_of_finset (Submonoid.powers
    (MatrixMonoid.coordinateBialgebraAlgEquiv R (Fin n)
      (Matrix.det (Matrix.mvPolynomialX (Fin n) (Fin n) R)))) s
  choose! p hp using hk
  let q (a : coordinateHopfAlgebra R n) : MatrixMonoid.CoordinateRing R (Fin n) :=
    (MatrixMonoid.coordinateBialgebraAlgEquiv R (Fin n)).symm (p a)
  refine ⟨s.sup fun a ↦ (q a).totalDegree, k, Submodule.span_le.mpr fun a ha ↦ ?_⟩
  refine ⟨fun d ↦ MatrixMonoid.homogeneousSubcoalgebraEquiv R (Fin n) d
    ⟨homogeneousComponent d (q a), homogeneousComponent_isHomogeneous _ _⟩, ?_⟩
  have hsum : ∑ d : Fin ((s.sup fun a ↦ (q a).totalDegree) + 1), homogeneousComponent d (q a) =
      q a := by
    rw [Fin.sum_univ_eq_sum_range fun d ↦ homogeneousComponent d (q a)]
    exact sum_homogeneousComponent_of_totalDegree_le
      (Finset.le_sup (f := fun a ↦ (q a).totalDegree) ha)
  have hpa := hp a ha
  have hdet : polynomialCoordinateBialgHom R n (MatrixMonoid.coordinateBialgebraAlgEquiv R (Fin n)
      (Matrix.det (Matrix.mvPolynomialX (Fin n) (Fin n) R))) = determinantGroupLike R n := by
    rw [polynomialCoordinateBialgHom_apply, coordinateRingMap_det_mvPolynomialX, det_genericMatrix]
  rw [Algebra.smul_def, algebraMap_polynomialCoordinateAlgebra,
    algebraMap_polynomialCoordinateAlgebra] at hpa
  simp only [map_pow, hdet] at hpa
  refine (coalgHomDesc_twistedPolynomialCoalgHom_apply R n _ _ _).trans ?_
  simp only [MatrixMonoid.coe_homogeneousSubcoalgebraEquiv, ← map_sum, hsum]
  rw [AlgEquiv.apply_symm_apply, hpa, mul_right_comm, ← GroupLike.val_pow, ← GroupLike.val_mul]
  simp

/-- The homogeneous polynomials of degree `d` in the matrix entries, with the coaction of the
coordinate ring of `GLₙ` for which `A` acts by `(A • p)(X) = det A ^ m · p(X A)`. -/
noncomputable abbrev twistedPolynomialComodule (d : ℕ) (m : ℤ) :
    FGComoduleCat.{u, u, u} R (coordinateHopfAlgebra R n) :=
  (FGComoduleCat.corestrict (twistedPolynomialCoalgHom R n d m)).obj
    (.of (MatrixMonoid.homogeneousSubcoalgebra R (Fin n) d).toSubmodule)

instance (d : ℕ) (m : ℤ) : Module.Projective R (twistedPolynomialComodule R n d m) :=
  inferInstanceAs <| Module.Projective R
    (MatrixMonoid.homogeneousSubcoalgebra R (Fin n) d).toSubmodule

/-- Tensoring with the `k`-th power of the determinant character adds `k` to the twist. -/
noncomputable def twistedPolynomialComoduleTensorIso (d : ℕ) (m k : ℤ) :
    twistedPolynomialComodule R n d m ⊗ (determinantGroupLike R n ^ k).line ≅
      twistedPolynomialComodule R n d (m + k) :=
  GroupLike.corestrictTensorLineIso (fun p ↦ by
    rw [twistedPolynomialCoalgHom_apply, twistedPolynomialCoalgHom_apply, mul_assoc, zpow_add,
      GroupLike.val_mul]) _

/-- On elements, `twistedPolynomialComoduleTensorIso` sends `p ⊗ r` to `r • p`. -/
theorem twistedPolynomialComoduleTensorIso_hom_tmul (d : ℕ) (m k : ℤ)
    (p : twistedPolynomialComodule R n d m) (r : R) :
    (twistedPolynomialComoduleTensorIso R n d m k).hom (p ⊗ₜ r) = r • p :=
  GroupLike.corestrictTensorLineIso_hom_tmul (f := twistedPolynomialCoalgHom R n d m)
    (f' := twistedPolynomialCoalgHom R n d (m + k)) (g := determinantGroupLike R n ^ k) _
    (.of (MatrixMonoid.homogeneousSubcoalgebra R (Fin n) d).toSubmodule) p r

/-- On elements, the inverse of `twistedPolynomialComoduleTensorIso` sends `p` to `p ⊗ 1`. -/
theorem twistedPolynomialComoduleTensorIso_inv_apply (d : ℕ) (m k : ℤ)
    (p : twistedPolynomialComodule R n d (m + k)) :
    (twistedPolynomialComoduleTensorIso R n d m k).inv p = p ⊗ₜ (1 : R) :=
  GroupLike.corestrictTensorLineIso_inv_apply (f := twistedPolynomialCoalgHom R n d m)
    (f' := twistedPolynomialCoalgHom R n d (m + k)) (g := determinantGroupLike R n ^ k) _
    (.of (MatrixMonoid.homogeneousSubcoalgebra R (Fin n) d).toSubmodule) p

end TauCeti.GeneralLinear
