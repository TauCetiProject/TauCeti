/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
public import Mathlib.RingTheory.MvPolynomial.DeterminantalIdeal
public import TauCeti.LinearAlgebra.Matrix.MvPolynomial.Basic
public import TauCeti.LinearAlgebra.Basis.DiagonalTorus.Basic
import Mathlib.Algebra.Algebra.Shrink
import Mathlib.Logic.Small.Set
import TauCeti.RingTheory.MvPolynomial.RegularSequence

/-!
# Polynomial coordinates on products of general linear groups

For a finite family of dimensions, the product of the general linear groups is the open
subscheme of the space of matrix families where the product of their determinants is
invertible. Its coordinate ring is the localization of the joint polynomial ring away
from that product. This file gives the universal evaluation map, identifies its points
with families of invertible matrices, provides the generic point and extensionality by values,
and proves that polynomial coordinates embed over
every commutative ring. Every regular function becomes polynomial after multiplication
by a power of the determinant product. For integer exponents `e_τ`, `detZPow` is the unit
`∏_τ det_τ ^ e_τ` of the coordinate ring.

These coordinates allow polynomial semi-invariance criteria to be applied to regular
functions on a product of general linear groups without assuming that rational points
separate polynomials. The construction includes empty families, dimensions zero, and
coefficient rings with zero divisors.

The single-factor models for this construction are
`TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Coordinate.HopfAlgebra`,
`TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Coordinate.Polynomial`, and
`TauCeti.Algebra.AlgebraicGroup.GeneralLinear.FunctorOfPoints`.

## References

* J. S. Milne, *Basic Theory of Affine Group Schemes*, Chapter IV, §1.8.
-/

public section

namespace TauCeti.GeneralLinear.Product

open MvPolynomial Matrix

universe u v

variable (R : Type u) [CommRing R] {Φ : Type v} [Fintype Φ] (N : Φ → ℕ)

/-- The product of the determinants of the generic matrix blocks, in their joint
polynomial ring. -/
noncomputable def determinantProduct : MvPolynomial (Σ τ, Fin (N τ) × Fin (N τ)) R :=
  ∏ τ, rename (Sigma.mk τ) (mvPolynomialX (Fin (N τ)) (Fin (N τ)) R).det

/-- The determinant product is the product of the renamed generic block determinants. -/
theorem determinantProduct_def :
    determinantProduct R N =
      ∏ τ, rename (Sigma.mk τ) (mvPolynomialX (Fin (N τ)) (Fin (N τ)) R).det := (rfl)

variable {R N}

/-- Evaluating the generic determinant product gives the product of the determinants. -/
@[simp]
theorem aeval_determinantProduct {A : Type*} [CommRing A] [Algebra R A]
    (Y : ∀ τ, Matrix (Fin (N τ)) (Fin (N τ)) A) :
    aeval (fun p : Σ τ, Fin (N τ) × Fin (N τ) ↦ Y p.1 p.2.1 p.2.2)
        (determinantProduct R N) = ∏ τ, (Y τ).det := by
  rw [determinantProduct_def, map_prod]
  refine Finset.prod_congr rfl fun τ _ ↦ ?_
  rw [aeval_rename, AlgHom.map_det]
  exact congrArg Matrix.det (Matrix.mvPolynomialX_mapMatrix_aeval R (Y τ))

variable (R N)

/-- The coordinate ring of a finite product of general linear groups, in joint matrix
coordinates. -/
abbrev CoordinateRing := Localization.Away (determinantProduct R N)

/-- Inclusion of joint polynomial matrix coordinates into the coordinate ring. -/
noncomputable def coordinateRingMap :
    MvPolynomial (Σ τ, Fin (N τ) × Fin (N τ)) R →ₐ[R] CoordinateRing R N :=
  IsScalarTower.toAlgHom R _ _

/-- The polynomial inclusion agrees with the localization algebra map. -/
@[simp ←]
theorem coordinateRingMap_apply (p : MvPolynomial (Σ τ, Fin (N τ) × Fin (N τ)) R) :
    coordinateRingMap R N p = algebraMap _ (CoordinateRing R N) p := (rfl)

/-- The generic matrix at a place, with entries in the coordinate ring of the product. -/
noncomputable def genericMatrix (τ : Φ) :
    Matrix (Fin (N τ)) (Fin (N τ)) (CoordinateRing R N) :=
  fun i j ↦ coordinateRingMap R N (X ⟨τ, (i, j)⟩)

/-- The entries of the generic matrix are the localized polynomial generators. -/
@[simp]
theorem genericMatrix_apply (τ : Φ) (i j : Fin (N τ)) :
    genericMatrix R N τ i j = coordinateRingMap R N (X ⟨τ, (i, j)⟩) := (rfl)

/-- Joint polynomial evaluation at the generic matrices is the polynomial coordinate
inclusion. -/
theorem aeval_genericMatrix :
    aeval (R := R) (fun p : Σ τ, Fin (N τ) × Fin (N τ) ↦
      genericMatrix R N p.1 p.2.1 p.2.2) = coordinateRingMap R N := by
  exact (MvPolynomial.aeval_unique (coordinateRingMap R N)).symm

/-- The product of the generic determinants is the image of the polynomial determinant
product. -/
theorem prod_det_genericMatrix :
    ∏ τ, (genericMatrix R N τ).det = coordinateRingMap R N (determinantProduct R N) := by
  rw [← aeval_genericMatrix, aeval_determinantProduct]

/-- Each generic block has invertible determinant, since their product was inverted. -/
theorem isUnit_det_genericMatrix (τ : Φ) : IsUnit (genericMatrix R N τ).det := by
  have h : IsUnit (∏ τ, (genericMatrix R N τ).det) := by
    rw [prod_det_genericMatrix]
    exact IsLocalization.Away.algebraMap_isUnit (determinantProduct R N)
  exact (IsUnit.prod_iff.mp h) τ (Finset.mem_univ τ)

/-- The generic determinant product is a non-zero-divisor even when the coefficient ring
has zero divisors. -/
theorem determinantProduct_mem_nonZeroDivisors :
    determinantProduct R N ∈ nonZeroDivisors (MvPolynomial (Σ τ, Fin (N τ) × Fin (N τ)) R) := by
  apply Submonoid.prod_mem
  intro τ _
  exact rename_mem_nonZeroDivisors sigma_mk_injective det_mvPolynomialX_mem_nonZeroDivisors

/-- Polynomial matrix coordinates inject into the coordinate ring of the product. -/
theorem coordinateRingMap_injective : Function.Injective (coordinateRingMap R N) :=
  IsLocalization.injective (CoordinateRing R N)
    (Submonoid.powers_le.mpr (determinantProduct_mem_nonZeroDivisors R N))

variable {R N}
variable {A : Type*} [CommRing A] [Algebra R A]

/-- Evaluation of a regular function at a family of invertible matrices. -/
noncomputable def eval (g : ∀ τ, GeneralLinearGroup (Fin (N τ)) A) :
    CoordinateRing R N →ₐ[R] A :=
  IsLocalization.Away.liftAlgHom (determinantProduct R N)
    (f := aeval fun p : Σ τ, Fin (N τ) × Fin (N τ) ↦ g p.1 p.2.1 p.2.2)
    (by
      exact (aeval_determinantProduct (R := R) (fun τ ↦ (g τ).val)).symm ▸
        (IsUnit.prod_iff.mpr fun τ _ ↦ (g τ).det.isUnit))

/-- Evaluation restricts to ordinary polynomial evaluation on matrix coordinates. -/
@[simp]
theorem eval_coordinateRingMap (g : ∀ τ, GeneralLinearGroup (Fin (N τ)) A)
    (p : MvPolynomial (Σ τ, Fin (N τ) × Fin (N τ)) R) :
    eval g (coordinateRingMap R N p) =
      aeval (fun p : Σ τ, Fin (N τ) × Fin (N τ) ↦ g p.1 p.2.1 p.2.2) p := by
  rw [coordinateRingMap_apply]
  simp only [eval, IsLocalization.Away.coe_liftAlgHom, IsLocalization.Away.lift_eq]
  rfl

/-- Evaluation sends each generic block to the specified invertible matrix. -/
@[simp]
theorem map_genericMatrix_eval (g : ∀ τ, GeneralLinearGroup (Fin (N τ)) A) (τ : Φ) :
    (genericMatrix R N τ).map (eval g) = (g τ).val := by
  ext i j
  simp

/-- Algebra maps out of the coordinate ring are determined by their values on the
matrix entries. -/
@[ext]
theorem algHom_ext {T : Type*} [Semiring T] [Algebra R T]
    {f g : CoordinateRing R N →ₐ[R] T}
    (h : ∀ τ i j, f (genericMatrix R N τ i j) = g (genericMatrix R N τ i j)) : f = g := by
  apply IsLocalization.algHom_ext (Submonoid.powers (determinantProduct R N))
  ext ⟨τ, i, j⟩
  exact h τ i j

variable (R N A)

/-- Points of the coordinate ring of the product are exactly families of invertible
matrices. -/
noncomputable def pointsEquiv :
    (CoordinateRing R N →ₐ[R] A) ≃ (∀ τ, GeneralLinearGroup (Fin (N τ)) A) where
  toFun f τ := GeneralLinearGroup.map f.toRingHom
    (GeneralLinearGroup.mk'' (genericMatrix R N τ) (isUnit_det_genericMatrix R N τ))
  invFun := eval
  left_inv f := by
    apply algHom_ext
    intro τ i j
    simp
  right_inv g := by
    funext τ
    apply Units.ext
    exact map_genericMatrix_eval g τ

variable {R N A}

/-- A point's matrix entries are its values on the generic polynomial entries. -/
@[simp]
theorem pointsEquiv_apply (f : CoordinateRing R N →ₐ[R] A) (τ : Φ) :
    (pointsEquiv R N A f τ).val = (genericMatrix R N τ).map f := (rfl)

/-- The inverse of the points equivalence is universal evaluation. -/
@[simp]
theorem pointsEquiv_symm_apply (g : ∀ τ, GeneralLinearGroup (Fin (N τ)) A) :
    (pointsEquiv R N A).symm g = eval g := (rfl)

/-- Evaluation followed by the points equivalence recovers the matrix family. -/
@[simp]
theorem pointsEquiv_eval (g : ∀ τ, GeneralLinearGroup (Fin (N τ)) A) :
    pointsEquiv R N A (eval g) = g := by
  rw [← pointsEquiv_symm_apply]
  exact (pointsEquiv R N A).apply_symm_apply g

/-- Evaluating the matrix family of a point recovers the algebra map. -/
@[simp]
theorem eval_pointsEquiv (f : CoordinateRing R N →ₐ[R] A) :
    eval (pointsEquiv R N A f) = f := by
  rw [← pointsEquiv_symm_apply]
  exact (pointsEquiv R N A).symm_apply_apply f

/-- The identification of points with matrix families is natural in the value algebra. -/
theorem pointsEquiv_comp {B : Type*} [CommRing B] [Algebra R B]
    (φ : A →ₐ[R] B) (f : CoordinateRing R N →ₐ[R] A) :
    pointsEquiv R N B (φ.comp f) =
      fun τ ↦ GeneralLinearGroup.map φ.toRingHom (pointsEquiv R N A f τ) := by
  funext τ
  exact DFunLike.congr_fun (GeneralLinearGroup.map_comp f.toRingHom φ.toRingHom) _

/-- Values of regular functions are natural in the value algebra. -/
theorem map_eval {B : Type*} [CommRing B] [Algebra R B]
    (φ : A →ₐ[R] B) (g : ∀ τ, GL (Fin (N τ)) A) (F : CoordinateRing R N) :
    φ (eval g F) = eval (fun τ ↦ GeneralLinearGroup.map (φ : A →+* B) (g τ)) F := by
  refine DFunLike.congr_fun (f := φ.comp (eval g)) (algHom_ext fun τ i j ↦ ?_) F
  simp

variable (R N) in
/-- The generic point of `∏_τ GL(N_τ)`: the family of the generic invertible matrices over the
coordinate ring. -/
noncomputable def genericPoint (τ : Φ) : GL (Fin (N τ)) (CoordinateRing R N) :=
  pointsEquiv R N (CoordinateRing R N) (AlgHom.id R _) τ

/-- The matrix of the generic point at a place is the generic matrix. -/
@[simp]
theorem coe_genericPoint (τ : Φ) : (genericPoint R N τ).val = genericMatrix R N τ := by
  ext i j
  simp [genericPoint]

/-- The value of a regular function at the generic point is the function itself. -/
@[simp]
theorem eval_genericPoint (F : CoordinateRing R N) : eval (genericPoint R N) F = F :=
  DFunLike.congr_fun (eval_pointsEquiv (AlgHom.id R (CoordinateRing R N))) F

/-- Every point is the specialization of the generic point along evaluation. -/
@[simp]
theorem map_eval_genericPoint (g : ∀ τ, GL (Fin (N τ)) A) (τ : Φ) :
    GeneralLinearGroup.map (eval (R := R) g : CoordinateRing R N →+* A) (genericPoint R N τ) =
      g τ := by
  ext i j
  simp

/-- A regular function on `∏_τ GL(N_τ)` is determined by its values at the points in all
commutative `R`-algebras. -/
theorem ext_eval {F F' : CoordinateRing R N}
    (h : ∀ (A : Type (max u v)) [CommRing A] [Algebra R A] (g : ∀ τ, GL (Fin (N τ)) A),
      eval g F = eval g F') : F = F' := by
  simpa using h _ (genericPoint R N)

/-- A finite family of general linear points over a commutative `R`-algebra `A`
lifts along an injective algebra map from a commutative `R`-algebra in
`Type (max u v)`, where `u` and `v` are the universes of `R` and the index type. -/
theorem exists_small_point_lift {J : Type v} [Finite J] {dims : J → ℕ}
    {A : Type*} [CommRing A] [Algebra R A] (points : ∀ j, GL (Fin (dims j)) A) :
    ∃ (B : Type (max u v)) (_ : CommRing B) (_ : Algebra R B)
      (φ : B →ₐ[R] A) (_ : Function.Injective φ) (lifts : ∀ j, GL (Fin (dims j)) B),
        ∀ j, GeneralLinearGroup.map φ.toRingHom (lifts j) = points j := by
  let := Fintype.ofFinite J
  let f := eval (R := R) (N := dims) points
  have : Small.{max u v} f.range := small_range f
  let e : Shrink.{max u v} f.range ≃ₐ[R] f.range := Shrink.algEquiv R _
  let φ := (Subalgebra.val f.range).comp e.toAlgHom
  have hφ : Function.Injective φ := Subtype.val_injective.comp e.injective
  let lifts := pointsEquiv R dims _ (e.symm.toAlgHom.comp f.rangeRestrict)
  refine ⟨_, inferInstance, inferInstance, φ, hφ, lifts, fun j ↦ ?_⟩
  have hcomp : φ.comp (e.symm.toAlgHom.comp f.rangeRestrict) = f := by
    ext x
    simp [φ]
  have h := pointsEquiv_comp φ (e.symm.toAlgHom.comp f.rangeRestrict)
  have hf : pointsEquiv R dims A f = points := pointsEquiv_eval points
  rw [hcomp, hf] at h
  exact (congrFun h j).symm

variable (R N)

/-- Every regular function becomes polynomial after multiplying by a power of the
product of the generic determinants. -/
theorem exists_mul_prod_det_pow_eq (f : CoordinateRing R N) :
    ∃ (m : ℕ) (p : MvPolynomial (Σ τ, Fin (N τ) × Fin (N τ)) R),
      f * (∏ τ, (genericMatrix R N τ).det) ^ m = coordinateRingMap R N p := by
  rw [prod_det_genericMatrix]
  exact IsLocalization.Away.surj (determinantProduct R N) f

section DetZPow

variable {R N}

variable (R N) in
/-- The unit `∏_τ det_τ ^ e_τ` of the coordinate ring of `∏_τ GL(N_τ)`, `det_τ` the determinant
of the generic matrix at the place `τ`. -/
noncomputable def detZPow (e : Φ → ℤ) : (CoordinateRing R N)ˣ :=
  torusCharacter (fun τ ↦ (isUnit_det_genericMatrix R N τ).unit) e

/-- The unit `∏_τ det_τ ^ e_τ` is the product of the powers of the generic determinants. -/
theorem detZPow_def (e : Φ → ℤ) :
    detZPow R N e = ∏ τ, (isUnit_det_genericMatrix R N τ).unit ^ e τ := torusCharacter_def _ _

/-- With all exponents zero, `∏_τ det_τ ^ e_τ` is `1`. -/
@[simp]
theorem detZPow_zero : detZPow R N 0 = 1 := by
  exact torusCharacter_zero _

/-- `∏_τ det_τ ^ e_τ` is multiplicative in the exponents. -/
theorem detZPow_add (e e' : Φ → ℤ) :
    detZPow R N (e + e') = detZPow R N e * detZPow R N e' := by
  exact torusCharacter_add _ e e'

/-- Negating the exponents inverts `∏_τ det_τ ^ e_τ`. -/
@[simp]
theorem detZPow_neg (e : Φ → ℤ) : detZPow R N (-e) = (detZPow R N e)⁻¹ := by
  exact torusCharacter_neg _ e

/-- For a constant natural exponent `m`, `∏_τ det_τ ^ m` is the `m`-th power of the product of
the generic determinants. -/
theorem val_detZPow_natCast (m : ℕ) :
    ((detZPow R N fun _ ↦ (m : ℤ) : (CoordinateRing R N)ˣ) : CoordinateRing R N) =
      (∏ τ, (genericMatrix R N τ).det) ^ m := by
  simp [detZPow_def, Finset.prod_pow]

/-- The product over the places of the `m`-th powers of the generic full minors is, as a
regular function, the `m`-th power of the product of the generic determinants. -/
theorem coordinateRingMap_prod_minor_pow (m : ℕ) :
    coordinateRingMap R N
        (∏ τ : Φ, rename (Sigma.mk τ) (mvPolynomialMinor R id (Fin.castLE (le_refl (N τ)))) ^ m) =
      ((detZPow R N fun _ ↦ (m : ℤ) : (CoordinateRing R N)ˣ) : CoordinateRing R N) := by
  rw [val_detZPow_natCast, prod_det_genericMatrix, ← map_pow]
  apply congrArg (coordinateRingMap R N)
  simp [determinantProduct_def, Fin.castLE_rfl, mvPolynomialMinor_eq_det_submatrix,
    Finset.prod_pow]

/-- Evaluating `∏_τ det_τ ^ e_τ` at a point `g` gives `∏_τ det(g_τ) ^ e_τ`. -/
@[simp]
theorem eval_detZPow (g : ∀ τ, GL (Fin (N τ)) A) (e : Φ → ℤ) :
    eval g ((detZPow R N e : (CoordinateRing R N)ˣ) : CoordinateRing R N) =
      ((∏ τ, GeneralLinearGroup.det (g τ) ^ e τ : Aˣ) : A) := by
  have h := Units.coe_map (eval (R := R) g : CoordinateRing R N →* A) (detZPow R N e)
  rw [MonoidHom.coe_ofClass] at h
  rw [← h, detZPow]
  -- Normalize the evaluation coercion to the ring hom expected by `map_torusCharacter`.
  change (Units.map (eval g).toRingHom.toMonoidHom (torusCharacter _ e) : A) = _
  have hm := map_torusCharacter (eval g).toRingHom
    (fun τ ↦ (isUnit_det_genericMatrix R N τ).unit) e
  refine (congrArg Units.val hm).trans ?_
  rw [← torusCharacter_def]
  apply congrArg Units.val
  apply congrArg (fun s : Φ → Aˣ ↦ torusCharacter s e)
  funext τ
  ext
  rw [Units.coe_map, IsUnit.unit_spec, GeneralLinearGroup.val_det_apply, MonoidHom.coe_ofClass]
  -- Restore the algebra hom application so `AlgHom.map_det` applies.
  change eval g (genericMatrix R N τ).det = _
  rw [AlgHom.map_det]
  exact congrArg Matrix.det (map_genericMatrix_eval g τ)

end DetZPow

end TauCeti.GeneralLinear.Product
