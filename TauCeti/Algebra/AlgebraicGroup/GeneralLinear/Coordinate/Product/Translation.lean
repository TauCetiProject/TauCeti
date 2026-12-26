/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Coordinate.Product
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.InverseTranspose
public import TauCeti.LinearAlgebra.Matrix.MvPolynomial.MulLeft
import Mathlib.RingTheory.MvPolynomial.Tower

/-!
# Translation, inverse transpose and base change on a product of general linear groups

Let `G = ∏_τ GL(N_τ)` be a finite product of general linear groups over a commutative ring `R`,
with coordinate ring `TauCeti.GeneralLinear.Product.CoordinateRing R N`. A regular function on `G`
is determined by its values at the points of `G` in all commutative `R`-algebras, and already by
its value at the generic point. This file uses the generic point to define three operations on
regular functions by their effect on values:

* left translation `(a · F)(g) = F(a⁻¹ g)` by the rational points `a` of `G`
  (`leftTranslation`, `eval_leftTranslation`);
* pullback `F ↦ (g ↦ F(g⁻ᵀ))` along the inverse transpose (`inverseTransposeAlgEquiv`,
  `eval_inverseTransposeAlgEquiv`), which carries translation by `a` to translation by `a⁻ᵀ`
  (`inverseTransposeAlgEquiv_leftTranslation`);
* the base change `CoordinateRing R N → CoordinateRing S N` to a commutative `R`-algebra `S`
  (`baseChangeMap`, `eval_baseChangeMap`).

It also computes them on polynomials in the matrix entries and on the units `∏_τ det_τ ^ e_τ`.

## Main declarations

* `TauCeti.GeneralLinear.Product.genericPoint`: the generic point of `∏_τ GL(N_τ)`.
* `TauCeti.GeneralLinear.Product.ext_eval`: regular functions with the same values are equal.
* `TauCeti.GeneralLinear.Product.leftTranslation`: the action of `∏_τ GL(N_τ, R)` on regular
  functions by left translation.
* `TauCeti.GeneralLinear.Product.inverseTransposeAlgEquiv`: pullback along `g ↦ g⁻ᵀ`.
* `TauCeti.GeneralLinear.Product.baseChangeMap`: base change of regular functions.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed., I.2.7 and I.2.8.
-/

public section

open MvPolynomial Matrix

namespace TauCeti.GeneralLinear.Product

universe u v

variable {R : Type u} [CommRing R] {Φ : Type v} [Fintype Φ] {N : Φ → ℕ}
variable {A B : Type*} [CommRing A] [Algebra R A] [CommRing B] [Algebra R B]

/-! ### The generic point -/

/-- Values of regular functions are natural in the value algebra. -/
theorem map_eval (φ : A →ₐ[R] B) (g : ∀ τ, GL (Fin (N τ)) A) (F : CoordinateRing R N) :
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

/-! ### Left translation -/

/-- The underlying algebra homomorphism of `leftTranslation`. -/
private noncomputable def leftTranslationAlgHom (a : ∀ τ, GL (Fin (N τ)) R) :
    CoordinateRing R N →ₐ[R] CoordinateRing R N :=
  eval fun τ ↦ GeneralLinearGroup.map (algebraMap R (CoordinateRing R N)) (a τ)⁻¹ *
    genericPoint R N τ

private theorem eval_leftTranslationAlgHom (a : ∀ τ, GL (Fin (N τ)) R)
    (g : ∀ τ, GL (Fin (N τ)) A) (F : CoordinateRing R N) :
    eval g (leftTranslationAlgHom a F) =
      eval (fun τ ↦ GeneralLinearGroup.map (algebraMap R A) (a τ)⁻¹ * g τ) F := by
  rw [leftTranslationAlgHom, map_eval]
  congr 2
  funext τ
  rw [map_mul, map_eval_genericPoint, ← MonoidHom.comp_apply, ← GeneralLinearGroup.map_comp,
    AlgHom.comp_algebraMap]

private theorem leftTranslationAlgHom_one :
    leftTranslationAlgHom (1 : ∀ τ, GL (Fin (N τ)) R) = AlgHom.id R _ :=
  AlgHom.ext fun F ↦ ext_eval fun A _ _ g ↦ by simp [eval_leftTranslationAlgHom]

private theorem leftTranslationAlgHom_mul (a b : ∀ τ, GL (Fin (N τ)) R) :
    leftTranslationAlgHom (a * b) = (leftTranslationAlgHom a).comp (leftTranslationAlgHom b) :=
  AlgHom.ext fun F ↦ ext_eval fun A _ _ g ↦ by
    simp only [eval_leftTranslationAlgHom, AlgHom.comp_apply, Pi.mul_apply, _root_.mul_inv_rev,
      map_mul, mul_assoc]

/-- **Left translation.** The action of the rational points `a` of `∏_τ GL(N_τ)` on regular
functions by `(a · F)(g) = F(a⁻¹ g)`, as algebra automorphisms. -/
noncomputable def leftTranslation :
    (∀ τ, GL (Fin (N τ)) R) →* (CoordinateRing R N ≃ₐ[R] CoordinateRing R N) where
  toFun a := AlgEquiv.ofAlgHom (leftTranslationAlgHom a) (leftTranslationAlgHom a⁻¹)
    (by rw [← leftTranslationAlgHom_mul, mul_inv_cancel, leftTranslationAlgHom_one])
    (by rw [← leftTranslationAlgHom_mul, inv_mul_cancel, leftTranslationAlgHom_one])
  map_one' := AlgEquiv.ext fun F ↦ DFunLike.congr_fun leftTranslationAlgHom_one F
  map_mul' a b := AlgEquiv.ext fun F ↦ DFunLike.congr_fun (leftTranslationAlgHom_mul a b) F

/-- The value of the left translate `a · F` at `g` is `F(a⁻¹ g)`. -/
@[simp]
theorem eval_leftTranslation (a : ∀ τ, GL (Fin (N τ)) R) (g : ∀ τ, GL (Fin (N τ)) A)
    (F : CoordinateRing R N) :
    eval g (leftTranslation a F) =
      eval (fun τ ↦ GeneralLinearGroup.map (algebraMap R A) (a τ)⁻¹ * g τ) F :=
  eval_leftTranslationAlgHom a g F

/-- On polynomials in the matrix entries, left translation by `a` is the row substitution
`p(X) ↦ p(a⁻¹ X)`. -/
theorem leftTranslation_coordinateRingMap (a : ∀ τ, GL (Fin (N τ)) R)
    (p : MvPolynomial (Σ τ, Fin (N τ) × Fin (N τ)) R) :
    leftTranslation a (coordinateRingMap R N p) =
      coordinateRingMap R N (prodMvPolynomialMulLeft (fun τ ↦ (a τ)⁻¹.val) p) := by
  refine DFunLike.congr_fun (f := (leftTranslation a).toAlgHom.comp (coordinateRingMap R N))
    (g := (coordinateRingMap R N).comp (prodMvPolynomialMulLeft fun τ ↦ (a τ)⁻¹.val))
    (MvPolynomial.algHom_ext fun q ↦ ext_eval fun A _ _ g ↦ ?_) p
  simp [Matrix.mul_apply, -map_inv]

/-- Left translation by `a` multiplies the unit `∏_τ det_τ ^ e_τ` by `∏_τ det(a_τ) ^ (-e_τ)`. -/
theorem leftTranslation_detZPow (a : ∀ τ, GL (Fin (N τ)) R) (e : Φ → ℤ) :
    leftTranslation a (detZPow R N e : CoordinateRing R N) =
      ((∏ τ, GeneralLinearGroup.det (a τ) ^ (-e τ) : Rˣ) : R) •
        (detZPow R N e : CoordinateRing R N) := by
  refine ext_eval fun A _ _ g ↦ ?_
  rw [eval_leftTranslation, eval_detZPow, map_smul, eval_detZPow, Algebra.smul_def,
    ← MonoidHom.coe_ofClass (algebraMap R A), ← Units.coe_map, ← Units.val_mul]
  congr 1
  simp only [map_mul, GeneralLinearGroup.map_det, map_inv, _root_.mul_zpow, _root_.inv_zpow',
    map_prod, map_zpow, Finset.prod_mul_distrib]

/-! ### Pullback along the inverse transpose -/

/-- The underlying algebra homomorphism of `inverseTransposeAlgEquiv`. -/
private noncomputable def inverseTransposeAlgHom :
    CoordinateRing R N →ₐ[R] CoordinateRing R N :=
  eval fun τ ↦ GeneralLinearGroup.inverseTranspose (genericPoint R N τ)

private theorem eval_inverseTransposeAlgHom (g : ∀ τ, GL (Fin (N τ)) A) (F : CoordinateRing R N) :
    eval g (inverseTransposeAlgHom F) =
      eval (fun τ ↦ GeneralLinearGroup.inverseTranspose (g τ)) F := by
  rw [inverseTransposeAlgHom, map_eval]
  simp only [GeneralLinearGroup.map_inverseTranspose, map_eval_genericPoint]

private theorem inverseTransposeAlgHom_comp_self :
    (inverseTransposeAlgHom (R := R) (N := N)).comp inverseTransposeAlgHom = AlgHom.id R _ :=
  AlgHom.ext fun F ↦ ext_eval fun A _ _ g ↦ by simp [eval_inverseTransposeAlgHom]

variable (R N) in
/-- Pullback of regular functions along the inverse transpose, `F ↦ (g ↦ F(g⁻ᵀ))`. -/
noncomputable def inverseTransposeAlgEquiv : CoordinateRing R N ≃ₐ[R] CoordinateRing R N :=
  AlgEquiv.ofAlgHom inverseTransposeAlgHom inverseTransposeAlgHom
    inverseTransposeAlgHom_comp_self inverseTransposeAlgHom_comp_self

/-- The value of the pullback of `F` along the inverse transpose at `g` is `F(g⁻ᵀ)`. -/
@[simp]
theorem eval_inverseTransposeAlgEquiv (g : ∀ τ, GL (Fin (N τ)) A) (F : CoordinateRing R N) :
    eval g (inverseTransposeAlgEquiv R N F) =
      eval (fun τ ↦ GeneralLinearGroup.inverseTranspose (g τ)) F :=
  eval_inverseTransposeAlgHom g F

/-- Pullback along the inverse transpose is its own inverse. -/
@[simp]
theorem inverseTransposeAlgEquiv_symm :
    (inverseTransposeAlgEquiv R N).symm = inverseTransposeAlgEquiv R N :=
  (rfl)

/-- Pulling back twice along the inverse transpose gives back the function. -/
@[simp]
theorem inverseTransposeAlgEquiv_inverseTransposeAlgEquiv (F : CoordinateRing R N) :
    inverseTransposeAlgEquiv R N (inverseTransposeAlgEquiv R N F) = F :=
  (inverseTransposeAlgEquiv R N).apply_symm_apply F

/-- Pullback along the inverse transpose carries left translation by `a` to left translation by
`a⁻ᵀ`. -/
theorem inverseTransposeAlgEquiv_leftTranslation (a : ∀ τ, GL (Fin (N τ)) R)
    (F : CoordinateRing R N) :
    inverseTransposeAlgEquiv R N (leftTranslation a F) =
      leftTranslation (fun τ ↦ GeneralLinearGroup.inverseTranspose (a τ))
        (inverseTransposeAlgEquiv R N F) :=
  ext_eval fun A _ _ g ↦ by
    simp only [eval_inverseTransposeAlgEquiv, eval_leftTranslation, map_mul, ← map_inv,
      GeneralLinearGroup.map_inverseTranspose, GeneralLinearGroup.inverseTranspose_inverseTranspose]

/-- Pullback along the inverse transpose inverts the unit `∏_τ det_τ ^ e_τ`. -/
@[simp]
theorem inverseTransposeAlgEquiv_detZPow (e : Φ → ℤ) :
    inverseTransposeAlgEquiv R N (detZPow R N e : CoordinateRing R N) =
      (detZPow R N (-e) : CoordinateRing R N) :=
  ext_eval fun A _ _ g ↦ by
    rw [eval_inverseTransposeAlgEquiv, eval_detZPow, eval_detZPow]
    simp

/-! ### Base change -/

section BaseChange

variable (R N) (S : Type*) [CommRing S] [Algebra R S]

/-- **Base change of regular functions** on `∏_τ GL(N_τ)` to a commutative `R`-algebra `S`. -/
noncomputable def baseChangeMap : CoordinateRing R N →ₐ[R] CoordinateRing S N :=
  eval (genericPoint S N)

variable {R N S}

/-- A regular function and its base change to `S` have the same values at the points in
`S`-algebras. -/
@[simp]
theorem eval_baseChangeMap [Algebra S A] [IsScalarTower R S A] (g : ∀ τ, GL (Fin (N τ)) A)
    (F : CoordinateRing R N) : eval g (baseChangeMap R N S F) = eval g F := by
  rw [baseChangeMap, ← AlgHom.restrictScalars_apply R (eval (R := S) g), map_eval]
  congr 2
  exact funext fun τ ↦ map_eval_genericPoint g τ

/-- On polynomials in the matrix entries, base change is the extension of coefficients. -/
@[simp]
theorem baseChangeMap_coordinateRingMap (p : MvPolynomial (Σ τ, Fin (N τ) × Fin (N τ)) R) :
    baseChangeMap R N S (coordinateRingMap R N p) =
      coordinateRingMap S N (MvPolynomial.map (algebraMap R S) p) := by
  rw [baseChangeMap, eval_coordinateRingMap, ← aeval_genericMatrix, aeval_map_algebraMap]
  simp only [coe_genericPoint]

/-- Base change preserves the units `∏_τ det_τ ^ e_τ`. -/
@[simp]
theorem baseChangeMap_detZPow (e : Φ → ℤ) :
    baseChangeMap R N S (detZPow R N e : CoordinateRing R N) =
      (detZPow S N e : CoordinateRing S N) := by
  rw [baseChangeMap, eval_detZPow, ← eval_detZPow (R := S), eval_genericPoint]

/-- Base change commutes with left translation. -/
theorem baseChangeMap_leftTranslation (a : ∀ τ, GL (Fin (N τ)) R) (F : CoordinateRing R N) :
    baseChangeMap R N S (leftTranslation a F) =
      leftTranslation (fun τ ↦ GeneralLinearGroup.map (algebraMap R S) (a τ))
        (baseChangeMap R N S F) := by
  refine ext_eval fun A _ _ g ↦ ?_
  let := Algebra.compHom A (algebraMap R S)
  have : IsScalarTower R S A := .of_algebraMap_eq fun _ ↦ rfl
  simp only [eval_baseChangeMap, eval_leftTranslation, ← map_inv, ← MonoidHom.comp_apply,
    ← GeneralLinearGroup.map_comp, ← IsScalarTower.algebraMap_eq]

/-- Base change commutes with pullback along the inverse transpose. -/
theorem baseChangeMap_inverseTransposeAlgEquiv (F : CoordinateRing R N) :
    baseChangeMap R N S (inverseTransposeAlgEquiv R N F) =
      inverseTransposeAlgEquiv S N (baseChangeMap R N S F) := by
  refine ext_eval fun A _ _ g ↦ ?_
  let := Algebra.compHom A (algebraMap R S)
  have : IsScalarTower R S A := .of_algebraMap_eq fun _ ↦ rfl
  simp only [eval_baseChangeMap, eval_inverseTransposeAlgEquiv]

end BaseChange

end TauCeti.GeneralLinear.Product
