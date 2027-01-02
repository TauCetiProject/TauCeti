/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Quaternion.Splitting.Criterion
public import TauCeti.FieldTheory.SquareClassGroup.Multiplicative
public import TauCeti.LinearAlgebra.QuadraticForm.Representation
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.Ring.Hom
import TauCeti.LinearAlgebra.QuadraticForm.Basic
import TauCeti.LinearAlgebra.QuadraticForm.Diagonal.Basic
import TauCeti.LinearAlgebra.QuadraticForm.Diagonal.SquareClass

/-!
# The norm-equation Hilbert symbol

`TauCeti.hilbertSymbol a b` is the sign `+1` when `b = x² - a y²` is solvable, and
`-1` otherwise. The definition makes sense over any field. This file supplies the
field-generic part of its theory: the quadratic-algebra norm and quaternion splitting
criteria, symmetry, square rescaling, invariance under isomorphisms of fields, and the elementary
split values.

The comparison theorems reuse the four-fold splitting criterion in
`TauCeti.Algebra.Quaternion.Splitting.Criterion`. No local classification enters the
definition. In particular, no bimultiplicativity is asserted over an arbitrary field:
that property needs a local norm-index theorem.

The symbol factors through square classes, so its value can be computed from any unit
representatives. Inverting either parameter preserves its square class and hence the symbol,
as expressed by `TauCeti.hilbertSymbol_inv_left` and `TauCeti.hilbertSymbol_inv_right`.

## Main results

* `TauCeti.hilbertSymbol_eq_one_iff_exists_unit_norm_eq`: `(a, b) = 1` exactly when `b` is the
  norm of a unit of `K[√a]`.
* `TauCeti.hilbertSymbol_eq_neg_one_iff_anisotropic_weightedSumSquares_neg_mul`: `(a, b) = -1`
  exactly when the ternary form `⟨a, b, -a b⟩` is anisotropic (when `2` is invertible).
* `TauCeti.hilbertSymbol_comm`: the symbol is symmetric when `2` is invertible.

* `TauCeti.represents_weightedSumSquares_neg_mul_of_hilbertSymbol_eq_one`: when `2` is invertible,
  a Hilbert symbol of `1` implies that `⟨a, b, -ab⟩` represents every scalar.

## References

* J.-P. Serre, *A Course in Arithmetic*, Chapter III, §1, Proposition 1.
* T. Y. Lam, *Introduction to Quadratic Forms over Fields*, Chapter III, §2.7.
-/

public section
noncomputable section

open QuadraticMap

open scoped Quaternion

namespace TauCeti

variable {K : Type*} [Field K]

open Classical in
/-- The norm-equation Hilbert symbol, with values in the two integer units. -/
def hilbertSymbol (a b : Kˣ) : ℤˣ :=
  if ∃ x y : K, (b : K) = x ^ 2 - a * y ^ 2 then 1 else -1

open Classical in
/-- The defining norm equation for the Hilbert symbol. -/
theorem hilbertSymbol_def (a b : Kˣ) :
    hilbertSymbol a b = if ∃ x y : K, (b : K) = x ^ 2 - a * y ^ 2 then 1 else -1 :=
  (rfl)

/-- The symbol is positive exactly when the norm equation has a solution. -/
theorem hilbertSymbol_eq_one_iff (a b : Kˣ) :
    hilbertSymbol a b = 1 ↔ ∃ x y : K, (b : K) = x ^ 2 - a * y ^ 2 := by
  classical
  simp [hilbertSymbol_def]

/-- The symbol is negative exactly when the norm equation has no solution. -/
theorem hilbertSymbol_eq_neg_one_iff (a b : Kˣ) :
    hilbertSymbol a b = -1 ↔ ¬∃ x y : K, (b : K) = x ^ 2 - a * y ^ 2 := by
  classical
  simp [hilbertSymbol_def]

/-- The symbol is positive exactly when the second parameter is a norm from the
quadratic algebra, including the split case. -/
theorem hilbertSymbol_eq_one_iff_exists_norm_eq (a b : Kˣ) :
    hilbertSymbol a b = 1 ↔ ∃ z : QuadraticAlgebra K (a : K) 0, z.norm = b := by
  rw [hilbertSymbol_eq_one_iff]
  constructor
  · rintro ⟨x, y, h⟩
    exact ⟨⟨x, y⟩, by simpa [QuadraticAlgebra.norm_def, pow_two, mul_assoc] using h.symm⟩
  · rintro ⟨z, h⟩
    exact ⟨z.re, z.im, by simpa [QuadraticAlgebra.norm_def, pow_two, mul_assoc] using h.symm⟩

/-- The second parameter is a nonzero norm exactly when it is the norm of a unit. -/
theorem hilbertSymbol_eq_one_iff_exists_unit_norm_eq (a b : Kˣ) :
    hilbertSymbol a b = 1 ↔
      ∃ z : (QuadraticAlgebra K (a : K) 0)ˣ, (z : QuadraticAlgebra K (a : K) 0).norm = b := by
  rw [hilbertSymbol_eq_one_iff_exists_norm_eq]
  constructor
  · rintro ⟨z, h⟩
    have hz := QuadraticAlgebra.isUnit_iff_norm_isUnit.mpr (h ▸ b.isUnit)
    exact ⟨hz.unit, by simpa using h⟩
  · rintro ⟨z, h⟩
    exact ⟨z, h⟩

/-- A square second parameter has positive symbol. -/
theorem hilbertSymbol_eq_one_of_isSquare_right (a : Kˣ) {b : Kˣ} (hb : IsSquare b) :
    hilbertSymbol a b = 1 := by
  obtain ⟨c, rfl⟩ := hb
  exact (hilbertSymbol_eq_one_iff _ _).mpr ⟨c, 0, by simp [pow_two]⟩

/-- The second parameter `1` has positive symbol. -/
@[simp] theorem hilbertSymbol_one_right (a : Kˣ) : hilbertSymbol a 1 = 1 :=
  hilbertSymbol_eq_one_of_isSquare_right a (by simp)

/-- The norm of the square-root generator is `-a`. -/
@[simp] theorem hilbertSymbol_neg_self (a : Kˣ) : hilbertSymbol a (-a) = 1 :=
  (hilbertSymbol_eq_one_iff _ _).mpr ⟨0, 1, by simp⟩

/-- `(a, ab)_K = (a, -b)_K`: the two second arguments differ by the norm `-a` from `K(√a)`. This
holds over every field, since both norm equations are solvable together. -/
theorem hilbertSymbol_self_mul (a b : Kˣ) :
    hilbertSymbol a (a * b) = hilbertSymbol a (-b) := by
  have h : hilbertSymbol a (a * b) = 1 ↔ hilbertSymbol a (-b) = 1 := by
    simp only [hilbertSymbol_eq_one_iff, Units.val_mul, Units.val_neg]
    have ha : (a : K) ≠ 0 := a.ne_zero
    constructor
    · rintro ⟨x, y, hx⟩
      refine ⟨y, x / a, ?_⟩
      field_simp
      linear_combination -hx
    · rintro ⟨x, y, hx⟩
      exact ⟨a * y, x, by linear_combination (-(a : K)) * hx⟩
  by_cases h1 : hilbertSymbol a (a * b) = 1
  · rw [h1, h.1 h1]
  · rw [Int.units_ne_iff_eq_neg.mp h1, Int.units_ne_iff_eq_neg.mp (mt h.2 h1)]

/-- `(a, -ab)_K = (a, b)_K`: the two second arguments differ by the norm `-a` from `K(√a)`. -/
theorem hilbertSymbol_neg_self_mul (a b : Kˣ) :
    hilbertSymbol a (-(a * b)) = hilbertSymbol a b := by
  rw [← mul_neg, hilbertSymbol_self_mul, neg_neg]

/-- The Steinberg relation follows from the norm of `1 + √a`. -/
@[simp] theorem hilbertSymbol_one_sub (a : Kˣ) (h : (1 : K) - a ≠ 0) :
    hilbertSymbol a (Units.mk0 (1 - a) h) = 1 :=
  (hilbertSymbol_eq_one_iff _ _).mpr ⟨1, 1, by simp⟩

/-- Multiplying the second parameter by a square does not change the symbol. -/
@[simp] theorem hilbertSymbol_mul_sq_right (a b c : Kˣ) :
    hilbertSymbol a (b * c ^ 2) = hilbertSymbol a b := by
  classical
  have he : (∃ x y : K, ((b * c ^ 2 : Kˣ) : K) = x ^ 2 - a * y ^ 2) ↔
      ∃ x y : K, (b : K) = x ^ 2 - a * y ^ 2 := by
    simp only [Units.val_mul, Units.val_pow_eq_pow_val]
    constructor
    · rintro ⟨x, y, h⟩
      refine ⟨x / c, y / c, ?_⟩
      field_simp
      linear_combination h
    · rintro ⟨x, y, h⟩
      refine ⟨x * c, y * c, ?_⟩
      rw [h]
      ring
  simp only [hilbertSymbol_def, he]

/-- Multiplying the first parameter by a square does not change the symbol. -/
@[simp] theorem hilbertSymbol_mul_sq_left (a b c : Kˣ) :
    hilbertSymbol (a * c ^ 2) b = hilbertSymbol a b := by
  classical
  have he : (∃ x y : K, (b : K) = x ^ 2 - (a * c ^ 2 : Kˣ) * y ^ 2) ↔
      ∃ x y : K, (b : K) = x ^ 2 - a * y ^ 2 := by
    simp only [Units.val_mul, Units.val_pow_eq_pow_val]
    constructor
    · rintro ⟨x, y, h⟩
      refine ⟨x, c * y, ?_⟩
      rw [h]
      ring
    · rintro ⟨x, y, h⟩
      refine ⟨x, y / c, ?_⟩
      rw [h]
      field_simp
  simp only [hilbertSymbol_def, he]

/-- The Hilbert symbol depends only on the square classes of its parameters. -/
theorem hilbertSymbol_congr_sq (a a' b b' : Kˣ)
    (ha : IsSquare (a * a')) (hb : IsSquare (b * b')) :
    hilbertSymbol a b = hilbertSymbol a' b' := by
  obtain ⟨c, hc⟩ := ha
  obtain ⟨d, hd⟩ := hb
  have ha' : a = a' * (c / a') ^ 2 := by
    rw [div_pow, pow_two c, ← hc]
    simp [pow_two, div_eq_mul_inv, mul_assoc, mul_left_comm]
  have hb' : b = b' * (d / b') ^ 2 := by
    rw [div_pow, pow_two d, ← hd]
    simp [pow_two, div_eq_mul_inv, mul_assoc, mul_left_comm]
  rw [ha', hb', hilbertSymbol_mul_sq_left, hilbertSymbol_mul_sq_right]

/-- Inverting the first argument does not change the Hilbert symbol. -/
@[simp]
theorem hilbertSymbol_inv_left (a b : Kˣ) :
    hilbertSymbol a⁻¹ b = hilbertSymbol a b := by
  apply hilbertSymbol_congr_sq
  · simpa only [inv_mul_cancel] using (IsSquare.one : IsSquare (1 : Kˣ))
  · exact IsSquare.mul_self b

/-- Inverting the second argument does not change the Hilbert symbol. -/
@[simp]
theorem hilbertSymbol_inv_right (a b : Kˣ) :
    hilbertSymbol a b⁻¹ = hilbertSymbol a b := by
  apply hilbertSymbol_congr_sq
  · exact IsSquare.mul_self a
  · simpa only [inv_mul_cancel] using (IsSquare.one : IsSquare (1 : Kˣ))

/-- The Hilbert symbol is invariant under a ring isomorphism of fields: the norm equation
`b = x² - a y²` is solvable over `K` exactly when its image is solvable over `L`. -/
@[simp]
theorem hilbertSymbol_units_map_ringEquiv {L : Type*} [Field L] (e : K ≃+* L) (a b : Kˣ) :
    hilbertSymbol (Units.map (e : K →* L) a) (Units.map (e : K →* L) b) = hilbertSymbol a b := by
  classical
  simp [hilbertSymbol_def, e.exists_eq_sq_sub_mul_sq_map_iff]

-- The quotient-representative construction follows
-- `TauCeti.BrauerGroup.quaternionClassOnSquareClasses`.
/-- The Hilbert symbol on square classes of a field. -/
def hilbertSymbolOnSquareClasses (x y : SquareClassGroup K) : ℤˣ :=
  hilbertSymbol (Additive.toMul (Quotient.out x)) (Additive.toMul (Quotient.out y))

/-- The square-class symbol agrees with the Hilbert symbol on representatives. -/
@[simp]
theorem hilbertSymbolOnSquareClasses_squareClass (a b : Kˣ) :
    hilbertSymbolOnSquareClasses (squareClass a) (squareClass b) = hilbertSymbol a b := by
  unfold hilbertSymbolOnSquareClasses
  apply hilbertSymbol_congr_sq
  · exact (squareClass_eq_iff_isSquare_mul _ _).mp (squareClass_toMul_out _)
  · exact (squareClass_eq_iff_isSquare_mul _ _).mp (squareClass_toMul_out _)

/-- The square-class Hilbert symbol is trivial on a zero second argument. -/
@[simp] theorem hilbertSymbolOnSquareClasses_zero_right (x : SquareClassGroup K) :
    hilbertSymbolOnSquareClasses x 0 = 1 := by
  rw [← (squareClass_eq_zero_iff (1 : Kˣ)).mpr IsSquare.one,
    ← squareClass_toMul_out x, hilbertSymbolOnSquareClasses_squareClass]
  exact hilbertSymbol_one_right _

variable [Invertible (2 : K)]

/-- The positive sign is equivalent to splitting the associated quaternion algebra. -/
theorem hilbertSymbol_eq_one_iff_nonempty_algEquiv_matrix (a b : Kˣ) :
    hilbertSymbol a b = 1 ↔
      Nonempty (ℍ[K,(a : K),(b : K)] ≃ₐ[K] Matrix (Fin 2) (Fin 2) K) := by
  rw [hilbertSymbol_eq_one_iff,
    QuaternionAlgebra.nonempty_algEquiv_matrix_iff_exists_eq_sq_sub_mul_sq]

/-- The negative sign is equivalent to `ℍ[K,a,b]` being a division algebra. -/
theorem hilbertSymbol_eq_neg_one_iff_forall_isUnit (a b : Kˣ) :
    hilbertSymbol a b = -1 ↔ ∀ x : ℍ[K,(a : K),(b : K)], x ≠ 0 → IsUnit x := by
  rw [← Int.units_ne_iff_eq_neg, Ne, hilbertSymbol_eq_one_iff_nonempty_algEquiv_matrix,
    QuaternionAlgebra.nonempty_algEquiv_matrix_iff_not_forall_isUnit, not_not]

/-- The positive sign is equivalent to isotropy of the ternary form `⟨1,-a,-b⟩`. -/
theorem hilbertSymbol_eq_one_iff_not_anisotropic_weightedSumSquares (a b : Kˣ) :
    hilbertSymbol a b = 1 ↔
      ¬(QuadraticMap.weightedSumSquares K ![1, -(a : K), -(b : K)]).Anisotropic := by
  rw [hilbertSymbol_eq_one_iff_nonempty_algEquiv_matrix,
    QuaternionAlgebra.nonempty_algEquiv_matrix_iff_not_anisotropic_weightedSumSquares]

/-- The negative sign is equivalent to anisotropy of the ternary form `⟨a, b, -a b⟩`. -/
theorem hilbertSymbol_eq_neg_one_iff_anisotropic_weightedSumSquares_neg_mul (a b : Kˣ) :
    hilbertSymbol a b = -1 ↔
      (QuadraticMap.weightedSumSquares K ![(a : K), b, -((a : K) * b)]).Anisotropic := by
  rw [← Int.units_ne_iff_eq_neg, Ne, hilbertSymbol_eq_one_iff_not_anisotropic_weightedSumSquares,
    not_not, ← QuadraticMap.anisotropic_smul_iff (-(a * b)).isUnit,
    QuadraticMap.smul_weightedSumSquares]
  have hsmul :
      ((-(a * b) : Kˣ) : K) • ![(1 : K), -(a : K), -(b : K)] =
        fun i : Fin 3 ↦ ((![-(a * b), a * a * b, a * b * b] i : Kˣ) : K) := by
    funext i
    fin_cases i
    · simp
    · simp; ring
    · simp
  rw [hsmul, ← QuadraticMap.weightedSumSquares_units]
  have hsq : QuadraticMap.Equivalent
      (QuadraticMap.weightedSumSquares K (![-(a * b), a * a * b, a * b * b] : Fin 3 → Kˣ))
      (QuadraticMap.weightedSumSquares K (![-(a * b), b, a] : Fin 3 → Kˣ)) := by
    refine equivalent_weightedSumSquares_of_isSquare_div fun i ↦ ?_
    fin_cases i
    · exact ⟨1, by simp⟩
    · exact ⟨a, by ext; simp⟩
    · exact ⟨b, by simp [mul_left_comm, mul_comm]⟩
  rw [QuadraticMap.weightedSumSquares_units] at hsq
  have hperm :
      (QuadraticMap.weightedSumSquares K
        fun i : Fin 3 ↦ ((![-(a * b), b, a] i : Kˣ) : K)).Equivalent
        (QuadraticMap.weightedSumSquares K ![(a : K), b, -((a : K) * b)]) := by
    refine QuadraticForm.equivalent_weightedSumSquares_of_comp_eq (Equiv.swap (0 : Fin 3) 2)
      fun i ↦ ?_
    fin_cases i <;> simp [Equiv.swap_apply_of_ne_of_ne]
  exact (hsq.trans hperm).anisotropic_iff

/-- If `2` is invertible and the Hilbert symbol of `a` and `b` is `1`, the form `⟨a, b, -ab⟩`
represents every scalar. -/
theorem represents_weightedSumSquares_neg_mul_of_hilbertSymbol_eq_one {a b : Kˣ}
    (h : hilbertSymbol a b = 1) (d : K) :
    Represents (weightedSumSquares K ![(a : K), b, -(a * b)]) d := by
  refine represents_of_nondegenerate_of_not_anisotropic _
    (nondegenerate_weightedSumSquares_iff.2 fun i ↦ ?_) ?_ d
  · fin_cases i <;> simp [isRegular_iff_ne_zero]
  · intro han
    exact (Int.units_ne_iff_eq_neg.mpr
      ((hilbertSymbol_eq_neg_one_iff_anisotropic_weightedSumSquares_neg_mul a b).mpr han)) h

/-- Isomorphic quaternion algebras have the same norm-equation sign. -/
theorem hilbertSymbol_eq_of_nonempty_algEquiv {a b c d : Kˣ}
    (h : Nonempty (ℍ[K,(a : K),(b : K)] ≃ₐ[K] ℍ[K,(c : K),(d : K)])) :
    hilbertSymbol a b = hilbertSymbol c d := by
  classical
  obtain ⟨e⟩ := h
  have he : (∃ x y : K, (b : K) = x ^ 2 - a * y ^ 2) ↔
      ∃ x y : K, (d : K) = x ^ 2 - c * y ^ 2 := by
    rw [← QuaternionAlgebra.nonempty_algEquiv_matrix_iff_exists_eq_sq_sub_mul_sq,
      ← QuaternionAlgebra.nonempty_algEquiv_matrix_iff_exists_eq_sq_sub_mul_sq]
    exact ⟨fun ⟨f⟩ => ⟨e.symm.trans f⟩, fun ⟨f⟩ => ⟨e.trans f⟩⟩
  simp only [hilbertSymbol_def, he]

/-- Symmetry of the norm-equation Hilbert symbol. -/
theorem hilbertSymbol_comm (a b : Kˣ) : hilbertSymbol a b = hilbertSymbol b a :=
  hilbertSymbol_eq_of_nonempty_algEquiv ⟨_root_.QuaternionAlgebra.swapEquiv _ _⟩

/-- The square-class Hilbert symbol is symmetric. -/
theorem hilbertSymbolOnSquareClasses_comm (x y : SquareClassGroup K) :
    hilbertSymbolOnSquareClasses x y = hilbertSymbolOnSquareClasses y x := by
  unfold hilbertSymbolOnSquareClasses
  exact hilbertSymbol_comm _ _

/-- The square-class Hilbert symbol is trivial on a zero first argument. -/
@[simp] theorem hilbertSymbolOnSquareClasses_zero_left (y : SquareClassGroup K) :
    hilbertSymbolOnSquareClasses 0 y = 1 := by
  rw [hilbertSymbolOnSquareClasses_comm, hilbertSymbolOnSquareClasses_zero_right]

/-- A square first parameter has positive symbol. -/
theorem hilbertSymbol_eq_one_of_isSquare_left {a : Kˣ} (ha : IsSquare a) (b : Kˣ) :
    hilbertSymbol a b = 1 := by
  rw [hilbertSymbol_comm]
  exact hilbertSymbol_eq_one_of_isSquare_right b ha

/-- If `2` is invertible in `K` and `1 - (a - 1) (b - 1)` is a square, then `(a, b)_K = 1`. -/
theorem hilbertSymbol_eq_one_of_isSquare_one_sub_mul {a b : Kˣ}
    (h : IsSquare (1 - ((a : K) - 1) * (b - 1))) : hilbertSymbol a b = 1 := by
  by_cases ha : (a : K) = 1
  · exact hilbertSymbol_eq_one_of_isSquare_left (by simp [Units.ext (v := (1 : Kˣ)) ha]) b
  obtain ⟨d, hd⟩ := h
  have ha' : (a : K) - 1 ≠ 0 := sub_ne_zero.mpr ha
  -- With `d² = 1 - (a - 1) (b - 1)`, the element `b` is the quotient of the norms `(a - 1)² b` of
  -- `(d + √a) (1 - √a)` and `(a - 1)²` of `a - 1`.
  refine (hilbertSymbol_eq_one_iff _ _).mpr ⟨(d - a) / (a - 1), (1 - d) / (a - 1), ?_⟩
  field_simp
  linear_combination (1 - a : K) * hd

/-- The first parameter `1` has positive symbol. -/
@[simp] theorem hilbertSymbol_one_left (b : Kˣ) : hilbertSymbol 1 b = 1 :=
  hilbertSymbol_eq_one_of_isSquare_left (by simp) b

end TauCeti

namespace RingEquiv

open TauCeti

/-- Pushing square classes forward along a ring isomorphism of fields leaves the square-class
Hilbert symbol unchanged. -/
@[simp↓]
theorem hilbertSymbolOnSquareClasses_squareClassMap {K L : Type*} [Field K] [Field L]
    (e : K ≃+* L) (x y : SquareClassGroup K) :
    hilbertSymbolOnSquareClasses ((e : K →+* L).squareClassMap x) ((e : K →+* L).squareClassMap y) =
      hilbertSymbolOnSquareClasses x y := by
  have hmap : (e : K →+* L).toMonoidHom = (e : K →* L) := MonoidHom.ext fun _ ↦ by simp
  rw [← squareClass_toMul_out x, ← squareClass_toMul_out y, RingHom.squareClassMap_apply,
    RingHom.squareClassMap_apply, hilbertSymbolOnSquareClasses_squareClass,
    hilbertSymbolOnSquareClasses_squareClass, hmap]
  exact hilbertSymbol_units_map_ringEquiv e _ _

end RingEquiv
