/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.List.Rotate
public import TauCeti.Algebra.ContinuedFractions.HirzebruchJung.Multiplier

import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.RingTheory.SimpleRing.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import TauCeti.Algebra.CharZero.RatCast

/-!
# Hirzebruch–Jung periods of lattices

Let `F` be a field with two real embeddings `v₁ v₂ : F →+* ℝ`, and let `M = ℤx + ℤy` be a
subgroup of `F` on two generators. This file shows that the Hirzebruch–Jung period of `x / y`
is an invariant of `M`, up to cyclic rotation, as long as `(x, y)` is positively oriented and
`x / y` is reduced.

The steps `w ↦ 1 / (⌈v₁ w⌉ - w)` of the continued fraction are changes of basis of `M`. Write
`w_j` for the complete quotients of `x / y` and `P_j = w₁ ⋯ w_j`. The points `A_j = y / P_j`
satisfy `A_{j-1} = w_j A_j` and the three-term relation

```text
A_j + A_{j+2} = b_{j+1} A_{j+1},   b_j = ⌈v₁ w_j⌉,
```

and any two consecutive ones generate `M`. When `x / y` is reduced and `y` is positive at both
embeddings, the points `A_j` descend strictly at `v₁` and ascend strictly at `v₂`, and no point
of `M` which is positive at both embeddings lies strictly below the corner `(v₁ A_{j-1}, v₂ A_j)`.
If the stream is periodic, it follows that every positive point of `M` that is the second vector
of a reduced basis is some `A_j` times a power of the product `P_d` over one period (the
multiplier `TauCeti.HirzebruchJung.hjMultiplier` of `x / y`), and that the quotients of any two
reduced bases of `M` lie in the same periodic orbit.

For a real quadratic field `F`, with `v₁` and `v₂` its two real embeddings, the points `A_j` span
the rays of the cone decomposition that resolves a cusp of a Hilbert modular surface with
translation lattice `M`, and the period is the cycle of its self-intersection numbers.

## Main definitions

* `TauCeti.HirzebruchJung.IsOriented`: a pair `(x, y)` is positively oriented for `(v₁, v₂)`.
* `TauCeti.HirzebruchJung.hjQuotientProd`: the product `P_j = w₁ ⋯ w_j` of complete quotients.

## Main statements

* `TauCeti.HirzebruchJung.span_hjStream_div_hjQuotientProd`: consecutive points `A_{j-1}, A_j`
  generate the same subgroup as `x, y`.
* `TauCeti.HirzebruchJung.inv_hjQuotientProd_add_inv_hjQuotientProd`: the three-term relation.
* `TauCeti.HirzebruchJung.IsReduced.le_map_of_mem_span`: no positive point of `ℤx + ℤy` lies
  strictly below the corner `(v₁ x, v₂ y)` of a reduced basis.
* `TauCeti.HirzebruchJung.IsReduced.exists_hjStream_eq_of_span_eq`: two reduced bases of the same
  subgroup differ by a step of the stream and a power of the product over one period.
* `TauCeti.HirzebruchJung.IsOriented.exists_isReduced_span_eq`: an oriented pair with quadratic
  irrational quotient can be replaced by one with reduced quotient.
* `TauCeti.HirzebruchJung.IsOriented.isRotated_hjPeriod`: the period of an oriented basis with
  reduced quotient depends only on the subgroup, up to cyclic rotation.

## References

* F. Hirzebruch, *Hilbert modular surfaces*, Enseign. Math. 19 (1973), 183–281, §2.5.
* G. van der Geer, *Hilbert Modular Surfaces*, Springer, 1988, Chapter II, §2.
-/

public section

open Function Set Submodule

namespace TauCeti.HirzebruchJung

variable {F : Type*} [Field F] {v₁ v₂ : F →+* ℝ} {w x y x' y' : F}

/-! ### Periods along the stream -/

/-- Advancing a periodic point along its stream rotates its period. -/
theorem hjPeriod_hjStream (hw : w ∈ periodicPts (hjStep v₁)) (j : ℕ) :
    hjPeriod v₁ (hjStream v₁ w j) = (hjPeriod v₁ w).rotate j := by
  refine List.ext_getElem ?_ fun i hi hi' => ?_
  · rw [List.length_rotate, length_hjPeriod, length_hjPeriod, hjStream_eq_iterate,
      minimalPeriod_apply_iterate hw]
  · rw [List.getElem_rotate, getElem_hjPeriod, getElem_hjPeriod, hjDigit_def, hjDigit_def,
      length_hjPeriod, ← hjStream_add, hjStream_eq_iterate, hjStream_eq_iterate,
      iterate_mod_minimalPeriod_eq, add_comm]

/-- The stream returns to its starting point after any number of periods. -/
theorem hjStream_mul_length_hjPeriod (v₁ : F →+* ℝ) (w : F) (n : ℕ) :
    hjStream v₁ w (n * (hjPeriod v₁ w).length) = w := by
  rw [hjStream_eq_iterate, length_hjPeriod]
  exact (isPeriodicPt_minimalPeriod _ _).const_mul n

/-! ### Products of complete quotients -/

/-- The product `P_j = w₁ ⋯ w_j` of the complete quotients of `w` after the first. The inverses
`1 / P_j` are the successive points of `ℤw + ℤ` produced by the continued fraction, starting
from `1 / P₀ = 1`. -/
noncomputable def hjQuotientProd (v₁ : F →+* ℝ) (w : F) (j : ℕ) : F :=
  ∏ i ∈ Finset.range j, hjStream v₁ w (i + 1)

theorem hjQuotientProd_def (v₁ : F →+* ℝ) (w : F) (j : ℕ) :
    hjQuotientProd v₁ w j = ∏ i ∈ Finset.range j, hjStream v₁ w (i + 1) := (rfl)

@[simp]
theorem hjQuotientProd_zero (v₁ : F →+* ℝ) (w : F) : hjQuotientProd v₁ w 0 = 1 := by
  simp [hjQuotientProd_def]

theorem hjQuotientProd_succ (v₁ : F →+* ℝ) (w : F) (j : ℕ) :
    hjQuotientProd v₁ w (j + 1) = hjQuotientProd v₁ w j * hjStream v₁ w (j + 1) := by
  simp only [hjQuotientProd_def, Finset.prod_range_succ]

theorem hjQuotientProd_add (v₁ : F →+* ℝ) (w : F) (i j : ℕ) :
    hjQuotientProd v₁ w (i + j) =
      hjQuotientProd v₁ w i * hjQuotientProd v₁ (hjStream v₁ w i) j := by
  simp only [hjQuotientProd_def, Finset.prod_range_add, ← hjStream_add, add_assoc]

/-- Over one period the product of the complete quotients is the multiplier. -/
@[simp]
theorem hjQuotientProd_length_hjPeriod (v₁ : F →+* ℝ) (w : F) :
    hjQuotientProd v₁ w (hjPeriod v₁ w).length = hjMultiplier v₁ w := by
  rw [hjQuotientProd_def, hjMultiplier_def, length_hjPeriod]

/-- Over `n` periods the product of the complete quotients is the `n`-th power of the
multiplier. -/
theorem hjQuotientProd_mul_length_hjPeriod (v₁ : F →+* ℝ) (w : F) (n : ℕ) :
    hjQuotientProd v₁ w (n * (hjPeriod v₁ w).length) = hjMultiplier v₁ w ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [add_one_mul, hjQuotientProd_add, hjStream_mul_length_hjPeriod, ih,
      hjQuotientProd_length_hjPeriod, pow_succ]

theorem hjQuotientProd_ne_zero (hw : w ∉ range ((↑) : ℚ → F)) (j : ℕ) :
    hjQuotientProd v₁ w j ≠ 0 := by
  rw [hjQuotientProd_def]
  exact Finset.prod_ne_zero_iff.2 fun i _ h =>
    hjStream_notMem_range_ratCast (v₁ := v₁) hw (i + 1) ⟨0, by rw [h, Rat.cast_zero]⟩

/-! ### The stream as a change of basis -/

/-- The pair `(x, y)` is **positively oriented** for the ordered pair of real embeddings
`(v₁, v₂)`: the determinant `v₁ x * v₂ y - v₂ x * v₁ y` is positive. -/
def IsOriented (v₁ v₂ : F →+* ℝ) (x y : F) : Prop :=
  0 < v₁ x * v₂ y - v₂ x * v₁ y

theorem isOriented_iff : IsOriented v₁ v₂ x y ↔ v₂ x * v₁ y < v₁ x * v₂ y := sub_pos

/-- Exchanging the two entries of a pair amounts to exchanging the two embeddings: either reverses
the sign of the determinant. -/
theorem isOriented_swap : IsOriented v₁ v₂ y x ↔ IsOriented v₂ v₁ x y := by
  rw [isOriented_iff, isOriented_iff, mul_comm (v₂ y), mul_comm (v₁ y)]

theorem IsOriented.right_ne_zero (h : IsOriented v₁ v₂ x y) : y ≠ 0 := by
  rintro rfl
  simp [isOriented_iff] at h

/-- The quotient of an oriented pair has distinct images under the two embeddings. -/
theorem IsOriented.map_div_ne (h : IsOriented v₁ v₂ x y) : v₁ (x / y) ≠ v₂ (x / y) := by
  have h₁ := (map_ne_zero v₁).2 h.right_ne_zero
  have h₂ := (map_ne_zero v₂).2 h.right_ne_zero
  rw [map_div₀, map_div₀, Ne, div_eq_div_iff h₁ h₂]
  exact (isOriented_iff.1 h).ne'

/-- A pair with reduced quotient is oriented exactly when the images of its second entry under
the two embeddings have the same sign. -/
theorem IsReduced.isOriented_iff (h : IsReduced v₁ v₂ (x / y)) :
    IsOriented v₁ v₂ x y ↔ 0 < v₁ y * v₂ y := by
  have hy : y ≠ 0 := by
    rintro rfl
    exact h.notMem_range_ratCast ⟨0, by simp⟩
  have hx : x = x / y * y := (div_mul_cancel₀ x hy).symm
  have hdet : v₁ x * v₂ y - v₂ x * v₁ y = (v₁ (x / y) - v₂ (x / y)) * (v₁ y * v₂ y) := by
    nth_rw 1 2 [hx]
    simp only [map_mul]
    ring
  rw [IsOriented, hdet]
  exact mul_pos_iff_of_pos_left (by
    obtain ⟨ha, -, hc⟩ := isReduced_iff.1 h
    linarith)

/-- The points `x_j = y w_j / P_j` and `y_j = y / P_j` satisfy `x_{j+1} = y_j` and
`y_{j+1} = b_j y_j - x_j`. -/
private theorem step_div_hjQuotientProd (hw : w ∉ range ((↑) : ℚ → F)) (y : F) (j : ℕ) :
    y * hjStream v₁ w (j + 1) / hjQuotientProd v₁ w (j + 1) = y / hjQuotientProd v₁ w j ∧
      y / hjQuotientProd v₁ w (j + 1) = hjDigit v₁ w j * (y / hjQuotientProd v₁ w j) -
        y * hjStream v₁ w j / hjQuotientProd v₁ w j := by
  have h₀ := hjQuotientProd_ne_zero (v₁ := v₁) hw j
  have h₁ := hjQuotientProd_ne_zero (v₁ := v₁) hw (j + 1)
  have hs := sub_mul_hjStep (v₁ := v₁) (notMem_range_intCast_of_notMem_range_ratCast
    (hjStream_notMem_range_ratCast (v₁ := v₁) hw j))
  rw [← hjStream_succ, ← hjDigit_def] at hs
  rw [hjQuotientProd_succ] at h₁ ⊢
  have h₂ := right_ne_zero_of_mul h₁
  constructor
  · field_simp
  · field_simp
    linear_combination (-y) * hs

/-- **The three-term relation** `A_j + A_{j+2} = b_{j+1} A_{j+1}` between the points
`A_j = 1 / (w₁ ⋯ w_j)`. -/
theorem inv_hjQuotientProd_add_inv_hjQuotientProd (hw : w ∉ range ((↑) : ℚ → F)) (j : ℕ) :
    (hjQuotientProd v₁ w j)⁻¹ + (hjQuotientProd v₁ w (j + 2))⁻¹ =
      hjDigit v₁ w (j + 1) * (hjQuotientProd v₁ w (j + 1))⁻¹ := by
  have h₁ := (step_div_hjQuotientProd (v₁ := v₁) hw 1 j).1
  have h₂ := (step_div_hjQuotientProd (v₁ := v₁) hw 1 (j + 1)).2
  rw [h₁] at h₂
  simp only [one_div] at h₂
  rw [h₂]
  ring

/-- Membership in a rescaled lattice, in the order of generators used for `ℤ + ℤ w`. -/
private theorem mem_span_mul_pair_iff {c : F} (hc : c ≠ 0) (a m : F) :
    m ∈ span ℤ {c * a, c} ↔ c⁻¹ * m ∈ span ℤ {1, a} := by
  simp only [mem_span_pair, zsmul_eq_mul, mul_one]
  constructor
  · rintro ⟨p, q, rfl⟩
    exact ⟨q, p, by field_simp; ring⟩
  · rintro ⟨p, q, h⟩
    exact ⟨q, p, by rw [← mul_inv_cancel_left₀ hc m, ← h]; ring⟩

/-- **The stream is a change of basis.** For irrational `x / y` with complete quotients `w_j` and
`P_j = w₁ ⋯ w_j`, the pair `(y w_j / P_j, y / P_j)`, whose quotient is `w_j`, generates the same
subgroup of `F` as `(x, y)`. -/
theorem span_hjStream_div_hjQuotientProd (hw : x / y ∉ range ((↑) : ℚ → F)) (j : ℕ) :
    span ℤ {y * hjStream v₁ (x / y) j / hjQuotientProd v₁ (x / y) j,
      y / hjQuotientProd v₁ (x / y) j} = span ℤ {x, y} := by
  have hy : y ≠ 0 := by
    rintro rfl
    exact hw ⟨0, by simp⟩
  have hP := hjQuotientProd_ne_zero (v₁ := v₁) hw j
  ext m
  have hm : (y / hjQuotientProd v₁ (x / y) j)⁻¹ * m = hjQuotientProd v₁ (x / y) j * (y⁻¹ * m) := by
    rw [inv_div, div_eq_mul_inv, mul_assoc]
  rw [mul_div_right_comm, mem_span_mul_pair_iff (div_ne_zero hy hP), hm, hjQuotientProd_def,
    prod_hjStream_mul_mem_span_iff hw, ← mem_span_mul_pair_iff hy, mul_div_cancel₀ x hy]

/-- The change of basis of `TauCeti.HirzebruchJung.span_hjStream_div_hjQuotientProd` preserves
orientation. -/
theorem IsOriented.hjStream_div_hjQuotientProd (h : IsOriented v₁ v₂ x y) (j : ℕ) :
    IsOriented v₁ v₂ (y * hjStream v₁ (x / y) j / hjQuotientProd v₁ (x / y) j)
      (y / hjQuotientProd v₁ (x / y) j) := by
  induction j with
  | zero => simpa [mul_div_cancel₀ x h.right_ne_zero] using h
  | succ j ih =>
    obtain ⟨h₁, h₂⟩ :=
      step_div_hjQuotientProd (v₁ := v₁) (notMem_range_ratCast_of_map_ne h.map_div_ne) y j
    rw [h₁, h₂]
    rw [IsOriented] at ih ⊢
    simp only [map_sub, map_mul, map_intCast] at ih ⊢
    linarith

/-- **Existence of reduced bases.** An oriented pair `(x, y)` whose quotient is a root of an
integral quadratic polynomial generates the same subgroup as an oriented pair with reduced
quotient. -/
theorem IsOriented.exists_isReduced_span_eq (h : IsOriented v₁ v₂ x y) {A B C : ℤ} (hA : A ≠ 0)
    (hw : (A : F) * (x / y) ^ 2 + B * (x / y) + C = 0) :
    ∃ x' y', IsOriented v₁ v₂ x' y' ∧ IsReduced v₁ v₂ (x' / y') ∧
      span ℤ {x', y'} = span ℤ {x, y} := by
  have hirr := notMem_range_ratCast_of_map_ne h.map_div_ne
  obtain ⟨j, hj⟩ := exists_isReduced_hjStream h.map_div_ne hA hw
  refine ⟨_, _, h.hjStream_div_hjQuotientProd j, ?_, span_hjStream_div_hjQuotientProd hirr j⟩
  rwa [div_div_div_cancel_right₀ (hjQuotientProd_ne_zero hirr j),
    mul_div_cancel_left₀ _ h.right_ne_zero]

/-! ### Products of complete quotients of a reduced element -/

theorem IsReduced.one_le_map_hjQuotientProd (h : IsReduced v₁ v₂ w) (j : ℕ) :
    1 ≤ v₁ (hjQuotientProd v₁ w j) := by
  rw [hjQuotientProd_def]
  cases j with
  | zero => simp
  | succ j => exact (isReduced_iff.1 (h.isReduced_prod_hjStream j)).1.le

theorem IsReduced.map_hjQuotientProd_pos (h : IsReduced v₁ v₂ w) (j : ℕ) :
    0 < v₂ (hjQuotientProd v₁ w j) := by
  rw [hjQuotientProd_def]
  cases j with
  | zero => simp
  | succ j => exact (h.isReduced_prod_hjStream j).pos_right

/-! ### Uniqueness of reduced bases -/

private theorem IsReduced.map_lt_map (h : IsReduced v₁ v₂ (x / y)) (h₁ : 0 < v₁ y)
    (h₂ : 0 < v₂ y) : v₁ y < v₁ x ∧ 0 < v₂ x ∧ v₂ x < v₂ y := by
  obtain ⟨ha, hb, hc⟩ := isReduced_iff.1 h
  rw [map_div₀] at ha hb hc
  exact ⟨(one_lt_div h₁).1 ha, (div_pos_iff_of_pos_right h₂).1 hb, (div_lt_one h₂).1 hc⟩

/-- **No positive lattice point lies strictly below the corner of a reduced basis.** Let `x / y`
be reduced with `y` positive at both embeddings. If `m ∈ ℤx + ℤy` is positive at both
embeddings and `v₁ m < v₁ x`, then `v₂ y ≤ v₂ m`. -/
theorem IsReduced.le_map_of_mem_span (h : IsReduced v₁ v₂ (x / y)) (h₁ : 0 < v₁ y)
    (h₂ : 0 < v₂ y) {m : F} (hm : m ∈ span ℤ {x, y}) (hm₁ : 0 < v₁ m) (hm₂ : 0 < v₂ m)
    (hlt : v₁ m < v₁ x) : v₂ y ≤ v₂ m := by
  obtain ⟨hyx, _, hxy⟩ := h.map_lt_map h₁ h₂
  obtain ⟨a, b, rfl⟩ := mem_span_pair.1 hm
  simp only [zsmul_eq_mul, map_add, map_mul, map_intCast] at hm₁ hm₂ hlt ⊢
  by_contra! hcon
  rcases le_or_gt a 0 with ha | ha
  · have ha' : (a : ℝ) ≤ 0 := by exact_mod_cast ha
    have hb₁ : (b : ℝ) < 1 - a := by nlinarith
    have hb₂ : (-a : ℝ) < b := by nlinarith
    have hb₁' : b < 1 - a := by exact_mod_cast hb₁
    have hb₂' : -a < b := by exact_mod_cast hb₂
    omega
  · have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
    have hb₁ : (b : ℝ) < 1 - a := by nlinarith
    have hb₂ : (-a : ℝ) < b := by nlinarith
    have hb₁' : b < 1 - a := by exact_mod_cast hb₁
    have hb₂' : -a < b := by exact_mod_cast hb₂
    omega

/-- Two reduced bases `(x, y)` and `(x', y')` of the same subgroup agree if `v₁ y'` is at most
`v₁ y` and greater than the value reached from `y` by one step of the stream. -/
private theorem eq_and_eq_of_le_of_lt (h : IsReduced v₁ v₂ (x / y)) (h₁ : 0 < v₁ y)
    (h₂ : 0 < v₂ y) (h' : IsReduced v₁ v₂ (x' / y')) (h₁' : 0 < v₁ y') (h₂' : 0 < v₂ y')
    (hspan : span ℤ {x', y'} = span ℤ {x, y}) (hle : v₁ y' ≤ v₁ y)
    (hlt : v₁ (y / hjStep v₁ (x / y)) < v₁ y') : x' = x ∧ y' = y := by
  have hirr := h.notMem_range_ratCast
  have hy : y ≠ 0 := (map_ne_zero v₁).1 h₁.ne'
  have hs := isReduced_hjStep h
  obtain ⟨hs₁, hs₂, -⟩ := isReduced_iff.1 hs
  have hs₀ : hjStep v₁ (x / y) ≠ 0 := (map_ne_zero v₁).1 (by linarith)
  set z := y / hjStep v₁ (x / y) with hz
  have hyz : y / z = hjStep v₁ (x / y) := by rw [hz, div_div_cancel₀ hy]
  have hz₁ : 0 < v₁ z := by rw [hz, map_div₀]; exact div_pos h₁ (by linarith)
  have hz₂ : 0 < v₂ z := by rw [hz, map_div₀]; exact div_pos h₂ hs₂
  have hspan' : span ℤ {y, z} = span ℤ {x, y} := by
    have := span_hjStream_div_hjQuotientProd (v₁ := v₁) hirr 1
    simpa [hjQuotientProd_succ, hs₀, hz] using this
  have hrz : IsReduced v₁ v₂ (y / z) := hyz ▸ hs
  obtain ⟨hyx', hx', hxy'⟩ := h'.map_lt_map h₁' h₂'
  obtain ⟨hyx, hx, hxy⟩ := h.map_lt_map h₁ h₂
  -- The second entries agree: otherwise each of `y'` and `z` lies below the corner of the
  -- other basis at `v₁`, which forces `v₂ y' = v₂ z`.
  have hyy : y' = y := by
    refine v₁.injective (hle.antisymm (le_of_not_gt fun hlt' => ?_))
    have ha : v₂ z ≤ v₂ y' := hrz.le_map_of_mem_span hz₁ hz₂
      (by rw [hspan', ← hspan]; exact mem_span_pair.2 ⟨0, 1, by simp⟩) h₁' h₂' hlt'
    have hb : v₂ y' ≤ v₂ z := h'.le_map_of_mem_span h₁' h₂'
      (by rw [hspan, ← hspan']; exact mem_span_pair.2 ⟨0, 1, by simp⟩) hz₁ hz₂ (hlt.trans hyx')
    exact hlt.ne (congrArg v₁ (v₂.injective (ha.antisymm hb)))
  subst hyy
  refine ⟨v₁.injective (le_antisymm (le_of_not_gt fun hlt' => ?_)
    (le_of_not_gt fun hlt' => ?_)), rfl⟩
  · exact hxy.not_ge (h'.le_map_of_mem_span h₁' h₂'
      (by rw [hspan]; exact mem_span_pair.2 ⟨1, 0, by simp⟩) (h₁.trans hyx) hx hlt')
  · exact hxy'.not_ge (h.le_map_of_mem_span h₁ h₂
      (by rw [← hspan]; exact mem_span_pair.2 ⟨1, 0, by simp⟩) (h₁'.trans hyx') hx' hlt')

/-- The case `v₁ y' ≤ v₁ y` of `TauCeti.HirzebruchJung.IsReduced.exists_hjStream_eq_of_span_eq`:
the basis `(x', y')` is reached by the stream of `x / y`. -/
private theorem exists_hjStream_eq_of_le (h : IsReduced v₁ v₂ (x / y)) (h₁ : 0 < v₁ y)
    (h₂ : 0 < v₂ y) (hper : x / y ∈ periodicPts (hjStep v₁)) (h' : IsReduced v₁ v₂ (x' / y'))
    (h₁' : 0 < v₁ y') (h₂' : 0 < v₂ y') (hspan : span ℤ {x', y'} = span ℤ {x, y})
    (hle : v₁ y' ≤ v₁ y) :
    ∃ j : ℕ, x' / y' = hjStream v₁ (x / y) j ∧ y' = y / hjQuotientProd v₁ (x / y) j := by
  classical
  have hirr := h.notMem_range_ratCast
  have hy : y ≠ 0 := (map_ne_zero v₁).1 h₁.ne'
  -- The points `y / P_j` tend to `0` at `v₁`, so some step of the stream passes below `y'`.
  have hex : ∃ j, v₁ (y / hjQuotientProd v₁ (x / y) j) < v₁ y' := by
    have hε := (isReduced_iff.1 (h.isReduced_hjMultiplier hper)).1
    obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (v₁ y / v₁ y') hε
    refine ⟨m * (hjPeriod v₁ (x / y)).length, ?_⟩
    rw [hjQuotientProd_mul_length_hjPeriod, map_div₀, map_pow,
      div_lt_comm₀ (by positivity) h₁']
    exact hm
  obtain ⟨j, hj⟩ : ∃ j, Nat.find hex = j + 1 := Nat.exists_eq_succ_of_ne_zero fun h₀ => by
    have := Nat.find_spec hex
    rw [h₀, hjQuotientProd_zero, div_one] at this
    exact this.not_ge hle
  have hlt := Nat.find_spec hex
  rw [hj] at hlt
  have hge := not_lt.1 (Nat.find_min hex (m := j) (by omega))
  have hP₁ : 0 < v₁ (hjQuotientProd v₁ (x / y) j) :=
    zero_lt_one.trans_le (h.one_le_map_hjQuotientProd j)
  have hP₂ := h.map_hjQuotientProd_pos j
  -- At the last step `j` before that, the two bases agree.
  have hq : y * hjStream v₁ (x / y) j / hjQuotientProd v₁ (x / y) j /
      (y / hjQuotientProd v₁ (x / y) j) = hjStream v₁ (x / y) j := by
    rw [div_div_div_cancel_right₀ (hjQuotientProd_ne_zero hirr j), mul_div_cancel_left₀ _ hy]
  obtain ⟨hx', hy'⟩ := eq_and_eq_of_le_of_lt (by rw [hq]; exact isReduced_hjStream h j)
    (by rw [map_div₀]; positivity) (by rw [map_div₀]; positivity) h' h₁' h₂'
    (hspan.trans (span_hjStream_div_hjQuotientProd hirr j).symm) hge
    (by rwa [hq, ← hjStream_succ, div_div, ← hjQuotientProd_succ])
  exact ⟨j, by rw [hx', hy', hq], hy'⟩

/-- Multiplication by a power of the multiplier of `x / y` preserves the subgroup generated by
`x` and `y`. -/
theorem IsReduced.span_hjMultiplier_pow_mul (h : IsReduced v₁ v₂ (x / y)) (n : ℕ) :
    span ℤ {hjMultiplier v₁ (x / y) ^ n * x, hjMultiplier v₁ (x / y) ^ n * y} = span ℤ {x, y} := by
  have hirr := h.notMem_range_ratCast
  have hy : y ≠ 0 := by
    rintro rfl
    exact hirr ⟨0, by simp⟩
  have hε : hjMultiplier v₁ (x / y) ^ n ≠ 0 := pow_ne_zero n h.hjMultiplier_ne_zero
  have hq : hjMultiplier v₁ (x / y) ^ n * x / (hjMultiplier v₁ (x / y) ^ n * y) = x / y :=
    mul_div_mul_left x y hε
  have := span_hjStream_div_hjQuotientProd (v₁ := v₁) (by rwa [hq])
    (n * (hjPeriod v₁ (x / y)).length) (x := hjMultiplier v₁ (x / y) ^ n * x)
  rw [hq, hjStream_mul_length_hjPeriod, hjQuotientProd_mul_length_hjPeriod,
    mul_assoc, mul_div_cancel_left₀ _ hε, mul_div_cancel_left₀ _ hε, mul_div_cancel₀ x hy] at this
  exact this.symm

/-- **Uniqueness of reduced bases.** Let `(x, y)` and `(x', y')` generate the same subgroup of
`F`, with `x / y` and `x' / y'` reduced and `y`, `y'` positive at both embeddings, and let `x / y`
be periodic with multiplier `ε`. Then `x' / y'` is the
complete quotient `w_j` of `x / y` for some `j`, and `y' = ε ^ n * y / (w₁ ⋯ w_j)` for some `n`. -/
theorem IsReduced.exists_hjStream_eq_of_span_eq (h : IsReduced v₁ v₂ (x / y)) (h₁ : 0 < v₁ y)
    (h₂ : 0 < v₂ y) (hper : x / y ∈ periodicPts (hjStep v₁)) (h' : IsReduced v₁ v₂ (x' / y'))
    (h₁' : 0 < v₁ y') (h₂' : 0 < v₂ y') (hspan : span ℤ {x', y'} = span ℤ {x, y}) :
    ∃ j n : ℕ, x' / y' = hjStream v₁ (x / y) j ∧
      y' = hjMultiplier v₁ (x / y) ^ n * y / hjQuotientProd v₁ (x / y) j := by
  have hε := (isReduced_iff.1 (h.isReduced_hjMultiplier hper)).1
  have hε₂ := (h.isReduced_hjMultiplier hper).pos_right
  -- Scaling `(x, y)` by a power of `ε` preserves the subgroup and achieves `v₁ y' ≤ v₁ y`.
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (v₁ y' / v₁ y) hε
  have hq : hjMultiplier v₁ (x / y) ^ n * x / (hjMultiplier v₁ (x / y) ^ n * y) = x / y :=
    mul_div_mul_left x y (pow_ne_zero n h.hjMultiplier_ne_zero)
  obtain ⟨j, hj, hy'⟩ := exists_hjStream_eq_of_le (v₂ := v₂) (by rwa [hq])
    (by rw [map_mul, map_pow]; positivity) (by rw [map_mul, map_pow]; positivity) (by rwa [hq])
    h' h₁' h₂' (hspan.trans (h.span_hjMultiplier_pow_mul n).symm)
    (by rw [map_mul, map_pow]; exact ((div_lt_iff₀ h₁).1 hn).le)
  rw [hq] at hj hy'
  exact ⟨j, n, hj, hy'⟩

/-- Up to the sign of both entries, an oriented pair with reduced quotient has its second entry
positive at both embeddings. -/
private theorem exists_pos_of_isOriented (ho : IsOriented v₁ v₂ x y)
    (h : IsReduced v₁ v₂ (x / y)) :
    ∃ a b, a / b = x / y ∧ span ℤ {a, b} = span ℤ {x, y} ∧ 0 < v₁ b ∧ 0 < v₂ b := by
  rcases pos_and_pos_or_neg_and_neg_of_mul_pos (h.isOriented_iff.1 ho) with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact ⟨x, y, rfl, rfl, h₁, h₂⟩
  · refine ⟨-x, -y, neg_div_neg_eq x y, ?_, by simpa using h₁, by simpa using h₂⟩
    rw [← span_neg {x, y}]
    simp [Set.neg_insert]

/-- The case of `TauCeti.HirzebruchJung.IsOriented.isRotated_hjPeriod` in which the first quotient
is periodic. -/
private theorem isRotated_hjPeriod_of_mem_periodicPts (ho : IsOriented v₁ v₂ x y)
    (h : IsReduced v₁ v₂ (x / y)) (hper : x / y ∈ periodicPts (hjStep v₁))
    (ho' : IsOriented v₁ v₂ x' y') (h' : IsReduced v₁ v₂ (x' / y'))
    (hspan : span ℤ {x', y'} = span ℤ {x, y}) :
    hjPeriod v₁ (x / y) ~r hjPeriod v₁ (x' / y') := by
  obtain ⟨a, b, hab, hspan₁, hb₁, hb₂⟩ := exists_pos_of_isOriented ho h
  obtain ⟨a', b', hab', hspan₂, hb₁', hb₂'⟩ := exists_pos_of_isOriented ho' h'
  rw [← hab] at h hper ⊢
  rw [← hab'] at h' ⊢
  obtain ⟨j, -, hj, -⟩ := h.exists_hjStream_eq_of_span_eq hb₁ hb₂ hper h' hb₁' hb₂'
    (hspan₂.trans (hspan.trans hspan₁.symm))
  exact ⟨j, by rw [hj, hjPeriod_hjStream hper]⟩

/-- **The period is an invariant of the lattice.** Two oriented pairs that generate the same
subgroup of `F` and have reduced quotients have the same Hirzebruch–Jung period up to cyclic
rotation. If neither quotient is periodic, both periods are empty; over a real quadratic field
every reduced quotient is periodic, by
`TauCeti.HirzebruchJung.IsReduced.mem_periodicPts_of_finrank_le_two`. -/
theorem IsOriented.isRotated_hjPeriod (ho : IsOriented v₁ v₂ x y) (h : IsReduced v₁ v₂ (x / y))
    (ho' : IsOriented v₁ v₂ x' y') (h' : IsReduced v₁ v₂ (x' / y'))
    (hspan : span ℤ {x', y'} = span ℤ {x, y}) :
    hjPeriod v₁ (x / y) ~r hjPeriod v₁ (x' / y') := by
  by_cases hper : x / y ∈ periodicPts (hjStep v₁)
  · exact isRotated_hjPeriod_of_mem_periodicPts ho h hper ho' h' hspan
  by_cases hper' : x' / y' ∈ periodicPts (hjStep v₁)
  · exact (isRotated_hjPeriod_of_mem_periodicPts ho' h' hper' ho h hspan.symm).symm
  · rw [hjPeriod_eq_nil_iff.2 hper, hjPeriod_eq_nil_iff.2 hper']

end TauCeti.HirzebruchJung
