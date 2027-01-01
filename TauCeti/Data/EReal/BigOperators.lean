/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.EReal.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.EReal.BigOperators

/-!
# Finite sums in `EReal`

`EReal.sum_ne_bot`: a finite sum of extended reals different from `⊥` is different from `⊥`.
`EReal.coe_ennreal_finsetSum`: the coercion `ℝ≥0∞ → EReal` commutes with finite sums.
`EReal.coe_ennreal_finsetSum_ofReal_mul`: a finite combination of elements of `ℝ≥0∞` with
nonnegative real coefficients has the same value in `ℝ≥0∞` and in `EReal`.

`EReal.coe_ennreal_finsetSum`: the coercion `ℝ≥0∞ → EReal` commutes with finite sums.

`EReal.coe_div_le_sum` transfers a real lower bound `c ≤ ∑ i, w i * v i`, valid for every real
vector `v` representing a family `a` of extended reals that are never `⊥`, to the normalized
weighted sum `∑ i, (w i / ∑ j, w j) * a i` in `EReal`, where some `a i` may be `⊤`.
-/

public section

open Finset
open scoped ENNReal

namespace EReal

/-- The coercion `ℝ≥0∞ → EReal` commutes with finite sums. -/
@[simp, norm_cast]
theorem coe_ennreal_finsetSum {ι : Type*} (s : Finset ι) (f : ι → ℝ≥0∞) :
    ((∑ i ∈ s, f i : ℝ≥0∞) : EReal) = ∑ i ∈ s, (f i : EReal) :=
  map_sum (⟨⟨(↑), coe_ennreal_zero⟩, coe_ennreal_add⟩ : ℝ≥0∞ →+ EReal) f s

/-- A finite combination of elements of `ℝ≥0∞` with nonnegative real coefficients has the same value
in `ℝ≥0∞` and in `EReal`. -/
theorem coe_ennreal_finsetSum_ofReal_mul {ι : Type*} {s : Finset ι} {c : ι → ℝ}
    (hc : ∀ i ∈ s, 0 ≤ c i) (f : ι → ℝ≥0∞) :
    ((∑ i ∈ s, ENNReal.ofReal (c i) * f i : ℝ≥0∞) : EReal) = ∑ i ∈ s, (c i : EReal) * f i := by
  rw [coe_ennreal_finsetSum]
  exact Finset.sum_congr rfl fun i hi ↦ by
    rw [coe_ennreal_mul, coe_ennreal_ofReal, max_eq_left (hc i hi)]

/-- A finite sum of extended reals that are all different from `⊥` is different from `⊥`. -/
theorem sum_ne_bot {ι : Type*} {s : Finset ι} {f : ι → EReal} (h : ∀ i ∈ s, f i ≠ ⊥) :
    ∑ i ∈ s, f i ≠ ⊥ :=
  Finset.sum_induction f (· ≠ ⊥) (fun _ _ ha hb ↦ add_ne_bot_iff.2 ⟨ha, hb⟩) zero_ne_bot h

/-- The coercion `ℝ≥0∞ → EReal` commutes with finite sums. -/
@[simp, norm_cast]
theorem coe_ennreal_finsetSum {ι : Type*} (s : Finset ι) (f : ι → ℝ≥0∞) :
    ((∑ i ∈ s, f i : ℝ≥0∞) : EReal) = ∑ i ∈ s, (f i : EReal) :=
  map_sum (⟨⟨(↑), coe_ennreal_zero⟩, coe_ennreal_add⟩ : ℝ≥0∞ →+ EReal) f s

/-- A lower bound `c ≤ ∑ i, w i * a i` for finite values `a i` gives the lower bound
`c / ∑ i, w i` for the normalized weighted sum in `EReal`, where some `a i` may be `⊤`. -/
theorem coe_div_le_sum {ι : Type*} [Fintype ι] {w : ι → ℝ} (hw : ∀ i, 0 < w i) {c : ℝ}
    {a : ι → EReal} (ha : ∀ i, a i ≠ ⊥)
    (hc : ∀ v : ι → ℝ, (∀ i, a i = v i) → c ≤ ∑ i, w i * v i) :
    ((c / ∑ i, w i : ℝ) : EReal) ≤ ∑ i, ((w i / ∑ j, w j : ℝ) : EReal) * a i := by
  classical
  set s := ∑ i, w i
  by_cases htop : ∀ i, a i ≠ ⊤
  · set v : ι → ℝ := fun i ↦ (a i).toReal
    have hav (i : ι) : a i = v i := (EReal.coe_toReal (htop i) (ha i)).symm
    have hsum : ∑ i, ((w i / s : ℝ) : EReal) * a i = ((∑ i, w i * v i / s : ℝ) : EReal) := by
      rw [EReal.coe_finsetSum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hav i, ← EReal.coe_mul, div_mul_eq_mul_div, mul_comm (w i)]
    rw [hsum, EReal.coe_le_coe_iff, ← Finset.sum_div]
    exact div_le_div_of_nonneg_right (hc v hav) (Finset.sum_nonneg fun i _ ↦ (hw i).le)
  · obtain ⟨j, hj⟩ : ∃ j, a j = ⊤ := by simpa using htop
    have hp (i : ι) : 0 < w i / s :=
      _root_.div_pos (hw i) (Finset.sum_pos (fun i _ ↦ hw i) ⟨j, mem_univ j⟩)
    have hrest : ∑ i ∈ Finset.univ.erase j, ((w i / s : ℝ) : EReal) * a i ≠ ⊥ :=
      sum_ne_bot fun i _ ↦ (EReal.mul_ne_bot _ _).2 ⟨.inl (EReal.coe_ne_bot _),
        .inr (ha i), .inl (EReal.coe_ne_top _), .inl (EReal.coe_nonneg.2 (hp i).le)⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), hj, EReal.coe_mul_top_of_pos (hp j),
      EReal.top_add_of_ne_bot hrest]
    exact le_top

end EReal
