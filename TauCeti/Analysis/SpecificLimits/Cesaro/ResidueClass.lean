/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Tactic.Positivity
import TauCeti.Algebra.BigOperators.Finset.Range
import TauCeti.Algebra.BigOperators.ModEq
import TauCeti.Analysis.SpecificLimits.Basic

/-!
# Cesàro averages along residue classes

* `TauCeti.tendsto_add_sub_div_div_succ`: residue-count density
  `(((n + q - r) / q : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) → (q : ℝ)⁻¹`, where the inner quotient is
  taken in `ℕ` and the resulting count is divided by `n + 1` in `ℝ`.
* `TauCeti.tendsto_cesaro_of_forall_mod`, `TauCeti.tendsto_cesaro_mul_add_of_ite_mod`:
  residue-class decompositions modulo `q > 0`.
-/

public section

open Filter Finset Topology

namespace TauCeti

/-- For `q > 0` and `r < q`, taking the inner quotient `(n + q - r) / q` in `ℕ` and dividing the
resulting count by `n + 1` in `ℝ` gives a sequence converging to `(q : ℝ)⁻¹`. -/
theorem tendsto_add_sub_div_div_succ {q r : ℕ} (hq : 0 < q) (hr : r < q) :
    Tendsto (fun n : ℕ ↦ (((n + q - r) / q : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ))
      atTop (𝓝 (q : ℝ)⁻¹) := by
  let t : ℕ → ℝ := fun n ↦ ((n + q - r : ℕ) : ℝ) / q
  have ht : Tendsto t atTop atTop :=
    (tendsto_natCast_atTop_atTop.comp (tendsto_atTop_atTop.mpr fun b ↦
      ⟨b + r, fun n hn ↦ by omega⟩)).atTop_div_const (Nat.cast_pos.mpr hq)
  have hfloor : Tendsto (fun n : ℕ ↦ (⌊t n⌋₊ : ℝ) / t n) atTop (𝓝 1) :=
    tendsto_nat_floor_div_atTop.comp ht
  have hratio : Tendsto (fun n : ℕ ↦ t n / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 (q : ℝ)⁻¹) := by
    simpa only [one_div] using ((tendsto_add_div_succ ((q : ℝ) - r)).div_const (q : ℝ)).congr
      fun n ↦ by
        simp only [t, Nat.cast_sub (by omega : r ≤ n + q), Nat.cast_add]; ring
  simpa using (hfloor.mul hratio).congr fun n ↦ by
    have ht0 : t n ≠ 0 := div_ne_zero (Nat.cast_ne_zero.mpr (by omega))
      (Nat.cast_ne_zero.mpr hq.ne')
    simp [t, Nat.floor_div_eq_div, div_mul_div_cancel₀ ht0]

section Seminormed

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- If a sequence has Cesàro limits along every residue class modulo `q > 0`, its Cesàro averages
converge to the average of those limits. -/
theorem tendsto_cesaro_of_forall_mod {f : ℕ → E} {q : ℕ} (hq : 0 < q) {L : ℕ → E}
    (hL : ∀ r < q, Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹ •
      ∑ i ∈ range (n + 1), f (q * i + r)) atTop (𝓝 (L r))) :
    Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹ • ∑ i ∈ range (n + 1), f i) atTop
      (𝓝 ((q : ℝ)⁻¹ • ∑ r ∈ range q, L r)) := by
  have hsum : Tendsto (fun n : ℕ ↦ ∑ r ∈ range q,
      ((((n + q - r) / q : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) •
        (((((n + q - r) / q - 1) + 1 : ℕ) : ℝ)⁻¹ •
          ∑ m ∈ range (((n + q - r) / q - 1) + 1), f (q * m + r))) atTop
      (𝓝 (∑ r ∈ range q, (q : ℝ)⁻¹ • L r)) :=
    tendsto_finsetSum (range q) fun r hr ↦ by
      have hrq : r < q := mem_range.mp hr
      exact (tendsto_add_sub_div_div_succ hq hrq).smul ((hL r hrq).comp
        (tendsto_atTop_atTop.mpr fun b ↦ ⟨q * (b + 1), fun n hn ↦ by
          have : b + 1 ≤ (n + q - r) / q := by rw [Nat.le_div_iff_mul_le hq, Nat.mul_comm]; omega
          omega⟩))
  rw [← smul_sum] at hsum; refine hsum.congr' ?_
  filter_upwards [eventually_ge_atTop q] with n hn
  rw [Finset.sum_range_succ_eq_sum_mod f hq n, smul_sum]
  refine sum_congr rfl fun r hr ↦ ?_; have hrq : r < q := mem_range.mp hr
  have hk : 1 ≤ (n + q - r) / q := by rw [Nat.le_div_iff_mul_le hq]; omega
  rw [Nat.sub_add_cancel hk, smul_smul]; congr 1
  field_simp [(by exact_mod_cast (by omega : (n + q - r) / q ≠ 0) :
    (((n + q - r) / q : ℕ) : ℝ) ≠ 0)]

/-- If the masked Cesàro average on `i % q = r` (`r < q`) converges to `L`, then the progression
`i ↦ q * i + r` has Cesàro limit `q • L`. -/
theorem tendsto_cesaro_mul_add_of_ite_mod {f : ℕ → E} {q r : ℕ} (hq : 0 < q) (hr : r < q) {L : E}
    (h : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹ •
      ∑ i ∈ range (n + 1), if i % q = r then f i else 0) atTop (𝓝 L)) :
    Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹ • ∑ i ∈ range (n + 1), f (q * i + r))
      atTop (𝓝 ((q : ℝ) • L)) := by
  have hsub : Tendsto (fun m : ℕ ↦ q * (m + 1) - 1) atTop atTop := tendsto_atTop_atTop.mpr
    fun b ↦ ⟨b, fun m hm ↦ by have : m + 1 ≤ q * (m + 1) := Nat.le_mul_of_pos_left _ hq; omega⟩
  refine ((h.comp hsub).const_smul (q : ℝ)).congr fun m ↦ ?_
  have hsum : ∑ i ∈ range (q * (m + 1)), (if i % q = r then f i else 0) =
      ∑ j ∈ range (m + 1), f (q * j + r) := by
    rw [sum_range_mul_eq_sum_sum, sum_comm, sum_congr rfl fun s hs ↦ (by
        by_cases hsr : s = r <;>
          simp [hsr, Nat.mod_eq_of_lt (mem_range.mp hs), Nat.mod_eq_of_lt hr] :
        ∑ j ∈ range (m + 1), (if (q * j + s) % q = r then f (q * j + s) else 0) =
          if s = r then ∑ j ∈ range (m + 1), f (q * j + r) else 0),
      sum_ite_eq' (range q) r]; simp [mem_range.mpr hr]
  simp only [Function.comp_apply, Nat.sub_add_cancel (Nat.mul_pos hq (Nat.succ_pos m)), hsum,
    smul_smul, Nat.cast_mul, mul_inv]
  rw [← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hq.ne'), one_mul]

end Seminormed

end TauCeti
