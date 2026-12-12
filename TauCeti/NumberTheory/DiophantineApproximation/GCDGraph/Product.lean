/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Summable
public import Mathlib.Data.Nat.Dist
import Mathlib.Analysis.PSeries

/-!
# Local factors of GCD graph quality

The correction with exponent 31/30 contributes a convergent product on any set of primes.
The full quality product converges when only finitely many recorded primes have a nonzero exponent.
-/

public section

namespace TauCeti.GCDGraph

/-- Local quality factor for vertex exponents k and l, from D. Koukoulopoulos and J. Maynard,
*On the Duffin–Schaeffer conjecture*, Definition 6.6(d). -/
noncomputable def localFactor (p k l : ℕ) : ℝ :=
  (p : ℝ) ^ Nat.dist k l /
    ((1 - (if k = l ∧ 0 < k then (p : ℝ)⁻¹ else 0)) ^ 2 *
      (1 - (p : ℝ) ^ (-(31 / 30 : ℝ))) ^ 10)

/-- Defining formula for the local quality factor. -/
theorem localFactor_def (p k l : ℕ) : localFactor p k l =
    (p : ℝ) ^ Nat.dist k l /
      ((1 - (if k = l ∧ 0 < k then (p : ℝ)⁻¹ else 0)) ^ 2 *
        (1 - (p : ℝ) ^ (-(31 / 30 : ℝ))) ^ 10) := (rfl)

/-- At two zero exponents only the uniform correction survives. -/
@[simp] theorem localFactor_zero_zero (p : ℕ) : localFactor p 0 0 =
    1 / (1 - (p : ℝ) ^ (-(31 / 30 : ℝ))) ^ 10 := by
  simp [localFactor_def, Nat.dist]

/-- Equal positive exponents contribute the extra inverse-prime correction. -/
theorem localFactor_self_of_pos (p : ℕ) {k : ℕ} (hk : 0 < k) : localFactor p k k =
    1 / ((1 - (p : ℝ)⁻¹)^2 * (1 - (p : ℝ) ^ (-(31 / 30 : ℝ))) ^ 10) := by
  simp [localFactor_def, hk, Nat.dist]

/-- Distinct exponents contribute the power of their distance. -/
theorem localFactor_of_ne (p : ℕ) {k l : ℕ} (h : k ≠ l) : localFactor p k l =
    (p : ℝ) ^ Nat.dist k l / (1 - (p : ℝ) ^ (-(31 / 30 : ℝ))) ^ 10 := by
  simp [localFactor_def, h]

/-- Each local factor is at least one at every index greater than one. -/
theorem one_le_localFactor {p : ℕ} (hp : 1 < p) (k l : ℕ) : 1 ≤ localFactor p k l := by
  have h : 1 < (p : ℝ) := by exact_mod_cast hp
  have ha : 0 < 1 - (p : ℝ)⁻¹ := sub_pos.mpr ((inv_lt_one₀ (by linarith)).mpr h)
  have hb : 0 < 1 - (p : ℝ) ^ (-(31/30 : ℝ)) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg h (by norm_num))
  have hb' : (1 - (p : ℝ) ^ (-(31/30 : ℝ))) ^ 10 ≤ 1 :=
    pow_le_one₀ hb.le (sub_le_self _ (Real.rpow_nonneg (by positivity) _))
  have ha' : (1 - (p : ℝ)⁻¹) ^ 2 ≤ 1 := pow_le_one₀ ha.le (sub_le_self _ (by positivity))
  rw [localFactor_def]
  apply (one_le_div (by split_ifs <;> positivity)).mpr
  split_ifs
  · exact (mul_le_of_le_one_left (by positivity) ha').trans (hb'.trans (one_le_pow₀ h.le))
  · simpa using hb'.trans (one_le_pow₀ h.le (n := Nat.dist k l))

/-- Every local factor at an index greater than one is strictly positive. -/
theorem localFactor_pos {p : ℕ} (hp : 1 < p) (k l : ℕ) : 0 < localFactor p k l :=
  zero_lt_one.trans_le (one_le_localFactor hp k l)

/-- With finitely supported nonzero exponents, the quality factors over any set of primes
have a convergent strictly positive product. -/
theorem multipliable_localFactor_and_tprod_pos_of_finite_support {P : Set ℕ} {f g : ℕ → ℕ}
    (hp : ∀ p ∈ P, 1 < p)
    (hfin : {p | p ∈ P ∧ (f p ≠ 0 ∨ g p ≠ 0)}.Finite) :
    Multipliable (fun p : P ↦ localFactor p (f p) (g p)) ∧
      0 < ∏' p : P, localFactor p (f p) (g p) := by
  have hpower : Summable (fun n : ℕ ↦ (n : ℝ) ^ (-(31 / 30 : ℝ))) :=
    Real.summable_nat_rpow.mpr (by norm_num)
  have hlog := Real.summable_log_one_add_of_summable ((hpower.subtype (· ∈ P)).neg)
  have hex := hfin.preimage (f := (Subtype.val : P → ℕ)) Subtype.val_injective.injOn
  have hs : Summable (fun p : P ↦ Real.log (localFactor p (f p) (g p))) := by
    apply (hlog.mul_left (-10)).congr_cofinite
    filter_upwards [hex.compl_mem_cofinite] with p h
    have hfg : f p = 0 ∧ g p = 0 := by
      have hn' : ¬ (p.val ∈ P ∧ (f p ≠ 0 ∨ g p ≠ 0)) := h
      simpa using (show ¬ (f p ≠ 0 ∨ g p ≠ 0) from fun he ↦ hn' ⟨p.property, he⟩)
    simp [localFactor, hfg.1, hfg.2, Nat.dist, Real.log_pow, sub_eq_add_neg]
  have hpos (p : P) := localFactor_pos (hp p p.property) (f p) (g p)
  exact ⟨Real.multipliable_of_summable_log hpos hs,
    (Real.rexp_tsum_eq_tprod hpos hs) ▸ Real.exp_pos _⟩

end TauCeti.GCDGraph
