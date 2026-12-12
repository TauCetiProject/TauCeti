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

open Filter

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
@[simp] theorem localFactor_self_of_pos (p : ℕ) {k : ℕ} (hk : 0 < k) : localFactor p k k =
    1 / ((1 - (p : ℝ)⁻¹)^2 * (1 - (p : ℝ) ^ (-(31 / 30 : ℝ))) ^ 10) := by
  simp [localFactor_def, hk, Nat.dist]

/-- Distinct exponents contribute the power of their distance. -/
@[simp] theorem localFactor_of_ne (p : ℕ) {k l : ℕ} (h : k ≠ l) : localFactor p k l =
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

/-- The product of local factors converges when the nonzero exponent pairs have finite support.
The finitely many indices below two do not affect multipliability. -/
theorem multipliable_localFactor_of_finite_support {P : Set ℕ} {f g : ℕ → ℕ}
    (hfin : {p | p ∈ P ∧ (f p ≠ 0 ∨ g p ≠ 0)}.Finite) :
    Multipliable (fun p : P ↦ localFactor p (f p) (g p)) := by
  have hpower : Summable (fun n : ℕ ↦ (n : ℝ) ^ (-(31 / 30 : ℝ))) :=
    Real.summable_nat_rpow.mpr (by norm_num)
  have hlog := Real.summable_log_one_add_of_summable ((hpower.subtype (· ∈ P)).neg)
  have hex := hfin.preimage (f := (Subtype.val : P → ℕ)) Subtype.val_injective.injOn
  have hs : Summable (fun p : P ↦ Real.log (localFactor p (f p) (g p))) := by
    apply (hlog.mul_left (-10)).congr_cofinite
    filter_upwards [hex.compl_mem_cofinite] with p h
    have hpair : ¬ (f p ≠ 0 ∨ g p ≠ 0) := fun he ↦ h ⟨p.property, he⟩
    have hfg : f p = 0 ∧ g p = 0 := by simpa using hpair
    rw [hfg.1, hfg.2, localFactor_zero_zero]
    simp [Real.log_pow, sub_eq_add_neg]
  refine Real.multipliable_of_summable_log' ?_ hs
  have he : ∀ᶠ n : ℕ in Filter.cofinite, 1 < n := by
    rw [Nat.cofinite_eq_atTop]
    exact Filter.eventually_gt_atTop 1
  have hi : Function.Injective (Subtype.val : P → ℕ) := Subtype.val_injective
  filter_upwards [hi.tendsto_cofinite.eventually he] with p hp
  exact localFactor_pos hp _ _

/-- At indices greater than one the totalized product is strictly positive, without any
finite-support assumption on the exponents. -/
theorem tprod_localFactor_pos {P : Set ℕ} {f g : ℕ → ℕ} (hp : ∀ p ∈ P, 1 < p) :
    0 < ∏' p : P, localFactor p (f p) (g p) := by
  apply zero_lt_one.trans_le
  -- Apply the upper-bound lemma in the order dual to bound the real product from below.
  have hprod (s : Finset P) : 1 ≤ ∏ p ∈ s, localFactor p (f p) (g p) :=
    Finset.one_le_prod₀ fun p _ ↦ one_le_localFactor (hp p p.property) _ _
  exact tprod_le_of_prod_le' (α := ℝᵒᵈ) (f := fun p : P ↦ localFactor p (f p) (g p))
    (a₂ := 1) le_rfl hprod

end TauCeti.GCDGraph
