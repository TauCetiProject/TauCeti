/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Summable
public import Mathlib.Data.Nat.Dist
public import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Analysis.PSeries

/-!
# Local factors of GCD graph quality

The correction with exponent 31/30 contributes a convergent product on any set of primes.
Only finitely many factors need adjustment for nonzero valuation metadata.
-/

public section

namespace DuffinSchaeffer.GCDGraph

/-- Local contribution to the quality at p for vertex exponents k and l. -/
@[expose] noncomputable def localFactor (p k l : ℕ) : ℝ :=
  (p : ℝ) ^ Nat.dist k l /
    ((1 - (if k = l ∧ 0 < k then (p : ℝ)⁻¹ else 0)) ^ 2 *
      (1 - (p : ℝ) ^ (-(31 / 30 : ℝ))) ^ 10)

/-- Every local factor at a prime is strictly positive. -/
theorem localFactor_pos {p : ℕ} (hp : p.Prime) (k l : ℕ) : 0 < localFactor p k l := by
  have h : 1 < (p : ℝ) := by exact_mod_cast hp.one_lt
  have h₁ : 0 < 1 - (p : ℝ)⁻¹ := sub_pos.mpr ((inv_lt_one₀ (by linarith)).mpr h)
  have h₂ : 0 < 1 - (p : ℝ) ^ (-(31 / 30 : ℝ)) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg h (by norm_num))
  unfold localFactor
  split_ifs <;> positivity

/-- With finitely supported nonzero exponents, the quality factors over any set of primes
have a convergent strictly positive product. -/
theorem quality_product_convergent_of_finite_support {P : Set ℕ} {f g : ℕ → ℕ}
    (hp : ∀ p ∈ P, Nat.Prime p)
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
      simpa [Set.mem_preimage, p.property] using h
    simp [localFactor, hfg.1, hfg.2, Nat.dist, Real.log_pow, sub_eq_add_neg]
  have hpos (p : P) := localFactor_pos (hp p p.property) (f p) (g p)
  exact ⟨Real.multipliable_of_summable_log hpos hs,
    (Real.rexp_tsum_eq_tprod hpos hs) ▸ Real.exp_pos _⟩

end DuffinSchaeffer.GCDGraph

