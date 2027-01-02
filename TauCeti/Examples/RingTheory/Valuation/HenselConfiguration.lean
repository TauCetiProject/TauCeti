/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.PadicNumbers
public import TauCeti.RingTheory.Valuation.HenselConfiguration
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import TauCeti.NumberTheory.Padics.ValuationSubring

/-!
# Tests for Hensel configurations

Over `ℚ_[p]`, the polynomial `f = p⁻² X² + X + p` satisfies the classical inequality
`v (f 0) < v (f' 0) ^ 2` at `0`, but it is not integral. It has no root in `ℚ_[p]`, and `f, 0` is
not in Hensel configuration. So integrality of the coefficients cannot be dropped in
`Valuation.isHenselConfiguration_of_valuation_eval_lt_sq`.
-/

public section

open Padic Polynomial WithZero

namespace TauCeti.Examples.HenselConfiguration

variable (p : ℕ) [Fact p.Prime]

/-- The polynomial `p⁻² X² + X + p` over `ℚ_[p]`. -/
noncomputable def poly : ℚ_[p][X] := C ((p : ℚ_[p]) ^ 2)⁻¹ * X ^ 2 + X + C (p : ℚ_[p])

/-- The polynomial `p⁻² X² + X + p` satisfies the classical Hensel inequality at `0`. -/
example : mulValuation ((poly p).eval 0) < mulValuation ((poly p).derivative.eval 0) ^ 2 := by
  have hp0 : (p : ℚ_[p]) ≠ 0 := mod_cast (Fact.out : p.Prime).ne_zero
  have h0 : (poly p).eval 0 = p := by simp [poly]
  have h1 : (poly p).derivative.eval 0 = 1 := by simp [poly]
  simp [h0, h1, hp0]

/-- The polynomial `p⁻² X² + X + p` has no root in `ℚ_[p]`. -/
theorem not_isRoot_poly (b : ℚ_[p]) : ¬ (poly p).IsRoot b := by
  intro hb
  have hp0 : (p : ℚ_[p]) ≠ 0 := mod_cast (Fact.out : p.Prime).ne_zero
  have hvp : mulValuation (p : ℚ_[p]) = exp (-1) := by simp [hp0]
  -- The quotient `c = b / p` is a root of the Eisenstein polynomial `Y² + p Y + p`.
  obtain ⟨c, rfl⟩ : ∃ c, b = p * c := ⟨b / p, by field_simp⟩
  have hc : c ^ 2 = -(p * (c + 1)) := by
    have := hb.eq_zero
    simp only [poly, eval_add, eval_mul, eval_C, eval_pow, eval_X] at this
    field_simp at this
    linear_combination this
  have hvc : mulValuation c ^ 2 = exp (-1) * mulValuation (c + 1) := by
    rw [← map_pow, hc, Valuation.map_neg, map_mul, hvp]
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact hp0 (by linear_combination hc)
  -- The valuation of `c` is below `1`, so `c + 1` is a unit and `v c ^ 2 = v p`.
  have hc1 : mulValuation c < 1 := by
    by_contra! h1
    have hlt : mulValuation c ^ 2 < mulValuation c := by
      calc mulValuation c ^ 2 ≤ exp (-1) * mulValuation c := by
            rw [hvc]
            gcongr
            exact (mulValuation.map_add c 1).trans (max_le le_rfl (by rwa [map_one]))
        _ < 1 * mulValuation c := by
            gcongr
            · exact zero_lt_one.trans_le h1
            · simp [← exp_zero]
        _ = mulValuation c := one_mul _
    exact hlt.not_ge (le_self_pow h1 two_ne_zero)
  rw [add_comm, mulValuation.map_one_add_of_lt hc1, mul_one] at hvc
  have : -(2 * c.valuation) = -1 := by
    simpa [hc0, ← exp_nsmul] using hvc
  lia

/-- The polynomial `p⁻² X² + X + p` is not in Hensel configuration at `0`, since a Hensel
configuration over the henselian field `ℚ_[p]` has a root. -/
example : ¬ mulValuation.IsHenselConfiguration (poly p) 0 := fun h ↦
  have ⟨b, hb, _⟩ := h.existsUnique_isRoot (Valuation.valuationSubring.integers _)
  not_isRoot_poly p b hb.1

end TauCeti.Examples.HenselConfiguration
