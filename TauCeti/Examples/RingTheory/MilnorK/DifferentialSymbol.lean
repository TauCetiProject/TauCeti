/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.FieldTheory.Finite.Basic
import TauCeti.FieldTheory.RatFunc.Kaehler
import TauCeti.RingTheory.MilnorK.DifferentialSymbol

/-!
# Checks for the differential symbol of Milnor K-theory

Over a rational function field `k(t)`, the differential symbol of `{t}` is the nonzero form
`dt / t`. Over `𝔽ₚ(t)` the kernel of the differential symbol on `K₁ᴹ` is `p K₁ᴹ`, so `{t}` is not
divisible by `p` in `K₁ᴹ(𝔽ₚ(t))`: the differential symbol detects that `t` is not a `p`-th power.
-/

namespace TauCeti.MilnorK.DifferentialSymbolChecks

/-- Over any field `k`, the differential symbol of `{t}` in `k(t)` is nonzero. -/
example (k : Type*) [Field k] :
    dlog k (ofUnit (Units.mk0 (RatFunc.X : RatFunc k) RatFunc.X_ne_zero)) ≠ 0 := by
  rw [dlog_ofUnit, ← map_smul, Ne, ← map_zero (ExteriorAlgebra.ι (RatFunc k)),
    ExteriorAlgebra.ι_inj, ← Derivation.logDeriv_apply, Derivation.logDeriv_eq_zero_iff]
  exact RatFunc.D_X_ne_zero k

/-- Over `𝔽ₚ(t)`, the symbol `{t}` is not `p` times a class in `K₁ᴹ`, as its differential symbol
does not vanish. -/
example (p : ℕ) [Fact p.Prime] :
    ¬ ∃ y ∈ degree (RatFunc (ZMod p)) 1,
      p • y = ofUnit (Units.mk0 RatFunc.X RatFunc.X_ne_zero) := by
  have hA : ∀ r : ZMod p,
      algebraMap (ZMod p) (RatFunc (ZMod p)) r ∈ (frobenius (RatFunc (ZMod p)) p).fieldRange :=
    fun r ↦ ⟨algebraMap (ZMod p) (RatFunc (ZMod p)) r, by
      rw [frobenius_def, ← map_pow, ZMod.pow_card]⟩
  rw [← dlog_eq_zero_iff_exists_nsmul_eq hA (ofUnit_mem_degree_one _), dlog_ofUnit, ← map_smul,
    ← map_zero (ExteriorAlgebra.ι (RatFunc (ZMod p))), ExteriorAlgebra.ι_inj,
    ← Derivation.logDeriv_apply, Derivation.logDeriv_eq_zero_iff]
  exact RatFunc.D_X_ne_zero (ZMod p)

end TauCeti.MilnorK.DifferentialSymbolChecks
