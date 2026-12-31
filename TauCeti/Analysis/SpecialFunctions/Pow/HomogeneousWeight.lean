/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.GroupWithZero.Action.Pi
public import Mathlib.Basic.ENNReal.Real
import TauCeti.Algebra.BigOperators.Finset.Pairs

/-!
# Products of homogeneous pair weights

Dilating a configuration of `n` particles multiplies the product of pair weights of degree `b`
by the scale to the power `n.choose 2 * b`. This algebraic identity is independent of the
one-particle potential or a reference measure.
-/

public section

open scoped ENNReal BigOperators

namespace TauCeti

/-- If a weight scales with degree `b` under dilation by `q ≥ 0` at every pair difference of a
configuration of `n` particles, then its product over all increasing pairs scales with degree
`n.choose 2 * b` under the same dilation. Extended values of the weight are allowed. -/
theorem prod_pairWeight_smul {E : Type*} [AddGroup E] [DistribSMul ℝ E]
    {W : E → ℝ≥0∞} {b q : ℝ} (hq : 0 ≤ q)
    {n : ℕ} (x : Fin n → E)
    (hW : ∀ p : {p : Fin n × Fin n // p.1 < p.2}, W (q • (x p.val.1 - x p.val.2)) =
      ENNReal.ofReal (q ^ b) * W (x p.val.1 - x p.val.2)) :
    (∏ p : {p : Fin n × Fin n // p.1 < p.2}, W ((q • x) p.val.1 - (q • x) p.val.2)) =
      ENNReal.ofReal (q ^ (n.choose 2 * b)) *
        ∏ p : {p : Fin n × Fin n // p.1 < p.2}, W (x p.val.1 - x p.val.2) := by
  simp only [Pi.smul_apply, ← smul_sub, hW]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, card_finStrictUpper,
    ← ENNReal.ofReal_pow (Real.rpow_nonneg hq _), ← Real.rpow_mul_natCast hq]
  congr 3
  ring

end TauCeti
