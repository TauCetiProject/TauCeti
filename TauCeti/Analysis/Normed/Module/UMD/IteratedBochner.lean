/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.UMD.Bochner
public import TauCeti.Analysis.Normed.Module.UMD.ChangeExponent.Binary
public import TauCeti.Analysis.Normed.Module.UMD.FiniteRepresentability

/-!
# Exponential UMD bounds for iterated Bochner spaces

For a sequence of spaces with `X (k + 1)` finitely representable in `L^p(μ; L^q(ν; X k))`,
`TauCeti.UMD.beta_iterated_bochner_le` bounds the UMD constant at exponent `r` by
`χ ^ n` times the constant of `X 0`. The finite factor `χ` depends only on the three
exponents. This includes iteration over the circle with normalized Haar measure.
The measures can be arbitrary and the spaces need not be complete.

The estimate uses the matching-exponent bound `TauCeti.UMD.beta_bochner_le` at each
layer. Changing the test exponent only between adjacent layers gives a second bound,
`TauCeti.UMD.beta_iterated_bochner_succ_le`, whose exponential rate depends only on
`p` and `q`. In particular the bound is uniform in the depth when `p = q`.

## References

* Y. Qiu, *On the UMD constants for a class of iterated L^p(L^q) spaces*,
  J. Funct. Anal. 263 (2012), 2409–2429, Proposition 3.11.
-/

public noncomputable section

open MeasureTheory
open scoped ENNReal NNReal

namespace TauCeti.UMD

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {p q r s : ℝ}

variable {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
  {μ : Measure Ω} {ν : Measure T}
  [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal q)]

/-- A mixed Bochner block at test exponent `r` is controlled by its fibre at exponent `s`,
paying only for the successive exponent changes from `s` through `q` and `p` to `r`. -/
theorem beta_mixed_bochner_le (hp : 1 < p) (hq : 1 < q) (hr : 1 < r) (hs : 1 < s) :
    beta 𝕜 (Lp (Lp E (.ofReal q) ν) (.ofReal p) μ) (.ofReal r) ≤
      ↑(exponentChangeFactor r p * exponentChangeFactor p q * exponentChangeFactor q s) *
        beta 𝕜 E (.ofReal s) := by
  rw [ENNReal.coe_mul, ENNReal.coe_mul, mul_assoc, mul_assoc]
  refine (beta_le_exponentChangeFactor_mul hr hp).trans (mul_le_mul' le_rfl ?_)
  refine (beta_bochner_le ENNReal.ofReal_ne_top).trans ?_
  refine (beta_le_exponentChangeFactor_mul hp hq).trans (mul_le_mul' le_rfl ?_)
  exact (beta_bochner_le ENNReal.ofReal_ne_top).trans (beta_le_exponentChangeFactor_mul hq hs)

variable {X : ℕ → Type*} [∀ k, NormedAddCommGroup (X k)] [∀ k, NormedSpace 𝕜 (X k)]

/-- **Qiu's exponential bound** for iterated mixed Bochner spaces. At depth `n` the
constant is at most `χ ^ n` times the initial constant, where `χ` depends only on
the exponents. Finite representability in each successive block suffices. -/
theorem beta_iterated_bochner_le (hp : 1 < p) (hq : 1 < q) (hr : 1 < r) (n : ℕ)
    (hX : ∀ k < n, FinitelyRepresentable 𝕜 (X (k + 1))
      (Lp (Lp (X k) (.ofReal q) ν) (.ofReal p) μ)) :
    beta 𝕜 (X n) (.ofReal r) ≤
      ↑((exponentChangeFactor r p * exponentChangeFactor p q * exponentChangeFactor q r) ^ n) *
        beta 𝕜 (X 0) (.ofReal r) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', ENNReal.coe_mul, mul_assoc]
    refine ((hX n (Nat.lt_succ_self n)).beta_le _).trans ?_
    exact (beta_mixed_bochner_le hp hq hr hr).trans
      (mul_le_mul' le_rfl (ih fun k hk ↦ hX k (Nat.lt_succ_of_lt hk)))

/-- At positive depth, the changes involving the test exponents need only be paid once.
The remaining factor per block is independent of both test exponents and equals one
when `p = q`. The bound allows the initial and final test exponents to differ. -/
theorem beta_iterated_bochner_succ_le (hp : 1 < p) (hq : 1 < q) (hr : 1 < r) (hs : 1 < s)
    (n : ℕ)
    (hX : ∀ k < n + 1, FinitelyRepresentable 𝕜 (X (k + 1))
      (Lp (Lp (X k) (.ofReal q) ν) (.ofReal p) μ)) :
    beta 𝕜 (X (n + 1)) (.ofReal r) ≤
      ↑(exponentChangeFactor r p * exponentChangeFactor p q * exponentChangeFactor q s) *
        (↑((exponentChangeFactor p q * exponentChangeFactor q p) ^ n) *
          beta 𝕜 (X 0) (.ofReal s)) := by
  induction n generalizing r with
  | zero =>
    simpa only [pow_zero, ENNReal.coe_one, one_mul] using
      ((hX 0 (Nat.lt_succ_self 0)).beta_le _).trans (beta_mixed_bochner_le hp hq hr hs)
  | succ n ih =>
    refine ((hX (n + 1) (Nat.lt_succ_self _)).beta_le _).trans ?_
    refine (beta_mixed_bochner_le hp hq hr hp).trans ?_
    refine (mul_le_mul' le_rfl (ih hp fun k hk ↦ hX k (Nat.lt_succ_of_lt hk))).trans_eq ?_
    simp only [exponentChangeFactor_self, one_mul, pow_succ, ENNReal.coe_mul]
    ac_rfl

end TauCeti.UMD
