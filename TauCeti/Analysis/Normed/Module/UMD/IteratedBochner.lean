/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.UMD.Bochner
import TauCeti.Analysis.Normed.Module.UMD.ChangeExponent.Binary

/-!
# Exponential UMD bounds for iterated Bochner spaces

For a sequence of spaces with `X (k + 1) = L^p(μ; L^q(ν; X k))` up to linear isometry,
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

/-- The factor charged for passing from a UMD bound at exponent `q` to one at `p`.
At equal exponents there is no loss. Otherwise this is the binary extrapolation
coefficient of `TauCeti.UMD.beta_le_mul_exponent_ratio`. -/
def exponentChangeFactor (p q : ℝ) : ℝ≥0 :=
  if p = q then 1 else
    (8 * (3 * Real.exp 1 + 1) * (p / q + Real.conjExponent p / Real.conjExponent q)).toNNReal

/-- No factor is lost between consecutive Bochner layers of equal exponent. -/
@[simp] theorem exponentChangeFactor_self (p : ℝ) : exponentChangeFactor p p = 1 := by
  simp [exponentChangeFactor]

/-- At distinct exponents the factor is the sum of the exponent ratios times `8(3e + 1)`. -/
theorem exponentChangeFactor_of_ne {p q : ℝ} (h : p ≠ q) :
    exponentChangeFactor p q =
      (8 * (3 * Real.exp 1 + 1) * (p / q + Real.conjExponent p / Real.conjExponent q)).toNNReal :=
  ite_eq_right h

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {p q r s : ℝ}

/-- The UMD exponent comparison with loss one on the diagonal. -/
theorem beta_le_exponentChangeFactor_mul (hp : 1 < p) (hq : 1 < q) :
    beta 𝕜 E (.ofReal p) ≤ exponentChangeFactor p q * beta 𝕜 E (.ofReal q) := by
  rcases eq_or_ne p q with rfl | h
  · simp
  rw [exponentChangeFactor_of_ne h, ENNReal.ofNNReal_toNNReal, Real.conjExponent,
    Real.conjExponent]
  exact beta_le_mul_exponent_ratio hp hq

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
the exponents. An isometric embedding into each successive block suffices. -/
theorem beta_iterated_bochner_le (hp : 1 < p) (hq : 1 < q) (hr : 1 < r) (n : ℕ)
    (hX : ∀ k < n, Nonempty (X (k + 1) →ₗᵢ[𝕜] Lp (Lp (X k) (.ofReal q) ν) (.ofReal p) μ)) :
    beta 𝕜 (X n) (.ofReal r) ≤
      ↑((exponentChangeFactor r p * exponentChangeFactor p q * exponentChangeFactor q r) ^ n) *
        beta 𝕜 (X 0) (.ofReal r) := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨J⟩ := hX n (Nat.lt_succ_self n)
    rw [pow_succ', ENNReal.coe_mul, mul_assoc]
    exact (J.beta_le _).trans ((beta_mixed_bochner_le hp hq hr hr).trans
      (mul_le_mul' le_rfl (ih fun k hk ↦ hX k (Nat.lt_succ_of_lt hk))))

/-- At positive depth, the changes involving the test exponents need only be paid once.
The remaining factor per block is independent of both test exponents and equals one
when `p = q`. The bound allows the initial and final test exponents to differ. -/
theorem beta_iterated_bochner_succ_le (hp : 1 < p) (hq : 1 < q) (hr : 1 < r) (hs : 1 < s)
    (n : ℕ)
    (hX : ∀ k < n + 1, Nonempty (X (k + 1) →ₗᵢ[𝕜] Lp (Lp (X k) (.ofReal q) ν) (.ofReal p) μ)) :
    beta 𝕜 (X (n + 1)) (.ofReal r) ≤
      ↑(exponentChangeFactor r p * exponentChangeFactor p q * exponentChangeFactor q s) *
        (↑((exponentChangeFactor p q * exponentChangeFactor q p) ^ n) *
          beta 𝕜 (X 0) (.ofReal s)) := by
  induction n generalizing r with
  | zero =>
    obtain ⟨J⟩ := hX 0 (Nat.lt_succ_self 0)
    simpa only [pow_zero, ENNReal.coe_one, one_mul] using
      (J.beta_le _).trans (beta_mixed_bochner_le hp hq hr hs)
  | succ n ih =>
    obtain ⟨J⟩ := hX (n + 1) (Nat.lt_succ_self _)
    refine ((J.beta_le _).trans (beta_mixed_bochner_le hp hq hr hp)).trans ?_
    refine (mul_le_mul' le_rfl (ih hp fun k hk ↦ hX k (Nat.lt_succ_of_lt hk))).trans_eq ?_
    simp only [exponentChangeFactor_self, one_mul, pow_succ, ENNReal.coe_mul]
    ac_rfl

end TauCeti.UMD
