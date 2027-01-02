/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.RingTheory.Binomial
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import TauCeti.Analysis.SpecialFunctions.Gamma.Reciprocal.Reflection
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Algebra.Ring.Parity
import TauCeti.Analysis.Complex.Sector.Bounds
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.Analysis.Complex.Sqrt
import TauCeti.Analysis.SpecialFunctions.Gamma.LogConvex
import TauCeti.Analysis.SpecialFunctions.Pochhammer
import TauCeti.Basic.Complex.Basic
import TauCeti.RingTheory.Binomial
import TauCeti.RingTheory.Polynomial.Pochhammer

/-!
# Measurability, reciprocal bounds, and ratio asymptotics of the Gamma function

`Real.Gamma` is smooth away from the nonpositive integers and has a pole at each of them, so it is
neither continuous nor locally bounded on all of `ℝ`. It is nevertheless Borel measurable, because
the set of its singularities is countable.

Mathlib records the analytic side of this (`Real.differentiableAt_Gamma`,
`Real.not_continuousAt_Gamma_neg_nat`) but never draws the measurability conclusion. It is needed
as soon as a formula containing `Real.Gamma s` is integrated or measured *in the variable `s`* —
for instance for the normalizing constants of the Gamma and Beta densities, which is why their
family-specific measurability modules use this result.

The reciprocal `(Real.Gamma s)⁻¹`, on the other hand, is continuous on all of `ℝ`: Mathlib's
convention `Real.Gamma (-n) = 0` makes it vanish at the poles, matching the zeros of the entire
function `1 / Γ`. It is bounded on every half-line `[a, ∞)`, which is what uniform estimates for
series with coefficients `1 / Γ(b + n)`, such as hypergeometric and Bessel series, need.
For a complex parameter the corresponding estimate is the factorial decay of `1 / Γ(s + n)` on
the half-plane `1 ≤ Re s`.

Finally, the rising factorial is recorded as a quotient of real Gamma values, and the asymptotic
equivalence `Γ(n + 1 + s) ~ n ^ s * n!` along the natural numbers, valid for every real shift `s`,
is read off from the real-variable Gamma-ratio asymptotic proved from Wendel's inequalities.
This is the form in which polynomial decay of Gamma quotients such as `Γ(n + a) / Γ(n + b)` enters
summability and moment arguments for discrete laws with Beta-function masses. Euler's reflection
formula is also recorded in the reciprocal form `Γ(s) sin (π s) = π / Γ(1 - s)` for `s ∉ -ℕ`,
valid including at positive integers where both sides vanish. Over `ℂ`, Euler's
limit formula is also written with the rising factorial `(s)ₙ = s (s + 1) ⋯ (s + n - 1)`:
`n^(s - 1) n! / (s)ₙ → Γ(s)` and `(s)ₙ / (n^(s - 1) n!) → 1 / Γ(s)` for every complex `s`, both
sides of either limit being `0` at the poles `s = -k`. For `s` off the poles, where `Γ(s) ≠ 0`,
the second limit is the asymptotic equivalence `(s)ₙ ∼ n^(s - 1) n! / Γ(s)`; the normalized limit,
valid for every `s`, gives subexponential bounds for `(s)ₙ / n!` and, off the poles, its inverse.
These bounds control the growth of hypergeometric coefficients.

## Main results

* `Complex.analyticAt_Gamma` — Gamma is analytic away from the nonpositive integers.
* `Real.analyticAt_Gamma` — the real Gamma function is real-analytic away from the nonpositive
  integers.
* `Real.Gamma_mul_div_mul_duplication` — duplication for half-shifted Gamma quotients.
* `Real.measurable_Gamma` — `Real.Gamma` is measurable.
* `Real.continuous_inv_Gamma` — `s ↦ (Real.Gamma s)⁻¹` is continuous.
* `Complex.differentiable_const_cpow_mul_inv_Gamma` — `s ↦ a ^ s Γ(s)⁻¹` is entire.
* `TauCeti.continuous_Gamma_sum_div_prod` — the finite Gamma quotient is jointly continuous on
  positive parameters.
* `Real.exists_abs_inv_Gamma_le` — `(Real.Gamma s)⁻¹` is bounded on `[a, ∞)`.
* `Real.Gamma_add_nat_div_Gamma_eq` — `Γ(x + n) / Γ x` is the rising factorial `x (x + 1) ⋯`.
* `Real.Gamma_add_natCast_eq_ascPochhammer_eval_mul` — `Γ(x + k) = (x)ₖ Γ(x)` off the poles.
* `Real.prod_range_add_mul_Gamma` — `s (s + 1) ⋯ (s + n - 1) Γ s = Γ(s + n)` for positive `s`.
* `Real.Gamma_two_sub` — `Γ(2 - s) = s (s - 1) Γ(-s)` for `s ≠ 0, 1`.
* `Real.Gamma_le_one_of_mem_Icc` — `Γ s ≤ 1` for `s ∈ [1, 2]`.
* `Real.Gamma_nat_add_half_eq_factorial`, `Complex.Gamma_natCast_add_half_eq_factorial` —
  `Γ(n + 1 / 2) = (2 n)! √π / (4 ^ n n!)`.
* `Real.Gamma_three_halves`, `Complex.Gamma_three_halves` — `Γ(3 / 2) = √π / 2`.
* `Real.doubleFactorial_add_two_mul_mul_Gamma` — `(y + 2j)‼ Γ(y/2 + 1) = y‼ 2^j Γ(y/2 + 1 + j)`.
* `Complex.Gamma_three_halves_eq_Gamma_one_half_div_two` — `Γ(3 / 2) = Γ(1 / 2) / 2` in `ℂ`.
* `Complex.Gamma_one_half_eq_sqrt`, `Complex.Gamma_natCast_add_one_add_half` — the complex
  values `Γ(1 / 2) = √π` and `Γ(k + 1 + 1 / 2) = (2 k + 1)‼ √π / 2 ^ (k + 1)`, with the real
  square root.
* `Real.isEquivalent_Gamma_natCast_add_one_add` — `Γ(n + 1 + s) ~ n ^ s * n!` as `n → ∞`.
* `Real.tendsto_Gamma_natCast_add_div_Gamma_natCast_add_atTop` — `Γ(n + a) / Γ(n + b) → 0` for
  `a < b`.
* `Nat.Gamma_natCast_succ_add_one_add_mul_I` — the Gamma recurrence on positive
  natural vertical lines.
* `Complex.Gamma_add_natCast_eq_ascPochhammer_eval_mul` — `Γ(c + k) = (c)ₖ Γ(c)` off the poles.
* `Complex.inv_Gamma_mul_Gamma_add_natCast_mul_choose` —
  `Γ(a)⁻¹ Γ(a + k) (c choose k) = (a)ₖ (-c)ₖ / k! (-1)ᵏ` off the poles.
* `Complex.ne_neg_natCast_of_le_norm` — a positive lower bound on `‖b + n‖` for all natural
  `n` excludes the poles of `Γ`.
* `Complex.ne_neg_natCast_of_re_pos`, `Complex.Gamma_ne_zero_of_im_ne_zero` — parameters with
  positive real part or nonzero imaginary part avoid `−ℕ`, so `Complex.Gamma` does not vanish off
  the real axis.
* `Complex.Gamma_natCast_div_two_ne_zero` — `Γ(n/2) ≠ 0` for `n ≠ 0`.
* `Complex.eventually_Gamma_add_ne_zero_cobounded_sector` — `Γ(z + b)` is eventually nonzero
  in a closed sector avoiding the cut.
* `Complex.inv_Gamma_eq_ascPochhammer_mul_inv_Gamma_add` and
  `Real.inv_Gamma_eq_ascPochhammer_mul_inv_Gamma_add` — the pole-free reciprocal identity
  `(Γ s)⁻¹ = s (s + 1) ⋯ (s + n - 1) (Γ(s + n))⁻¹`, valid at every `s`.
* `Real.inv_Gamma_sub_natCast` — the same identity shifted down, with a falling factorial:
  `(Γ(s - n))⁻¹ = (s - 1) ⋯ (s - n) (Γ s)⁻¹`.
* `Complex.ne_neg_natCast_of_neg_one_lt_re_of_ne_zero`,
  `Real.ne_neg_natCast_of_neg_one_lt_of_ne_zero` — a nonzero parameter strictly to the right of
  `-1` avoids `−ℕ`, with the positive case `Real.ne_neg_natCast_of_pos`.
* `Real.sub_natCast_ne_neg_natCast` — a real number strictly between `0` and `1`, shifted left by
  a natural number, avoids `−ℕ`.
* `Complex.neg_one_pow_div_factorial_mul_Gamma_sub_natCast` and
  `Real.neg_one_pow_div_factorial_mul_Gamma_sub_natCast` — the reflection formula at `c - k`:
  `(-1)^k / k! · Γ(c - k) = (π / sin πc) / (k! Γ(1 - c + k))` when `sin πc ≠ 0`.
* `Real.neg_one_pow_mul_Gamma_pos_of_mem_Ioo` — the sign of `Γ` between consecutive poles:
  `(-1)ᵏ Γ s > 0` on `(-k, -k + 1)`, with the even and odd cases `Real.Gamma_pos_of_mem_Ioo` and
  `Real.Gamma_neg_of_mem_Ioo`.
* `Real.pi_div_factorial_le_neg_one_pow_mul_Gamma_of_mem_Ioo` — `π / k! ≤ (-1)ᵏ Γ s` on
  `(-k, -k + 1)`, `k ≥ 1`, with the even case `Real.pi_div_factorial_le_Gamma_of_mem_Ioo`.
* `Real.ne_neg_natCast_of_mem_Ioo` — a real number strictly between `-(k + 1)` and `-k` avoids
  `−ℕ`.
* `Real.eventually_ne_neg_natCast`, `Complex.eventually_ne_neg_natCast` — the points near a
  number off `−ℕ` are off `−ℕ`.
* `Complex.norm_inv_Gamma_add_natCast_le` — `‖1 / Γ(s + k)‖ ≤ ‖1 / Γ(s)‖ / k!` for `1 ≤ Re s`, the
  complex counterpart of the half-line bound used for series with coefficients `1 / Γ(b + k)`.
* `Complex.norm_inv_Gamma_add_natCast_mul_factorial_le` —
  `‖1 / Γ(c + k)‖ k! ≤ ‖1 / Γ(c + N)‖ (R + N + k) ^ N` for every `c` with `1 - Re c ≤ N` and
  `‖c‖ ≤ R`: factorial decay up to a polynomial factor, without a half-plane restriction.
* `Complex.exists_norm_inv_Gamma_ofReal_add_mul_factorial_floor_le` —
  `‖1 / Γ(x + β)‖ ⌊x⌋₊! ≤ C D ^ ⌊x⌋₊` for all real `x ≥ 0`: factorial decay along real shifts.
* `Real.inv_Gamma_add_natCast_le` — `(Γ(s + k))⁻¹ ≤ (Γ s)⁻¹ / k!` for `1 ≤ s`, the real
  specialization giving factorial decay of the reciprocal Gamma function along natural-number
  shifts on `[1, ∞)`.
* `Complex.Gamma_mul_sin_pi_mul` — Euler's reflection formula in reciprocal form:
  `Γ(s) * sin (π * s) = π / Γ(1 - s)` for `s ∉ -ℕ`, including at positive integers where both
  sides vanish.
* `Complex.Gamma_one_third_mul_Gamma_two_thirds` — `Γ(1/3) Γ(2/3) = 2π/√3`, with its real form
  `Real.Gamma_one_third_mul_Gamma_two_thirds`, and
  `Complex.Gamma_one_third_mul_Gamma_two_thirds_mul_cpow_half` — `Γ(1/3) Γ(2/3) 3^{1/2} = 2π`.
* `Complex.tendsto_natCast_cpow_mul_factorial_div_ascPochhammer_eval`:
  `n^(s - 1) n! / (s)ₙ → Γ(s)` (DLMF 5.8.1 in Pochhammer form).
* `Complex.tendsto_ascPochhammer_eval_div_natCast_cpow_mul_factorial`:
  `(s)ₙ / (n^(s - 1) n!) → (Γ(s))⁻¹`.
* `Complex.exists_norm_le_mul_pow_of_tendsto_div_natCast_cpow`: if `uₙ / n^w` converges,
  then `‖uₙ‖ ≤ C σⁿ` for every `σ > 1`.
* `Complex.exists_norm_ascPochhammer_eval_le`: `‖(s)ₙ‖ ≤ C σⁿ n!` for every `σ > 1`.
* `Complex.exists_factorial_le_mul_pow_mul_norm_ascPochhammer_eval`:
  `n! ≤ C σⁿ ‖(s)ₙ‖` for every `σ > 1`, away from the nonpositive integers.
* `Complex.tendsto_inv_Gamma_add_natCast_mul_factorial_mul_cpow`:
  `n! n^(s - 1) / Γ(s + n) → 1` for every complex `s`, including the poles.
* `Complex.exists_norm_inv_Gamma_add_natCast_le`:
  `‖1 / Γ(s + n)‖ ≤ C σⁿ / n!` for every complex `s` and every `σ > 1`.
* `Complex.isEquivalent_factorial_div_ascPochhammer_eval_succ`:
  `n! / (s)ₙ₊₁ ~ Γ(s) n^(-s)` for `s ∉ {0, -1, -2, …}`.

## References

* NIST Digital Library of Mathematical Functions, 5.8.1, <https://dlmf.nist.gov/5.8.E1>.

The two Pochhammer forms of Euler's limit formula are adapted from the lean-DLMF project
(<https://github.com/bjbraams/lean-DLMF>), file `DLMF/Hypergeometric/Basic/GaussSeries.lean`.
-/

public section

open Filter Asymptotics Topology
open scoped Nat

namespace TauCeti

/-- The real Gamma function is Borel measurable on all of `ℝ`, including at its poles. -/
@[fun_prop]
theorem _root_.Real.measurable_Gamma : Measurable Real.Gamma := by
  refine measurable_of_countable_not_continuousAt (Set.Countable.mono ?_
    (Set.countable_range fun m : ℕ => -(m : ℝ)))
  intro s hs
  by_contra hrange
  exact hs (Real.differentiableAt_Gamma fun m hm => hrange ⟨m, hm.symm⟩).continuousAt

/-- The reciprocal of the real Gamma function is continuous on all of `ℝ`, including at the poles
of `Real.Gamma`, where both it and the entire function `1 / Γ` vanish. -/
@[fun_prop]
theorem _root_.Real.continuous_inv_Gamma : Continuous fun s : ℝ => (Real.Gamma s)⁻¹ := by
  have h : (fun s : ℝ => (Real.Gamma s)⁻¹) = fun s : ℝ => ((Complex.Gamma s)⁻¹).re := by
    ext s
    rw [Complex.Gamma_ofReal, ← Complex.ofReal_inv, Complex.ofReal_re]
  rw [h]
  exact Complex.continuous_re.comp
    (Complex.differentiable_one_div_Gamma.continuous.comp Complex.continuous_ofReal)

/-- For a finite family of positive parameters, the Gamma quotient
`Γ(∑ i, a i) / ∏ i, Γ(a i)` is jointly continuous. -/
@[fun_prop]
theorem continuous_Gamma_sum_div_prod {ι : Type*} [Fintype ι] :
    Continuous (fun a : ι → Set.Ioi (0 : ℝ) ↦
      Real.Gamma (∑ i, (a i : ℝ)) / ∏ i, Real.Gamma (a i)) := by
  cases isEmpty_or_nonempty ι with
  | inl h =>
    let := h
    -- With no parameters, the quotient is constant.
    simpa using (continuous_const : Continuous (fun _ : ι → Set.Ioi (0 : ℝ) ↦ Real.Gamma 0))
  | inr h =>
    let := h
    have hΓ := Real.differentiableOn_Gamma_Ioi.continuousOn
    have hc (i : ι) : Continuous (fun a : ι → Set.Ioi (0 : ℝ) ↦ (a i : ℝ)) := by
      fun_prop
    exact (hΓ.comp_continuous (by fun_prop)
      (fun a ↦ Finset.sum_pos (fun i _ ↦ (a i).property) Finset.univ_nonempty)).div
      (continuous_finsetProd _ fun i _ ↦ hΓ.comp_continuous (hc i) fun a ↦ (a i).property)
      (fun a ↦ Finset.prod_ne_zero_iff.mpr fun i _ ↦ (Real.Gamma_pos_of_pos (a i).property).ne')

/-- The reciprocal of the real Gamma function is bounded on every half-line `[a, ∞)`. -/
theorem _root_.Real.exists_abs_inv_Gamma_le (a : ℝ) :
    ∃ C, ∀ s, a ≤ s → |(Real.Gamma s)⁻¹| ≤ C := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (Real.continuous_inv_Gamma.continuousOn (s := Set.Icc a 2))
  refine ⟨max C 1, fun s hs => ?_⟩
  rcases le_total s 2 with h | h
  · exact (hC s ⟨hs, h⟩).trans (le_max_left _ _)
  · have h1 : 1 ≤ Real.Gamma s := Real.Gamma_two ▸
      Real.Gamma_strictMonoOn_Ici.monotoneOn Set.self_mem_Ici h h
    rw [abs_inv, abs_of_pos (by linarith)]
    exact (inv_le_one_of_one_le₀ h1).trans (le_max_right _ _)

open Complex in
/-- The Gamma recurrence along the vertical lines through positive natural numbers. -/
theorem _root_.Nat.Gamma_natCast_succ_add_one_add_mul_I (ℓ : ℕ) (η : ℝ) :
    Gamma (((ℓ + 1 : ℕ) : ℂ) + 1 + η * I) =
      ((ℓ : ℂ) + 1 + η * I) * Gamma ((ℓ : ℂ) + 1 + η * I) := by
  -- Align the cast successor with the argument of the Gamma recurrence.
  rw [show ((ℓ + 1 : ℕ) : ℂ) + 1 + η * I = ((ℓ : ℂ) + 1 + η * I) + 1 by push_cast; ring]
  exact Gamma_add_one _ (ne_zero_of_re_pos (re_natCast_add_one_add_mul_I_pos ℓ η))

end TauCeti

namespace Real

/-- Legendre duplication combines two half-shifted ratios of Gamma products.
The identity holds at poles as well, since only the powers of two and π cancel. -/
theorem Gamma_mul_div_mul_duplication (a b s : ℝ) :
    (Gamma (a + 1 / 2 + s / 2) * Gamma (a + 1 / 2 + b) /
        (Gamma (a + 1 / 2) * Gamma (a + 1 / 2 + b + s / 2))) *
      (Gamma (a + s / 2) * Gamma (a + b) / (Gamma a * Gamma (a + b + s / 2))) =
      Gamma (2 * a + s) * Gamma (2 * a + 2 * b) /
        (Gamma (2 * a) * Gamma (2 * a + 2 * b + s)) := by
  rw [add_right_comm a (1 / 2) (s / 2), add_right_comm a (1 / 2) b,
    add_right_comm (a + b) (1 / 2) (s / 2), mul_comm, div_mul_div_comm,
    mul_mul_mul_comm, mul_mul_mul_comm (Gamma a), Gamma_mul_Gamma_add_half,
    Gamma_mul_Gamma_add_half, Gamma_mul_Gamma_add_half, Gamma_mul_Gamma_add_half]
  have e₁ : 2 * (a + s / 2) = 2 * a + s := by ring
  have e₂ : 2 * (a + b + s / 2) = 2 * a + 2 * b + s := by ring
  rw [e₁, e₂, mul_add 2 a b, mul_mul_mul_comm, mul_mul_mul_comm (Gamma (2 * a) * _),
    mul_div_mul_right _ _ (by positivity : √π * √π ≠ 0), mul_mul_mul_comm,
    mul_mul_mul_comm (Gamma (2 * a)), ← rpow_add two_pos, ← rpow_add two_pos]
  have e : 1 - (2 * a + s) + (1 - (2 * a + 2 * b)) =
      1 - 2 * a + (1 - (2 * a + 2 * b + s)) := by ring
  rw [e, mul_div_mul_right _ _ (by positivity : (2 : ℝ) ^ (1 - 2 * a +
    (1 - (2 * a + 2 * b + s))) ≠ 0)]

/-- The ascending Pochhammer symbol is given by the ratio of real `Γ` values; this is the real
counterpart of `Complex.Gamma_add_nat_div_Gamma_eq`. -/
theorem Gamma_add_nat_div_Gamma_eq {n : ℕ} (x : ℝ) (hx : ∀ k : ℕ, x ≠ -k) :
    Gamma (x + n) / Gamma x = (ascPochhammer ℝ n).eval x := by
  induction n with
  | zero => simp [Gamma_ne_zero hx]
  | succ n ih =>
    have hxn : x + n ≠ 0 := fun h => hx n (by linarith)
    rw [ascPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_natCast, ← ih, Nat.cast_succ, ← add_assoc, Gamma_add_one hxn]
    ring

/-- `Γ(x + k) = (x)ₖ Γ(x)` for real `x` off the poles of `Γ`; the real counterpart of
`Complex.Gamma_add_natCast_eq_ascPochhammer_eval_mul`. -/
theorem Gamma_add_natCast_eq_ascPochhammer_eval_mul {x : ℝ} (hx : ∀ m : ℕ, x ≠ -m) (k : ℕ) :
    Gamma (x + k) = (ascPochhammer ℝ k).eval x * Gamma x := by
  rw [← Gamma_add_nat_div_Gamma_eq x hx, div_mul_cancel₀ _ (Gamma_ne_zero hx)]

/-- The product `s (s + 1) ⋯ (s + n - 1)` times `Γ s` is `Γ (s + n)`, for positive `s`. -/
theorem prod_range_add_mul_Gamma {s : ℝ} (hs : 0 < s) (n : ℕ) :
    (∏ j ∈ Finset.range n, (s + j)) * Gamma s = Gamma (s + n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, mul_right_comm, ih, Nat.cast_succ, ← add_assoc,
      Gamma_add_one (by positivity), mul_comm]

/-- The functional equation applied twice: `Γ(2 - s) = s (s - 1) Γ(-s)` for `s ≠ 0, 1`. -/
theorem Gamma_two_sub {s : ℝ} (h0 : s ≠ 0) (h1 : s ≠ 1) :
    Gamma (2 - s) = s * (s - 1) * Gamma (-s) := by
  rw [show 2 - s = (-s + 1) + 1 by ring, Gamma_add_one (by grind),
    Gamma_add_one (neg_ne_zero.2 h0)]
  ring

/-- The real Gamma function is at most `1` on `[1, 2]`: it is convex there, with
`Γ 1 = Γ 2 = 1`. -/
theorem Gamma_le_one_of_mem_Icc {s : ℝ} (hs : s ∈ Set.Icc (1 : ℝ) 2) : Gamma s ≤ 1 := by
  simpa [Gamma_one, Gamma_two] using
    convexOn_Gamma.le_max_of_mem_Icc (by norm_num : (1 : ℝ) ∈ Set.Ioi 0) (by norm_num) hs

/-- The half-integer value `Γ(n + 1 / 2) = (2 n)! √π / (4 ^ n n!)`, the factorial form of
`Real.Gamma_nat_add_half`, obtained from Legendre's duplication formula at `n + 1 / 2`. -/
theorem Gamma_nat_add_half_eq_factorial (n : ℕ) :
    Gamma (n + 1 / 2) = (2 * n)! * √π / (4 ^ n * n !) := by
  -- the arguments and exponent of duplication at `n + 1 / 2`, rewritten as natural-number casts
  have hshift : (n : ℝ) + 1 / 2 + 1 / 2 = n + 1 := by ring
  have hdouble : 2 * ((n : ℝ) + 1 / 2) = ((2 * n : ℕ) : ℝ) + 1 := by push_cast; ring
  have hexp : (1 : ℝ) - (((2 * n : ℕ) : ℝ) + 1) = -((2 * n : ℕ) : ℝ) := by ring
  have hfour : (4 : ℝ) ^ n = 2 ^ (2 * n) := by rw [pow_mul]; norm_num
  have h := Gamma_mul_Gamma_add_half ((n : ℝ) + 1 / 2)
  rw [hshift, hdouble, hexp, Gamma_nat_eq_factorial, Gamma_nat_eq_factorial,
    rpow_neg zero_le_two, rpow_natCast] at h
  rw [eq_div_iff (by positivity), hfour, mul_left_comm, h]
  field_simp

/-- The half-integer value `Γ(3 / 2) = √π / 2`: the case `n = 1` of
`Real.Gamma_nat_add_half_eq_factorial`. -/
theorem Gamma_three_halves : Gamma (3 / 2) = √π / 2 := by
  have h := Gamma_nat_add_half_eq_factorial 1
  have harg : ((1 : ℕ) : ℝ) + 1 / 2 = 3 / 2 := by norm_num
  have hval : ((2 * 1)! : ℝ) * √π / (4 ^ 1 * (1 : ℕ)!) = √π / 2 := by
    simp only [mul_one, Nat.factorial_two, Nat.factorial_one, Nat.cast_ofNat, Nat.cast_one,
      pow_one]
    ring
  rwa [harg, hval] at h

/-- Double factorials of equal parity as a quotient of Gamma values:
`(y + 2j)‼ Γ(y/2 + 1) = y‼ 2^j Γ(y/2 + 1 + j)`, that is, `(y + 2j)‼ / y‼ = 2^j (y/2 + 1)ⱼ`. -/
theorem doubleFactorial_add_two_mul_mul_Gamma (y j : ℕ) :
    ((y + 2 * j)‼ : ℝ) * Gamma (y / 2 + 1) = y‼ * 2 ^ j * Gamma (y / 2 + 1 + j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hpos : 0 < (y : ℝ) / 2 + 1 + j := by positivity
    rw [show y + 2 * (j + 1) = y + 2 * j + 2 by ring, Nat.doubleFactorial_add_two, Nat.cast_mul,
      mul_assoc, ih]
    push_cast
    rw [← add_assoc, Gamma_add_one hpos.ne']
    ring

/-- **Euler's limit formula in ratio form.** For every real `s`, `Γ(n + 1 + s)` is asymptotic to
`n ^ s * n!` as the natural number `n` tends to infinity: the case `x = n` of
`Γ(x + 1)/Γ(x + (1 + s)) ∼ x^{-s}` (`Real.isEquivalent_Gamma_add_one_div_Gamma_add`), inverted
and multiplied by `Γ(n + 1) = n!`. -/
theorem isEquivalent_Gamma_natCast_add_one_add (s : ℝ) :
    (fun n : ℕ => Gamma (n + 1 + s)) ~[atTop] fun n => (n : ℝ) ^ s * n ! := by
  have h := (((isEquivalent_Gamma_add_one_div_Gamma_add (1 + s)).comp_tendsto
    tendsto_natCast_atTop_atTop).inv).mul (IsEquivalent.refl (u := fun n : ℕ => (n ! : ℝ)))
  refine (h.congr_left ?_).congr_right ?_
  · refine Eventually.of_forall fun n => ?_
    have hfac : (n ! : ℝ) ≠ 0 := by positivity
    simp only [Function.comp_apply, Pi.inv_apply, Pi.mul_apply]
    rw [Gamma_nat_eq_factorial, add_assoc]
    field_simp
  · filter_upwards [eventually_ne_atTop 0] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
    simp only [Function.comp_apply, Pi.inv_apply, Pi.mul_apply]
    rw [sub_add_cancel_left, rpow_neg hn'.le, inv_inv]

/-- The Gamma quotients `Γ(n + a) / Γ(n + b)` tend to zero along the natural numbers when `a < b`,
since they decay like `n ^ (a - b)`. -/
theorem tendsto_Gamma_natCast_add_div_Gamma_natCast_add_atTop {a b : ℝ} (hab : a < b) :
    Tendsto (fun n : ℕ => Gamma (n + a) / Gamma (n + b)) atTop (𝓝 0) := by
  have hequiv := (isEquivalent_Gamma_natCast_add_one_add (a - 1)).div
    (isEquivalent_Gamma_natCast_add_one_add (b - 1))
  have hlim := (tendsto_rpow_neg_atTop (sub_pos.mpr hab)).comp tendsto_natCast_atTop_atTop
  refine ((hequiv.symm.tendsto_nhds (hlim.congr' ?_)).congr' ?_)
  · filter_upwards [eventually_ne_atTop 0] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hfac : (n ! : ℝ) ≠ 0 := by positivity
    simp only [Function.comp_apply, Pi.div_apply]
    rw [show -(b - a) = (a - 1) - (b - 1) by ring, rpow_sub hn']
    field_simp
  · refine Eventually.of_forall fun n => ?_
    simp only [Pi.div_apply]
    rw [show (n : ℝ) + 1 + (a - 1) = n + a by ring, show (n : ℝ) + 1 + (b - 1) = n + b by ring]

end Real

namespace Complex

open scoped Real in
/-- The complex half-integer value `Γ(n + 1 / 2) = (2 n)! √π / (4 ^ n n!)`, the complex form of
`Real.Gamma_nat_add_half_eq_factorial`. -/
theorem Gamma_natCast_add_half_eq_factorial (n : ℕ) :
    Gamma (n + 1 / 2) = (2 * n)! * √π / (4 ^ n * n !) := by
  have h := congrArg ((↑) : ℝ → ℂ) (Real.Gamma_nat_add_half_eq_factorial n)
  rw [← Gamma_ofReal] at h
  push_cast at h
  exact h

open scoped Real in
/-- `Γ(1 / 2) = √π` with the real square root, the complex form of `Real.Gamma_one_half_eq`
(Mathlib's `Complex.Gamma_one_half_eq` states it with the power `π ^ (1 / 2)`). -/
theorem Gamma_one_half_eq_sqrt : Gamma (1 / 2) = √π := by
  have h := congrArg ((↑) : ℝ → ℂ) Real.Gamma_one_half_eq
  rw [← Gamma_ofReal] at h
  push_cast at h
  exact h

/-- `Γ(3/2) = Γ(1/2)/2`, the functional equation `Γ(s + 1) = s Γ(s)` at `s = 1/2`. -/
theorem Gamma_three_halves_eq_Gamma_one_half_div_two : Gamma (3 / 2) = Gamma (1 / 2) / 2 := by
  rw [show (3 / 2 : ℂ) = 1 / 2 + 1 by norm_num, Gamma_add_one _ (by norm_num)]
  ring

open scoped Real in
/-- `Γ(3 / 2) = √π / 2` with the real square root, the complex form of
`Real.Gamma_three_halves`. -/
theorem Gamma_three_halves : Gamma (3 / 2) = √π / 2 := by
  have h := congrArg ((↑) : ℝ → ℂ) Real.Gamma_three_halves
  rw [← Gamma_ofReal] at h
  push_cast at h
  exact h

open scoped Real in
/-- The negative half-integer value `Γ(−1 / 2) = −2 √π`, with the real square root. -/
theorem Gamma_neg_one_half : Gamma (-1 / 2) = -2 * √π := by
  have h := Gamma_add_one (-1 / 2 : ℂ) (by norm_num)
  rw [show (-1 / 2 : ℂ) + 1 = 1 / 2 by norm_num, Gamma_one_half_eq_sqrt] at h
  linear_combination 2 * h

open scoped Nat Real in
/-- The complex half-integer value `Γ(k + 1 + 1 / 2) = (2 k + 1)‼ √π / 2 ^ (k + 1)`, the complex
form of `Real.Gamma_nat_add_one_add_half`. -/
theorem Gamma_natCast_add_one_add_half (k : ℕ) :
    Gamma (k + 1 + 1 / 2) = (2 * k + 1 : ℕ)‼ * √π / 2 ^ (k + 1) := by
  have h := congrArg ((↑) : ℝ → ℂ) (Real.Gamma_nat_add_one_add_half k)
  rw [← Gamma_ofReal] at h
  push_cast at h
  exact h

/-- `Γ(c + k) = (c)ₖ Γ(c)` for `c` off the poles of `Γ`. -/
theorem Gamma_add_natCast_eq_ascPochhammer_eval_mul {c : ℂ} (hc : ∀ m : ℕ, c ≠ -m) (k : ℕ) :
    Gamma (c + k) = (ascPochhammer ℂ k).eval c * Gamma c := by
  rw [← Gamma_add_nat_div_Gamma_eq c hc, div_mul_cancel₀ _ (Gamma_ne_zero hc)]

/-- For `a` off the poles of `Γ` and every `c`, the product of the Gamma ratio `Γ(a + k) / Γ(a)`
and the generalized binomial coefficient `(c choose k)` is `(a)ₖ (-c)ₖ / k! (-1)ᵏ`. -/
theorem inv_Gamma_mul_Gamma_add_natCast_mul_choose {a : ℂ} (ha : ∀ m : ℕ, a ≠ -m) (c : ℂ)
    (k : ℕ) :
    (Gamma a)⁻¹ * (Gamma (a + k) * Ring.choose c k) =
      (ascPochhammer ℂ k).eval a * (ascPochhammer ℂ k).eval (-c) / k ! * (-1) ^ k := by
  have hk : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.2 k.factorial_ne_zero
  have h1 := TauCeti.neg_one_pow_mul_neg_one_pow (α := ℂ) k
  rw [Gamma_add_natCast_eq_ascPochhammer_eval_mul ha,
    ← TauCeti.Ring.factorial_mul_choose_mul_neg_one_pow c k]
  field_simp [Gamma_ne_zero ha]
  linear_combination -((ascPochhammer ℂ k).eval a * Ring.choose c k) * h1

/-- A positive uniform lower bound on `‖b + n‖` excludes the nonpositive integers. -/
theorem ne_neg_natCast_of_le_norm {b : ℂ} {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ n : ℕ, δ ≤ ‖b + n‖) (m : ℕ) : b ≠ -m := by
  exact norm_sub_pos_iff.mp (by simpa only [sub_neg_eq_add] using hδ.trans_le (h m))

/-- A complex number with positive real part is not a nonpositive integer. -/
theorem ne_neg_natCast_of_re_pos {b : ℂ} (hb : 0 < b.re) (n : ℕ) :
    b ≠ -(n : ℂ) := by
  intro h
  have heq := congrArg re h
  simp only [neg_re, natCast_re] at heq
  linarith [n.cast_nonneg (α := ℝ)]

/-- The function `s ↦ a ^ s Γ(s)⁻¹` is entire, since `1 / Γ` is. For `a = 0` it vanishes
identically: `0 ^ s = 0` for `s ≠ 0`, and `Γ(0)⁻¹ = 0`. -/
theorem differentiable_const_cpow_mul_inv_Gamma (a : ℂ) :
    Differentiable ℂ fun s : ℂ ↦ a ^ s * (Gamma s)⁻¹ := by
  rcases eq_or_ne a 0 with rfl | ha
  · have h0 : (fun s : ℂ ↦ (0 : ℂ) ^ s * (Gamma s)⁻¹) = 0 := by
      funext s
      rcases eq_or_ne s 0 with rfl | hs
      · simp [Gamma_zero]
      · simp [zero_cpow hs]
    rw [h0]
    exact differentiable_const 0
  · exact (differentiable_id.const_cpow (Or.inl ha)).mul differentiable_one_div_Gamma

/-- The points near a complex number off `−ℕ` are off `−ℕ`: the poles of `Γ` are isolated. -/
theorem eventually_ne_neg_natCast {s : ℂ} (hs : ∀ m : ℕ, s ≠ -(m : ℂ)) :
    ∀ᶠ w in 𝓝 s, ∀ m : ℕ, w ≠ -(m : ℂ) := by
  -- The poles are the zeros of the entire function `1 / Γ`.
  have hne : (Gamma s)⁻¹ ≠ 0 := inv_ne_zero (Gamma_ne_zero hs)
  filter_upwards [differentiable_one_div_Gamma.continuous.continuousAt.eventually_ne hne]
    with w hw m hm
  exact hw (by simp [hm, Gamma_neg_nat_eq_zero])

/-- `Complex.Gamma` does not vanish off the real axis. -/
theorem Gamma_ne_zero_of_im_ne_zero {z : ℂ} (hz : z.im ≠ 0) : Gamma z ≠ 0 :=
  Gamma_ne_zero fun n hn ↦ hz (by simp [hn])

/-- The Gamma factor at a real order shifted by one is nonzero for `ν > -1`. -/
theorem Gamma_ofReal_add_one_ne_zero {ν : ℝ} (hν : -1 < ν) : Gamma ((ν : ℂ) + 1) ≠ 0 :=
  Gamma_ne_zero_of_re_pos (by simpa using neg_lt_iff_pos_add.1 hν)

open Bornology in
/-- For any fixed shift `b`, `Γ(z + b)` is eventually nonzero
as `z` tends to infinity in a closed sector avoiding the negative real axis. -/
theorem eventually_Gamma_add_ne_zero_cobounded_sector (b : ℂ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ z in cobounded ℂ ⊓ 𝓟 {z : ℂ | |arg z| ≤ Real.pi - δ},
      Gamma (z + b) ≠ 0 := by
  filter_upwards [eventually_add_mem_slitPlane_cobounded_sector b hδ] with z hz
  exact Gamma_ne_zero (TauCeti.ne_neg_natCast_of_mem_slitPlane hz)

/-- `Γ(n/2) ≠ 0` for every positive integer `n`: the real part `n/2` is positive. -/
theorem Gamma_natCast_div_two_ne_zero {n : ℕ} (hn : n ≠ 0) : Gamma ((n : ℂ) / 2) ≠ 0 :=
  Gamma_ne_zero_of_re_pos (by
    rw [div_ofNat_re, natCast_re]
    exact div_pos (by exact_mod_cast Nat.pos_of_ne_zero hn) two_pos)

/-- The reciprocal Gamma function satisfies `(Γ s)⁻¹ = s (s + 1) ⋯ (s + n - 1) (Γ(s + n))⁻¹`
for every complex `s`, including at the nonpositive integer poles where `(Γ s)⁻¹ = 0`. -/
theorem inv_Gamma_eq_ascPochhammer_mul_inv_Gamma_add (s : ℂ) (n : ℕ) :
    (Gamma s)⁻¹ = (ascPochhammer ℂ n).eval s * (Gamma (s + n))⁻¹ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ih, one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (s + n), ascPochhammer_succ_eval,
      Nat.cast_succ, ← add_assoc]
    ring

/-- `Γ(c) = Γ(c + n) / (c)ₙ` for every `c`: at a pole `c = -k` of `Γ` the left side is `0`, and so
is `Γ(c + n)` for `n ≤ k` and `(c)ₙ` for `n > k`. -/
theorem Gamma_eq_Gamma_add_div_ascPochhammer (n : ℕ) (c : ℂ) :
    Gamma c = Gamma (c + n) / (ascPochhammer ℂ n).eval c := by
  apply inv_injective
  rw [inv_Gamma_eq_ascPochhammer_mul_inv_Gamma_add c n, inv_div, div_eq_mul_inv]

/-- The downward Gamma recurrence `Γ(c) = (c - n)ₙ Γ(c - n)` holds whenever `(c - n)ₙ ≠ 0`,
including at the poles of `Γ(c)`. -/
theorem Gamma_eq_ascPochhammer_mul_Gamma_sub {c : ℂ} {n : ℕ}
    (hc : (ascPochhammer ℂ n).eval (c - n) ≠ 0) :
    Gamma c = (ascPochhammer ℂ n).eval (c - n) * Gamma (c - n) := by
  rw [Gamma_eq_Gamma_add_div_ascPochhammer n (c - n), sub_add_cancel, mul_div_cancel₀ _ hc]

/-- The ratio `(−s)ₖ / Γ(s + 1) = (−1)ᵏ / Γ(s − k + 1)` holds even at poles of Gamma. -/
theorem ascPochhammer_eval_neg_div_Gamma (s : ℂ) (k : ℕ) :
    (ascPochhammer ℂ k).eval (-s) / Gamma (s + 1) = (-1) ^ k / Gamma (s - k + 1) := by
  have h := inv_Gamma_eq_ascPochhammer_mul_inv_Gamma_add (s - k + 1) k
  have hp := TauCeti.ascPochhammer_eval_neg_sub_add_one (-s) k
  rw [neg_neg] at hp
  have hs : s - k + 1 + k = s + 1 := by ring
  rw [hp, hs] at h
  rw [div_eq_mul_inv, div_eq_mul_inv, h]
  rcases neg_one_pow_eq_or (R := ℂ) k with hk | hk <;> rw [hk] <;> ring

/-- A nonzero complex number with `Re z > -1` is not a nonpositive integer. -/
theorem ne_neg_natCast_of_neg_one_lt_re_of_ne_zero {z : ℂ} (hz₀ : -1 < z.re) (hz : z ≠ 0)
    (n : ℕ) : z ≠ -(n : ℂ) := by
  rcases n with _ | k
  · simpa using hz
  · intro hn
    have hre := congrArg re hn
    simp only [neg_re, Nat.cast_add, Nat.cast_one, add_re, natCast_re, one_re] at hre
    linarith [k.cast_nonneg (α := ℝ)]

/-- On the half-plane `1 ≤ Re s`, the reciprocal Gamma function decays factorially along
`s + k`: `‖1 / Γ(s + k)‖ ≤ ‖1 / Γ(s)‖ / k!`. Together with the boundedness of `1 / Γ` on compact
sets, this gives locally uniform bounds for series with coefficients `1 / Γ(b + k)` as functions
of a complex parameter `b`. -/
theorem norm_inv_Gamma_add_natCast_le {s : ℂ} (hs : 1 ≤ s.re) (k : ℕ) :
    ‖(Gamma (s + k))⁻¹‖ ≤ ‖(Gamma s)⁻¹‖ / k ! := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk : ((k + 1 : ℕ) : ℝ) ≤ ‖s + k‖ := by
      refine le_trans ?_ (Complex.re_le_norm _)
      rw [add_re, natCast_re, Nat.cast_succ]
      linarith
    -- `1 / Γ(s + k) = (s + k) / Γ(s + k + 1)`
    have hrec : ‖(Gamma (s + k))⁻¹‖ = ‖s + k‖ * ‖(Gamma (s + (k + 1 : ℕ)))⁻¹‖ := by
      rw [one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (s + k), norm_mul, Nat.cast_succ,
        add_assoc]
    rw [Nat.factorial_succ, Nat.cast_mul, le_div_iff₀ (by positivity)]
    calc ‖(Gamma (s + (k + 1 : ℕ)))⁻¹‖ * ((k + 1 : ℕ) * k !)
        ≤ ‖(Gamma (s + (k + 1 : ℕ)))⁻¹‖ * (‖s + k‖ * k !) := by gcongr
      _ = ‖(Gamma (s + k))⁻¹‖ * k ! := by rw [hrec]; ring
      _ ≤ ‖(Gamma s)⁻¹‖ := (le_div_iff₀ (by positivity)).1 ih

/-- On the half-plane `1 ≤ Re s`, a bound `‖1 / Γ(s)‖ ≤ C` gives the factorially decaying bound
`‖1 / Γ(s + k)‖ ≤ C / k!`. -/
theorem norm_inv_Gamma_add_natCast_le_of_le {s : ℂ} (hs : 1 ≤ s.re) {C : ℝ}
    (hC : ‖(Gamma s)⁻¹‖ ≤ C) (k : ℕ) : ‖(Gamma (s + k))⁻¹‖ ≤ C / k ! :=
  (norm_inv_Gamma_add_natCast_le hs k).trans (div_le_div_of_nonneg_right hC (Nat.cast_nonneg _))

/-- Once a natural shift `M` exceeds `‖s‖ + 1`, a bound for `1 / Γ(s + M)` gives a
factorially decaying bound for `1 / Γ(s + M + k)`. This supplies uniform tail bounds when `s`
ranges over a bounded set. -/
theorem norm_inv_Gamma_add_natCast_le_of_norm_le {s : ℂ} {M : ℕ}
    (hs : ‖s‖ + 1 ≤ (M : ℝ)) {C : ℝ} (hC : ‖(Gamma (s + M))⁻¹‖ ≤ C) (k : ℕ) :
    ‖(Gamma (s + M + k))⁻¹‖ ≤ C / k ! := by
  have hre : 1 ≤ (s + M).re := by
    have := neg_le_of_abs_le (abs_re_le_norm s)
    simp only [add_re, natCast_re]
    linarith
  exact norm_inv_Gamma_add_natCast_le_of_le hre hC k

/-- For every complex `c`, the reciprocal Gamma function decays along `c + k` like `1 / k!` up to a
polynomial factor: if `1 - Re c ≤ N` and `‖c‖ ≤ R`, then
`‖1 / Γ(c + k)‖ k! ≤ ‖1 / Γ(c + N)‖ (R + N + k) ^ N`. This extends
`Complex.norm_inv_Gamma_add_natCast_le` from the half-plane `1 ≤ Re s` to all `c`, by writing
`1 / Γ(c + k) = (c + k)_N / Γ(c + N + k)`. -/
theorem norm_inv_Gamma_add_natCast_mul_factorial_le {c : ℂ} {N : ℕ} {R : ℝ}
    (hN : 1 - c.re ≤ N) (hR : ‖c‖ ≤ R) (k : ℕ) :
    ‖(Gamma (c + k))⁻¹‖ * k ! ≤ ‖(Gamma (c + N))⁻¹‖ * (R + N + k) ^ N := by
  rw [inv_Gamma_eq_ascPochhammer_mul_inv_Gamma_add (c + k) N, norm_mul]
  have hR₀ : 0 ≤ R := (norm_nonneg c).trans hR
  have h₁ : ‖(ascPochhammer ℂ N).eval (c + k)‖ ≤ (R + N + k) ^ N := by
    have hck : ‖c + k‖ ≤ R + k :=
      (norm_add_le _ _).trans (by rw [Complex.norm_natCast]; linarith)
    refine (TauCeti.norm_ascPochhammer_eval_le_of_norm_le N hck).trans ?_
    rw [TauCeti.ascPochhammer_eval_eq_prod_range]
    calc ∏ i ∈ Finset.range N, (R + k + i) ≤ ∏ _i ∈ Finset.range N, (R + N + k) := by
          refine Finset.prod_le_prod₀ (fun i _ => by positivity) fun i hi => ?_
          have : (i : ℝ) ≤ N := by exact_mod_cast (Finset.mem_range.1 hi).le
          linarith
      _ = (R + N + k) ^ N := by simp
  have h₂ : ‖(Gamma (c + k + N))⁻¹‖ * k ! ≤ ‖(Gamma (c + N))⁻¹‖ := by
    have := norm_inv_Gamma_add_natCast_le (s := c + N) (by simp; linarith) k
    rw [show c + k + N = c + N + k by ring]
    rwa [le_div_iff₀ (by positivity)] at this
  calc ‖(ascPochhammer ℂ N).eval (c + k)‖ * ‖(Gamma (c + k + N))⁻¹‖ * k !
      = ‖(ascPochhammer ℂ N).eval (c + k)‖ * (‖(Gamma (c + k + N))⁻¹‖ * k !) := by ring
    _ ≤ (R + N + k) ^ N * ‖(Gamma (c + N))⁻¹‖ := by gcongr
    _ = ‖(Gamma (c + N))⁻¹‖ * (R + N + k) ^ N := by ring

/-- The reciprocal Gamma function decays factorially along real shifts: for every complex `β`
there are `C, D ≥ 0` with `‖1 / Γ(x + β)‖ ⌊x⌋₊! ≤ C D ^ ⌊x⌋₊` for all real `x ≥ 0`. -/
theorem exists_norm_inv_Gamma_ofReal_add_mul_factorial_floor_le (β : ℂ) :
    ∃ C D : ℝ, 0 ≤ C ∧ 0 ≤ D ∧ ∀ x : ℝ, 0 ≤ x →
      ‖(Complex.Gamma (x + β))⁻¹‖ * ⌊x⌋₊ ! ≤ C * D ^ ⌊x⌋₊ := by
  set N : ℕ := ⌈1 - β.re⌉₊
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (f := fun t : ℝ ↦ (Complex.Gamma (β + t + N))⁻¹)
    (differentiable_one_div_Gamma.continuous.comp (by fun_prop)).continuousOn
  have hB₀ : 0 ≤ B := (norm_nonneg _).trans (hB 0 (by simp))
  set A : ℝ := ‖β‖ + 1 + N
  refine ⟨B * (A + 1) ^ N, 2 ^ N, by positivity, by positivity, fun x hx ↦ ?_⟩
  set n : ℕ := ⌊x⌋₊
  have hn₀ : (n : ℝ) ≤ x := Nat.floor_le hx
  have hn₁ : x < n + 1 := Nat.lt_floor_add_one _
  -- the decomposition `x + β = (β + t) + n` with `t = x - n ∈ [0, 1]`
  have hdec : (x : ℂ) + β = β + ((x - n : ℝ) : ℂ) + n := by push_cast; ring
  have hkey := norm_inv_Gamma_add_natCast_mul_factorial_le (c := β + ((x - n : ℝ) : ℂ))
    (N := N) (R := ‖β‖ + 1) (by
      rw [add_re, ofReal_re]
      linarith [Nat.le_ceil (1 - β.re)]) (by
      refine (norm_add_le _ _).trans ?_
      rw [norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
      linarith) n
  rw [← hdec] at hkey
  -- `(A + n) ^ N ≤ (A + 1) ^ N (2 ^ N) ^ n` because `A + n ≤ (A + 1) 2 ^ n`
  have hpoly : (A + n) ^ N ≤ (A + 1) ^ N * (2 ^ N) ^ n := by
    rw [← pow_mul, mul_comm N n, pow_mul, ← mul_pow]
    have h2 : (n : ℝ) + 1 ≤ 2 ^ n := by exact_mod_cast Nat.lt_two_pow_self
    have hA : 0 ≤ A := by positivity
    gcongr
    nlinarith
  calc ‖(Complex.Gamma (x + β))⁻¹‖ * n !
      ≤ B * ((A + 1) ^ N * (2 ^ N) ^ n) :=
        hkey.trans (mul_le_mul (hB (x - n) ⟨by linarith, by linarith⟩) hpoly (by positivity) hB₀)
    _ = B * (A + 1) ^ N * (2 ^ N) ^ n := by ring

open scoped Real in
/-- The reflection formula at `c - k`: when `sin (π * c) ≠ 0`,
`(-1)^k / k! · Γ(c - k) = (π / sin (π * c)) / (k! * Γ(1 - c + k))`. -/
theorem neg_one_pow_div_factorial_mul_Gamma_sub_natCast {c : ℂ}
    (hc : sin (π * c) ≠ 0) (k : ℕ) :
    (-1 : ℂ) ^ k / (k ! : ℂ) * Gamma (c - k) =
      π / sin (π * c) / (k ! * Gamma (1 - c + k)) := by
  have hrefl := Gamma_mul_Gamma_one_sub (c - k)
  have hsin : sin (π * (c - k)) = (-1 : ℂ) ^ k * sin (π * c) := by
    rw [mul_sub, mul_comm (π : ℂ) (k : ℂ)]
    exact sin_antiperiodic.sub_nat_mul_eq k
  rw [hsin, ← sub_add] at hrefl
  have hsgn : ((-1 : ℂ) ^ k) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hfac : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hG : Gamma (1 - c + k) ≠ 0 := fun h ↦ by
    rw [h, mul_zero] at hrefl
    exact div_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero) (mul_ne_zero hsgn hc) hrefl.symm
  rw [eq_div_iff (mul_ne_zero hsgn hc)] at hrefl
  rw [div_div, eq_div_iff (mul_ne_zero hc (mul_ne_zero hfac hG)),
    div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_iff hfac]
  linear_combination (k ! : ℂ) * hrefl

end Complex

namespace Real

/-- The reciprocal of the real Gamma function satisfies
`(Γ s)⁻¹ = s (s + 1) ⋯ (s + n - 1) (Γ(s + n))⁻¹` for every real `s`, including at the nonpositive
integer poles where `(Γ s)⁻¹ = 0`. -/
theorem inv_Gamma_eq_ascPochhammer_mul_inv_Gamma_add (s : ℝ) (n : ℕ) :
    (Gamma s)⁻¹ = (ascPochhammer ℝ n).eval s * (Gamma (s + n))⁻¹ := by
  have h := Complex.inv_Gamma_eq_ascPochhammer_mul_inv_Gamma_add (s : ℂ) n
  have hcast : (s : ℂ) + n = ((s + n : ℝ) : ℂ) := by push_cast; ring
  rw [hcast, Complex.Gamma_ofReal, Complex.Gamma_ofReal, ← Complex.ascPochhammer_eval_ofReal,
    ← Complex.ofReal_inv, ← Complex.ofReal_inv, ← Complex.ofReal_mul] at h
  exact Complex.ofReal_injective h

/-- Shifting the argument of the reciprocal Gamma function down by `n` multiplies it by a falling
factorial: `(Γ(s - n))⁻¹ = (s - 1)(s - 2) ⋯ (s - n) (Γ s)⁻¹` for every real `s`, including at
the nonpositive integer poles where the reciprocals vanish. -/
theorem inv_Gamma_sub_natCast (s : ℝ) (n : ℕ) :
    (Gamma (s - n))⁻¹ = (descPochhammer ℝ n).eval (s - 1) * (Gamma s)⁻¹ := by
  have hs : s - 1 - n + 1 = s - n := by ring
  rw [inv_Gamma_eq_ascPochhammer_mul_inv_Gamma_add, sub_add_cancel,
    descPochhammer_eval_eq_ascPochhammer, hs]

/-- A positive real number is not a nonpositive integer. -/
theorem ne_neg_natCast_of_pos {x : ℝ} (hx : 0 < x) (m : ℕ) : x ≠ -(m : ℝ) := by
  linarith [Nat.cast_nonneg (α := ℝ) m]

/-- A nonzero real number strictly greater than `-1` is not a nonpositive integer. -/
theorem ne_neg_natCast_of_neg_one_lt_of_ne_zero {σ : ℝ} (hσ₀ : -1 < σ) (hσ : σ ≠ 0) (n : ℕ) :
    σ ≠ -(n : ℝ) := fun hn ↦
  Complex.ne_neg_natCast_of_neg_one_lt_re_of_ne_zero (z := σ) (by simpa using hσ₀)
    (Complex.ofReal_ne_zero.mpr hσ) n (by exact_mod_cast hn)

/-- A real number strictly between `0` and `1`, shifted left by a natural number, is not a
nonpositive integer: `a - N ≠ -n`. -/
theorem sub_natCast_ne_neg_natCast {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (N n : ℕ) :
    a - N ≠ -n := by
  intro h
  rcases le_or_gt N n with hNn | hNn
  · have : (N : ℝ) ≤ n := by exact_mod_cast hNn
    linarith
  · have : (n : ℝ) + 1 ≤ N := by exact_mod_cast hNn
    linarith

open scoped Real in
/-- The reflection formula at `c - k`: when `sin πc ≠ 0`,
`(-1)^k / k! · Γ(c - k) = (π / sin πc) / (k! Γ(1 - c + k))`. -/
theorem neg_one_pow_div_factorial_mul_Gamma_sub_natCast {c : ℝ}
    (hc : sin (π * c) ≠ 0) (k : ℕ) :
    (-1) ^ k / (k ! : ℝ) * Gamma (c - k) =
      π / sin (π * c) / (k ! * Gamma (1 - c + k)) := by
  apply Complex.ofReal_injective
  push_cast
  rw [← Complex.Gamma_ofReal, ← Complex.Gamma_ofReal]
  push_cast
  exact Complex.neg_one_pow_div_factorial_mul_Gamma_sub_natCast (c := (c : ℂ))
    (by exact_mod_cast hc) k

/-- The reflection formula between consecutive poles:
`(-1)ᵏ Γ s = π / sin(π(s + k)) / Γ(1 - s)` for `s ∈ (-k, -k + 1)`, where `0 < π(s + k) < π`. -/
private theorem neg_one_pow_mul_Gamma_eq_of_mem_Ioo {k : ℕ} {s : ℝ}
    (hs : s ∈ Set.Ioo (-(k : ℝ)) (-k + 1)) :
    0 < sin (π * (s + k)) ∧ (-1) ^ k * Gamma s = π / sin (π * (s + k)) / Gamma (1 - s) := by
  have hsin : 0 < sin (π * (s + k)) :=
    sin_pos_of_pos_of_lt_pi (by nlinarith [hs.1, pi_pos]) (by nlinarith [hs.2, pi_pos])
  refine ⟨hsin, ?_⟩
  have h := neg_one_pow_div_factorial_mul_Gamma_sub_natCast hsin.ne' k
  rw [add_sub_cancel_right, show 1 - (s + k) + k = 1 - s by ring, mul_comm (k ! : ℝ), ← div_div,
    div_mul_eq_mul_div, div_left_inj₀ (by positivity)] at h
  exact h

/-- The sign of `Γ` between consecutive poles: `(-1)ᵏ Γ s > 0` for `s ∈ (-k, -k + 1)`. For
`k = 0` this is the interval `(0, 1)`. -/
theorem neg_one_pow_mul_Gamma_pos_of_mem_Ioo {k : ℕ} {s : ℝ}
    (hs : s ∈ Set.Ioo (-(k : ℝ)) (-k + 1)) : 0 < (-1) ^ k * Gamma s := by
  obtain ⟨hsin, h⟩ := neg_one_pow_mul_Gamma_eq_of_mem_Ioo hs
  have h1 : 0 < Gamma (1 - s) := Gamma_pos_of_pos (by linarith [hs.2])
  rw [h]
  positivity

/-- `Γ` is positive between the poles `-2n` and `-2n + 1`. -/
theorem Gamma_pos_of_mem_Ioo {n : ℕ} {s : ℝ} (hs : s ∈ Set.Ioo (-2 * (n : ℝ)) (-2 * n + 1)) :
    0 < Gamma s := by
  simpa [pow_mul] using neg_one_pow_mul_Gamma_pos_of_mem_Ioo (k := 2 * n)
    (by push_cast; constructor <;> linarith [hs.1, hs.2])

/-- `Γ` is negative between the poles `-2n - 1` and `-2n`. -/
theorem Gamma_neg_of_mem_Ioo {n : ℕ} {s : ℝ} (hs : s ∈ Set.Ioo (-2 * (n : ℝ) - 1) (-2 * n)) :
    Gamma s < 0 := by
  simpa [pow_succ, pow_mul] using neg_one_pow_mul_Gamma_pos_of_mem_Ioo (k := 2 * n + 1)
    (by push_cast; constructor <;> linarith [hs.1, hs.2])

/-- `(-1)ᵏ Γ s ≥ π / k!` between the poles `-k` and `-k + 1`, for `k ≥ 1`: in the reflection
formula `(-1)ᵏ Γ s = π / sin(π(s + k)) / Γ(1 - s)` the factor `Γ(1 - s)` is at most
`Γ(k + 1) = k!` and `sin(π(s + k))` is at most `1`. -/
theorem pi_div_factorial_le_neg_one_pow_mul_Gamma_of_mem_Ioo {k : ℕ} (hk : 1 ≤ k) {s : ℝ}
    (hs : s ∈ Set.Ioo (-(k : ℝ)) (-k + 1)) : π / (k ! : ℝ) ≤ (-1) ^ k * Gamma s := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  obtain ⟨hsin, h⟩ := neg_one_pow_mul_Gamma_eq_of_mem_Ioo hs
  have hG1 : 0 < Gamma (1 - s) := Gamma_pos_of_pos (by linarith [hs.2])
  -- `Γ` is convex on `[1, k + 1]`, with `Γ 1 = 1 ≤ k! = Γ (k + 1)`
  have hle : Gamma (1 - s) ≤ (k ! : ℝ) := by
    have h := convexOn_Gamma.le_max_of_mem_Icc (Set.mem_Ioi.2 one_pos)
      (Set.mem_Ioi.2 (by positivity : (0 : ℝ) < k + 1)) (z := 1 - s)
      ⟨by linarith [hs.2], by linarith [hs.1]⟩
    rwa [Gamma_one, Gamma_nat_eq_factorial, max_eq_right (Nat.one_le_cast.2 k.factorial_pos)] at h
  rw [h, div_div]
  exact div_le_div_of_nonneg_left pi_pos.le (by positivity)
    ((mul_le_of_le_one_left hG1.le (sin_le_one _)).trans hle)

/-- `Γ s ≥ π / (2n)!` between the poles `-2n` and `-2n + 1`, for `n ≥ 1`. -/
theorem pi_div_factorial_le_Gamma_of_mem_Ioo {n : ℕ} (hn : 1 ≤ n) {s : ℝ}
    (hs : s ∈ Set.Ioo (-2 * (n : ℝ)) (-2 * n + 1)) : π / ((2 * n) ! : ℝ) ≤ Gamma s := by
  simpa [pow_mul] using pi_div_factorial_le_neg_one_pow_mul_Gamma_of_mem_Ioo (k := 2 * n)
    (by omega) (by push_cast; constructor <;> linarith [hs.1, hs.2])

/-- A real number strictly between `-(k + 1)` and `-k` is not a nonpositive integer. -/
theorem ne_neg_natCast_of_mem_Ioo {k : ℕ} {a : ℝ} (ha : a ∈ Set.Ioo (-(k + 1 : ℝ)) (-k))
    (n : ℕ) : a ≠ -n := by
  rintro rfl
  have h₁ : (n : ℝ) < k + 1 := by linarith [ha.1]
  have h₂ : (k : ℝ) < n := by linarith [ha.2]
  norm_cast at h₁ h₂
  omega

/-- The points near a real number off `−ℕ` are off `−ℕ`: the poles of `Γ` are isolated. -/
theorem eventually_ne_neg_natCast {x : ℝ} (hx : ∀ m : ℕ, x ≠ -(m : ℝ)) :
    ∀ᶠ y in 𝓝 x, ∀ m : ℕ, y ≠ -(m : ℝ) := by
  have hcl : IsClosed (Set.range fun m : ℕ => -(m : ℝ)) := by
    have := (Homeomorph.neg ℝ).isClosedMap _ Nat.isClosedEmbedding_coe_real.isClosed_range
    rwa [← Set.range_comp] at this
  filter_upwards [hcl.isOpen_compl.mem_nhds fun ⟨m, hm⟩ => hx m hm.symm] with y hy m hm
  exact hy ⟨m, hm.symm⟩

/-- On `[1, ∞)`, the reciprocal Gamma function decays factorially along natural-number shifts:
`(Γ(s + k))⁻¹ ≤ (Γ s)⁻¹ / k!`, the real specialization of
`Complex.norm_inv_Gamma_add_natCast_le`. -/
theorem inv_Gamma_add_natCast_le {s : ℝ} (hs : 1 ≤ s) (k : ℕ) :
    (Gamma (s + k))⁻¹ ≤ (Gamma s)⁻¹ / k ! := by
  have hnorm (t : ℝ) (ht : 0 < t) : ‖(Complex.Gamma t)⁻¹‖ = (Gamma t)⁻¹ := by
    rw [Complex.Gamma_ofReal, norm_inv, Complex.norm_of_nonneg (Gamma_pos_of_pos ht).le]
  have h := Complex.norm_inv_Gamma_add_natCast_le (s := s) (by simpa using hs) k
  have hcast : (s : ℂ) + k = ((s + k : ℝ) : ℂ) := by push_cast; ring
  rwa [hcast, hnorm (s + k) (by positivity), hnorm s (by positivity)] at h

end Real

namespace Complex

open scoped Real in
/-- Euler's reflection formula in reciprocal form: for `s ∉ -ℕ`,
`Γ(s) * sin (π * s) = π / Γ(1 - s)`. This identity also holds at positive integers `s = n + 1`,
where both sides vanish (`sin (π * (n + 1)) = 0` and `Γ(-n) = 0`). -/
theorem Gamma_mul_sin_pi_mul {s : ℂ} (hs : ∀ n : ℕ, s ≠ -n) :
    Gamma s * sin (π * s) = π / Gamma (1 - s) := by
  have h := inv_Gamma_mul_inv_Gamma_one_sub s
  rw [eq_div_iff (ofReal_ne_zero.2 Real.pi_ne_zero)] at h
  rw [← h]
  field_simp [Gamma_ne_zero hs]

open scoped Real in
/-- The reflection formula for the reciprocal Gamma function in the shifted form
`(1 - s) (Γ(s))⁻¹ (Γ(2 - s))⁻¹ = sin (π s) / π`, for every `s`. -/
theorem one_sub_mul_inv_Gamma_mul_inv_Gamma_two_sub (s : ℂ) :
    (1 - s) * (Gamma s)⁻¹ * (Gamma (2 - s))⁻¹ = sin (π * s) / π := by
  -- the Gamma argument normalization `2 - s = (1 - s) + 1`
  have h₂ : (2 : ℂ) - s = 1 - s + 1 := by ring
  -- the recurrence `1 / Γ(1 - s) = (1 - s) / Γ(2 - s)`, then the reflection formula
  rw [← inv_Gamma_mul_inv_Gamma_one_sub, one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (1 - s),
    ← h₂]
  ring

open scoped Real in
/-- Shifted Gamma reflection with the sine factor cleared at all nonpole arguments. -/
theorem Gamma_mul_Gamma_mul_sin_pi_mul_div_pi {s : ℂ} (hs : ∀ k : ℕ, s + 1 ≠ -k)
    (hs' : ∀ k : ℕ, -s + 1 ≠ -k) :
    Gamma (s + 1) * Gamma (-s + 1) * (sin (π * s) / π) = s := by
  have h := one_sub_mul_inv_Gamma_mul_inv_Gamma_two_sub (-s + 1)
  rw [show (2 : ℂ) - (-s + 1) = s + 1 by ring, mul_add, mul_one, sin_add_pi, mul_neg, sin_neg,
    neg_neg] at h
  have := Gamma_ne_zero hs
  have := Gamma_ne_zero hs'
  rw [← h]
  field_simp
  ring

/-- `Γ(1/3) Γ(2/3) = 2π/√3`, by the reflection formula. -/
theorem Gamma_one_third_mul_Gamma_two_thirds :
    Gamma (1 / 3) * Gamma (2 / 3) = 2 * Real.pi / (Real.sqrt 3 : ℂ) := by
  have h := Gamma_mul_Gamma_one_sub (1 / 3)
  -- The reflection formula is stated at `1 - s`; put `1 - 1/3` in the form `2/3` of the goal.
  have h23 : (1 : ℂ) - 1 / 3 = 2 / 3 := by norm_num
  rw [h23] at h
  have hs : sin (Real.pi * (1 / 3)) = (Real.sqrt 3 : ℂ) / 2 := by
    -- Write the argument as the cast of the real number `π/3`, to use `Real.sin_pi_div_three`.
    have hpi : (Real.pi : ℂ) * (1 / 3) = ((Real.pi / 3 : ℝ) : ℂ) := by push_cast; ring
    rw [hpi, ← ofReal_sin, Real.sin_pi_div_three]
    push_cast
    ring
  have h3 : (Real.sqrt 3 : ℂ) ≠ 0 := by simp
  rw [h, hs]
  field_simp

/-- `Γ(1/3) Γ(2/3) 3^{1/2} = 2π`, the form of `Γ(1/3) Γ(2/3) = 2π/√3` with the power of `3`
cleared. -/
theorem Gamma_one_third_mul_Gamma_two_thirds_mul_cpow_half :
    Gamma (1 / 3) * Gamma (2 / 3) * (3 : ℂ) ^ (1 / 2 : ℂ) = 2 * Real.pi := by
  have h3 : (Real.sqrt 3 : ℂ) ≠ 0 := by simp
  rw [Gamma_one_third_mul_Gamma_two_thirds, ofNat_cpow_one_half]
  field_simp

/-- `Γ(1/3) Γ(2/3) = 2π/√3` for the real Gamma function, by the reflection formula. -/
theorem _root_.Real.Gamma_one_third_mul_Gamma_two_thirds :
    Real.Gamma (1 / 3) * Real.Gamma (2 / 3) = 2 * Real.pi / Real.sqrt 3 := by
  have h := Complex.Gamma_one_third_mul_Gamma_two_thirds
  rw [show (1 / 3 : ℂ) = ((1 / 3 : ℝ) : ℂ) by push_cast; ring,
    show (2 / 3 : ℂ) = ((2 / 3 : ℝ) : ℂ) by push_cast; ring, Gamma_ofReal, Gamma_ofReal] at h
  exact_mod_cast h

open Polynomial

/-- **Euler's limit formula in Pochhammer form.** For every complex `s`,
`n^(s - 1) n! / (s)ₙ → Γ(s)` as `n → ∞`. -/
theorem tendsto_natCast_cpow_mul_factorial_div_ascPochhammer_eval (s : ℂ) :
    Tendsto (fun n : ℕ => (n : ℂ) ^ (s - 1) * n ! / (ascPochhammer ℂ n).eval s) atTop
      (𝓝 (Gamma s)) := by
  have hlin : Tendsto (fun n : ℕ => s / n + 1) atTop (𝓝 1) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat s).add_const 1
  have h := (GammaSeq_tendsto_Gamma s).mul hlin
  rw [mul_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_ne_atTop 0,
    tendsto_natCast_atTop_cobounded.eventually_ne_cobounded (-s)] with n hn hs
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hsn : s + n ≠ 0 := fun h => hs (by linear_combination h)
  -- Only the last factor `s + n` of the product cancels against the correction `(s + n) / n`.
  rw [GammaSeq, Finset.prod_range_succ, ← TauCeti.ascPochhammer_eval_eq_prod_range, ← div_div,
    div_add_one hn', div_mul_div_cancel₀ hsn, cpow_sub _ _ hn', cpow_one]
  ring

/-- **Euler's limit formula for `1 / Γ` in Pochhammer form.** For every complex `s`,
`(s)ₙ / (n^(s - 1) n!) → (Γ(s))⁻¹` as `n → ∞`; at the poles `s = -k` both sides are eventually
`0`. -/
theorem tendsto_ascPochhammer_eval_div_natCast_cpow_mul_factorial (s : ℂ) :
    Tendsto (fun n : ℕ => (ascPochhammer ℂ n).eval s / ((n : ℂ) ^ (s - 1) * n !)) atTop
      (𝓝 (Gamma s)⁻¹) := by
  by_cases hs : ∀ m : ℕ, s ≠ -m
  · simpa only [inv_div] using
      (tendsto_natCast_cpow_mul_factorial_div_ascPochhammer_eval s).inv₀ (Gamma_ne_zero hs)
  · push Not at hs
    obtain ⟨k, rfl⟩ := hs
    rw [Gamma_neg_nat_eq_zero, inv_zero]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop k] with n hn
    rw [ascPochhammer_eval_neg_natCast_of_lt hn, zero_div]

/-- If `uₙ / n^w` converges, then `‖uₙ‖ ≤ C σⁿ` for every `σ > 1`. -/
theorem exists_norm_le_mul_pow_of_tendsto_div_natCast_cpow {u : ℕ → ℂ} {w L : ℂ}
    (h : Tendsto (fun n : ℕ => u n / (n : ℂ) ^ w) atTop (𝓝 L)) {σ : ℝ} (hσ : 1 < σ) :
    ∃ C, ∀ n, ‖u n‖ ≤ C * σ ^ n := by
  have h₁ : u =O[atTop] fun n : ℕ => (n : ℂ) ^ w := by
    refine ((h.isBigO_one ℂ).mul (isBigO_refl (fun n : ℕ => (n : ℂ) ^ w) atTop)).congr' ?_
      (Eventually.of_forall fun n => one_mul _)
    filter_upwards [eventually_ne_atTop 0] with n hn
    rw [div_mul_cancel₀ _ (cpow_ne_zero_iff.2 (Or.inl (Nat.cast_ne_zero.2 hn)))]
  have h₂ : (fun n : ℕ => (n : ℂ) ^ w) =O[atTop] fun n : ℕ => σ ^ n := by
    have h₃ := ((isLittleO_rpow_exp_pos_mul_atTop w.re (Real.log_pos hσ)).comp_tendsto
      tendsto_natCast_atTop_atTop).isBigO
    refine isBigO_norm_left.1 (h₃.congr' ?_ (Eventually.of_forall fun n => ?_))
    · filter_upwards [eventually_gt_atTop 0] with n hn
      simp [norm_natCast_cpow_of_pos hn]
    · simp only [Function.comp_apply]
      rw [← Real.rpow_def_of_pos (by linarith), Real.rpow_natCast]
  obtain ⟨C, hC⟩ := (isBigO_cofinite_iff (f'' := u) (g'' := fun n : ℕ => σ ^ n) fun n hn =>
    absurd hn (pow_ne_zero n (by linarith))).1 (by rw [Nat.cofinite_eq_atTop]; exact h₁.trans h₂)
  exact ⟨C, fun n => by simpa [abs_of_pos (zero_lt_one.trans hσ)] using hC n⟩

/-- For every `σ > 1`, `‖(s)ₙ‖ ≤ C σⁿ n!`. -/
theorem exists_norm_ascPochhammer_eval_le (s : ℂ) {σ : ℝ} (hσ : 1 < σ) :
    ∃ C, 0 ≤ C ∧ ∀ n : ℕ, ‖(ascPochhammer ℂ n).eval s‖ ≤ C * σ ^ n * n ! := by
  obtain ⟨C, hC⟩ := exists_norm_le_mul_pow_of_tendsto_div_natCast_cpow
    (u := fun n => (ascPochhammer ℂ n).eval s / n !) (w := s - 1)
    ((tendsto_ascPochhammer_eval_div_natCast_cpow_mul_factorial s).congr fun n => by
      rw [div_div, mul_comm (n ! : ℂ)]) hσ
  have hC' : ∀ n : ℕ, ‖(ascPochhammer ℂ n).eval s‖ ≤ C * σ ^ n * n ! := fun n => by
    have := hC n
    rwa [norm_div, norm_natCast, div_le_iff₀ (by positivity)] at this
  exact ⟨C, zero_le_one.trans (by simpa using hC' 0), hC'⟩

/-- For every `σ > 1`, `n! ≤ C σⁿ ‖(s)ₙ‖`, if `s` is not a nonpositive integer. -/
theorem exists_factorial_le_mul_pow_mul_norm_ascPochhammer_eval {s : ℂ}
    (hs : ∀ m : ℕ, s ≠ -m) {σ : ℝ} (hσ : 1 < σ) :
    ∃ C, 0 ≤ C ∧ ∀ n : ℕ, (n ! : ℝ) ≤ C * σ ^ n * ‖(ascPochhammer ℂ n).eval s‖ := by
  obtain ⟨C, hC⟩ := exists_norm_le_mul_pow_of_tendsto_div_natCast_cpow
    (u := fun n => (n ! : ℂ) / (ascPochhammer ℂ n).eval s) (w := 1 - s)
    ((tendsto_natCast_cpow_mul_factorial_div_ascPochhammer_eval s).congr fun n => by
      rw [show (1 : ℂ) - s = -(s - 1) by ring, cpow_neg, div_inv_eq_mul]; ring) hσ
  have hC' : ∀ n : ℕ, (n ! : ℝ) ≤ C * σ ^ n * ‖(ascPochhammer ℂ n).eval s‖ := fun n => by
    have hne := TauCeti.ascPochhammer_eval_ne_zero hs n
    have := hC n
    rwa [norm_div, norm_natCast, div_le_iff₀ (norm_pos_iff.2 hne)] at this
  exact ⟨C, zero_le_one.trans (by simpa using hC' 0), hC'⟩

/-- **Euler's limit formula for `1 / Γ(y + n)`.** For every complex `y`,
`n! n^(y − 1) / Γ(y + n) → 1` as `n → ∞`. -/
theorem tendsto_inv_Gamma_add_natCast_mul_factorial_mul_cpow (y : ℂ) :
    Tendsto (fun n : ℕ => (Gamma (y + n))⁻¹ * (n ! * (n : ℂ) ^ (y - 1))) atTop (𝓝 1) := by
  -- off the poles, `Γ(y + n) = (y)ₙ Γ(y)` and Euler's limit formula in Pochhammer form
  have hpos : ∀ s : ℂ, (∀ m : ℕ, s ≠ -m) →
      Tendsto (fun n : ℕ => (Gamma (s + n))⁻¹ * (n ! * (n : ℂ) ^ (s - 1))) atTop (𝓝 1) := by
    intro s hs
    have h := (tendsto_natCast_cpow_mul_factorial_div_ascPochhammer_eval s).div_const (Gamma s)
    rw [div_self (Gamma_ne_zero hs)] at h
    refine h.congr fun n => ?_
    rw [Gamma_add_natCast_eq_ascPochhammer_eval_mul hs, mul_inv]
    ring
  -- crossing a pole: `1 / Γ(s + n) = (s + n) / Γ(s + 1 + n)` and `n^(s − 1) = n^s / n`
  have hstep : ∀ s : ℂ, Tendsto (fun n : ℕ => (Gamma (s + 1 + n))⁻¹ *
      (n ! * (n : ℂ) ^ (s + 1 - 1))) atTop (𝓝 1) →
      Tendsto (fun n : ℕ => (Gamma (s + n))⁻¹ * (n ! * (n : ℂ) ^ (s - 1))) atTop (𝓝 1) := by
    intro s h
    have hlin : Tendsto (fun n : ℕ => s / n + 1) atTop (𝓝 1) := by
      simpa using (tendsto_const_div_atTop_nhds_zero_nat s).add_const 1
    have h' := h.mul hlin
    rw [one_mul] at h'
    refine h'.congr' ?_
    filter_upwards [eventually_ne_atTop 0] with n hn
    have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn
    rw [one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (s + n),
      show s + n + 1 = s + 1 + n by ring, add_sub_cancel_right, cpow_sub _ _ hn', cpow_one]
    field_simp
  -- descend from a parameter with positive real part
  have hind : ∀ (j : ℕ) (s : ℂ), (∀ m : ℕ, s + j ≠ -m) →
      Tendsto (fun n : ℕ => (Gamma (s + n))⁻¹ * (n ! * (n : ℂ) ^ (s - 1))) atTop (𝓝 1) := by
    intro j
    induction j with
    | zero => intro s hs; exact hpos s (by simpa using hs)
    | succ j ih =>
      intro s hs
      exact hstep s (ih (s + 1) fun m => by rw [add_assoc, add_comm 1]; exact_mod_cast hs m)
  refine hind (⌈|y.re|⌉₊ + 1) y (ne_neg_natCast_of_re_pos ?_)
  simp only [add_re, natCast_re, Nat.cast_add, Nat.cast_one, one_re]
  linarith [Nat.le_ceil |y.re|, neg_abs_le y.re]

/-- For every complex `s` and every `σ > 1`, `‖1 / Γ(s + n)‖ ≤ C σⁿ / n!`, including when `s` is
a pole of `Γ`. -/
theorem exists_norm_inv_Gamma_add_natCast_le (s : ℂ) {σ : ℝ} (hσ : 1 < σ) :
    ∃ C, 0 ≤ C ∧ ∀ n : ℕ, ‖(Gamma (s + n))⁻¹‖ ≤ C * σ ^ n / n ! := by
  obtain ⟨C, hC⟩ := exists_norm_le_mul_pow_of_tendsto_div_natCast_cpow
    (u := fun n => (Gamma (s + n))⁻¹ * n !) (w := 1 - s)
    ((tendsto_inv_Gamma_add_natCast_mul_factorial_mul_cpow s).congr fun n => by
      rw [← neg_sub s 1, cpow_neg, div_inv_eq_mul, mul_assoc]) hσ
  have hC' (n : ℕ) : ‖(Gamma (s + n))⁻¹‖ ≤ C * σ ^ n / n ! := by
    rw [le_div_iff₀ (by positivity)]
    simpa only [norm_mul, norm_natCast] using hC n
  exact ⟨C, (norm_nonneg (Gamma s)⁻¹).trans (by simpa using hC' 0), hC'⟩

/-- **Euler's limit formula as an asymptotic equivalence.** For `s ∉ {0, -1, -2, …}`,
`n! / (s)_{n+1} ~ Γ(s) n^{-s}` as `n → ∞`. -/
theorem isEquivalent_factorial_div_ascPochhammer_eval_succ {s : ℂ} (hs : ∀ m : ℕ, s ≠ -m) :
    (fun n : ℕ => (n ! : ℂ) / (ascPochhammer ℂ (n + 1)).eval s) ~[atTop]
      fun n => Gamma s * ((n : ℂ) ^ s)⁻¹ := by
  refine (((isEquivalent_const_iff_tendsto (Gamma_ne_zero hs)).2 (GammaSeq_tendsto_Gamma s)).mul
    (IsEquivalent.refl (u := fun n : ℕ => ((n : ℂ) ^ s)⁻¹))).congr_left ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  have hn' : (n : ℂ) ^ s ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl (Nat.cast_ne_zero.mpr hn))
  simp only [Pi.mul_apply, GammaSeq, ← TauCeti.ascPochhammer_eval_eq_prod_range]
  field_simp

end Complex

namespace Complex

open scoped Nat in
/-- `Γ(2ℓ + 2) = (2ℓ + 1)!` for every natural number `ℓ`. -/
theorem Gamma_two_mul_natCast_add_two (ℓ : ℕ) :
    Gamma (2 * (ℓ : ℂ) + 2) = ((2 * ℓ + 1)! : ℂ) := by
  rw [show 2 * (ℓ : ℂ) + 2 = ((2 * ℓ + 1 : ℕ) : ℂ) + 1 by push_cast; ring, Gamma_nat_eq_factorial]

/-- Gamma is analytic away from the nonpositive integers. -/
@[fun_prop]
theorem analyticAt_Gamma {s : ℂ} (hs : ∀ n : ℕ, s ≠ -(n : ℂ)) : AnalyticAt ℂ Gamma s := by
  have h := (differentiable_one_div_Gamma.analyticAt s).inv (inv_ne_zero (Gamma_ne_zero hs))
  simpa only [Pi.inv_def, inv_inv] using h

end Complex

namespace Real

/-- The real Gamma function is real-analytic away from the nonpositive integers: it is the real
part of the complex Gamma function on the real line (`Complex.analyticAt_Gamma`). -/
theorem analyticAt_Gamma {s : ℝ} (hs : ∀ n : ℕ, s ≠ -(n : ℝ)) : AnalyticAt ℝ Gamma s := by
  have hC : AnalyticAt ℂ Complex.Gamma (s : ℂ) := Complex.analyticAt_Gamma fun n h ↦
    hs n (by exact_mod_cast h)
  have h : AnalyticAt ℝ (fun t : ℝ ↦ (Complex.Gamma t).re) s :=
    (Complex.reCLM.analyticAt _).comp (hC.restrictScalars.comp (Complex.ofRealCLM.analyticAt s))
  exact h.congr (Filter.Eventually.of_forall fun t ↦ by simp [Complex.Gamma_ofReal])

end Real
