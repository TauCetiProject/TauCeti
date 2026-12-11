/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Claude
-/
module

public import TauCeti.Probability.LittlewoodOfford.AntiConcentration
public import TauCeti.Probability.LittlewoodOfford.Inverse
public import TauCeti.Probability.RandomMatrix.LeastSingularValue.IIDRows
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Analysis.Matrix.EntrywiseOpNorm
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.HasLaw

/-!
# A polynomial lower bound for the least singular value of `M + X`

Let `X` be an `N × N` random matrix with independent rows, each with independent entries of a
law `ν` on `ℂ` with `κ`-controlled second moment and support in the disc `|x| ≤ N ^ C₂`, and
let `M` be a deterministic matrix with `‖M‖ ≤ N ^ C₁`. Tao and Vu's least singular value
theorem says that the least singular value of `M + X` is polynomially small only with
polynomially small probability: for every `A` there is `B`, depending only on `κ`, `A`, `C₁` and
`C₂`, with `P(s_min(M + X) < N ^ (-B)) ≤ N ^ (-A)` for all large `N`.

This is the polynomial bound that the circular law needs to control the logarithm of the least
singular value of `Xₙ / √n - z I`, here for entries of polynomially bounded size. The
truncation level `N ^ C₂` and the norm bound `N ^ C₁` may grow polynomially, which is what the
truncation of an entry law of finite second moment produces
(`TauCeti.Probability.HasControlledSecondMoment.cond_closedBall`).

## Main results

* `TauCeti.Probability.exists_forall_measure_minimalStretch_toEuclideanLin_add_lt_le`: for
  `κ`, `A`, `C₁` and `C₂` there is `B` such that for all large `N`, every matrix `X` with
  independent rows of independent entries of a law `ν` with `κ`-controlled second moment and
  `|x| ≤ N ^ C₂` almost surely, and every `M` with `‖M‖ ≤ N ^ C₁`, the least singular value of
  `M + X` is below `N ^ (-B)` with probability at most `N ^ (-A)`.

## Implementation notes

The proof combines the conditional bound
`ProbabilityTheory.iIndepFun.measure_minimalStretch_toEuclideanLin_add_lt_le`, which splits the
unit sphere into poor and rich vectors and sums over level sets of the small ball probability,
with nets of the level sets from the inverse Littlewood–Offord theorem
`TauCeti.Probability.eventually_exists_finset_isCover_setOf_le_smallBallProb` (exponent
`ε = 1 / 8`) and the crude bound
`TauCeti.Probability.HasControlledSecondMoment.smallBallProb_le_ofReal_one_sub`, which caps
every small ball probability at a small radius by `1 - η`, `η = (2²² κ¹²)⁻¹`.

The parameters are as follows, with `A' = max A 0`.

* Poor vectors have small ball probability at most `q₀ = N ^ (-(A' + 2))`; they contribute
  `N q₀ = N ^ (-(A' + 1))`.
* The levels are `p k = max (2 ^ (-k)) (q₀ / 2)` for `k ≤ N`, so consecutive levels differ by at
  most the factor `2` and every level is at least `N ^ (-(A' + 3))`.
* The ratio is `c = N ^ (1 / 8)` and there are `J = ⌈8 (A' + 2)⌉₊` radii, so `c ^ J q₀ ≥ 1`.
* The radii are `r j = 2 √N t R ^ j` with `t = N ^ (-B)` and `R = 1 + L √N + N ^ (C₂ + 1)`, where
  `L = N ^ C₁ + N ^ (C₂ + 1)` bounds `‖M + X‖` almost surely; with `m = 0` exceptional rows the
  slack radii are `s j = t + L √N r j`. Since `R ≤ 4 N ^ D` with
  `D = max (C₁ + 1 / 2) (C₂ + 3 / 2) ⊔ 0`, the choice `B = D J + 3 / 2` makes
  `r J ≤ 2 · 4 ^ J / N`, below the radius `1 / (8 κ²)` of the crude bound.

On the level `k` at radius `r j` a net has at most `N ^ (-3 N / 8) / p (k + 1) ^ N + exp (η N / 2)`
points and each point fails with probability at most `min (c p k, 1 - η) ^ N`, so the level
contributes at most `(2 N ^ (-1 / 4)) ^ N + exp (-η N / 2)`. There are `J N` levels, and the
norm event has probability zero.

## References

* T. Tao and V. Vu, *Random matrices: the circular law*, Commun. Contemp. Math. 10 (2008),
  261–307, Theorem 2.1 and its proof in §11, https://arxiv.org/abs/0708.2895.
-/

public section

open Filter MeasureTheory Matrix Metric ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology Matrix.Norms.L2Operator

universe u v

namespace TauCeti.Probability

/-- The eventual inequalities between the parameters of the least singular value bound. -/
private theorem eventually_parameters (s : ℝ) {η B κ : ℝ} (hη : 0 < η) (hκ : 0 < κ) (J : ℕ) :
    ∀ᶠ N : ℕ in atTop, 2 ≤ (N : ℝ) ∧ (N : ℝ) ^ s * (1 / 2 : ℝ) ^ N ≤ 1 / (4 * J + 4) ∧
      (N : ℝ) ^ s * rexp (-(η / 2) * N) ≤ 1 / (4 * J + 4) ∧ 2 * 4 ^ J / N ≤ 1 / (8 * κ ^ 2) ∧
      rexp (-(N : ℝ) ^ ((1 / 8 : ℝ) / 2)) ≤ (N : ℝ) ^ (-B) ∧ (N : ℝ) ^ (-(1 / 4 : ℝ)) ≤ 1 / 4 := by
  have hJ : (0 : ℝ) < 1 / (4 * J + 4) := by positivity
  have hcast := tendsto_natCast_atTop_atTop (R := ℝ)
  -- `N ^ s 2 ^ (-N) = N ^ s exp (-(log 2) N) → 0`.
  have hhalf : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ s * (1 / 2 : ℝ) ^ N) atTop (𝓝 0) := by
    refine ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero s (log 2)
      (log_pos one_lt_two)).comp hcast).congr fun N ↦ ?_
    rw [Function.comp_apply, neg_mul, exp_neg, mul_comm (log 2), exp_natCast_mul,
      exp_log two_pos, one_div, inv_pow]
  have hexp := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero s (η / 2) (by positivity)).comp hcast
  have hinv := (tendsto_const_div_atTop_nhds_zero_nat (2 * 4 ^ J : ℝ)).eventually
    (eventually_le_nhds (show (0 : ℝ) < 1 / (8 * κ ^ 2) by positivity))
  have hquart := ((tendsto_rpow_neg_atTop (y := 1 / 4) (by norm_num)).comp hcast).eventually
    (eventually_le_nhds (show (0 : ℝ) < 1 / 4 by norm_num))
  -- `B log N ≤ N ^ (1 / 16)` eventually, since `log =o[atTop] (· ^ (1 / 16))`.
  have hlog := hcast.eventually (((isLittleO_log_rpow_atTop (r := (1 / 8 : ℝ) / 2)
    (by norm_num)).bound (c := 1 / (|B| + 1)) (by positivity)).and (eventually_ge_atTop 1))
  filter_upwards [hcast.eventually (eventually_ge_atTop 2),
    hhalf.eventually (eventually_le_nhds hJ),
    hexp.eventually (eventually_le_nhds hJ), hinv, hlog, hquart] with N h2 hhalf hexpN hinvN
    ⟨hlogN, h1⟩ hquartN
  refine ⟨h2, hhalf, ?_, hinvN, ?_, hquartN⟩
  · simpa only [Function.comp_apply] using hexpN
  · have hN : (0 : ℝ) < N := by linarith
    rw [rpow_def_of_pos hN (-B), exp_le_exp]
    rw [Real.norm_of_nonneg (log_nonneg h1), Real.norm_of_nonneg (by positivity)] at hlogN
    have hB : B * log N ≤ |B| * log N := mul_le_mul_of_nonneg_right (le_abs_self B) (log_nonneg h1)
    have : |B| * log N ≤ (N : ℝ) ^ ((1 / 8 : ℝ) / 2) := by
      calc |B| * log N ≤ |B| * (1 / (|B| + 1) * (N : ℝ) ^ ((1 / 8 : ℝ) / 2)) := by gcongr
        _ ≤ (N : ℝ) ^ ((1 / 8 : ℝ) / 2) := by
          rw [← mul_assoc, ← div_eq_mul_one_div]
          exact mul_le_of_le_one_left (by positivity)
            ((div_le_one (by positivity)).2 (by linarith))
    linarith [mul_comm (log N) (-B)]

/-- The level `max (2 ^ (-k)) (q / 2)` is at most twice the next one. -/
private theorem max_half_pow_le_two_mul (q : ℝ) (hq : 0 ≤ q) (k : ℕ) :
    max ((1 / 2 : ℝ) ^ k) (q / 2) ≤ 2 * max ((1 / 2 : ℝ) ^ (k + 1)) (q / 2) := by
  refine max_le ?_ ?_
  · calc (1 / 2 : ℝ) ^ k = 2 * (1 / 2) ^ (k + 1) := by rw [pow_succ]; ring
      _ ≤ 2 * max ((1 / 2 : ℝ) ^ (k + 1)) (q / 2) := by gcongr; exact le_max_left _ _
  · calc q / 2 ≤ 2 * (q / 2) := by linarith
      _ ≤ 2 * max ((1 / 2 : ℝ) ^ (k + 1)) (q / 2) := by gcongr; exact le_max_right _ _

/-- One level of the sum over level sets: a net of size `N ^ (-3 N / 8) / P' ^ N + exp (η N / 2)`,
where each point fails with probability `min (N ^ (1 / 8) P, 1 - η) ^ N` and `P ≤ 2 P'`,
contributes at most `2 ^ (-N) + exp (-η N / 2)` once `N ^ (-1 / 4) ≤ 1 / 4`. -/
private theorem card_mul_min_pow_le {N : ℕ} {η P P' a : ℝ} (hN : 0 < (N : ℝ)) (hη1 : η ≤ 1)
    (hP : 0 ≤ P) (hP' : 0 < P') (hPP : P ≤ 2 * P')
    (hquart : (N : ℝ) ^ (-(1 / 4 : ℝ)) ≤ 1 / 4)
    (ha : a ≤ (N : ℝ) ^ ((1 / 8 - 1 / 2 : ℝ) * N) / P' ^ N + rexp (η / 2 * N)) :
    ENNReal.ofReal a * min (ENNReal.ofReal ((N : ℝ) ^ (1 / 8 : ℝ)) * ENNReal.ofReal P)
        (ENNReal.ofReal (1 - η)) ^ N ≤
      ENNReal.ofReal ((1 / 2 : ℝ) ^ N + rexp (-(η / 2) * N)) := by
  have hx := hN.le
  -- The first part of the net bound pays the factor `(N ^ (1 / 8) P) ^ N`.
  have h₁ : (N : ℝ) ^ ((1 / 8 - 1 / 2 : ℝ) * N) / P' ^ N * ((N : ℝ) ^ (1 / 8 : ℝ) * P) ^ N ≤
      (1 / 2) ^ N := by
    have hcomb : (N : ℝ) ^ ((1 / 8 - 1 / 2 : ℝ) * N) / P' ^ N * ((N : ℝ) ^ (1 / 8 : ℝ) * P) ^ N =
        ((N : ℝ) ^ (-(1 / 4 : ℝ)) * (P / P')) ^ N := by
      rw [rpow_mul_natCast hx, show -(1 / 4 : ℝ) = (1 / 8 - 1 / 2) + 1 / 8 by norm_num,
        rpow_add hN]
      simp only [mul_pow, div_pow]
      ring
    rw [hcomb]
    refine pow_le_pow_left₀ (by positivity) ?_ N
    calc (N : ℝ) ^ (-(1 / 4 : ℝ)) * (P / P') ≤ 1 / 4 * 2 := by
          gcongr
          rwa [div_le_iff₀ hP']
      _ = 1 / 2 := by norm_num
  -- The second part pays `(1 - η) ^ N ≤ exp (-η N)`.
  have h₂ : rexp (η / 2 * N) * (1 - η) ^ N ≤ rexp (-(η / 2) * N) := by
    calc rexp (η / 2 * N) * (1 - η) ^ N ≤ rexp (η / 2 * N) * rexp (-η) ^ N := by
          gcongr
          exact one_sub_le_exp_neg η
      _ = rexp (-(η / 2) * N) := by rw [← exp_natCast_mul, ← exp_add]; ring_nf
  -- In `ℝ`, split the net bound and pay each part with the matching side of the minimum.
  have hm : 0 ≤ min ((N : ℝ) ^ (1 / 8 : ℝ) * P) (1 - η) := le_min (by positivity) (by linarith)
  have hreal : a * min ((N : ℝ) ^ (1 / 8 : ℝ) * P) (1 - η) ^ N ≤
      (1 / 2 : ℝ) ^ N + rexp (-(η / 2) * N) :=
    calc a * min ((N : ℝ) ^ (1 / 8 : ℝ) * P) (1 - η) ^ N
        ≤ ((N : ℝ) ^ ((1 / 8 - 1 / 2 : ℝ) * N) / P' ^ N + rexp (η / 2 * N)) *
            min ((N : ℝ) ^ (1 / 8 : ℝ) * P) (1 - η) ^ N :=
          mul_le_mul_of_nonneg_right ha (pow_nonneg hm N)
      _ ≤ (N : ℝ) ^ ((1 / 8 - 1 / 2 : ℝ) * N) / P' ^ N * ((N : ℝ) ^ (1 / 8 : ℝ) * P) ^ N +
            rexp (η / 2 * N) * (1 - η) ^ N := by
          rw [add_mul]
          gcongr
          · exact min_le_left _ _
          · exact min_le_right _ _
      _ ≤ (1 / 2 : ℝ) ^ N + rexp (-(η / 2) * N) := add_le_add h₁ h₂
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_min, ← ENNReal.ofReal_pow hm,
    ← ENNReal.ofReal_mul' (pow_nonneg hm N)]
  exact ENNReal.ofReal_le_ofReal hreal

/-- The final count: if `q y = 1`, `a y = N ²` and `y ρ ≤ 2 / (4 J + 4)` with `N ≥ 2`, then
`N q + J N ρ ≤ a`. -/
private theorem mul_add_mul_mul_le {x q a y ρ J : ℝ} (hx : 2 ≤ x) (hJ : 0 ≤ J) (ha : 0 < a)
    (hqy : q * y = 1) (hay : a * y = x ^ 2) (hyρ0 : 0 ≤ y * ρ) (hyρ : y * ρ ≤ 2 / (4 * J + 4)) :
    x * q + J * (x * ρ) ≤ a := by
  -- `N q = a / N` and `N ρ = (a / N) (y ρ)`, with `a / N ≤ a / 2`.
  have hxq : x * q = a / x := by
    field_simp
    linear_combination (-q) * hay + a * hqy
  have hxρ : x * ρ = a / x * (y * ρ) := by
    field_simp
    rw [← hay]
    ring
  have hax : a / x ≤ a / 2 := div_le_div_of_nonneg_left ha.le two_pos hx
  have hJ2 : J * (2 / (4 * J + 4)) ≤ 1 / 2 := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    linarith
  rw [hxq, hxρ]
  have h1 : a / x * (y * ρ) ≤ a / 2 * (2 / (4 * J + 4)) :=
    mul_le_mul hax hyρ hyρ0 (by positivity)
  calc a / x + J * (a / x * (y * ρ)) ≤ a / 2 + J * (a / 2 * (2 / (4 * J + 4))) := by
        linarith [mul_le_mul_of_nonneg_left h1 hJ]
    _ = a / 2 + a / 2 * (J * (2 / (4 * J + 4))) := by ring
    _ ≤ a / 2 + a / 2 * (1 / 2) := by gcongr
    _ ≤ a := by linarith

/-- The ratio of consecutive radii, `R = 1 + (N ^ C₁ + N N ^ C₂) √N + N ^ C₂ N`, is at most
`4 N ^ D` for `D = max (C₁ + 1 / 2) (C₂ + 3 / 2) ⊔ 0` once `N ≥ 1`. -/
private theorem one_add_mul_sqrt_add_le {x : ℝ} (hx1 : 1 ≤ x) (C₁ C₂ : ℝ) :
    1 + (x ^ C₁ + x * x ^ C₂) * √x + x ^ C₂ * x ≤
      4 * x ^ max (max (C₁ + 1 / 2) (C₂ + 3 / 2)) 0 := by
  have hx0 : 0 < x := by linarith
  rw [show 1 + (x ^ C₁ + x * x ^ C₂) * √x + x ^ C₂ * x =
      1 + x ^ (C₁ + 1 / 2) + x ^ (C₂ + 1 + 1 / 2) + x ^ (C₂ + 1) by
    rw [sqrt_eq_rpow, rpow_add hx0, rpow_add hx0, rpow_add_one hx0.ne']
    ring]
  -- Each of the four terms is at most `N ^ D`.
  set D := max (max (C₁ + 1 / 2) (C₂ + 3 / 2)) 0
  have hD1 : C₁ + 1 / 2 ≤ D := (le_max_left _ _).trans (le_max_left _ _)
  have hD2 : C₂ + 3 / 2 ≤ D := (le_max_right _ _).trans (le_max_left _ _)
  have := one_le_rpow hx1 (le_max_right _ _ : (0 : ℝ) ≤ D)
  have := rpow_le_rpow_of_exponent_le hx1 hD1
  have := rpow_le_rpow_of_exponent_le hx1 (show C₂ + 1 + 1 / 2 ≤ D by linarith)
  have := rpow_le_rpow_of_exponent_le hx1 (show C₂ + 1 ≤ D by linarith)
  linarith

/-- With the ratio `R = 1 + L √N + T N`, a radius `r ≥ t` grows in one step enough to cover the
slack radius `t + L √N r` plus the shift `T N r` of the small ball radius caused by moving to a net
point within `r` in each coordinate: `t + L √N r + T N r ≤ r R`. -/
private theorem add_mul_add_mul_le_mul {t L T x r R : ℝ} (htr : t ≤ r)
    (hR : R = 1 + L * √x + T * x) : t + L * (√x * r) + T * (x * r) ≤ r * R := by
  rw [hR]
  linear_combination htr

/-- **A polynomial lower bound for the least singular value** (Tao–Vu, Theorem 2.1, for entries
of polynomially bounded size). For all `κ`, `A`, `C₁` and `C₂` there is `B` such that for all
large `N` the following holds. Let `X` be a random `N × N` matrix with independent rows, each
with independent entries of a law `ν` on `ℂ` with `κ`-controlled second moment and
`|x| ≤ N ^ C₂` for `ν`-almost every `x`, and let `M` be a deterministic matrix with
`‖M‖ ≤ N ^ C₁`. Then the least singular value of `M + X` is below `N ^ (-B)` with probability at
most `N ^ (-A)`. -/
theorem exists_forall_measure_minimalStretch_toEuclideanLin_add_lt_le (κ A C₁ C₂ : ℝ) :
    ∃ B : ℝ, ∀ᶠ N : ℕ in atTop, ∀ {Ω : Type u} {n : Type v} [MeasurableSpace Ω] [Fintype n]
      [DecidableEq n] {P : Measure Ω} {X : Ω → Matrix n n ℂ} {ν : Measure ℂ},
      Fintype.card n = N → HasControlledSecondMoment ν κ →
      (∀ᵐ x ∂ν, ‖x‖ ≤ (N : ℝ) ^ C₂) → iIndepFun (fun i ω ↦ (X ω).row i) P →
      (∀ i, HasLaw (fun ω ↦ (X ω).row i) (Measure.pi fun _ : n ↦ ν) P) →
      ∀ M : Matrix n n ℂ, ‖M‖ ≤ (N : ℝ) ^ C₁ →
      P {ω | (toEuclideanLin (M + X ω)).minimalStretch < (N : ℝ) ^ (-B)} ≤
        ENNReal.ofReal ((N : ℝ) ^ (-A)) := by
  -- Without `1 ≤ κ` no law has `κ`-controlled second moment.
  rcases lt_or_ge κ 1 with hκ1 | hκ1
  · exact ⟨0, Eventually.of_forall fun N Ω n _ _ _ P X ν _ hκ ↦ absurd hκ.one_le hκ1.not_ge⟩
  set A' := max A 0
  set η : ℝ := (2 ^ 22 * κ ^ 12)⁻¹
  have hη : 0 < η := by positivity
  have hη1 : η ≤ 1 := inv_le_one_of_one_le₀ (one_le_mul_of_one_le_of_one_le (by norm_num)
    (one_le_pow₀ hκ1))
  set J : ℕ := ⌈8 * (A' + 2)⌉₊
  set D : ℝ := max (max (C₁ + 1 / 2) (C₂ + 3 / 2)) 0
  refine ⟨D * J + 3 / 2, ?_⟩
  filter_upwards [eventually_exists_finset_isCover_setOf_le_smallBallProb.{v} κ (ε := 1 / 8)
    (by norm_num) (by norm_num) (δ := η / 2) (by positivity) (A' + 3),
    eventually_parameters (A' + 2) (B := D * J + 3 / 2) (κ := κ) hη (by linarith) J] with N hinv
    ⟨h2, hhalf, hexpN, hinvN, hβ, hquart⟩
  intro Ω n _ _ _ P X ν hn hκ hν hind hX M hM
  subst hn
  set x : ℝ := (Fintype.card n : ℝ) with hx_def
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have : Nonempty n := Fintype.card_pos_iff.1 (Nat.cast_pos.1 hx0)
  -- The rows have the probability law `ν ^ n` under the probability measure `P`.
  have := hκ.isFiniteMeasure
  have := hind.isProbabilityMeasure
  have : IsProbabilityMeasure ν := (hX (Classical.arbitrary n)).isProbabilityMeasure_of_pi
  -- The parameters of the conditional bound.
  set T : ℝ := x ^ C₂
  set L : ℝ := x ^ C₁ + x * T
  set R : ℝ := 1 + L * √x + T * x with hR_def
  set t : ℝ := x ^ (-(D * J + 3 / 2)) with ht_def
  set q : ℝ := x ^ (-(A' + 2)) with hq_def
  set a : ℝ := x ^ (-A') with ha_def
  set y : ℝ := x ^ (A' + 2) with hy_def
  have hR1 : 1 ≤ R := by
    have : 0 ≤ L * √x + T * x := by positivity
    linarith
  have hq : 0 < q := rpow_pos_of_pos hx0 _
  have ha : 0 < a := rpow_pos_of_pos hx0 _
  have hqy : q * y = 1 := by
    rw [hq_def, hy_def, rpow_neg hx0.le, inv_mul_cancel₀ (rpow_pos_of_pos hx0 _).ne']
  have hay : a * y = x ^ 2 := by
    rw [ha_def, hy_def, ← rpow_add hx0, show -A' + (A' + 2) = ((2 : ℕ) : ℝ) by push_cast; ring,
      rpow_natCast]
  set r : ℕ → ℝ≥0 := fun j ↦ Real.toNNReal (2 * √x * t * R ^ j)
  have hr_coe (j : ℕ) : (r j : ℝ) = 2 * √x * t * R ^ j :=
    Real.coe_toNNReal _ (by positivity)
  have hr : Monotone r := fun i j hij ↦
    Real.toNNReal_mono (by gcongr)
  have htr (j : ℕ) : t ≤ r j := by
    rw [hr_coe]
    have h2x : 1 ≤ 2 * √x := by nlinarith [one_le_sqrt.2 hx1]
    calc t = 1 * t * 1 := by ring
      _ ≤ 2 * √x * t * R ^ j := by gcongr; exact one_le_pow₀ hR1
  -- The radii start at the poor-vector radius `2 √N t`.
  have hr0 : 2 * √x * t ≤ r 0 := by rw [hr_coe, pow_zero, mul_one]
  -- The radii grow by the factor `R`, which covers the slack radius `t + L √N r j` and the net
  -- shift `T N r j`.
  have hrec (j : ℕ) : t + L * (√x * r j) + T * (x * r j) ≤ r (j + 1) := by
    rw [hr_coe (j + 1), pow_succ, ← mul_assoc (2 * √x * t), ← hr_coe j]
    exact add_mul_add_mul_le_mul (htr j) hR_def
  set c : ℝ≥0 := (x ^ (1 / 8 : ℝ)).toNNReal
  have hc : (c : ℝ≥0∞) = ENNReal.ofReal (x ^ (1 / 8 : ℝ)) := by
    rw [← Real.coe_toNNReal _ (rpow_nonneg hx0.le _)]
    exact ENNReal.ofReal_coe_nnreal.symm
  -- `c ^ J q₀ = N ^ (J / 8 - (A' + 2)) ≥ 1` because `J ≥ 8 (A' + 2)`.
  have hcJ : 1 ≤ (c : ℝ≥0∞) ^ J * ENNReal.ofReal q := by
    have hJ8 : 8 * (A' + 2) ≤ (J : ℝ) := Nat.le_ceil _
    have h : 1 ≤ (x ^ (1 / 8 : ℝ)) ^ J * q := by
      rw [← rpow_mul_natCast hx0.le, hq_def, ← rpow_add hx0]
      exact one_le_rpow hx1 (by linarith)
    rw [hc, ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.one_le_ofReal.2 h
  set p : ℕ → ℝ≥0∞ := fun k ↦ ENNReal.ofReal (max ((1 / 2 : ℝ) ^ k) (q / 2)) with hp_def
  set d : ℝ≥0∞ := ENNReal.ofReal (1 - η)
  -- The top level is `p 0 = 1`.
  have hp0 : 1 ≤ p 0 := by simp [hp_def]
  -- The bottom level is `p N ≤ q₀`, since `N ^ (A' + 2) 2 ^ (-N) ≤ 1` for large `N`.
  have hpN : p (Fintype.card n) ≤ ENNReal.ofReal q := by
    refine ENNReal.ofReal_le_ofReal (max_le ?_ (by linarith))
    calc (1 / 2 : ℝ) ^ Fintype.card n = q * (y * (1 / 2) ^ Fintype.card n) := by
          rw [← mul_assoc, hqy, one_mul]
      _ ≤ q * 1 := by
          gcongr
          exact hhalf.trans (div_le_one_of_le₀
            (by linarith [Nat.cast_nonneg (α := ℝ) J]) (by positivity))
      _ = q := mul_one q
  -- Every level is at least `N ^ (-(A' + 3))`, as the inverse theorem needs.
  have hpk (k : ℕ) : x ^ (-(A' + 3)) ≤ max ((1 / 2 : ℝ) ^ (k + 1)) (q / 2) := by
    refine le_max_of_le_right ?_
    rw [show -(A' + 3) = -(A' + 2) - 1 by ring, rpow_sub_one hx0.ne']
    exact div_le_div_of_nonneg_left hq.le two_pos h2
  -- Nets of the level sets, from the inverse Littlewood–Offord theorem.
  have hnet (j k : ℕ) : ∃ V : Finset (EuclideanSpace ℂ n),
      (∀ v : EuclideanSpace ℂ n, ‖v‖ = 1 → p (k + 1) ≤ smallBallProb ν v (r j) →
        ∃ u ∈ V, ∀ i, ‖v i - u i‖ ≤ r j) ∧
      (V.card : ℝ) ≤ x ^ ((1 / 8 - 1 / 2) * x) /
        max ((1 / 2 : ℝ) ^ (k + 1)) (q / 2) ^ Fintype.card n + rexp (η / 2 * x) := by
    have hβj : rexp (-x ^ ((1 / 8 : ℝ) / 2)) ≤ (r j : ℝ) := hβ.trans (htr j)
    obtain ⟨S, hS, hcard⟩ := hinv rfl hκ hβj (hpk k)
    refine ⟨S.image (WithLp.toLp 2), fun v hv hvp ↦ ?_,
      (Nat.cast_le.2 Finset.card_image_le).trans hcard⟩
    obtain ⟨u, hu, hvu⟩ := hS (x := v) ⟨fun i ↦ (PiLp.norm_apply_le v i).trans hv.le, hvp⟩
    refine ⟨WithLp.toLp 2 u, Finset.mem_image_of_mem _ hu, fun i ↦ ?_⟩
    have hi : edist (v i) (u i) ≤ r j := (edist_le_pi_edist _ _ i).trans hvu
    rw [← dist_eq_norm, dist_nnDist]
    exact_mod_cast edist_le_coe.1 hi
  choose V hV hVcard using hnet
  -- The crude bound caps every small ball probability at the last radius.
  have hd : ∀ v : EuclideanSpace ℂ n, ‖v‖ = 1 → smallBallProb ν v (r J) ≤ d := by
    intro v hv
    have hv0 : (v : n → ℂ) ≠ 0 := by
      intro h
      have : ‖v‖ = 0 := by rw [EuclideanSpace.norm_eq]; simp [h]
      linarith
    refine hκ.smallBallProb_le_ofReal_one_sub hv0 ?_
    rw [← EuclideanSpace.norm_eq, hv]
    -- `r J = 2 √N t R ^ J ≤ 2 · 4 ^ J / N`, because `R ≤ 4 N ^ D`.
    have hRle : R ≤ 4 * x ^ D := one_add_mul_sqrt_add_le hx1 C₁ C₂
    calc ((r J : ℝ)) = 2 * √x * t * R ^ J := hr_coe J
      _ ≤ 2 * √x * t * (4 * x ^ D) ^ J := by gcongr
      _ = 2 * 4 ^ J * (x ^ (1 / 2 : ℝ) * x ^ (-(D * J + 3 / 2)) * x ^ (D * J)) := by
        rw [mul_pow, ← rpow_mul_natCast hx0.le, sqrt_eq_rpow, ht_def]
        ring
      _ = 2 * 4 ^ J / x := by
        rw [← rpow_add hx0, ← rpow_add hx0,
          show (1 / 2 : ℝ) + -(D * J + 3 / 2) + D * J = -1 by ring, rpow_neg_one,
          div_eq_mul_inv]
      _ ≤ 1 / (8 * κ ^ 2) := hinvN
  -- The entries are bounded by `T`, so `‖M + X‖ ≤ L` almost surely.
  have hnorm : P {ω | L < ‖M + X ω‖} = 0 := by
    have hbdd : ∀ᵐ ω ∂P, ∀ i j, ‖X ω i j‖ ≤ T :=
      ae_all_iff.2 fun i ↦ (hX i).ae (Measure.ae_pi_of_ae (p := fun _ z ↦ ‖z‖ ≤ T) fun _ ↦ hν)
    refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.1 hbdd)
    intro hb
    refine (not_le.2 hω) ((norm_add_le _ _).trans (add_le_add hM ?_))
    exact l2_opNorm_le_card_mul_of_norm_apply_le hb
  -- The conditional least singular value bound with these parameters and `m = 0` exceptional
  -- rows, so that the slack radii are `s j = t + L √N r j`.
  have key := hind.measure_minimalStretch_toEuclideanLin_add_lt_le hX hν M (J := J)
    (K := Fintype.card n) (m := 0) hr (s := fun j ↦ t + L * (√x * r j)) (t := t) (L := L) hr0
    (fun j _ ↦ by positivity) (fun j _ ↦ hrec j)
    (fun j _ ↦ by simp only [Nat.cast_zero, zero_add, one_mul]; exact le_rfl) hcJ hd hp0 hpN V
    (fun j _ k _ ↦ hV j k)
  refine key.trans ?_
  -- Each level contributes at most `2 ^ (-N) + exp (-η N / 2)`.
  set ρ : ℝ := (1 / 2 : ℝ) ^ Fintype.card n + rexp (-(η / 2) * x)
  have hlevel : ∀ j ∈ Finset.range J, ∀ k ∈ Finset.range (Fintype.card n),
      P {ω | L < ‖M + X ω‖} + ((V j k).card : ℝ≥0∞) *
        (((Fintype.card n).choose (Fintype.card n - 0) : ℝ≥0∞) *
          min (c * p k) d ^ (Fintype.card n - 0)) ≤ ENNReal.ofReal ρ := by
    intro j _ k _
    rw [hnorm, zero_add, Nat.sub_zero, Nat.choose_self, Nat.cast_one, one_mul,
      ← ENNReal.ofReal_natCast, hc]
    exact card_mul_min_pow_le hx0 hη1 (by positivity) (by positivity)
      (max_half_pow_le_two_mul q hq.le k) hquart (hVcard j k)
  calc (Fintype.card n : ℝ≥0∞) * ENNReal.ofReal q + ∑ j ∈ Finset.range J,
        ∑ k ∈ Finset.range (Fintype.card n), (P {ω | L < ‖M + X ω‖} + ((V j k).card : ℝ≥0∞) *
          (((Fintype.card n).choose (Fintype.card n - 0) : ℝ≥0∞) *
            min (c * p k) d ^ (Fintype.card n - 0)))
      ≤ ENNReal.ofReal x * ENNReal.ofReal q +
          ∑ _j ∈ Finset.range J, ∑ _k ∈ Finset.range (Fintype.card n), ENNReal.ofReal ρ := by
        rw [hx_def, ENNReal.ofReal_natCast]
        gcongr with _ hj _ hk
        exact hlevel _ hj _ hk
    _ = ENNReal.ofReal (x * q + J * (x * ρ)) := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        rw [ENNReal.ofReal_add (p := x * q) (q := J * (x * ρ)) (by positivity) (by positivity),
          ENNReal.ofReal_mul hx0.le,
          ENNReal.ofReal_mul (Nat.cast_nonneg J), ENNReal.ofReal_mul hx0.le, hx_def]
        simp only [ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal (x ^ (-A)) := by
        refine ENNReal.ofReal_le_ofReal ((mul_add_mul_mul_le h2 (Nat.cast_nonneg J) ha hqy hay
          (mul_nonneg (rpow_nonneg hx0.le _) (add_nonneg (pow_nonneg (by norm_num) _)
            (exp_pos _).le)) ?_).trans
          (rpow_le_rpow_of_exponent_le hx1 (neg_le_neg (le_max_left A 0))))
        rw [mul_add]
        have := add_le_add hhalf hexpN
        linarith [show 1 / (4 * (J : ℝ) + 4) + 1 / (4 * J + 4) = 2 / (4 * J + 4) by ring]

end TauCeti.Probability
