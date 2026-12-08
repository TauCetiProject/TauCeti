/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Interpolation.RealMethod.SecondMean.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Function.Floor
import TauCeti.Analysis.Normed.Interpolation.Exponent
import TauCeti.Analysis.SpecialFunctions.Log.Floor
import TauCeti.Data.ENNReal.InterpolatedExponent
import TauCeti.MeasureTheory.Function.LpSeminorm.Count
import TauCeti.Topology.Order.IntegerLevels

/-!
# The second mean is bounded by the `K`-method norm

Let `(X₀, X₁)` be a compatible couple of Banach spaces, `0 < θ < 1`, and let `1 ≤ p₀, p₁ < ∞`
with `1 / p = (1 - θ) / p₀ + θ / p₁`. Every element `x` of the real interpolation space
`(X₀, X₁)_{θ,p}` has a mean representation `x = ∫₀^∞ u(t) dt / t` whose weighted norms
`‖t ^ (-θ) u‖_{L^{p₀}(dt / t; X₀)}` and `‖t ^ (1 - θ) u‖_{L^{p₁}(dt / t; X₁)}` are controlled by
its `K`-method norm, and

`secondMean θ p₀ p₁ x ≤ 12 ‖x‖_{θ,p}`

(`TauCeti.CompatibleCouple.secondMean_le_twelve_mul_kMethodENorm`). In particular every element of
`(X₀, X₁)_{θ,p}` has finite second mean
(`TauCeti.CompatibleCouple.secondMean_lt_top_of_mem_kMethod_of_ne_top`). The two exponents need
not be equal, nor ordered.

## Implementation notes

Write `ψ(t) = t ^ (-θ) K(t, x)`, `α = p / p₀`, `β = p / p₁` and `c = (α - 1) / θ`, so that
`α = 1 + c θ` and `β = 1 - c (1 - θ)`. The function `s ↦ s - c log ψ(e ^ s)` is continuous, and
its difference quotients lie between `α` and `β` because `K(·, x)` is increasing and
`K(t, x) / t` is decreasing. So it takes every integer value `n` at some point `sₙ`, and
`sₙ₊₁ - sₙ ≥ 1 / p`. Take near-optimal decompositions `x = aₙ + bₙ` for `K(e ^ sₙ, x)` and place
the intersection element `aₙ₊₁ - aₙ = bₙ - bₙ₊₁` on `[e ^ n, e ^ (n + 1))`, an interval of mass
one for `dt / t`. The choice of `sₙ` makes the two weighted norms of this piece at most constant
multiples of `ψ(e ^ sₙ₊₁) ^ α` and `ψ(e ^ sₙ) ^ β`, whose `p₀`-th and `p₁`-th powers are both
`ψ(e ^ sₙ) ^ p` up to the shift. Since `sₙ₊₁ - sₙ ≥ 1 / p`, the sum of `ψ(e ^ sₙ) ^ p` is at most
`p e ^ θ` times `∫ ψ(t) ^ p dt / t`. For `p₀ = p₁` the points are `sₙ = n`, the dyadic
construction of the diagonal case.

## References

* J.-L. Lions and J. Peetre, *Sur une classe d'espaces d'interpolation*, Publ. Math. IHÉS 19
  (1964), Chapter I.
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*, Volume I,
  Springer, 2016, Appendix C.3 (Theorem C.3.14).
-/

public noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace TauCeti.CompatibleCouple

/-- An `L^q(dt / t)` bound for a function dominated on each interval `[e ^ n, e ^ (n + 1))` by
`A exp (r ℓ (n + k))`, where `r q = P`. -/
private theorem eLpNorm_le_of_le_exp_floor_log {f : ℝ → ℝ} {q : ℝ≥0∞} (hq0 : q ≠ 0)
    (hq : q ≠ ∞) (hf : AEStronglyMeasurable f multHaar) {A r P : ℝ} (hA : 0 ≤ A)
    (hr : r * q.toReal = P) {ℓ : ℤ → ℝ} (k : ℤ)
    (h : ∀ t > 0, ‖f t‖ ≤ A * Real.exp (r * ℓ (⌊Real.log t⌋ + k))) :
    eLpNorm f q multHaar ≤
      ENNReal.ofReal A * (∑' n, ENNReal.ofReal (Real.exp (P * ℓ n))) ^ q.toReal⁻¹ := by
  have hQ : 0 < q.toReal := ENNReal.toReal_pos hq0 hq
  refine (eLpNorm_multHaar_le_eLpNorm_count_of_le_floor_log hf
    (g := fun n ↦ ENNReal.ofReal (A * Real.exp (r * ℓ (n + k)))) fun t ht ↦ ?_).trans ?_
  · rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (h t ht)
  · rw [eLpNorm_count_eq_tsum hq0 hq, one_div]
    have hterm (n : ℤ) : ‖ENNReal.ofReal (A * Real.exp (r * ℓ (n + k)))‖ₑ ^ q.toReal =
        ENNReal.ofReal A ^ q.toReal * ENNReal.ofReal (Real.exp (P * ℓ (n + k))) := by
      rw [eNorm_eq_self, ENNReal.ofReal_mul hA, ENNReal.mul_rpow_of_nonneg _ _ hQ.le,
        ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le hQ.le, ← Real.exp_mul, ← hr]
      ring_nf
    have hshift : ∑' n : ℤ, ENNReal.ofReal (Real.exp (P * ℓ (n + k))) =
        ∑' n : ℤ, ENNReal.ofReal (Real.exp (P * ℓ n)) :=
      (Equiv.addRight k).tsum_eq fun n ↦ ENNReal.ofReal (Real.exp (P * ℓ n))
    simp_rw [hterm]
    rw [ENNReal.tsum_mul_left, hshift, ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.2 hQ.le),
      ← ENNReal.rpow_mul, mul_inv_cancel₀ hQ.ne', ENNReal.rpow_one]

/-- `(5 / 2) e ^ (2 θ (1 - θ)) (P e ^ θ) ^ (1 / P) ≤ 12` for `0 ≤ θ ≤ 1` and `P ≥ 1`. -/
private theorem five_div_two_mul_exp_mul_rpow_le {θ P : ℝ} (hθ : θ ∈ Icc 0 1) (hP : 1 ≤ P) :
    5 / 2 * Real.exp (2 * θ * (1 - θ)) * (P * Real.exp θ) ^ P⁻¹ ≤ 12 := by
  have hP0 : 0 < P := zero_lt_one.trans_le hP
  have he₁ := Real.exp_one_gt_d9
  have he₂ := Real.exp_one_lt_d9
  -- `log P ≤ P / e ≤ 3 P / 8`
  have hlog : Real.log P ≤ 3 / 8 * P := by
    have h := Real.log_le_sub_one_of_pos (div_pos hP0 (Real.exp_pos 1))
    rw [Real.log_div hP0.ne' (Real.exp_pos 1).ne', Real.log_exp] at h
    have : P / Real.exp 1 ≤ 3 / 8 * P := by
      rw [div_le_iff₀ (Real.exp_pos 1)]
      nlinarith
    linarith
  have hθP : θ * P⁻¹ ≤ θ := mul_le_of_le_one_right hθ.1 (inv_le_one_of_one_le₀ hP)
  have hlogP : Real.log P * P⁻¹ ≤ 3 / 8 := by
    rw [← div_eq_mul_inv, div_le_iff₀ hP0]
    linarith
  -- the exponent is at most `3 / 2`
  have hexp : 2 * θ * (1 - θ) + (Real.log P + θ) * P⁻¹ ≤ 3 / 2 := by
    nlinarith [sq_nonneg (θ - 3 / 4)]
  -- `e ^ (3 / 2) ≤ 24 / 5`, since `e ^ 3 ≤ (24 / 5) ^ 2`
  have he3 : Real.exp (3 / 2) ≤ 24 / 5 := by
    have h3 : Real.exp (3 / 2) ^ 2 = Real.exp 1 ^ 3 := by
      rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul]
      norm_num
    have he3 : Real.exp 1 ^ 3 < 2.72 ^ 3 :=
      pow_lt_pow_left₀ (by linarith) (Real.exp_pos 1).le (by norm_num)
    nlinarith [Real.exp_pos (3 / 2)]
  calc 5 / 2 * Real.exp (2 * θ * (1 - θ)) * (P * Real.exp θ) ^ P⁻¹
      = 5 / 2 * Real.exp (2 * θ * (1 - θ) + (Real.log P + θ) * P⁻¹) := by
        rw [Real.rpow_def_of_pos (by positivity), Real.log_mul hP0.ne' (Real.exp_pos θ).ne',
          Real.log_exp, Real.exp_add, mul_assoc]
    _ ≤ 5 / 2 * Real.exp (3 / 2) := by gcongr
    _ ≤ 12 := by linarith

/-- The final numerical estimate: if two weighted norms are at most `(5 / 2) e ^ θ S ^ (1 / P₀)` and
`(5 / 2) e ^ (1 - θ) S ^ (1 / P₁)`, where `S ≤ P e ^ θ N ^ P` and
`1 / P = (1 - θ) / P₀ + θ / P₁`, then their geometric mean is at most `12 N`. -/
private theorem rpow_mul_rpow_le_twelve_mul {θ : ℝ} (hθ : θ ∈ Ioo 0 1) {A₀ A₁ S N : ℝ≥0∞}
    {P₀ P₁ P : ℝ} (hP₀ : 0 ≤ P₀) (hP₁ : 0 ≤ P₁) (hP : 1 ≤ P)
    (hPinv : P⁻¹ = (1 - θ) * P₀⁻¹ + θ * P₁⁻¹)
    (h₀ : A₀ ≤ ENNReal.ofReal (5 / 2 * Real.exp θ) * S ^ P₀⁻¹)
    (h₁ : A₁ ≤ ENNReal.ofReal (5 / 2 * Real.exp (1 - θ)) * S ^ P₁⁻¹)
    (hS : S ≤ ENNReal.ofReal (P * Real.exp θ) * N ^ P) :
    A₀ ^ (1 - θ) * A₁ ^ θ ≤ 12 * N := by
  obtain ⟨hθ0, hθ1⟩ := hθ
  have hP0 : 0 < P := zero_lt_one.trans_le hP
  have hconst : ENNReal.ofReal (5 / 2 * Real.exp θ) ^ (1 - θ) *
      ENNReal.ofReal (5 / 2 * Real.exp (1 - θ)) ^ θ =
      ENNReal.ofReal (5 / 2 * Real.exp (2 * θ * (1 - θ))) := by
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by linarith),
      ENNReal.ofReal_rpow_of_nonneg (by positivity) hθ0.le, ← ENNReal.ofReal_mul (by positivity),
      Real.mul_rpow (by norm_num) (Real.exp_pos _).le,
      Real.mul_rpow (by norm_num) (Real.exp_pos _).le, ← Real.exp_mul, ← Real.exp_mul]
    congr 1
    rw [mul_mul_mul_comm, ← Real.rpow_add (by norm_num), ← Real.exp_add, sub_add_cancel,
      Real.rpow_one]
    ring_nf
  calc A₀ ^ (1 - θ) * A₁ ^ θ
      ≤ (ENNReal.ofReal (5 / 2 * Real.exp θ) * S ^ P₀⁻¹) ^ (1 - θ) *
          (ENNReal.ofReal (5 / 2 * Real.exp (1 - θ)) * S ^ P₁⁻¹) ^ θ :=
        mul_le_mul' (ENNReal.rpow_le_rpow h₀ (by linarith)) (ENNReal.rpow_le_rpow h₁ hθ0.le)
    _ = ENNReal.ofReal (5 / 2 * Real.exp (2 * θ * (1 - θ))) * S ^ P⁻¹ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by linarith),
          ENNReal.mul_rpow_of_nonneg _ _ hθ0.le, mul_mul_mul_comm, hconst, ← ENNReal.rpow_mul,
          ← ENNReal.rpow_mul, ← ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by positivity),
          hPinv]
        congr 2
        ring
    _ ≤ ENNReal.ofReal (5 / 2 * Real.exp (2 * θ * (1 - θ))) *
          (ENNReal.ofReal (P * Real.exp θ) * N ^ P) ^ P⁻¹ := by
        gcongr
    _ = ENNReal.ofReal (5 / 2 * Real.exp (2 * θ * (1 - θ)) * (P * Real.exp θ) ^ P⁻¹) * N := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.2 hP0.le), ← ENNReal.rpow_mul,
          mul_inv_cancel₀ hP0.ne', ENNReal.rpow_one, ← mul_assoc,
          ENNReal.ofReal_rpow_of_nonneg (by positivity) (inv_nonneg.2 hP0.le),
          ← ENNReal.ofReal_mul (by positivity)]
    _ ≤ 12 * N := by
        gcongr
        exact (ENNReal.ofReal_le_ofReal
          (five_div_two_mul_exp_mul_rpow_le ⟨hθ0.le, hθ1.le⟩ hP)).trans_eq (ENNReal.ofReal_ofNat 12)

variable {𝕜 X₀ X₁ V : Type*} [NormedField 𝕜]
  [NormedAddCommGroup X₀] [NormedSpace 𝕜 X₀] [NormedAddCommGroup X₁] [NormedSpace 𝕜 X₁]
  [AddCommGroup V] [Module 𝕜 V] [TopologicalSpace V] [ContinuousAdd V]
  {C : CompatibleCouple 𝕜 X₀ X₁ V} {θ : ℝ} {p₀ p₁ p : ℝ≥0∞} {x : C.SumSpace}

/-- The real exponents behind `1 / p = (1 - θ) / p₀ + θ / p₁` for `1 ≤ p₀, p₁ < ∞`: `P = p` is a
real number at least `1`, and `α = P / p₀` and `c = (α - 1) / θ` satisfy `α - c = P / p₁`. -/
private theorem exists_exponents (hθ : θ ∈ Ioo 0 1) (hp₀ : 1 ≤ p₀) (hp₁ : 1 ≤ p₁)
    (hp₀_top : p₀ ≠ ∞) (hp₁_top : p₁ ≠ ∞)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹) :
    1 ≤ p ∧ p ≠ ∞ ∧ 1 ≤ p.toReal ∧ p.toReal⁻¹ = (1 - θ) * p₀.toReal⁻¹ + θ * p₁.toReal⁻¹ ∧
      ∃ α c : ℝ, θ * c = α - 1 ∧ α * p₀.toReal = p.toReal ∧ (α - c) * p₁.toReal = p.toReal ∧
        0 < α ∧ α ≤ p.toReal ∧ 0 < α - c ∧ α - c ≤ p.toReal := by
  have hθ' : θ ∈ Icc 0 1 := Ioo_subset_Icc_self hθ
  have hp₀0 : p₀ ≠ 0 := (zero_lt_one.trans_le hp₀).ne'
  have hp₁0 : p₁ ≠ 0 := (zero_lt_one.trans_le hp₁).ne'
  have hp1 : 1 ≤ p := one_le_of_inv_eq hp₀ hp₁ hθ' hp
  have hp_top : p ≠ ∞ := fun h ↦ hp₀_top ((eq_top_iff_of_inv_eq hθ hp).1 h).1
  have hP : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp_top hp1
  have hP₀ : 1 ≤ p₀.toReal := by simpa using ENNReal.toReal_mono hp₀_top hp₀
  have hP₁ : 1 ≤ p₁.toReal := by simpa using ENNReal.toReal_mono hp₁_top hp₁
  have hP0 : 0 < p.toReal := zero_lt_one.trans_le hP
  refine ⟨hp1, hp_top, hP, inv_toReal_eq_of_inv_eq hp₀0 hp₁0 hθ' hp, ?_⟩
  -- the slopes: `(1 - θ) α + θ (α - c) = 1` with `α = P / P₀` forces `α - c = P / P₁`
  have key := one_sub_mul_div_add_mul_div_eq_one_of_inv_eq hp₀0 hp₁0 hp_top hθ' hp
  obtain ⟨α, hαdef⟩ : ∃ α, α = p.toReal / p₀.toReal := ⟨_, rfl⟩
  obtain ⟨c, hcdef⟩ : ∃ c, c = (α - 1) / θ := ⟨_, rfl⟩
  have hθ0 : θ ≠ 0 := hθ.1.ne'
  have hc : θ * c = α - 1 := by rw [hcdef]; field_simp
  have hβ : α - c = p.toReal / p₁.toReal := by
    refine mul_left_cancel₀ hθ0 ?_
    rw [mul_sub, hc]
    linear_combination (θ - 1) * hαdef - key
  refine ⟨α, c, hc, by rw [hαdef, div_mul_cancel₀ _ (zero_lt_one.trans_le hP₀).ne'],
    by rw [hβ, div_mul_cancel₀ _ (zero_lt_one.trans_le hP₁).ne'],
    hαdef ▸ div_pos hP0 (zero_lt_one.trans_le hP₀), hαdef ▸ div_le_self hP0.le hP₀,
    hβ ▸ div_pos hP0 (zero_lt_one.trans_le hP₁), hβ ▸ div_le_self hP0.le hP₁⟩

/-- The difference quotients of `s ↦ α s - c log K(e ^ s, x)` lie in `[μ, P]` when
`μ ≤ α, α - c ≤ P`, since `s ↦ log K(e ^ s, x)` is increasing with difference quotients at most
`1`. -/
private theorem slope_mem_Icc [T1Space V] {α c P μ : ℝ} (hαP : α ≤ P) (hβP : α - c ≤ P)
    (hαμ : μ ≤ α) (hβμ : μ ≤ α - c) (x : C.SumSpace) {s s' : ℝ} (hss' : s ≤ s') :
    μ * (s' - s) ≤ (α * s' - c * Real.log (C.kFunctional (Real.exp s') x)) -
        (α * s - c * Real.log (C.kFunctional (Real.exp s) x)) ∧
      (α * s' - c * Real.log (C.kFunctional (Real.exp s') x)) -
        (α * s - c * Real.log (C.kFunctional (Real.exp s) x)) ≤ P * (s' - s) := by
  have hL : Real.log (C.kFunctional (Real.exp s) x) ≤ Real.log (C.kFunctional (Real.exp s') x) :=
    monotone_log_kFunctional_exp x hss'
  have hL' := log_kFunctional_exp_le_add (C := C) hss' x
  rcases le_total 0 c with hc | hc
  · constructor <;> nlinarith [mul_le_mul_of_nonneg_left hL' hc, mul_le_mul_of_nonneg_left hL hc]
  · constructor <;> nlinarith [mul_le_mul_of_nonpos_left hL' hc, mul_le_mul_of_nonpos_left hL hc]

/-- The points `sₙ` of the construction: for `0 < α, α - c ≤ P`, there are points with
`α sₙ - c log K(e ^ sₙ, x) = n` for every `n ∈ ℤ`, consecutive ones at least `1 / P` apart. -/
private theorem exists_levels [T1Space V] {α c P : ℝ} (hα0 : 0 < α) (hβ0 : 0 < α - c)
    (hαP : α ≤ P) (hβP : α - c ≤ P) (x : C.SumSpace) :
    ∃ s : ℤ → ℝ, (∀ n : ℤ, α * s n - c * Real.log (C.kFunctional (Real.exp (s n)) x) = n) ∧
      ∀ n : ℤ, s n + P⁻¹ ≤ s (n + 1) := by
  refine Continuous.exists_eq_intCast_of_slope_mem_Icc
    (G := fun s ↦ α * s - c * Real.log (C.kFunctional (Real.exp s) x)) ?_ (lt_min hα0 hβ0)
    fun _ _ ↦ slope_mem_Icc hαP hβP (min_le_left _ _) (min_le_right _ _) x
  exact (continuous_const.mul continuous_id).sub
    (continuous_const.mul (continuous_log_kFunctional_exp x))

variable (C θ x) in
/-- `log (e ^ (-θ s) K(e ^ s, x))`, the logarithm of the weighted `K`-functional at `e ^ s`. -/
private def logWeight (s : ℝ) : ℝ :=
  -θ * s + Real.log (C.kFunctional (Real.exp s) x)

/-- The increment `(aₙ₊₁ - aₙ, bₙ - bₙ₊₁)` of a sequence of decompositions `x = aₙ + bₙ`, an
element of the intersection. -/
private def piece {a : ℤ → X₀} {b : ℤ → X₁} (hab : ∀ n, C.fstToSum (a n) + C.sndToSum (b n) = x)
    (n : ℤ) : C.inter :=
  ⟨(a (n + 1) - a n, b n - b (n + 1)), by
    have h (m : ℤ) : C.embed₀ (a m) = C.sumSpaceEmbed x - C.embed₁ (b m) := by
      rw [← hab m]; simp
    simp only [mem_inter_iff, map_sub, h]
    abel⟩

/-! ### Near-optimal decompositions along a sequence of parameters -/

/-- For `x` of finite `K`-method norm and parameters `τₙ = e ^ sₙ` with consecutive `sₙ` at least
`δ > 0` apart, the decompositions `x = aₙ + bₙ` controlled by `K(τₙ, x)` satisfy `aₙ → x` as
`n → ∞` (since `bₙ → 0` in `X₁`) and `aₙ → 0` as `n → -∞`. -/
private theorem tendsto_of_decomposition [T1Space V] (hθ : θ ∈ Ioo 0 1) (hp : 1 ≤ p)
    (hx : C.kMethodENorm θ p x < ⊤) {c : ℝ} (hc : 0 ≤ c) {s : ℤ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hsδ : ∀ n, s n + δ ≤ s (n + 1))
    {a : ℤ → X₀} {b : ℤ → X₁} (hab : ∀ n, C.fstToSum (a n) + C.sndToSum (b n) = x)
    (hle : ∀ n : ℤ, ‖a n‖ + Real.exp (s n) * ‖b n‖ ≤ c * C.kFunctional (Real.exp (s n)) x) :
    Tendsto (fun N : ℕ ↦ C.fstToSum (a N)) atTop (𝓝 x) ∧
      Tendsto (fun N : ℕ ↦ C.fstToSum (a (-N))) atTop (𝓝 0) := by
  have hs : Tendsto (fun N : ℕ ↦ s N) atTop atTop :=
    (tendsto_atTop_of_add_le_succ hδ hsδ).comp tendsto_natCast_atTop_atTop
  have hs' : Tendsto (fun N : ℕ ↦ s (-N)) atTop atBot :=
    (tendsto_atBot_of_add_le_succ hδ hsδ).comp
      (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
  -- `K(t, x) ≤ M t ^ θ` for all `t > 0`
  have : Fact (1 ≤ p) := ⟨hp⟩
  set y := KMethodSpace.mk x (mem_kMethod_iff.2 hx)
  obtain ⟨M, hM⟩ : ∃ M, ∀ r, C.kFunctional (Real.exp r) x ≤ M * Real.exp (r * θ) := by
    refine ⟨(kMethodConst θ p).toReal⁻¹ * ‖y‖, fun r ↦ ?_⟩
    have h := KMethodSpace.kFunctional_le_rpow_mul y (Real.exp_pos r)
    rwa [KMethodSpace.toSumₗ_mk, ← Real.exp_mul, mul_comm (Real.exp _)] at h
  constructor
  · rw [← tendsto_sub_nhds_zero_iff]
    refine squeeze_zero_norm (a := fun N : ℕ ↦ c * M * Real.exp ((θ - 1) * s N))
      (fun N ↦ ?_) ?_
    · have h := hle N
      have hK := mul_le_mul_of_nonneg_left (hM (s N)) hc
      have hb : ‖C.fstToSum (a N) - x‖ ≤ ‖b N‖ := by
        rw [← hab N, sub_add_cancel_left, norm_neg]
        exact C.norm_sndToSum_le _
      have hN : (θ - 1) * s N = s N * θ - s N := by ring
      rw [hN, Real.exp_sub, mul_div_assoc',
        le_div_iff₀ (Real.exp_pos _)]
      nlinarith [norm_nonneg (a N), norm_nonneg (b N), Real.exp_pos (s N)]
    · have h := (Real.tendsto_exp_atBot.comp (hs.const_mul_atTop_of_neg
        (by linarith [hθ.2] : θ - 1 < 0))).const_mul (c * M)
      rwa [mul_zero] at h
  · refine squeeze_zero_norm (a := fun N : ℕ ↦ c * M * Real.exp (θ * s (-N))) (fun N ↦ ?_) ?_
    · have h := hle (-N)
      have hK := mul_le_mul_of_nonneg_left (hM (s (-N))) hc
      rw [mul_comm (s _) θ] at hK
      nlinarith [C.norm_fstToSum_le (a (-N)), norm_nonneg (b (-N)), Real.exp_pos (s (-N))]
    · have h := (Real.tendsto_exp_atBot.comp (hs'.const_mul_atBot hθ.1)).const_mul (c * M)
      rwa [mul_zero] at h

/-- On `[e ^ s, e ^ (s + 1 / P))`, `t ^ (-θ) K(t, x) ≥ e ^ (-θ / P) e ^ (-θ s) K(e ^ s, x)`; in
`P`-th powers, with `e ^ (-θ) = (e ^ (-θ / P)) ^ P`. -/
private theorem le_eNorm_rpow_neg_mul_kFunctional_rpow (hθ : 0 ≤ θ) {P : ℝ} (hP : 0 < P)
    {s t : ℝ} (ht : t ∈ Ico (Real.exp s) (Real.exp (s + P⁻¹))) :
    ENNReal.ofReal (Real.exp (-θ)) *
        ENNReal.ofReal (Real.exp (-θ * s) * C.kFunctional (Real.exp s) x) ^ P ≤
      ‖t ^ (-θ) * C.kFunctional t x‖ₑ ^ P := by
  have ht0 : 0 < t := (Real.exp_pos _).trans_le ht.1
  have hrpow : Real.exp ((s + P⁻¹) * -θ) ≤ t ^ (-θ) := by
    rw [Real.exp_mul]
    exact Real.rpow_le_rpow_of_nonpos ht0 ht.2.le (neg_nonpos.2 hθ)
  have hψ : Real.exp (-θ * P⁻¹) * (Real.exp (-θ * s) * C.kFunctional (Real.exp s) x) ≤
      t ^ (-θ) * C.kFunctional t x := by
    have hexp : -θ * P⁻¹ + -θ * s = (s + P⁻¹) * -θ := by ring
    rw [← mul_assoc, ← Real.exp_add, hexp]
    exact mul_le_mul hrpow (kFunctional_mono (Real.exp_pos s).le ht.1 x)
      (kFunctional_nonneg (Real.exp_pos s).le) (Real.rpow_nonneg ht0.le _)
  have hθP : Real.exp (-θ) = Real.exp (-θ * P⁻¹) ^ P := by
    rw [← Real.exp_mul, mul_assoc, inv_mul_cancel₀ hP.ne', mul_one]
  rw [← ofReal_norm, Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg ht0.le _)
    (kFunctional_nonneg ht0.le)), hθP, ← ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le hP.le,
    ← ENNReal.mul_rpow_of_nonneg _ _ hP.le, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hψ) hP.le

/-- The `ℓ^p` comparison: if consecutive points `sₙ` are at least `1 / P` apart, where `P = p`,
then `P⁻¹ e ^ (-θ) ∑ₙ (e ^ (-θ sₙ) K(e ^ sₙ, x)) ^ P ≤ ‖x‖_{θ,p} ^ P`. -/
private theorem ofReal_mul_tsum_le_kMethodENorm_rpow (hθ : 0 ≤ θ) (hp0 : p ≠ 0) (hp : p ≠ ∞)
    {s : ℤ → ℝ} (hs : ∀ n : ℤ, s n + p.toReal⁻¹ ≤ s (n + 1)) :
    ENNReal.ofReal (p.toReal⁻¹ * Real.exp (-θ)) * ∑' n, ENNReal.ofReal
      (Real.exp (-θ * s n) * C.kFunctional (Real.exp (s n)) x) ^ p.toReal ≤
      C.kMethodENorm θ p x ^ p.toReal := by
  set P := p.toReal
  have hP : 0 < P := ENNReal.toReal_pos hp0 hp
  set I : ℤ → Set ℝ := fun n ↦ Ico (Real.exp (s n)) (Real.exp (s n + P⁻¹))
  have hI (n : ℤ) : multHaar (I n) = ENNReal.ofReal P⁻¹ := by
    rw [multHaar_Ico (Real.exp_pos _) (Real.exp_le_exp.2 (by linarith [inv_pos.2 hP])),
      Real.log_exp, Real.log_exp, add_sub_cancel_left]
  rw [kMethodENorm_def, eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp
    (aestronglyMeasurable_rpow_neg_mul_kFunctional θ x), one_div, ← ENNReal.rpow_mul,
    inv_mul_cancel₀ hP.ne', ENNReal.rpow_one, ENNReal.ofReal_mul (inv_nonneg.2 hP.le), mul_assoc,
    ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
  calc ∑' n, ENNReal.ofReal P⁻¹ * (ENNReal.ofReal (Real.exp (-θ)) * ENNReal.ofReal
        (Real.exp (-θ * s n) * C.kFunctional (Real.exp (s n)) x) ^ P)
      ≤ ∑' n, ∫⁻ t in I n, ‖t ^ (-θ) * C.kFunctional t x‖ₑ ^ P ∂multHaar := by
        refine tsum_le_tsum fun n ↦ ?_
        rw [mul_comm, ← hI, ← setLIntegral_const]
        exact setLIntegral_mono' measurableSet_Ico
          fun t ht ↦ le_eNorm_rpow_neg_mul_kFunctional_rpow hθ hP ht
    _ = ∫⁻ t in ⋃ n, I n, ‖t ^ (-θ) * C.kFunctional t x‖ₑ ^ P ∂multHaar :=
        (lintegral_iUnion (fun _ ↦ measurableSet_Ico)
          (pairwise_disjoint_Ico_comp_of_add_le_succ Real.exp_monotone (inv_pos.2 hP).le hs) _).symm
    _ ≤ ∫⁻ t, ‖t ^ (-θ) * C.kFunctional t x‖ₑ ^ P ∂multHaar := setLIntegral_le_lintegral _ _

/-- The `ℓ^p` comparison in the form used below: if consecutive points `sₙ` are at least `1 / P`
apart, where `P = p`, then `∑ₙ e ^ (P logWeight sₙ) ≤ P e ^ θ ‖x‖_{θ,p} ^ P`. -/
private theorem tsum_le_ofReal_mul_kMethodENorm_rpow [T1Space V] (hx : x ≠ 0) (hθ : 0 ≤ θ)
    (hp0 : p ≠ 0) (hp : p ≠ ∞) {s : ℤ → ℝ} (hs : ∀ n : ℤ, s n + p.toReal⁻¹ ≤ s (n + 1)) :
    ∑' n, ENNReal.ofReal (Real.exp (p.toReal * logWeight C θ x (s n))) ≤
      ENNReal.ofReal (p.toReal * Real.exp θ) * C.kMethodENorm θ p x ^ p.toReal := by
  set P := p.toReal
  have hP : 0 < P := ENNReal.toReal_pos hp0 hp
  have hterm (n : ℤ) : ENNReal.ofReal (Real.exp (P * logWeight C θ x (s n))) =
      ENNReal.ofReal (Real.exp (-θ * s n) * C.kFunctional (Real.exp (s n)) x) ^ P := by
    rw [logWeight, ENNReal.ofReal_rpow_of_nonneg
      (mul_nonneg (Real.exp_pos _).le (kFunctional_nonneg (Real.exp_pos _).le)) hP.le,
      ← Real.exp_log ((kFunctional_pos_iff (Real.exp_pos (s n))).2 hx), ← Real.exp_add,
      ← Real.exp_mul, Real.log_exp, mul_comm]
  simp_rw [hterm]
  have hone : P * Real.exp θ * (P⁻¹ * Real.exp (-θ)) = 1 := by rw [Real.exp_neg]; field_simp
  calc _ = ENNReal.ofReal (P * Real.exp θ) * (ENNReal.ofReal (P⁻¹ * Real.exp (-θ)) *
        ∑' n, ENNReal.ofReal (Real.exp (-θ * s n) * C.kFunctional (Real.exp (s n)) x) ^ P) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), hone, ENNReal.ofReal_one, one_mul]
    _ ≤ ENNReal.ofReal (P * Real.exp θ) * C.kMethodENorm θ p x ^ P := by
        gcongr
        exact ofReal_mul_tsum_le_kMethodENorm_rpow hθ hp0 hp hs

/-- The bound on the first coordinate of the piece on `[e ^ n, e ^ (n + 1))`. -/
private theorem norm_interFst_piece_le [T1Space V] (hx : x ≠ 0) {a : ℤ → X₀} {b : ℤ → X₁}
    (hab : ∀ n, C.fstToSum (a n) + C.sndToSum (b n) = x) {s : ℤ → ℝ} (hsmono : Monotone s)
    (hle : ∀ n, ‖a n‖ + Real.exp (s n) * ‖b n‖ ≤ 5 / 4 * C.kFunctional (Real.exp (s n)) x)
    {α c : ℝ} (hc : θ * c = α - 1)
    (hs : ∀ n : ℤ, α * s n - c * Real.log (C.kFunctional (Real.exp (s n)) x) = n)
    (hθ : 0 ≤ θ) {t : ℝ} (ht : 0 < t) :
    ‖t ^ (-θ) * ‖C.interFst (piece hab ⌊Real.log t⌋)‖‖ ≤
      5 / 2 * Real.exp θ * Real.exp (α * logWeight C θ x (s (⌊Real.log t⌋ + 1))) := by
  set n := ⌊Real.log t⌋
  have hI := (Real.floor_log_eq_iff_mem_Ico ht n).1 rfl
  have hK : C.kFunctional (Real.exp (s n)) x ≤ C.kFunctional (Real.exp (s (n + 1))) x :=
    kFunctional_mono (Real.exp_pos _).le (Real.exp_le_exp.2 (hsmono (by omega))) x
  have ha : ‖a (n + 1) - a n‖ ≤ 5 / 2 * C.kFunctional (Real.exp (s (n + 1))) x := by
    nlinarith [norm_sub_le (a (n + 1)) (a n), hle n, hle (n + 1), Real.exp_pos (s n),
      Real.exp_pos (s (n + 1)), norm_nonneg (b n), norm_nonneg (b (n + 1))]
  have ht' : t ^ (-θ) ≤ Real.exp (n * -θ) := by
    rw [Real.exp_mul]
    exact Real.rpow_le_rpow_of_nonpos (Real.exp_pos _) hI.1 (by linarith)
  -- the choice of `sₙ₊₁` turns `e ^ (-θ n) K(e ^ sₙ₊₁, x)` into `e ^ θ (e ^ logWeight sₙ₊₁) ^ α`
  have hexp : Real.exp θ * Real.exp (α * logWeight C θ x (s (n + 1))) =
      Real.exp (n * -θ) * C.kFunctional (Real.exp (s (n + 1))) x := by
    rw [← Real.exp_log ((kFunctional_pos_iff (Real.exp_pos (s (n + 1)))).2 hx),
      ← Real.exp_add, ← Real.exp_add]
    congr 1
    have := hs (n + 1)
    push_cast at this
    simp only [logWeight]
    linear_combination -θ * this - Real.log (C.kFunctional (Real.exp (s (n + 1))) x) * hc
  rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg ht.le _) (norm_nonneg _)), mul_assoc,
    hexp]
  simp only [piece, interFst_apply]
  calc t ^ (-θ) * ‖a (n + 1) - a n‖
      ≤ Real.exp (n * -θ) * (5 / 2 * C.kFunctional (Real.exp (s (n + 1))) x) :=
        mul_le_mul ht' ha (norm_nonneg _) (Real.exp_pos _).le
    _ = 5 / 2 * (Real.exp (n * -θ) * C.kFunctional (Real.exp (s (n + 1))) x) := by ring

/-- `e ^ sₙ ‖bₙ - bₙ₊₁‖ ≤ (5 / 2) K(e ^ sₙ, x)`, since `K(t, x) / t` is decreasing. -/
private theorem exp_mul_norm_sub_le {b : ℤ → X₁} {a : ℤ → X₀} {s : ℤ → ℝ} (hsmono : Monotone s)
    (hle : ∀ n, ‖a n‖ + Real.exp (s n) * ‖b n‖ ≤ 5 / 4 * C.kFunctional (Real.exp (s n)) x)
    (n : ℤ) :
    Real.exp (s n) * ‖b n - b (n + 1)‖ ≤ 5 / 2 * C.kFunctional (Real.exp (s n)) x := by
  have hτ0 := Real.exp_pos (s n)
  have h1 := kFunctional_le_max_mul (C := C) hτ0 (Real.exp_pos (s (n + 1))).le x
  rw [max_eq_right ((one_le_div hτ0).2 (Real.exp_le_exp.2 (hsmono (by omega))))] at h1
  have hb₁ : Real.exp (s n) * ‖b (n + 1)‖ ≤ 5 / 4 * C.kFunctional (Real.exp (s n)) x := by
    refine le_of_mul_le_mul_left ?_ (Real.exp_pos (s (n + 1)))
    calc Real.exp (s (n + 1)) * (Real.exp (s n) * ‖b (n + 1)‖)
        = Real.exp (s n) * (Real.exp (s (n + 1)) * ‖b (n + 1)‖) := by ring
      _ ≤ Real.exp (s n) * (5 / 4 * C.kFunctional (Real.exp (s (n + 1))) x) :=
          mul_le_mul_of_nonneg_left (by linarith [hle (n + 1), norm_nonneg (a (n + 1))]) hτ0.le
      _ ≤ Real.exp (s n) * (5 / 4 * (Real.exp (s (n + 1)) / Real.exp (s n) *
            C.kFunctional (Real.exp (s n)) x)) := by gcongr
      _ = Real.exp (s (n + 1)) * (5 / 4 * C.kFunctional (Real.exp (s n)) x) := by field_simp
  nlinarith [norm_sub_le (b n) (b (n + 1)), hle n, norm_nonneg (a n)]

/-- The bound on the second coordinate of the piece on `[e ^ n, e ^ (n + 1))`. -/
private theorem norm_interSnd_piece_le [T1Space V] (hx : x ≠ 0) {a : ℤ → X₀} {b : ℤ → X₁}
    (hab : ∀ n, C.fstToSum (a n) + C.sndToSum (b n) = x) {s : ℤ → ℝ} (hsmono : Monotone s)
    (hle : ∀ n, ‖a n‖ + Real.exp (s n) * ‖b n‖ ≤ 5 / 4 * C.kFunctional (Real.exp (s n)) x)
    {α c : ℝ} (hc : θ * c = α - 1)
    (hs : ∀ n : ℤ, α * s n - c * Real.log (C.kFunctional (Real.exp (s n)) x) = n)
    (hθ : θ ≤ 1) {t : ℝ} (ht : 0 < t) :
    ‖t ^ (1 - θ) * ‖C.interSnd (piece hab ⌊Real.log t⌋)‖‖ ≤
      5 / 2 * Real.exp (1 - θ) * Real.exp ((α - c) * logWeight C θ x (s (⌊Real.log t⌋ + 0))) := by
  set n := ⌊Real.log t⌋
  have hI := (Real.floor_log_eq_iff_mem_Ico ht n).1 rfl
  have hb : ‖b n - b (n + 1)‖ ≤
      5 / 2 * Real.exp (Real.log (C.kFunctional (Real.exp (s n)) x) - s n) := by
    rw [Real.exp_sub, Real.exp_log ((kFunctional_pos_iff (Real.exp_pos _)).2 hx), mul_div_assoc',
      le_div_iff₀ (Real.exp_pos _), mul_comm]
    exact exp_mul_norm_sub_le hsmono hle n
  have ht' : t ^ (1 - θ) ≤ Real.exp ((n + 1) * (1 - θ)) := by
    rw [Real.exp_mul]
    exact Real.rpow_le_rpow ht.le hI.2.le (by linarith)
  -- the choice of `sₙ` turns `e ^ ((1 - θ)(n + 1)) K(e ^ sₙ, x) / e ^ sₙ` into
  -- `e ^ (1 - θ) (e ^ logWeight sₙ) ^ (α - c)`
  have hexp : Real.exp (1 - θ) * Real.exp ((α - c) * logWeight C θ x (s (n + 0))) =
      Real.exp ((n + 1) * (1 - θ)) *
        Real.exp (Real.log (C.kFunctional (Real.exp (s n)) x) - s n) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    simp only [logWeight, add_zero]
    linear_combination (1 - θ) * hs n +
      (s n - Real.log (C.kFunctional (Real.exp (s n)) x)) * hc
  rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg ht.le _) (norm_nonneg _)), mul_assoc,
    hexp]
  simp only [piece, interSnd_apply]
  calc t ^ (1 - θ) * ‖b n - b (n + 1)‖
      ≤ Real.exp ((n + 1) * (1 - θ)) *
          (5 / 2 * Real.exp (Real.log (C.kFunctional (Real.exp (s n)) x) - s n)) :=
        mul_le_mul ht' hb (norm_nonneg _) (Real.exp_pos _).le
    _ = 5 / 2 * (Real.exp ((n + 1) * (1 - θ)) *
          Real.exp (Real.log (C.kFunctional (Real.exp (s n)) x) - s n)) := by ring

variable [NormedAlgebra ℝ 𝕜] [NormedSpace ℝ X₀] [IsScalarTower ℝ 𝕜 X₀] [NormedSpace ℝ X₁]
  [IsScalarTower ℝ 𝕜 X₁] [T1Space V]

variable [CompleteSpace X₀] [CompleteSpace X₁]

/-- **The second mean is dominated by the `K`-method norm.** For `0 < θ < 1`, finite exponents
`1 ≤ p₀, p₁ < ∞` and `1 / p = (1 - θ) / p₀ + θ / p₁`,
`secondMean θ p₀ p₁ x ≤ 12 ‖x‖_{θ,p}` for every element `x` of the sum space; the right side is
infinite unless `x ∈ (X₀, X₁)_{θ,p}`. -/
theorem secondMean_le_twelve_mul_kMethodENorm (hθ : θ ∈ Ioo 0 1) (hp₀ : 1 ≤ p₀) (hp₁ : 1 ≤ p₁)
    (hp₀_top : p₀ ≠ ∞) (hp₁_top : p₁ ≠ ∞)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹) (x : C.SumSpace) :
    C.secondMean θ p₀ p₁ x ≤ 12 * C.kMethodENorm θ p x := by
  rcases eq_or_ne (C.kMethodENorm θ p x) ⊤ with hx | hx
  · rw [hx, ENNReal.mul_top (by norm_num)]
    exact le_top
  rcases eq_or_ne x 0 with rfl | hx0
  · simp
  have hp₀0 : p₀ ≠ 0 := (zero_lt_one.trans_le hp₀).ne'
  have hp₁0 : p₁ ≠ 0 := (zero_lt_one.trans_le hp₁).ne'
  obtain ⟨hp1, hp_top, hP, hPinv, α, c, hc, hα, hβ, hα0, hαP, hβ0, hβP⟩ :=
    exists_exponents hθ hp₀ hp₁ hp₀_top hp₁_top hp
  -- the points `sₙ`, with `α sₙ - c log K(e ^ sₙ, x) = n`, at least `1 / p` apart
  obtain ⟨s, hs, hspace⟩ := exists_levels (C := C) hα0 hβ0 hαP hβP x
  have hP0 : 0 < p.toReal⁻¹ := inv_pos.2 (zero_lt_one.trans_le hP)
  have hsmono := (strictMono_of_add_le_succ hP0 hspace).monotone
  -- near-optimal decompositions `x = aₙ + bₙ` for `K(e ^ sₙ, x)`; their increments represent `x`
  obtain ⟨a₀, b₀, hab₀, hle₀⟩ := exists_decomposition_le_mul (C := C) (c := 5 / 4) (by norm_num) x
  have hab (n : ℤ) : C.fstToSum (a₀ (Real.exp (s n))) + C.sndToSum (b₀ (Real.exp (s n))) = x :=
    hab₀ _ (Real.exp_pos _)
  have hle (n : ℤ) := hle₀ (Real.exp (s n)) (Real.exp_pos _)
  set u : ℝ → C.inter := fun t ↦ piece hab ⌊Real.log t⌋
  have hmeas : AEStronglyMeasurable u multHaar :=
    ((StronglyMeasurable.of_discrete (f := piece hab)).comp_measurable
      Real.measurable_log.floor).aestronglyMeasurable
  set S := ∑' n, ENNReal.ofReal (Real.exp (p.toReal * logWeight C θ x (s n)))
  have h₀ : C.meanENormFst θ p₀ u ≤ ENNReal.ofReal (5 / 2 * Real.exp θ) * S ^ p₀.toReal⁻¹ := by
    rw [meanENormFst_def]
    exact eLpNorm_le_of_le_exp_floor_log hp₀0 hp₀_top
      (aestronglyMeasurable_rpow_mul_norm_interFst hmeas _) (by positivity) hα 1
      fun t ht ↦ norm_interFst_piece_le hx0 hab hsmono hle hc hs hθ.1.le ht
  have h₁ : C.meanENormSnd θ p₁ u ≤
      ENNReal.ofReal (5 / 2 * Real.exp (1 - θ)) * S ^ p₁.toReal⁻¹ := by
    rw [meanENormSnd_def]
    exact eLpNorm_le_of_le_exp_floor_log hp₁0 hp₁_top
      (aestronglyMeasurable_rpow_mul_norm_interSnd hmeas _) (by positivity) hβ 0
      fun t ht ↦ norm_interSnd_piece_le hx0 hab hsmono hle hc hs hθ.2.le ht
  have hS := tsum_le_ofReal_mul_kMethodENorm_rpow hx0 hθ.1.le (zero_lt_one.trans_le hp1).ne'
    hp_top hspace
  have hfin (A y : ℝ) (hy : 0 ≤ y) : ENNReal.ofReal A * S ^ y < ⊤ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.rpow_lt_top_of_nonneg hy (hS.trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.rpow_lt_top_of_nonneg
        ENNReal.toReal_nonneg hx))).ne)
  obtain ⟨hdecay₀, hdecay₁⟩ := tendsto_of_decomposition hθ hp1 (lt_top_iff_ne_top.2 hx)
    (by norm_num) hP0 hspace hab hle
  have hrep : C.IsMeanRepresentation u x :=
    isMeanRepresentation_comp_floor_log (A := fun n ↦ C.fstToSum (a₀ (Real.exp (s n))))
      (fun n ↦ by simp [piece]) hdecay₀ hdecay₁
      (integrable_fstToSum_of_meanENorm_lt_top hθ hp₀ hp₁ hmeas
        (h₀.trans_lt (hfin _ _ (inv_nonneg.2 ENNReal.toReal_nonneg)))
        (h₁.trans_lt (hfin _ _ (inv_nonneg.2 ENNReal.toReal_nonneg))))
  exact (secondMean_le_rpow_mul_rpow hθ hp₀0 hp₁0 hrep).trans (rpow_mul_rpow_le_twelve_mul hθ
    ENNReal.toReal_nonneg ENNReal.toReal_nonneg hP hPinv h₀ h₁ hS)

/-- For `0 < θ < 1`, finite exponents `1 ≤ p₀, p₁ < ∞` and `1 / p = (1 - θ) / p₀ + θ / p₁`, every
element of the real interpolation space `(X₀, X₁)_{θ,p}` has finite second mean. -/
theorem secondMean_lt_top_of_mem_kMethod_of_ne_top (hθ : θ ∈ Ioo 0 1) (hp₀ : 1 ≤ p₀)
    (hp₁ : 1 ≤ p₁) (hp₀_top : p₀ ≠ ∞) (hp₁_top : p₁ ≠ ∞)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    (hx : x ∈ C.kMethod θ p) : C.secondMean θ p₀ p₁ x < ⊤ :=
  (secondMean_le_twelve_mul_kMethodENorm hθ hp₀ hp₁ hp₀_top hp₁_top hp x).trans_lt
    (ENNReal.mul_lt_top (by norm_num) (mem_kMethod_iff.1 hx))

end TauCeti.CompatibleCouple
