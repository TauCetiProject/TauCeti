/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.PrekopaLeindler.Basic
public import TauCeti.Probability.Concentration.Poincare.LogSobolev
public import TauCeti.Probability.Distributions.Gibbs.Potential
import TauCeti.Analysis.Calculus.MeanValue.SquaredDerivative
import TauCeti.Analysis.Convex.Measure
import TauCeti.MeasureTheory.Integral.Bochner.Fatou
import TauCeti.MeasureTheory.Integral.Entropy.Convergence
import TauCeti.MeasureTheory.Integral.Entropy.Exp
import TauCeti.MeasureTheory.Integral.PrekopaLeindler.UniformConvex
import TauCeti.Probability.Concentration.Poincare.CompactSupport
import TauCeti.Probability.Moments.IntegrableExpMul
import TauCeti.Topology.Order.OrderClosed

/-!
# The Bakry–Émery logarithmic Sobolev inequality

Let `V` be a `κ`-strongly convex potential with `κ > 0` on a finite-dimensional real normed space.
Its Gibbs law `π`, with density proportional to `exp (-V)`, satisfies the logarithmic Sobolev
inequality with constant `κ⁻¹` (`StrongConvexOn.logSobolevInequality_gibbsMeasure`):

`Ent_π(f²) ≤ (2 / κ) ∫ ‖∇f‖² dπ`.

No smoothness of `V` is assumed. The potential may also be strongly convex on a convex set only,
the law being restricted to that set (`StrongConvexOn.logSobolevInequality_tilted_restrict`), and
Lebesgue measure may be replaced by any reference measure with the Prékopa–Leindler property at
every weight (`StrongConvexOn.logSobolevInequality_tilted`).

The inequality is stated for smooth test functions. It extends to continuously differentiable ones,
in particular to those that are bounded with a bounded derivative, by
`MeasureTheory.Measure.LogSobolevInequality.apply_of_contDiff_one` and
`MeasureTheory.Measure.LogSobolevInequality.apply_of_bounded`.

The proof is that of Bobkov and Ledoux. Let `g` be differentiable, and let `‖∇g‖` be bounded and
uniformly continuous. All exponential moments of `g` are finite
(`StrongConvexOn.integrable_exp_mul_tilted_of_lipschitzWith`), by the Prékopa–Leindler inequality
at the weight `1 / 2` applied to truncations of `t g` and `-t g`. For small `s > 0`, strong
convexity and the Prékopa–Leindler inequality at the weight `s / (1 + s)` give

`(∫ exp ((1 + s) g) dπ) ^ (1 / (1 + s)) ≤ ∫ exp (g + s (‖∇g‖² + ε) / (2 κ)) dπ`.

Both sides agree at `s = 0`, and comparing derivatives there gives
`Ent_π(exp g) ≤ (2 κ)⁻¹ ∫ ‖∇g‖² exp g dπ` (`StrongConvexOn.entropy_tilted_exp_le`), which does not
need the space to be finite-dimensional. The choice `g = log (f² + a)` with `a → 0` concludes.

The constant is optimal: `V x = ‖x‖² / 2` on a nontrivial Euclidean space gives the standard
Gaussian law, for which `κ⁻¹ = 1` is the smallest possible constant
(`TauCeti.Probability.logSobolevInequality_stdGaussian_iff`).

## References

* D. Bakry and M. Émery, *Diffusions hypercontractives*, Séminaire de probabilités (Strasbourg)
  **19** (1985), 177–206.
* S. G. Bobkov and M. Ledoux, *From Brunn–Minkowski to Brascamp–Lieb and to logarithmic Sobolev
  inequalities*, Geometric and Functional Analysis **10** (2000), 1028–1052.

The formal development follows that of the Poincaré inequality in
`TauCeti.Probability.Concentration.Poincare.StrongConvex`:
`StrongConvexOn.poincareInequality_tilted` and its specializations
`StrongConvexOn.poincareInequality_tilted_restrict` and
`StrongConvexOn.poincareInequality_gibbsMeasure`. That file is adapted from LML
(https://github.com/anhhuyalex/LML at commit 17b73482f81dcb13d3aa15f20212dd7fcdfef6e2), file
`LeanMachineLearning/ForMathlib/Probability/Moments/LogConcave/Poincare.lean`.
-/

public section

open Filter MeasureTheory Set TauCeti
open scoped ContDiff NNReal Topology

namespace StrongConvexOn

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E} {κ : ℝ} {V : E → ℝ}

section Tilted

variable [MeasurableSpace E] {ν : Measure E}

/-- The Prékopa–Leindler inequality at the weight `t / (1 + t)` for small `t > 0`, applied to
`(1 + t) g`, `0` and `g + t (‖∇g‖² + ε) / (2 κ)`. -/
private theorem eventually_integral_exp_rpow_le (hV : StrongConvexOn s κ V) (hκ : 0 < κ)
    (hν : ∀ ⦃θ : ℝ⦄, 0 ≤ θ → θ ≤ 1 → ν.HasPrekopaLeindler θ) (hs : ∀ᵐ x ∂ν, x ∈ s)
    [IsProbabilityMeasure (ν.tilted fun x ↦ -V x)] {g : E → ℝ} (hg : Differentiable ℝ g)
    {L : ℝ} (hL : ∀ x, ‖fderiv ℝ g x‖ ≤ L) (huc : UniformContinuous fun x ↦ ‖fderiv ℝ g x‖)
    {ε : ℝ} (hε : 0 < ε) (hint : ∀ t : ℝ, Integrable (fun x ↦
      Real.exp (g x + t * ((‖fderiv ℝ g x‖ ^ 2 + ε) / (2 * κ)))) (ν.tilted fun x ↦ -V x)) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ),
      (∫ x, Real.exp (g x + t * g x) ∂ν.tilted fun x ↦ -V x) ^ (1 + t)⁻¹ ≤
        ∫ x, Real.exp (g x + t * ((‖fderiv ℝ g x‖ ^ 2 + ε) / (2 * κ)))
          ∂ν.tilted fun x ↦ -V x := by
  -- The increments of `g` are controlled with the quadratic penalty `κ / (2 t) ‖x - z‖²`.
  have hc : Tendsto (fun t : ℝ ↦ κ / 2 * t⁻¹) (𝓝[>] 0) atTop :=
    tendsto_inv_nhdsGT_zero.const_mul_atTop (by positivity)
  filter_upwards [hc.eventually
    (hg.eventually_norm_sub_le_of_uniformContinuous_norm_fderiv hL huc hε),
    self_mem_nhdsWithin] with t ht ht₀
  have ht₀ : 0 < t := ht₀
  have hθ : 1 - t / (1 + t) = (1 + t)⁻¹ := by field_simp; ring
  have hPL := hV.integral_exp_rpow_mul_integral_exp_rpow_le
    (hν (θ := t / (1 + t)) (by positivity) (div_le_one_of_le₀ (by linarith) (by positivity)))
    (by positivity) (div_le_one_of_le₀ (by linarith) (by positivity)) hs
    (u := fun x ↦ g x + t * g x) (v := fun _ ↦ 0) (hint t) fun x _ y _ ↦ by
      have hinc := (le_abs_self _).trans (ht x ((1 - t / (1 + t)) • x + (t / (1 + t)) • y))
      have hxz : ‖x - ((1 - t / (1 + t)) • x + (t / (1 + t)) • y)‖ = t / (1 + t) * ‖x - y‖ := by
        simpa only [AffineMap.lineMap_apply_module, dist_eq_norm,
          Real.norm_of_nonneg (show 0 ≤ t / (1 + t) by positivity)] using
          dist_left_lineMap x y (t / (1 + t))
      rw [hxz] at hinc
      rw [hθ] at hinc ⊢
      generalize (1 + t)⁻¹ • x + (t / (1 + t)) • y = z at hinc ⊢
      have h₁ : (1 + t)⁻¹ * (g x + t * g x) = g x := by field_simp
      have h₂ : (‖fderiv ℝ g z‖ ^ 2 + ε) / (4 * (κ / 2 * t⁻¹)) =
          t * ((‖fderiv ℝ g z‖ ^ 2 + ε) / (2 * κ)) := by field_simp; ring
      have h₃ : κ / 2 * t⁻¹ * (t / (1 + t) * ‖x - y‖) ^ 2 =
          (1 + t)⁻¹ * (t / (1 + t)) * (κ / 2 * ‖x - y‖ ^ 2) := by field_simp
      rw [h₂, h₃] at hinc
      rw [h₁]
      linarith
  simpa [hθ] using hPL

variable [OpensMeasurableSpace E]

/-- **Exponential integrability of Lipschitz functions.** Let the measure `ν` with the
Prékopa–Leindler property at the weight `1 / 2` be carried by `s`, and let `V` be `κ`-strongly
convex on `s` with `κ > 0`. Every real exponential moment of a Lipschitz function is finite under
the tilted measure with density proportional to `exp (-V)` against `ν`. The space may be
infinite-dimensional. -/
theorem integrable_exp_mul_tilted_of_lipschitzWith (hV : StrongConvexOn s κ V) (hκ : 0 < κ)
    (hν : ν.HasPrekopaLeindler 2⁻¹) (hs : ∀ᵐ x ∂ν, x ∈ s) {g : E → ℝ} {K : ℝ≥0}
    (hg : LipschitzWith K g) (t : ℝ) :
    Integrable (fun x ↦ Real.exp (t * g x)) (ν.tilted fun x ↦ -V x) := by
  rcases eq_zero_or_isProbabilityMeasure (ν.tilted fun x ↦ -V x) with h0 | _
  · simp [h0]
  have hgc := hg.continuous
  -- Exponentials of continuous functions that are bounded above are integrable.
  have hint {u : E → ℝ} (hu : Continuous u) {b : ℝ} (hb : ∀ x, u x ≤ b) :
      Integrable (fun x ↦ Real.exp (u x)) (ν.tilted fun x ↦ -V x) := by
    simpa only [one_mul] using
      ProbabilityTheory.integrable_exp_mul_of_le 1 b zero_le_one hu.aemeasurable (.of_forall hb)
  -- Prékopa–Leindler for `t g` cut off at `n`, `-t g` cut off at `0`, and a constant.
  have hPL (n : ℕ) := hV.integral_exp_rpow_mul_integral_exp_rpow_le hν (by norm_num) (by norm_num)
    hs (u := fun x ↦ min (t * g x) n) (v := fun x ↦ min (-(t * g x)) 0)
    (w := fun _ ↦ (|t| * K) ^ 2 / (2 * κ)) (integrable_const _) fun x _ y _ ↦ by
      have hinc : t * g x - t * g y ≤ |t| * K * ‖x - y‖ := by
        rw [← mul_sub, mul_assoc]
        refine (le_abs_self _).trans ?_
        rw [abs_mul]
        gcongr
        simpa only [dist_eq_norm, Real.norm_eq_abs] using hg.dist_le_mul x y
      have hsq : |t| * K * ‖x - y‖ / 2 ≤
          (|t| * K) ^ 2 / (2 * κ) + κ / 8 * ‖x - y‖ ^ 2 := by
        have h : 0 ≤ (2 * (|t| * K) - κ * ‖x - y‖) ^ 2 / (8 * κ) := by positivity
        field_simp at h ⊢
        linarith
      have h₁ := min_le_left (t * g x) (n : ℝ)
      have h₂ := min_le_left (-(t * g y)) 0
      norm_num
      linarith
  have hpos := integral_exp_pos (hint (u := fun x ↦ min (-(t * g x)) 0) (by fun_prop)
    fun x ↦ min_le_right _ _)
  -- The bound does not depend on `n`, so Fatou's lemma applies.
  refine integrable_of_tendsto_of_integral_le (l := atTop)
    (F := fun (n : ℕ) x ↦ Real.exp (min (t * g x) n))
    (.of_forall fun n ↦ hint (by fun_prop) fun x ↦ min_le_right _ _)
    (.of_forall fun _ ↦ .of_forall fun _ ↦ (Real.exp_pos _).le)
    (.of_forall fun x ↦ tendsto_const_nhds.congr' ?_) (.of_forall fun n ↦ ?_)
    (D := (Real.exp ((|t| * K) ^ 2 / (2 * κ)) / (∫ x, Real.exp (min (-(t * g x)) 0)
      ∂ν.tilted fun x ↦ -V x) ^ (2⁻¹ : ℝ)) ^ (2 : ℝ))
  · filter_upwards [eventually_ge_atTop ⌈t * g x⌉₊] with n hn
    rw [min_eq_left (Nat.ceil_le.1 hn)]
  · have h := hPL n
    rw [integral_const, probReal_univ, one_smul, ← le_div_iff₀ (by positivity),
      show (1 : ℝ) - 2⁻¹ = 2⁻¹ by norm_num] at h
    rwa [Real.rpow_inv_le_iff_of_pos (integral_nonneg fun _ ↦ (Real.exp_pos _).le)
      (by positivity) two_pos] at h

/-- **The exponential form of the Bakry–Émery inequality.** Let the measure `ν` with the
Prékopa–Leindler property be carried by `s`, let `V` be `κ`-strongly convex on `s` with `κ > 0`, and
let `π` be the tilted measure with density proportional to `exp (-V)` against `ν`. If `g` is
differentiable, and `‖∇g‖` is bounded and uniformly continuous, then
`Ent_π(exp g) ≤ (2 κ)⁻¹ ∫ ‖∇g‖² exp g dπ`. The function `g` may be unbounded: `exp g` is integrable
because `g` is Lipschitz (`StrongConvexOn.integrable_exp_mul_tilted_of_lipschitzWith`). The space
may be infinite-dimensional. The function `exp (-V)` is not assumed to be integrable: if it is not,
`π` is zero. -/
theorem entropy_tilted_exp_le (hV : StrongConvexOn s κ V) (hκ : 0 < κ)
    (hν : ∀ ⦃θ : ℝ⦄, 0 ≤ θ → θ ≤ 1 → ν.HasPrekopaLeindler θ) (hs : ∀ᵐ x ∂ν, x ∈ s)
    {g : E → ℝ} (hg : Differentiable ℝ g) {L : ℝ} (hL : ∀ x, ‖fderiv ℝ g x‖ ≤ L)
    (huc : UniformContinuous fun x ↦ ‖fderiv ℝ g x‖) :
    (ν.tilted fun x ↦ -V x).entropy (fun x ↦ Real.exp (g x)) ≤
      (2 * κ)⁻¹ * ∫ x, ‖fderiv ℝ g x‖ ^ 2 * Real.exp (g x) ∂ν.tilted fun x ↦ -V x := by
  rcases eq_zero_or_isProbabilityMeasure (ν.tilted fun x ↦ -V x) with h0 | _
  · simp [h0]
  have hgc := hg.continuous
  have hDc := huc.continuous
  -- The function `g` is Lipschitz, so all its exponential moments are finite.
  have hmul := hV.integrable_exp_mul_tilted_of_lipschitzWith hκ
    (hν (by norm_num) (by norm_num)) hs (lipschitzWith_of_nnNorm_fderiv_le hg
      fun x ↦ NNReal.le_toNNReal_of_coe_le (hL x))
  have hexp : Integrable (fun x ↦ Real.exp (g x)) (ν.tilted fun x ↦ -V x) := by
    simpa only [one_mul] using hmul 1
  have hsq : Integrable (fun x ↦ ‖fderiv ℝ g x‖ ^ 2 * Real.exp (g x)) (ν.tilted fun x ↦ -V x) :=
    hexp.bdd_mul (c := L ^ 2) (hDc.pow 2).aestronglyMeasurable (.of_forall fun x ↦ by
      rw [norm_pow, norm_norm]
      gcongr
      exact hL x)
  -- The bound with an additional `ε`, which contributes `ε (2 κ)⁻¹ ∫ exp g`.
  have hε {ε : ℝ} (hε : 0 < ε) : (ν.tilted fun x ↦ -V x).entropy (fun x ↦ Real.exp (g x)) ≤
      (2 * κ)⁻¹ * ∫ x, ‖fderiv ℝ g x‖ ^ 2 * Real.exp (g x) ∂ν.tilted (fun x ↦ -V x) +
        ε * ((2 * κ)⁻¹ * ∫ x, Real.exp (g x) ∂ν.tilted fun x ↦ -V x) := by
    have hG (t : ℝ) : Integrable (fun x ↦
        Real.exp (g x + t * ((‖fderiv ℝ g x‖ ^ 2 + ε) / (2 * κ)))) (ν.tilted fun x ↦ -V x) := by
      refine integrable_exp_of_ae_le_add (by fun_prop) hexp (|t| * ((L ^ 2 + ε) / (2 * κ)))
        (.of_forall fun x ↦ ?_)
      gcongr
      exacts [le_abs_self t, hL x]
    refine (Measure.entropy_exp_le_of_frequently_rpow_le
      (.of_forall fun t ↦ by simpa only [one_add_mul] using hmul (1 + t))
      (.of_forall hG)
      (hV.eventually_integral_exp_rpow_le hκ hν hs hg hL huc hε hG).frequently).trans_eq ?_
    rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
      ← integral_add (hsq.const_mul _) ((hexp.const_mul _).const_mul _)]
    congr with x
    field_simp
  exact le_of_forall_pos_le_add_smul (𝕜 := ℝ)
    (z := (2 * κ)⁻¹ * ∫ x, Real.exp (g x) ∂ν.tilted fun x ↦ -V x) fun _ ↦ hε

/-- The logarithmic Sobolev inequality for a continuously differentiable function with compact
support, the square being shifted by a constant `a > 0`. -/
private theorem entropy_sq_add_le (hV : StrongConvexOn s κ V) (hκ : 0 < κ)
    (hν : ∀ ⦃θ : ℝ⦄, 0 ≤ θ → θ ≤ 1 → ν.HasPrekopaLeindler θ) (hs : ∀ᵐ x ∂ν, x ∈ s)
    {f : E → ℝ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) {a : ℝ} (ha : 0 < a) :
    (ν.tilted fun x ↦ -V x).entropy (fun x ↦ f x ^ 2 + a) ≤
      2 * κ⁻¹ * ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂ν.tilted fun x ↦ -V x := by
  have hpos (x : E) : 0 < f x ^ 2 + a := by positivity
  have hfa : ContDiff ℝ 1 fun x ↦ f x ^ 2 + a := by fun_prop
  -- Apply the exponential form to `g = log (f² + a)`, whose derivative has compact support.
  have hg : ContDiff ℝ 1 fun x ↦ Real.log (f x ^ 2 + a) := hfa.log fun x ↦ (hpos x).ne'
  have hD (x : E) : fderiv ℝ (fun x ↦ Real.log (f x ^ 2 + a)) x =
      (f x ^ 2 + a)⁻¹ • (2 * f x) • fderiv ℝ f x := by
    rw [fderiv.log (hfa.differentiable one_ne_zero x) (hpos x).ne', fderiv_add_const,
      fderiv_fun_pow 2 (hf.differentiable one_ne_zero x)]
    simp
  have hDc : HasCompactSupport (fderiv ℝ fun x ↦ Real.log (f x ^ 2 + a)) :=
    (hc.fderiv ℝ).mono fun x hx h ↦ hx (by simp [hD, h])
  have hDcont := hg.continuous_fderiv one_ne_zero
  obtain ⟨L, hL⟩ := hDc.exists_bound_of_continuous hDcont
  have hexp := hV.entropy_tilted_exp_le hκ hν hs (hg.differentiable one_ne_zero) hL
    (uniformContinuous_norm.comp (hDc.uniformContinuous_of_continuous hDcont))
  simp only [Real.exp_log (hpos _)] at hexp
  refine hexp.trans ?_
  have hint : Integrable (fun x ↦ ‖fderiv ℝ f x‖ ^ 2) (ν.tilted fun x ↦ -V x) :=
    ((hf.continuous_fderiv one_ne_zero).norm.memLp_of_hasCompactSupport
      (hc.fderiv ℝ).norm).integrable_sq
  rw [← integral_const_mul, ← integral_const_mul]
  refine integral_mono_of_nonneg (.of_forall fun x ↦ by positivity) (hint.const_mul _)
    (.of_forall fun x ↦ ?_)
  -- Pointwise, `‖∇g‖² (f² + a) = 4 f² ‖∇f‖² / (f² + a) ≤ 4 ‖∇f‖²`.
  have hle : f x ^ 2 / (f x ^ 2 + a) ≤ 1 := div_le_one_of_le₀ (by linarith) (hpos x).le
  calc (2 * κ)⁻¹ * (‖fderiv ℝ (fun x ↦ Real.log (f x ^ 2 + a)) x‖ ^ 2 * (f x ^ 2 + a))
      = 2 * κ⁻¹ * ‖fderiv ℝ f x‖ ^ 2 * (f x ^ 2 / (f x ^ 2 + a)) := by
        have := (hpos x).ne'
        simp only [hD, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
        field_simp
    _ ≤ 2 * κ⁻¹ * ‖fderiv ℝ f x‖ ^ 2 := mul_le_of_le_one_right (by positivity) hle

variable [FiniteDimensional ℝ E]

/-- **The Bakry–Émery logarithmic Sobolev inequality**, relative to a reference measure `ν` with
the Prékopa–Leindler property: if `ν` is carried by `s` and `V` is `κ`-strongly convex on `s` with
`κ > 0`, then the tilted measure with density proportional to `exp (-V)` satisfies the logarithmic
Sobolev inequality with constant `κ⁻¹`. The function `exp (-V)` is not assumed to be integrable: if
it is not, the tilted measure is zero. -/
theorem logSobolevInequality_tilted (hV : StrongConvexOn s κ V) (hκ : 0 < κ)
    (hν : ∀ ⦃θ : ℝ⦄, 0 ≤ θ → θ ≤ 1 → ν.HasPrekopaLeindler θ) (hs : ∀ᵐ x ∂ν, x ∈ s) :
    (ν.tilted fun x ↦ -V x).LogSobolevInequality κ⁻¹ := by
  rw [Measure.logSobolevInequality_iff_forall_hasCompactSupport]
  intro f hf hc
  have hf₁ : ContDiff ℝ 1 f := hf.of_le (by simp)
  obtain ⟨M, hM⟩ := hc.exists_bound_of_continuous hf.continuous
  -- Let the shift `a` of the square tend to zero.
  have hlim := (ν.tilted fun x ↦ -V x).tendsto_entropy_add_const (f := fun x ↦ f x ^ 2)
    (hf.continuous.pow 2).aestronglyMeasurable (M := M ^ 2) (.of_forall fun x ↦ by
      rw [abs_pow]
      gcongr
      exact hM x)
  exact le_of_tendsto (hlim.mono_left (nhdsWithin_le_nhds (s := Ioi 0)))
    (eventually_mem_nhdsWithin.mono fun a ha ↦ hV.entropy_sq_add_le hκ hν hs hf₁ hc ha)

end Tilted

/-- **The logarithmic Sobolev inequality for a strongly convex potential on a convex set.** If `V`
is `κ`-strongly convex on `s` with `κ > 0`, then the probability measure on `s` with density
proportional to `exp (-V)` satisfies the logarithmic Sobolev inequality with constant `κ⁻¹`. When
`s` is null this measure is zero. -/
theorem logSobolevInequality_tilted_restrict [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] (hV : StrongConvexOn s κ V) (hκ : 0 < κ) (ρ : Measure E) [ρ.IsAddHaarMeasure] :
    ((ρ.restrict s).tilted fun x ↦ -V x).LogSobolevInequality κ⁻¹ := by
  refine hV.logSobolevInequality_tilted hκ (fun θ hθ₀ hθ₁ ↦ ?_)
    (ae_restrict_mem₀ (hV.1.nullMeasurableSet ρ))
  -- A convex set differs from its interior by a null set.
  rw [hV.1.restrict_eq_restrict_interior ρ]
  exact (Measure.hasPrekopaLeindler_of_isAddHaarMeasure ρ hθ₀ hθ₁).restrict hθ₀ hθ₁
    measurableSet_interior hV.1.interior

/-- **The Bakry–Émery criterion.** The Gibbs law of a `κ`-strongly convex potential with `κ > 0`
satisfies the logarithmic Sobolev inequality with constant `κ⁻¹`. -/
theorem logSobolevInequality_gibbsMeasure {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
    [(volume : Measure E).IsAddHaarMeasure] {κ : ℝ} {V : E → ℝ}
    (hV : StrongConvexOn univ κ V) (hκ : 0 < κ) :
    (gibbsMeasure V).LogSobolevInequality κ⁻¹ := by
  simpa only [Measure.restrict_univ, gibbsMeasure_def] using
    hV.logSobolevInequality_tilted_restrict hκ volume

end StrongConvexOn
