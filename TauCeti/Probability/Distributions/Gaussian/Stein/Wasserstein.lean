/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic
public import TauCeti.Probability.Distributions.Gaussian.Stein.Solution
import TauCeti.Analysis.Calculus.MeanValue.Quadratic
import TauCeti.Analysis.Calculus.FDeriv.Remainder
import TauCeti.Analysis.Calculus.Taylor.LipschitzDeriv
import TauCeti.MeasureTheory.Function.ConditionalExpectation
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Gaussian.Real
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein
import TauCeti.Probability.Distributions.Gaussian.Integrable
import TauCeti.Probability.Distributions.Gaussian.Stein.Bounds
import TauCeti.Probability.Distributions.Gaussian.Stein.Derivative
import TauCeti.Probability.Distributions.Gaussian.Stein.SecondDerivative
import TauCeti.Probability.Moments.Variance

/-!
# The Wasserstein distance to the standard normal law through the Stein class

Let `γ = gaussianReal 0 1`. The *Stein class* `TauCeti.Probability.steinClass` is the set of
differentiable `f : ℝ → ℝ` with `|f| ≤ 1`, `|f′| ≤ √(2/π)` and `f′` `2`-Lipschitz. By the bounds
on the Stein solution, it contains the solution `f_h` of the Stein equation
`f′(w) - w f(w) = h(w) - ∫ h dγ` for every `1`-Lipschitz `h`.

Integrating the Stein equation against a law `μ` turns `∫ h dμ - ∫ h dγ` into the integral of the
Stein operator `f ↦ f′(x) - x f(x)` applied to `f_h`. Combined with the Kantorovich–Rubinstein
duality, this bounds the `1`-Wasserstein distance from `μ` to `γ` by the supremum, over the Stein
class, of `|∫ (f′(x) - x f(x)) dμ(x)|`. This is the form in which Stein's method bounds the
distance to the normal law: a normal approximation theorem in `W₁` only has to control the
Stein operator, uniformly over a class of functions with explicit bounds.

The bound needs no moment hypothesis on `μ`. If `μ` has no finite first moment, the supremum is
infinite: the truncations `x ↦ min |x| n` are `1`-Lipschitz and bounded, so their integrals
against `μ` are controlled by the supremum, while they increase to `∫ |x| dμ = ∞`.

## Main definitions

* `TauCeti.Probability.steinClass`: differentiable `f` with `|f| ≤ 1`, `|f′| ≤ √(2/π)` and
  `f′` `2`-Lipschitz.

## Main results

* `TauCeti.Probability.abs_sub_sub_mul_deriv_le_sq`: the first-order Taylor remainder of a
  function in the Stein class is at most the square of the increment.
* `TauCeti.Probability.integrable_deriv_comp_of_mem_steinClass`,
  `TauCeti.Probability.integrable_mul_comp_of_mem_steinClass`: for `f` in the Stein class,
  `f′(Y)` is integrable for a finite measure, and `X f(Y)` is integrable for integrable `X`.
* `TauCeti.Probability.integral_mul_deriv_comp_eq_condExp_of_mem_steinClass`: for `f` in the Stein
  class and `W` measurable with respect to `m`, `E[S f′(W)] = E[E[S | m] f′(W)]`.
* `TauCeti.Probability.abs_integral_deriv_comp_mul_le_of_mem_steinClass`: for `f` in the Stein
  class and integrable `Z`, `|∫ f′(W) Z| ≤ √(2/π) ∫ |Z|`.
* `TauCeti.Probability.abs_integral_deriv_mul_sub_le_of_mem_steinClass`: for `f` in the Stein
  class, `|E[f′(W) (E Y - Y)]| ≤ √(2/π) √(Var Y)`.
* `TauCeti.Probability.steinSolution_mem_steinClass`: the Stein solution of a `1`-Lipschitz test
  function lies in the Stein class.
* `TauCeti.Probability.abs_sub_sub_mul_deriv_le_of_mem_steinClass`: Taylor's formula on the Stein
  class, `|f(y) - f(x) - (y - x) f′(x)| ≤ (y - x)²`.
* `TauCeti.Probability.abs_integral_sub_mul_sub_sq_mul_deriv_le_of_mem_steinClass`: the
  second-order Taylor formula for an antiderivative `F` of `f`,
  `|F(y) - F(x) - (y - x) f(x) - (y - x)² f′(x) / 2| ≤ |y - x|³ / 3`.
* `TauCeti.Probability.integral_stein_steinSolution`: for continuous `h` integrable against `γ`
  and against a probability measure `μ`, `∫ (f_h′(x) - x f_h(x)) dμ(x) = ∫ h dμ - ∫ h dγ`.
* `TauCeti.Probability.iSup_steinClass_eq_top_of_not_hasFiniteMoment`: without a finite first
  moment, the supremum of the Stein operator over the Stein class is infinite.
* `TauCeti.Probability.wassersteinEDist_le_iSup_steinClass`: for every probability measure `μ`
  on `ℝ`, `W₁(μ, γ) ≤ ⨆ f ∈ steinClass, |∫ (f′(x) - x f(x)) dμ(x)|`.
* `TauCeti.Probability.wassersteinEDist_map_le_of_abs_integral_stein_le`: the same bound for the
  law of a random variable `W`, `W₁(law of W, γ) ≤ C` once `|E[f′(W) - W f(W)]| ≤ C` on the
  Stein class.

## Implementation notes

The class here bounds `f` by `1` and asks `f′` to be `2`-Lipschitz, where Ross bounds `f` and
`f''` by `2`: the bound `|f_h| ≤ ‖h′‖` is Daly's sharper one, and a `2`-Lipschitz derivative
is what the Taylor expansions of Stein's method use, with no second derivative needed.

## References

* N. Ross, *Fundamentals of Stein's method*, Probability Surveys 8 (2011), 210–293,
  Theorem 3.1.
* F. Daly, *Upper bounds for Stein-type operators*, Electronic Journal of Probability 13 (2008),
  566–587, (1.6) and Theorem 1.1.
-/

public section

open MeasureTheory ProbabilityTheory Real
open scoped NNReal ENNReal

namespace TauCeti.Probability

/-- The **Stein class** of the standard normal law: the differentiable `f : ℝ → ℝ` with
`|f| ≤ 1`, `|f′| ≤ √(2/π)` and `f′` `2`-Lipschitz. It contains the Stein solution of every
`1`-Lipschitz test function. -/
def steinClass : Set (ℝ → ℝ) :=
  {f | Differentiable ℝ f ∧ (∀ x, |f x| ≤ 1) ∧ (∀ x, |deriv f x| ≤ √(2 / π)) ∧
    LipschitzWith 2 (deriv f)}

@[simp]
theorem mem_steinClass {f : ℝ → ℝ} :
    f ∈ steinClass ↔ Differentiable ℝ f ∧ (∀ x, |f x| ≤ 1) ∧
      (∀ x, |deriv f x| ≤ √(2 / π)) ∧ LipschitzWith 2 (deriv f) := by
  rw [steinClass]
  exact Iff.rfl

/-- The first-order Taylor remainder of a function in the Stein class is at most the square of
the increment: `|f (x + h) - f x - h f′(x)| ≤ h²`, since `f′` is `2`-Lipschitz. -/
theorem abs_sub_sub_mul_deriv_le_sq {f : ℝ → ℝ} (hf : f ∈ steinClass) (x h : ℝ) :
    |f (x + h) - f x - h * deriv f x| ≤ h ^ 2 := by
  obtain ⟨hfd, -, -, hf3⟩ := mem_steinClass.1 hf
  -- `f′`, as a continuous linear map `ℝ →L[ℝ] ℝ`, is `2`-Lipschitz, so the quadratic mean value
  -- inequality bounds the Taylor remainder by `(2 / 2) h²`
  have hlip : LipschitzWith 2 fun w => ContinuousLinearMap.toSpanSingleton ℝ (deriv f w) := by
    simpa [Function.comp_def] using
      (ContinuousLinearMap.toSpanSingletonLIE ℝ ℝ).isometry.lipschitzWith.comp hf3
  have hR := convex_univ.norm_image_sub_sub_le_of_lipschitzOnWith
    (fun w _ => (hfd w).hasDerivAt.hasFDerivAt.hasFDerivWithinAt) hlip.lipschitzOnWith
    (Set.mem_univ x) (Set.mem_univ x) (Set.mem_univ (x + h))
  simp only [add_sub_cancel_left, sub_self, norm_zero, zero_add,
    ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, NNReal.coe_ofNat] at hR
  rw [← Real.norm_eq_abs]
  refine hR.trans_eq ?_
  rw [Real.norm_eq_abs, mul_assoc, abs_mul_abs_self]
  ring

/-- The derivative of a function in the Stein class is bounded by `√(2/π)`, so its composite
with an almost everywhere measurable `Y` is integrable for a finite measure. -/
theorem integrable_deriv_comp_of_mem_steinClass {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {f : ℝ → ℝ} (hf : f ∈ steinClass) {Y : Ω → ℝ}
    (hY : AEMeasurable Y P) :
    Integrable (fun ω => deriv f (Y ω)) P := by
  obtain ⟨-, -, hf2, hf3⟩ := mem_steinClass.1 hf
  exact .of_bound (hf3.continuous.comp_aestronglyMeasurable hY.aestronglyMeasurable) √(2 / π)
    (.of_forall fun ω => hf2 (Y ω))

/-- A function in the Stein class is bounded by `1`, so `X f(Y)` is integrable for integrable `X`
and almost everywhere measurable `Y`. -/
theorem integrable_mul_comp_of_mem_steinClass {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {f : ℝ → ℝ} (hf : f ∈ steinClass) {X Y : Ω → ℝ} (hX : Integrable X P)
    (hY : AEMeasurable Y P) :
    Integrable (fun ω => X ω * f (Y ω)) P := by
  obtain ⟨hfd, hf1, -, -⟩ := mem_steinClass.1 hf
  exact hX.mul_bdd (hfd.continuous.comp_aestronglyMeasurable hY.aestronglyMeasurable)
    (.of_forall fun ω => (Real.norm_eq_abs _).trans_le (hf1 _))

/-- **Conditioning in Stein's method.** For `f` in the Stein class and `W` measurable with respect
to a σ-algebra `m`, `f′(W)` is `m`-measurable and bounded, so it does not distinguish an integrable
`S` from its conditional expectation: `E[S f′(W)] = E[E[S | m] f′(W)]`. -/
theorem integral_mul_deriv_comp_eq_condExp_of_mem_steinClass {Ω : Type*} {m mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {f : ℝ → ℝ} (hf : f ∈ steinClass) (hm : m ≤ mΩ) [SigmaFinite (P.trim hm)]
    {W S : Ω → ℝ} (hW : AEStronglyMeasurable[m] W P) (hS : Integrable S P) :
    ∫ ω, S ω * deriv f (W ω) ∂P = ∫ ω, P[S | m] ω * deriv f (W ω) ∂P := by
  obtain ⟨-, -, hf2, hf3⟩ := mem_steinClass.1 hf
  have hd := hf3.continuous.comp_aestronglyMeasurable hW
  have h := TauCeti.MeasureTheory.integral_condExp_smul hm hS hd
    (hS.mul_bdd (hd.mono hm) (.of_forall fun ω => (Real.norm_eq_abs _).trans_le (hf2 (W ω))))
  simp only [smul_eq_mul] at h
  exact h.symm

/-- For `f` in the Stein class, `|f′| ≤ √(2/π)` gives `|∫ f′(W) Z| ≤ √(2/π) ∫ |Z|` for every
integrable `Z`. -/
theorem abs_integral_deriv_comp_mul_le_of_mem_steinClass {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {f : ℝ → ℝ} (hf : f ∈ steinClass) (W : Ω → ℝ) {Z : Ω → ℝ}
    (hZ : Integrable Z P) :
    |∫ ω, deriv f (W ω) * Z ω ∂P| ≤ √(2 / π) * ∫ ω, |Z ω| ∂P := by
  obtain ⟨-, -, hd, -⟩ := mem_steinClass.1 hf
  rw [← integral_const_mul]
  refine abs_integral_le_integral_abs.trans (integral_mono_of_nonneg
    (.of_forall fun ω => abs_nonneg _) (hZ.abs.const_mul _) (.of_forall fun ω => ?_))
  dsimp only
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (hd _) (abs_nonneg _)

/-- **The variance term of Stein's method.** For `f` in the Stein class and a square-integrable
`Y`, `|E[f′(W) (E Y - Y)]| ≤ √(2/π) √(Var Y)`, since `|f′| ≤ √(2/π)` and the mean absolute
deviation of `Y` is at most its standard deviation. -/
theorem abs_integral_deriv_mul_sub_le_of_mem_steinClass {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {f : ℝ → ℝ} (hf : f ∈ steinClass) (W : Ω → ℝ)
    {Y : Ω → ℝ} (hY : MemLp Y 2 P) :
    |∫ ω, deriv f (W ω) * (P[Y] - Y ω) ∂P| ≤ √(2 / π) * √(variance Y P) := by
  refine (abs_integral_deriv_comp_mul_le_of_mem_steinClass hf W (Z := fun ω => P[Y] - Y ω)
    ((integrable_const _).sub (hY.integrable one_le_two))).trans ?_
  simp_rw [abs_sub_comm _ (Y _)]
  gcongr
  exact integral_abs_sub_integral_le_sqrt_variance hY

/-- The Stein solution of a `1`-Lipschitz test function lies in the Stein class. See Ross,
Lemma 2.5, and Daly, (1.6) and Theorem 1.1. -/
theorem steinSolution_mem_steinClass {h : ℝ → ℝ} (hh : LipschitzWith 1 h) :
    steinSolution h ∈ steinClass := by
  refine mem_steinClass.2 ⟨differentiable_steinSolution
    (IsGaussian.integrable_of_lipschitzWith hh) hh.continuous, fun w => ?_, fun w => ?_, ?_⟩
  · simpa using abs_steinSolution_le hh w
  · simpa using abs_deriv_steinSolution_le hh w
  · simpa using lipschitzWith_deriv_steinSolution hh

/-- **Taylor's formula on the Stein class.** The derivative of a function of the Stein class is
`2`-Lipschitz, so its first-order Taylor remainder is at most the square of the increment:
`|f(y) - f(x) - (y - x) f′(x)| ≤ (y - x)²`. This is the expansion that Stein's method applies to
sums of random variables. -/
theorem abs_sub_sub_mul_deriv_le_of_mem_steinClass {f : ℝ → ℝ} (hf : f ∈ steinClass) (x y : ℝ) :
    |f y - f x - (y - x) * deriv f x| ≤ (y - x) ^ 2 := by
  obtain ⟨hd, -, -, hL⟩ := mem_steinClass.1 hf
  -- on `ℝ`, `fderiv ℝ f a = toSpanSingleton ℝ (deriv f a)`, and `toSpanSingleton` is an isometry
  have hfd (a b : ℝ) : ‖fderiv ℝ f a - fderiv ℝ f b‖ = |deriv f a - deriv f b| := by
    simp only [← toSpanSingleton_deriv, ← ContinuousLinearMap.toSpanSingleton_sub,
      ContinuousLinearMap.norm_toSpanSingleton, Real.norm_eq_abs]
  have h := TauCeti.norm_add_sub_sub_fderiv_le_integral (f := f) x (y - x) (φ := fun t => 2 * t)
    (fun w _ => hd _) (fun a _ b _ hab => by linarith) fun w _ => by
      rw [hfd, ← Real.dist_eq]
      simpa using hL.dist_le_mul (x + w) x
  -- the remainder in terms of `deriv`, and the integral of the bound `2 t` up to `|y - x|`
  have hrem : f (x + (y - x)) - f x - fderiv ℝ f x (y - x) = f y - f x - (y - x) * deriv f x := by
    rw [add_sub_cancel, ← toSpanSingleton_deriv, ContinuousLinearMap.toSpanSingleton_apply,
      smul_eq_mul]
  have hint : ∫ t in (0 : ℝ)..‖y - x‖, 2 * t = (y - x) ^ 2 := by
    rw [intervalIntegral.integral_const_mul, integral_id, Real.norm_eq_abs, sq_abs]
    ring
  rw [hrem, hint, Real.norm_eq_abs] at h
  exact h

/-- **Second-order Taylor's formula on the Stein class**, for an antiderivative of `f`: with
`F(w) = ∫₀ʷ f`, `|F(y) - F(x) - (y - x) f(x) - (y - x)² f′(x) / 2| ≤ |y - x|³ / 3`. The left side
is the integral from `x` to `y` of the first-order Taylor remainder of `f`, which is at most
`(t - x)²`. Stein's method of exchangeable pairs applies it to the antisymmetric function
`F(W′) - F(W)`. -/
theorem abs_integral_sub_mul_sub_sq_mul_deriv_le_of_mem_steinClass {f : ℝ → ℝ}
    (hf : f ∈ steinClass) (x y : ℝ) :
    |(∫ t in x..y, f t) - (y - x) * f x - (y - x) ^ 2 / 2 * deriv f x| ≤ |y - x| ^ 3 / 3 := by
  obtain ⟨hfd, -, -, hL⟩ := mem_steinClass.1 hf
  -- the second-order Taylor residual of `r ↦ ∫ₓʳ f`, whose second derivative `f′` is
  -- `2`-Lipschitz, is at most `2 |y - x|³ / 6`
  have h := TauCeti.norm_sub_sub_smul_sub_smul_le_of_lipschitzOnWith (a := min x y)
    (b := max x y) (w := fun r => ∫ t in x..r, f t) (w' := f) (w'' := deriv f) (M := 2)
    (fun r _ => (hfd.continuous.integral_hasStrictDerivAt x r).hasDerivAt.hasDerivWithinAt)
    (fun r _ => (hfd r).hasDerivAt.hasDerivWithinAt) hL.lipschitzOnWith
    ⟨min_le_left x y, le_max_left x y⟩ ⟨min_le_right x y, le_max_right x y⟩
  simp only [intervalIntegral.integral_same, sub_zero, smul_eq_mul, Real.norm_eq_abs,
    NNReal.coe_ofNat] at h
  exact h.trans_eq (by ring)

/-- **The integrated Stein equation.** For a continuous `h` integrable against both the standard
normal law and a probability measure `μ`, the Stein operator applied to the Stein solution `f_h`
integrates against `μ` to `∫ h dμ - ∫ h dγ`. -/
theorem integral_stein_steinSolution {h : ℝ → ℝ} (hh : Integrable h (gaussianReal 0 1))
    (hc : Continuous h) {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : Integrable h μ) :
    ∫ x, (deriv (steinSolution h) x - x * steinSolution h x) ∂μ =
      ∫ x, h x ∂μ - ∫ x, h x ∂gaussianReal 0 1 := by
  have hstein (x : ℝ) : deriv (steinSolution h) x - x * steinSolution h x =
      h x - ∫ y, h y ∂gaussianReal 0 1 := by
    rw [deriv_steinSolution hh hc.continuousAt]
    ring
  simp [hstein, integral_sub hμ (integrable_const _)]

/-- For a `1`-Lipschitz `h` integrable against a probability measure `μ`, the Stein solution `f_h`
bounds `∫ h dμ - ∫ h dγ` by the supremum of the Stein operator over the Stein class. -/
private theorem ofReal_integral_sub_integral_le_iSup_steinClass {h : ℝ → ℝ}
    (hh : LipschitzWith 1 h) {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : Integrable h μ) :
    ENNReal.ofReal (∫ x, h x ∂μ - ∫ x, h x ∂gaussianReal 0 1) ≤
      ⨆ f ∈ steinClass, ‖∫ x, (deriv f x - x * f x) ∂μ‖ₑ := by
  rw [← integral_stein_steinSolution (IsGaussian.integrable_of_lipschitzWith hh) hh.continuous hμ]
  exact (ofReal_le_eNorm _).trans <|
    le_iSup₂ (f := fun f _ => ‖∫ x, (deriv f x - x * f x) ∂μ‖ₑ) (steinSolution h)
      (steinSolution_mem_steinClass hh)

/-- The truncation `x ↦ min ‖x‖ n` of the norm bounds the integral of `‖x‖ₑ ⊓ n` against a
probability measure by the supremum of the Stein operator over the Stein class, up to the
constant `∫ |x| dγ`. -/
private theorem lintegral_enorm_inf_natCast_le_iSup_steinClass (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (n : ℕ) :
    ∫⁻ x, ‖x‖ₑ ⊓ n ∂μ ≤ (⨆ f ∈ steinClass, ‖∫ x, (deriv f x - x * f x) ∂μ‖ₑ) +
      ENNReal.ofReal (∫ x, ‖x‖ ∂gaussianReal 0 1) := by
  have hg : LipschitzWith 1 fun x : ℝ => min ‖x‖ (n : ℝ) := lipschitzWith_one_norm.min_const n
  set g : ℝ → ℝ := fun x => min ‖x‖ (n : ℝ)
  have hg0 (x : ℝ) : 0 ≤ g x := le_min (norm_nonneg x) n.cast_nonneg
  have hgμ : Integrable g μ := Integrable.of_bound hg.continuous.aestronglyMeasurable n
    (.of_forall fun x => by rw [Real.norm_of_nonneg (hg0 x)]; exact min_le_right _ _)
  have hgγ : Integrable g (gaussianReal 0 1) := IsGaussian.integrable_of_lipschitzWith hg
  have hnorm : Integrable (fun x : ℝ => ‖x‖) (gaussianReal 0 1) :=
    IsGaussian.integrable_of_lipschitzWith lipschitzWith_one_norm
  calc ∫⁻ x, ‖x‖ₑ ⊓ n ∂μ = ENNReal.ofReal (∫ x, g x ∂μ) := by
        rw [ofReal_integral_eq_lintegral_ofReal hgμ (.of_forall hg0)]
        refine lintegral_congr fun x => ?_
        simp [g, Real.eNorm_eq_ofReal_abs]
    _ = ENNReal.ofReal ((∫ x, g x ∂μ - ∫ x, g x ∂gaussianReal 0 1) +
          ∫ x, g x ∂gaussianReal 0 1) := by rw [sub_add_cancel]
    _ ≤ ENNReal.ofReal (∫ x, g x ∂μ - ∫ x, g x ∂gaussianReal 0 1) +
          ENNReal.ofReal (∫ x, g x ∂gaussianReal 0 1) := ENNReal.ofReal_add_le
    _ ≤ _ := by
      gcongr
      · exact ofReal_integral_sub_integral_le_iSup_steinClass hg hgμ
      · exact fun x => min_le_left _ _

/-- **Without a finite first moment, the Stein operator is unbounded on the Stein class.** If a
probability measure `μ` on `ℝ` has no finite first moment, then the supremum of
`|∫ (f′(x) - x f(x)) dμ(x)|` over the Stein class is infinite. -/
theorem iSup_steinClass_eq_top_of_not_hasFiniteMoment {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : ¬HasFiniteMoment 1 μ) :
    ⨆ f ∈ steinClass, ‖∫ x, (deriv f x - x * f x) ∂μ‖ₑ = ∞ := by
  by_contra hS
  refine hμ (hasFiniteMoment_iff_memLp_id.2 (memLp_one_iff_integrable.2
    ⟨aestronglyMeasurable_id, ?_⟩))
  -- the truncations `‖x‖ₑ ⊓ n` increase to `‖x‖ₑ`, so monotone convergence bounds `∫⁻ ‖x‖ₑ dμ`
  have hsup (x : ℝ) : ⨆ n : ℕ, ‖x‖ₑ ⊓ (n : ℝ≥0∞) = ‖x‖ₑ := by
    rw [← inf_iSup_eq, ENNReal.iSup_natCast, inf_top_eq]
  have hmono : Monotone fun (n : ℕ) (x : ℝ) => ‖x‖ₑ ⊓ (n : ℝ≥0∞) :=
    fun m n hmn x => inf_le_inf_left _ (Nat.cast_le.2 hmn)
  have hlint : ∫⁻ x, ‖x‖ₑ ∂μ = ⨆ n : ℕ, ∫⁻ x, ‖x‖ₑ ⊓ n ∂μ := by
    refine (lintegral_congr fun x => (hsup x).symm).trans ?_
    exact lintegral_iSup (fun n => measurable_eNorm.inf measurable_const) hmono
  rw [hasFiniteIntegral_def]
  simp only [id_eq, hlint]
  exact lt_of_le_of_lt (iSup_le (lintegral_enorm_inf_natCast_le_iSup_steinClass μ))
    (ENNReal.add_lt_top.2 ⟨lt_top_iff_ne_top.2 hS, ENNReal.ofReal_lt_top⟩)

/-- **The Wasserstein distance to the standard normal law through the Stein class.** For every
probability measure `μ` on `ℝ`, `W₁(μ, γ)` is at most the supremum over the Stein class of
`|∫ (f′(x) - x f(x)) dμ(x)|`. No moment hypothesis is needed: without a finite first moment the
right side is infinite. A variant of Ross, Theorem 3.1: the class here bounds `f` by `1` and asks
`f′` to be `2`-Lipschitz, where Ross bounds `f` and `f''` by `2`, so neither class contains the
other. -/
theorem wassersteinEDist_le_iSup_steinClass (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    wassersteinEDist 1 μ (gaussianReal 0 1) ≤
      ⨆ f ∈ steinClass, ‖∫ x, (deriv f x - x * f x) ∂μ‖ₑ := by
  by_cases hμ : HasFiniteMoment 1 μ
  · rw [wassersteinEDist_one_eq_iSup hμ (hasFiniteMoment_gaussianReal ENNReal.one_ne_top 0 1)]
    exact iSup₂_le fun h hh =>
      ofReal_integral_sub_integral_le_iSup_steinClass hh (hμ.integrable_of_lipschitzWith hh)
  · rw [iSup_steinClass_eq_top_of_not_hasFiniteMoment hμ]
    exact le_top

/-- **The Wasserstein distance from the law of a random variable to the standard normal law.**
If `|E[f′(W) - W f(W)]| ≤ C` for every `f` in the Stein class, then the law of `W` is within `C`
of the standard normal law in the `1`-Wasserstein distance. This is the form in which
`wassersteinEDist_le_iSup_steinClass` is applied to a random variable. -/
theorem wassersteinEDist_map_le_of_abs_integral_stein_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {W : Ω → ℝ} (hW : AEMeasurable W P) {C : ℝ}
    (h : ∀ f ∈ steinClass, |∫ ω, (deriv f (W ω) - W ω * f (W ω)) ∂P| ≤ C) :
    wassersteinEDist 1 (P.map W) (gaussianReal 0 1) ≤ ENNReal.ofReal C := by
  refine (wassersteinEDist_le_iSup_steinClass _).trans (iSup₂_le fun f hf => ?_)
  obtain ⟨hfd, -, -, hL⟩ := mem_steinClass.1 hf
  have hcont : Continuous fun x => deriv f x - x * f x :=
    hL.continuous.sub (continuous_id.mul hfd.continuous)
  rw [integral_map hW hcont.aestronglyMeasurable, Real.eNorm_eq_ofReal_abs]
  exact ENNReal.ofReal_le_ofReal (h f hf)

end TauCeti.Probability
