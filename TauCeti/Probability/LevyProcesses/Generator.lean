/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import TauCeti.Probability.InfinitelyDivisible.Gaussian
public import TauCeti.Probability.InfinitelyDivisible.Poisson
public import TauCeti.Probability.LevyProcesses.Triplet
import TauCeti.Analysis.Calculus.Deriv.Truncate
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear
import TauCeti.Analysis.Distribution.SchwartzSpace.Deriv
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Fourier.Multiplier.Measure
import TauCeti.Analysis.SpecialFunctions.Exp.Taylor
import TauCeti.Probability.InfinitelyDivisible.Existence

/-!
# The generator of a Lévy process

For a Lévy–Khintchine triplet `T = (b, σ², ν)` with truncation `y 1_{|y| ≤ 1}`, the **Lévy
generator** is the integro-differential operator
`L f (x) = b f'(x) + σ² f''(x) / 2 + ∫ (f (x + y) - f x - y 1_{|y| ≤ 1} f'(x)) dν(y)`.
It is the infinitesimal generator of the transition semigroup `f ↦ (x ↦ E f (x + X t))` of a Lévy
process in law `X` whose law at time `1` has triplet `T`: for a Schwartz function `f` with values
in a real Banach space, `t⁻¹ (E f (x + X t) - f x) → L f (x)` as `t ↓ 0`, uniformly in `x`.

The operator `L` is defined for functions with values in a real normed space. The case of
real-valued functions is the classical one; complex values are needed because `L` is diagonalised
by the Fourier transform: on Schwartz functions with values in a complex Banach space it is the
Fourier multiplier with symbol `ξ ↦ ψ(2πξ)`, for `ψ` the Lévy–Khintchine exponent of `T`, while
`f ↦ (x ↦ E f (x + X t))` is the multiplier with symbol `ξ ↦ exp (t ψ(2πξ))`. The limit
follows by dominated convergence on the Fourier side, since `|exp (t ψ) - 1| ≤ t |ψ|` (as
`Re ψ ≤ 0`) and `ψ` grows at most quadratically. For values in a real Banach space the estimate is
applied to `ℓ ∘ f` for the continuous linear forms `ℓ`, with a bound proportional to `‖ℓ‖`.

## Main definitions

* `TauCeti.levyGenerator T f`: the function `L f`.

## Main results

* `TauCeti.levyGenerator_gaussian`, `TauCeti.levyGenerator_poisson`: the generator is
  `b f' + (v / 2) f''` for the triplet `(b, v, 0)` and `r (f (x + 1) - f x)` for the triplet
  `(r, 0, r δ₁)` of the Poisson process of rate `r`, the latter for values in a Banach space.
* `TauCeti.levyGenerator_compoundPoisson`: the generator is `∫ (f (x + y) - f x) dl(y)` for the
  compound Poisson process with finite jump measure `l`, for values in a Banach space.
* `TauCeti.LevyTriplet.integrable_sub_sub_truncate_smul_deriv`: the jump integrand is integrable
  at `x` for a bounded function `f`, differentiable with a Lipschitz derivative near `x`, if
  `y ↦ f (x + y)` is a.e. strongly measurable for the Lévy measure.
* `TauCeti.norm_levyGenerator_le`: a bound for `L f (x)`, for a bounded function `f` with a
  Lipschitz derivative near `x`.
* `TauCeti.continuous_levyGenerator`: `L f` is continuous for a bounded twice continuously
  differentiable function `f`.
* `TauCeti.levyGenerator_eq_fourierInv`: on Schwartz functions with values in a complex Banach
  space, the generator is the Fourier multiplier with symbol `ξ ↦ ψ(2πξ)`.
* `TauCeti.IsLevyProcessInLaw.integral_comp_add_eq_fourierInv`: `x ↦ E f (x + X t)` is the Fourier
  multiplier with symbol `ξ ↦ exp (t ψ(2πξ))` applied to `f`.
* `TauCeti.IsLevyProcessInLaw.tendstoUniformly_generator`: the generator limit.

## References

* K. Sato, *Lévy Processes and Infinitely Divisible Distributions*, Cambridge Studies in
  Advanced Mathematics 68, Cambridge University Press, 1999, Theorem 31.5. Sato proves the limit
  for twice continuously differentiable functions vanishing at infinity with their first two
  derivatives.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped FourierTransform NNReal Real SchwartzMap Topology

namespace TauCeti

section Generator

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- The **Lévy generator** of the triplet `T = (b, σ², ν)`,
`L f (x) = b f'(x) + σ² f''(x) / 2 + ∫ (f (x + y) - f x - y 1_{|y| ≤ 1} f'(x)) dν(y)`,
for `f : ℝ → E` with values in a real normed space. As usual for `deriv` and the Bochner integral,
a derivative that does not exist and an integral that does not converge are read as `0`, and so is
every integral if `E` is not complete. The integrand is integrable for a bounded continuous `f`,
differentiable with a Lipschitz derivative near `x`
(`TauCeti.LevyTriplet.integrable_sub_sub_truncate_smul_deriv`). -/
def levyGenerator (T : LevyTriplet) (f : ℝ → E) (x : ℝ) : E :=
  T.drift • deriv f x + ((T.gaussVar : ℝ) / 2) • iteratedDeriv 2 f x +
    ∫ y, (f (x + y) - f x - Real.truncate 1 y • deriv f x) ∂T.levyMeasure

variable (T : LevyTriplet)

/-- Unfolding `levyGenerator`. -/
theorem levyGenerator_apply (f : ℝ → E) (x : ℝ) :
    levyGenerator T f x = T.drift • deriv f x + ((T.gaussVar : ℝ) / 2) • iteratedDeriv 2 f x +
      ∫ y, (f (x + y) - f x - Real.truncate 1 y • deriv f x) ∂T.levyMeasure :=
  (rfl)

/-- The Lévy generator annihilates constants. -/
@[simp]
theorem levyGenerator_const (c : E) : levyGenerator T (fun _ ↦ c) = 0 := by
  ext x
  simp [levyGenerator_apply, iteratedDeriv_const]

/-- The Lévy generator of the zero function is zero. -/
@[simp]
theorem levyGenerator_zero : levyGenerator T (0 : ℝ → E) = 0 :=
  levyGenerator_const T 0

/-- The Lévy generator is homogeneous in the function. -/
@[simp]
theorem levyGenerator_const_smul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 E]
    [SMulCommClass ℝ 𝕜 E] (c : 𝕜) (f : ℝ → E) :
    levyGenerator T (c • f) = c • levyGenerator T f := by
  ext x
  simp only [levyGenerator_apply, deriv_const_smul_field, iteratedDeriv_const_smul_field,
    Pi.smul_apply, smul_comm (_ : ℝ) c, ← smul_sub, integral_smul, smul_add]

/-- The generator of `c • T` is `c` times the generator of `T`: running a Lévy process at speed `c`
multiplies its generator by `c`. -/
@[simp]
theorem levyGenerator_smul (c : ℝ≥0) (f : ℝ → E) :
    levyGenerator (c • T) f = c • levyGenerator T f := by
  ext x
  simp only [levyGenerator_apply, LevyTriplet.smul_drift, LevyTriplet.smul_gaussVar,
    LevyTriplet.smul_levyMeasure, integral_smul_nnreal_measure, Pi.smul_apply, NNReal.smul_def,
    smul_add, smul_smul, NNReal.coe_mul, mul_div_assoc]

/-- The generator of the triplet `(b, v, 0)`, that of Brownian motion with drift `b` and variance
`v`, is `b f' + (v / 2) f''`. -/
@[simp]
theorem levyGenerator_gaussian (b : ℝ) (v : ℝ≥0) (f : ℝ → E) (x : ℝ) :
    levyGenerator (.gaussian b v) f x = b • deriv f x + ((v : ℝ) / 2) • iteratedDeriv 2 f x := by
  simp [levyGenerator_apply]

/-- The generator of the triplet `(r, 0, r δ₁)`, that of the Poisson process of rate `r`, is
`r (f (x + 1) - f x)`, for every function `f` with values in a Banach space: the
drift `r` cancels the truncation term. -/
@[simp]
theorem levyGenerator_poisson [CompleteSpace E] (r : ℝ≥0) (f : ℝ → E) (x : ℝ) :
    levyGenerator (.poisson r) f x = r • (f (x + 1) - f x) := by
  simp [levyGenerator_apply, integral_smul_nnreal_measure, NNReal.smul_def, smul_sub]

variable {f g : ℝ → E} {x : ℝ}

/-- The generator of the compound Poisson process with finite jump measure `l` is
`x ↦ ∫ (f (x + y) - f x) dl(y)`, for values in a Banach space: the drift `∫ y 1_{|y| ≤ 1} dl(y)`
cancels the truncation term. No regularity of `f` is needed, only integrability of `f (x + ·)`. -/
theorem levyGenerator_compoundPoisson [CompleteSpace E] (l : Measure ℝ) [IsFiniteMeasure l]
    (hf : Integrable (fun y ↦ f (x + y)) l) :
    levyGenerator (.compoundPoisson l) f x = ∫ y, (f (x + y) - f x) ∂l := by
  have ht : Integrable (fun y ↦ Real.truncate 1 y • deriv f x) l :=
    (Integrable.of_bound (Real.measurable_truncate 1).aestronglyMeasurable 1
      (ae_of_all _ fun y ↦ by simp)).smul_const _
  rw [levyGenerator_apply, LevyTriplet.integral_compoundPoisson_levyMeasure l
    (by simp [Real.truncate_of_abs_le]),
    integral_sub (by exact hf.sub (integrable_const _)) ht, integral_smul_const]
  simp

/-- The Lévy generator is additive on functions that are twice continuously differentiable at the
point and have an integrable jump integrand there. -/
theorem levyGenerator_add (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x)
    (hfi : Integrable (fun y ↦ f (x + y) - f x - Real.truncate 1 y • deriv f x) T.levyMeasure)
    (hgi : Integrable (fun y ↦ g (x + y) - g x - Real.truncate 1 y • deriv g x) T.levyMeasure) :
    levyGenerator T (f + g) x = levyGenerator T f x + levyGenerator T g x := by
  have h (y : ℝ) : (f + g) (x + y) - (f + g) x - Real.truncate 1 y • (deriv f x + deriv g x) =
      (f (x + y) - f x - Real.truncate 1 y • deriv f x) +
        (g (x + y) - g x - Real.truncate 1 y • deriv g x) := by
    simp only [Pi.add_apply]
    module
  simp only [levyGenerator_apply]
  rw [deriv_add (hf.differentiableAt two_ne_zero) (hg.differentiableAt two_ne_zero),
    iteratedDeriv_add (mod_cast hf) (mod_cast hg)]
  simp_rw [h]
  rw [integral_add hfi hgi]
  module

/-- The Lévy generator commutes with a continuous linear map between Banach spaces, applied to the
values of a function that is twice continuously differentiable at the point and has an integrable
jump integrand there. -/
theorem _root_.ContinuousLinearMap.levyGenerator_comp_left [CompleteSpace E] [CompleteSpace F]
    (L : E →L[ℝ] F) {T : LevyTriplet} (hf : ContDiffAt ℝ 2 f x)
    (hfi : Integrable (fun y ↦ f (x + y) - f x - Real.truncate 1 y • deriv f x) T.levyMeasure) :
    levyGenerator T (L ∘ f) x = L (levyGenerator T f x) := by
  have hd : deriv (L ∘ f) x = L (deriv f x) := by
    simpa using L.iteratedDeriv_comp_left hf one_le_two
  simp only [levyGenerator_apply, hd, L.iteratedDeriv_comp_left hf le_rfl, map_add, map_smul,
    ← L.integral_comp_comm hfi, map_sub, Function.comp_apply]

/-- **Integrability of the jump integrand.** Let `f` be bounded by `C`, and differentiable with
`K`-Lipschitz derivative on `[x - 1, x + 1]`. If `y ↦ f (x + y)` is almost everywhere strongly
measurable for the Lévy measure, for instance if `f` is continuous, then
`y ↦ f (x + y) - f x - y 1_{|y| ≤ 1} f'(x)` is integrable against it: it is `O(y²)` on `|y| ≤ 1` and
bounded on `|y| > 1`. -/
theorem LevyTriplet.integrable_sub_sub_truncate_smul_deriv {K : ℝ≥0} {C : ℝ}
    (hfm : AEStronglyMeasurable (fun y ↦ f (x + y)) T.levyMeasure)
    (hf : ∀ z ∈ Metric.closedBall x 1, DifferentiableAt ℝ f z)
    (hK : LipschitzOnWith K (deriv f) (Metric.closedBall x 1)) (hC : ∀ z, ‖f z‖ ≤ C) :
    Integrable (fun y ↦ f (x + y) - f x - Real.truncate 1 y • deriv f x) T.levyMeasure :=
  (T.integrable_min_one_sq.const_mul (K + 2 * C)).mono'
    ((hfm.sub aestronglyMeasurable_const).sub
      ((Real.measurable_truncate 1).aestronglyMeasurable.smul_const _))
    (ae_of_all _ (hK.norm_sub_sub_truncate_smul_deriv_le hf hC))

/-- The jump integrand of the Lévy generator of a Schwartz function is integrable. -/
theorem LevyTriplet.integrable_schwartzMap_sub_sub_truncate_smul_deriv (f : 𝓢(ℝ, E)) (x : ℝ) :
    Integrable (fun y ↦ f (x + y) - f x - Real.truncate 1 y • deriv f x) T.levyMeasure :=
  T.integrable_sub_sub_truncate_smul_deriv
    (f.continuous.comp (continuous_const_add x)).aestronglyMeasurable
    (fun _ _ ↦ f.differentiableAt) (f.lipschitzWith_deriv ℝ).lipschitzOnWith
    (f.norm_le_seminorm ℝ)

/-- **Bound for the Lévy generator.** Let `f` be bounded by `C`, and differentiable with
`K`-Lipschitz derivative on `[x - 1, x + 1]`. Then
`‖L f (x)‖ ≤ |b| ‖f'(x)‖ + σ² K / 2 + (K + 2 C) ∫ min 1 y² dν(y)`. -/
theorem norm_levyGenerator_le {K : ℝ≥0} {C : ℝ}
    (hf : ∀ z ∈ Metric.closedBall x 1, DifferentiableAt ℝ f z)
    (hK : LipschitzOnWith K (deriv f) (Metric.closedBall x 1)) (hC : ∀ z, ‖f z‖ ≤ C) :
    ‖levyGenerator T f x‖ ≤ |T.drift| * ‖deriv f x‖ + T.gaussVar / 2 * K +
      (K + 2 * C) * ∫ y, min 1 (y ^ 2) ∂T.levyMeasure := by
  have h2 : ‖iteratedDeriv 2 f x‖ ≤ K := by
    simpa [iteratedDeriv_succ] using
      norm_deriv_le_of_lipschitzOn (Metric.closedBall_mem_nhds x one_pos) hK
  rw [levyGenerator_apply, ← integral_const_mul]
  refine norm_add₃_le.trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
  gcongr
  exact norm_integral_le_of_norm_le (T.integrable_min_one_sq.const_mul _)
    (ae_of_all _ (hK.norm_sub_sub_truncate_smul_deriv_le hf hC))

/-- The Lévy generator maps a bounded twice continuously differentiable function to a continuous
function. -/
theorem continuous_levyGenerator {C : ℝ} (hf : ContDiff ℝ 2 f) (hC : ∀ x, ‖f x‖ ≤ C) :
    Continuous (levyGenerator T f) := by
  have hd : ContDiff ℝ 1 (deriv f) := hf.deriv'
  have hf0 := hf.continuous
  have hd0 := hd.continuous
  have hj : Continuous fun x ↦
      ∫ y, (f (x + y) - f x - Real.truncate 1 y • deriv f x) ∂T.levyMeasure := by
    refine continuous_iff_continuousAt.2 fun x₀ ↦ ?_
    -- As `f'` is Lipschitz near `x₀`, the jump integrands have a common bound there.
    obtain ⟨K, hK⟩ := hd.contDiffOn.exists_lipschitzOnWith one_ne_zero (convex_closedBall x₀ 2)
      (isCompact_closedBall x₀ 2)
    have hsub {x : ℝ} (hx : x ∈ Metric.closedBall x₀ 1) :
        Metric.closedBall x 1 ⊆ Metric.closedBall x₀ 2 :=
      Metric.closedBall_subset_closedBall' (by linarith [Metric.mem_closedBall.1 hx])
    refine continuousAt_of_dominated (.of_forall fun x ↦ ?_)
      (Filter.mem_of_superset (Metric.closedBall_mem_nhds x₀ one_pos) fun x hx ↦
        ae_of_all _ ((hK.mono (hsub hx)).norm_sub_sub_truncate_smul_deriv_le
          (fun z _ ↦ hf.differentiable two_ne_zero z) hC))
      (T.integrable_min_one_sq.const_mul _) (ae_of_all _ fun y ↦ by fun_prop)
    exact ((hf0.comp (continuous_const_add x)).sub continuous_const).aestronglyMeasurable.sub
      ((Real.measurable_truncate 1).aestronglyMeasurable.smul_const _)
  exact (((hd0.const_smul _).add
    ((hf.continuous_iteratedDeriv 2 le_rfl).const_smul _)).add hj).congr
      fun x ↦ (levyGenerator_apply T f x).symm

/-- The Lévy generator maps a Schwartz function to a bounded function. -/
theorem exists_forall_norm_levyGenerator_schwartzMap_le (f : 𝓢(ℝ, E)) :
    ∃ C, ∀ x, ‖levyGenerator T f x‖ ≤ C :=
  ⟨_, fun x ↦ (norm_levyGenerator_le T (fun _ _ ↦ f.differentiableAt)
    (f.lipschitzWith_deriv ℝ).lipschitzOnWith (f.norm_le_seminorm ℝ)).trans <|
      add_le_add_three (mul_le_mul_of_nonneg_left
        (f.norm_deriv_le_seminorm ℝ x) (abs_nonneg _)) le_rfl le_rfl⟩

/-- The Lévy generator maps a Schwartz function to a continuous function. -/
theorem continuous_levyGenerator_schwartzMap (f : 𝓢(ℝ, E)) : Continuous (levyGenerator T f) :=
  continuous_levyGenerator T (f.smooth 2) (f.norm_le_seminorm ℝ)

end Generator

section Symbol

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

omit [CompleteSpace E] in
private theorem integrable_one_add_sq_mul_norm (u : 𝓢(ℝ, E)) :
    Integrable fun ξ : ℝ ↦ (1 + ξ ^ 2) * ‖u ξ‖ := by
  simpa using u.integrable_one_add_norm_sq_rpow_mul_norm (μ := volume) 1

/-- The jump integrand of a Schwartz function, as an inverse Fourier transform. -/
private theorem sub_sub_truncate_smul_deriv_eq_fourierInv (f : 𝓢(ℝ, E)) (x y : ℝ) :
    f (x + y) - f x - Real.truncate 1 y • deriv f x =
      ∫ ξ : ℝ, 𝐞 (ξ * x) • (levyIntegrand (2 * π * ξ) y • 𝓕 f ξ) := by
  have hinv (u : 𝓢(ℝ, E)) (z : ℝ) : u z = ∫ ξ : ℝ, 𝐞 (ξ * z) • 𝓕 u ξ := by
    have h := congrFun (SchwartzMap.fourierInv_coe (𝓕 u)) z
    rw [FourierTransform.fourierInv_fourier_eq] at h
    simpa [Real.fourierInv_eq, mul_comm] using h
  have hi (u : 𝓢(ℝ, E)) (z : ℝ) : Integrable fun ξ : ℝ ↦ 𝐞 (ξ * z) • 𝓕 u ξ :=
    (𝓕 u).integrable.fourierChar_smul (by fun_prop)
  have hexp (ξ : ℝ) : (𝐞 (ξ * (x + y)) : ℂ) =
      𝐞 (ξ * x) * Complex.exp ((2 * π * ξ : ℝ) * y * Complex.I) := by
    rw [mul_add, AddChar.map_add_eq_mul, Circle.coe_mul, Real.fourierChar_apply (ξ * y)]
    push_cast
    ring_nf
  rw [← SchwartzMap.derivCLM_apply ℂ, hinv f, hinv f, hinv (SchwartzMap.derivCLM ℂ E f),
    ← integral_smul, ← integral_sub (hi _ _) (hi _ _),
    ← integral_sub (by exact (hi _ _).sub (hi _ _)) (by exact (hi _ x).smul (Real.truncate 1 y))]
  refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
  simp only [f.fourier_derivCLM_apply, Circle.smul_def, ← Complex.coe_smul, smul_smul,
    ← sub_smul, hexp, levyIntegrand_def]
  congr 1
  push_cast
  ring

omit [CompleteSpace E] in
/-- The jump part of the generator is the Fourier multiplier with symbol
`ξ ↦ ∫ levyIntegrand (2πξ) y dν(y)`, by Fubini's theorem. -/
private theorem integral_sub_sub_truncate_smul_deriv_eq_fourierInv (T : LevyTriplet)
    (f : 𝓢(ℝ, E)) (x : ℝ) :
    ∫ y, (f (x + y) - f x - Real.truncate 1 y • deriv f x) ∂T.levyMeasure =
      𝓕⁻ (fun ξ : ℝ ↦ (∫ y, levyIntegrand (2 * π * ξ) y ∂T.levyMeasure) • 𝓕 f ξ) x := by
  by_cases hE : CompleteSpace E
  swap
  · simp [Real.fourierInv_eq, integral_of_not_completeSpace hE]
  have hint : Integrable (Function.uncurry fun (y ξ : ℝ) ↦
      𝐞 (ξ * x) • (levyIntegrand (2 * π * ξ) y • 𝓕 f ξ)) (T.levyMeasure.prod volume) := by
    refine (T.integrable_min_one_sq.mul_prod
      ((integrable_one_add_sq_mul_norm (𝓕 f)).const_mul (2 * π ^ 2 + 2))).mono' ?_
      (ae_of_all _ fun p ↦ ?_)
    · have h : Measurable fun p : ℝ × ℝ ↦ levyIntegrand (2 * π * p.2) p.1 := by fun_prop
      exact (by fun_prop : Continuous fun p : ℝ × ℝ ↦ 𝐞 (p.2 * x)).aestronglyMeasurable.smul
        (h.aestronglyMeasurable.smul ((𝓕 f).continuous.comp continuous_snd).aestronglyMeasurable)
    · have : 0 ≤ min 1 (p.1 ^ 2) := le_min zero_le_one (sq_nonneg _)
      simp only [Function.uncurry, Circle.norm_smul, norm_smul]
      calc _ ≤ ((2 * π * p.2) ^ 2 / 2 + 2) * min 1 (p.1 ^ 2) * ‖𝓕 f p.2‖ := by
            gcongr
            exact norm_levyIntegrand_le _ _
        _ ≤ ((2 * π ^ 2 + 2) * (1 + p.2 ^ 2)) * min 1 (p.1 ^ 2) * ‖𝓕 f p.2‖ := by
            gcongr
            nlinarith [sq_nonneg π, sq_nonneg p.2]
        _ = _ := by ring
  simp_rw [sub_sub_truncate_smul_deriv_eq_fourierInv]
  rw [integral_integral_swap hint, Real.fourierInv_eq]
  refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
  simp only [RCLike.inner_apply, conj_trivial, Circle.smul_def]
  rw [integral_smul, integral_smul_const, mul_comm x ξ]

/-- The symbol `ξ ↦ ψ(2πξ)` of the generator grows at most quadratically. -/
private theorem LevyTriplet.exists_norm_exponent_two_pi_mul_le (T : LevyTriplet) :
    ∃ C, 0 ≤ C ∧ ∀ ξ : ℝ, ‖T.exponent (2 * π * ξ)‖ ≤ C * (1 + ξ ^ 2) := by
  set C := |T.drift| + T.gaussVar / 2 + 2 * ∫ x, min 1 (x ^ 2) ∂T.levyMeasure
  have hC : 0 ≤ C := by
    have : 0 ≤ ∫ x, min 1 (x ^ 2) ∂T.levyMeasure :=
      integral_nonneg fun x ↦ le_min zero_le_one (sq_nonneg x)
    positivity
  refine ⟨C * (1 + (2 * π) ^ 2), by positivity, fun ξ ↦ (T.norm_exponent_le _).trans ?_⟩
  rw [mul_assoc C]
  refine mul_le_mul_of_nonneg_left ?_ hC
  nlinarith [sq_nonneg ξ, sq_nonneg (2 * π)]

omit [CompleteSpace E] in
/-- The symbol `ξ ↦ ψ(2πξ)` times the Fourier transform of a Schwartz function is integrable. -/
private theorem LevyTriplet.integrable_exponent_two_pi_mul_smul_fourier (T : LevyTriplet)
    (f : 𝓢(ℝ, E)) : Integrable fun ξ : ℝ ↦ T.exponent (2 * π * ξ) • 𝓕 f ξ := by
  obtain ⟨C, -, hC⟩ := T.exists_norm_exponent_two_pi_mul_le
  refine ((integrable_one_add_sq_mul_norm (𝓕 f)).const_mul C).mono'
    ((T.continuous_exponent.comp (by fun_prop)).smul (𝓕 f).continuous).aestronglyMeasurable
    (ae_of_all _ fun ξ ↦ ?_)
  rw [norm_smul, ← mul_assoc]
  gcongr
  exact hC ξ

/-- **The symbol of the generator.** On Schwartz functions with values in a complex Banach space,
the Lévy generator of `T` is the Fourier multiplier with symbol `ξ ↦ ψ(2πξ)`, for `ψ` the
Lévy–Khintchine exponent of `T`. -/
theorem levyGenerator_eq_fourierInv (T : LevyTriplet) (f : 𝓢(ℝ, E)) :
    levyGenerator T f = 𝓕⁻ (fun ξ : ℝ ↦ T.exponent (2 * π * ξ) • 𝓕 f ξ) := by
  -- `w` is the drift and Gaussian part of the generator, a Schwartz function.
  set w : 𝓢(ℝ, E) := (T.drift : ℂ) • SchwartzMap.derivCLM ℂ E f +
    ((T.gaussVar : ℂ) / 2) • (SchwartzMap.derivCLM ℂ E ^ 2) f
  have hw (ξ : ℝ) : 𝓕 w ξ = (T.drift * (2 * π * Complex.I * ξ) +
      (T.gaussVar : ℂ) / 2 * (2 * π * Complex.I * ξ) ^ 2) • 𝓕 f ξ := by
    simp only [w, FourierTransform.fourier_add, FourierTransform.fourier_smul, add_apply,
      smul_apply, f.fourier_derivCLM_apply, f.fourier_derivCLM_pow_apply, smul_smul, ← add_smul]
  have hjump : (fun ξ : ℝ ↦ (∫ y, levyIntegrand (2 * π * ξ) y ∂T.levyMeasure) • 𝓕 f ξ) =
      (fun ξ : ℝ ↦ T.exponent (2 * π * ξ) • 𝓕 f ξ) - 𝓕 w := by
    ext ξ
    rw [Pi.sub_apply, hw, ← sub_smul, LevyTriplet.exponent_def]
    congr 1
    push_cast
    linear_combination (2 * T.gaussVar * π ^ 2 * ξ ^ 2 : ℂ) * Complex.I_sq
  ext x
  have hwx : w x = T.drift • deriv f x + ((T.gaussVar : ℝ) / 2) • iteratedDeriv 2 f x := by
    rw [← f.coe_derivCLM_pow (𝕜 := ℂ) 2, ← Complex.coe_smul, ← Complex.coe_smul]
    simp [w]
  have hinv : 𝓕⁻ ⇑(𝓕 w : 𝓢(ℝ, E)) x = w x := by
    rw [← SchwartzMap.fourierInv_coe, FourierTransform.fourierInv_fourier_eq]
  rw [levyGenerator_apply, integral_sub_sub_truncate_smul_deriv_eq_fourierInv, hjump,
    (T.integrable_exponent_two_pi_mul_smul_fourier f).fourierInv_sub (𝓕 w).integrable,
    Pi.sub_apply, hinv, hwx]
  abel

end Symbol

section SymbolError

/-- The difference `(exp (t ψ(2πξ)) - 1) / t - ψ(2πξ)` between the symbol of the difference
quotient at time `t` and the symbol of the generator. -/
private def symbolError (T : LevyTriplet) (t : ℝ≥0) (ξ : ℝ) : ℂ :=
  (t : ℂ)⁻¹ * (Complex.exp (t * T.exponent (2 * π * ξ)) - 1) - T.exponent (2 * π * ξ)

private theorem continuous_symbolError (T : LevyTriplet) (t : ℝ≥0) :
    Continuous (symbolError T t) := by
  have := T.continuous_exponent
  unfold symbolError
  fun_prop

/-- As `|exp (t ψ) - 1| ≤ t |ψ|`, the symbol error is at most `2 |ψ|`. That `Re ψ ≤ 0` is read off
from the characteristic function `exp ψ` of a law with triplet `T`, whose norm is at most one. -/
private theorem norm_symbolError_le (T : LevyTriplet) (t : ℝ≥0) (ξ : ℝ) :
    ‖symbolError T t ξ‖ ≤ 2 * ‖T.exponent (2 * π * ξ)‖ := by
  set z := T.exponent (2 * π * ξ)
  have hre : ((t : ℂ) * z).re ≤ 0 := by
    obtain ⟨μ, -, hμ⟩ := T.exists_hasLevyTriplet
    have := hμ.isProbabilityMeasure
    have h := norm_charFun_le_one (μ := μ) (2 * π * ξ)
    rw [hμ.charFun_eq, Complex.norm_exp, Real.exp_le_one_iff] at h
    rw [Complex.re_ofReal_mul]
    exact mul_nonpos_of_nonneg_of_nonpos t.coe_nonneg h
  have h : ‖Complex.exp (t * z) - 1‖ ≤ t * ‖z‖ := by
    simpa using Complex.norm_exp_sub_sum_range_le_of_re_nonpos _ 1 hre
  have h' : ‖(t : ℂ)⁻¹ * (Complex.exp (t * z) - 1)‖ ≤ ‖z‖ := by
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg t.coe_nonneg]
    exact inv_mul_le_of_le_mul₀ t.coe_nonneg (norm_nonneg _) h
  calc _ ≤ _ := norm_sub_le _ _
    _ ≤ ‖z‖ + ‖z‖ := by gcongr
    _ = 2 * ‖z‖ := (two_mul _).symm

/-- The symbol error tends to `0` pointwise as `t ↓ 0`, since `(exp (t z) - 1) / t → z`. -/
private theorem tendsto_symbolError (T : LevyTriplet) (ξ : ℝ) :
    Tendsto (fun t ↦ symbolError T t ξ) (𝓝[>] 0) (𝓝 0) := by
  set z := T.exponent (2 * π * ξ)
  have hd : HasDerivAt (fun t : ℝ ↦ Complex.exp (t * z)) z 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const z).cexp
  have hc : Tendsto ((↑) : ℝ≥0 → ℝ) (𝓝[>] 0) (𝓝[>] 0) := (NNReal.map_coe_nhdsGT 0).le
  simpa [Function.comp_def, symbolError] using (hd.tendsto_slope_zero_right.comp hc).sub_const z

/-- With the weight `(1 + ξ⁴)⁻¹`, the symbol error is dominated by a multiple of `(1 + ξ²)⁻¹`,
uniformly in `t`. -/
private theorem exists_norm_symbolError_mul_le (T : LevyTriplet) :
    ∃ C, ∀ (t : ℝ≥0) (ξ : ℝ), ‖symbolError T t ξ‖ * (1 + ξ ^ 4)⁻¹ ≤ C * (1 + ξ ^ 2)⁻¹ := by
  obtain ⟨C, hC0, hC⟩ := T.exists_norm_exponent_two_pi_mul_le
  refine ⟨4 * C, fun t ξ ↦ ?_⟩
  have h : (1 + ξ ^ 2) * (1 + ξ ^ 4)⁻¹ ≤ 2 * (1 + ξ ^ 2)⁻¹ := by
    rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg (ξ ^ 2 - 1)]
  calc _ ≤ 2 * (C * (1 + ξ ^ 2)) * (1 + ξ ^ 4)⁻¹ := by
        gcongr
        exact (norm_symbolError_le T t ξ).trans (by gcongr; exact hC ξ)
    _ = 2 * C * ((1 + ξ ^ 2) * (1 + ξ ^ 4)⁻¹) := by ring
    _ ≤ 2 * C * (2 * (1 + ξ ^ 2)⁻¹) := by gcongr
    _ = _ := by ring

private theorem integrable_norm_symbolError_mul (T : LevyTriplet) (t : ℝ≥0) :
    Integrable fun ξ : ℝ ↦ ‖symbolError T t ξ‖ * (1 + ξ ^ 4)⁻¹ := by
  obtain ⟨C, hC⟩ := exists_norm_symbolError_mul_le T
  have hm := (continuous_symbolError T t).measurable
  refine (integrable_inv_one_add_sq.const_mul C).mono'
    (by fun_prop : Measurable _).aestronglyMeasurable (ae_of_all _ fun ξ ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  exact hC t ξ

private theorem tendsto_integral_norm_symbolError_mul (T : LevyTriplet) :
    Tendsto (fun t ↦ ∫ ξ : ℝ, ‖symbolError T t ξ‖ * (1 + ξ ^ 4)⁻¹) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨C, hC⟩ := exists_norm_symbolError_mul_le T
  rw [← integral_zero ℝ ℝ (μ := volume)]
  refine tendsto_integral_filter_of_dominated_convergence (fun ξ ↦ C * (1 + ξ ^ 2)⁻¹)
    (.of_forall fun t ↦ (integrable_norm_symbolError_mul T t).aestronglyMeasurable)
    (.of_forall fun t ↦ ae_of_all _ fun ξ ↦ ?_) (integrable_inv_one_add_sq.const_mul C)
    (ae_of_all _ fun ξ ↦ ?_)
  · rw [Real.norm_of_nonneg (by positivity)]
    exact hC t ξ
  · simpa using (tendsto_symbolError T ξ).norm.mul_const (1 + ξ ^ 4)⁻¹

end SymbolError

namespace IsLevyProcessInLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ} {T : LevyTriplet}

/-- **The symbol of the transition semigroup.** Let `X` be a Lévy process in law whose law at time
`1` has triplet `T`, with exponent `ψ`. On Schwartz functions `f` with values in a complex normed
space, `f ↦ (x ↦ E f (x + X t))` is the Fourier multiplier with symbol `ξ ↦ exp (t ψ(2πξ))`.
If the space is not complete, all the integrals involved are `0` by convention. -/
theorem integral_comp_add_eq_fourierInv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (hX : IsLevyProcessInLaw X P) (hT : HasLevyTriplet (P.map (X 1)) T) (t : ℝ≥0) (f : 𝓢(ℝ, E))
    (x : ℝ) :
    ∫ ω, f (x + X t ω) ∂P =
      𝓕⁻ (fun ξ : ℝ ↦ Complex.exp (t * T.exponent (2 * π * ξ)) • 𝓕 f ξ) x := by
  by_cases hE : CompleteSpace E
  swap
  · simp [Real.fourierInv_eq, integral_of_not_completeSpace hE]
  have := (hX.hasLevyTriplet_map hT t).isProbabilityMeasure
  have hf : Continuous fun y ↦ f (x + y) := f.continuous.comp (continuous_const_add x)
  have h := (𝓕 f).integrable.integral_fourierInv_add_eq (P.map (X t)) x
  rw [← SchwartzMap.fourierInv_coe, FourierTransform.fourierInv_fourier_eq,
    integral_map (hX.aemeasurable t) hf.aestronglyMeasurable] at h
  simpa only [hX.charFun_map hT, smul_eq_mul] using h

/-- For complex values, the difference between the difference quotient at time `t` and the
generator is bounded, uniformly in `x`, on the Fourier side. -/
private theorem norm_inv_smul_sub_sub_levyGenerator_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] (hX : IsLevyProcessInLaw X P)
    (hT : HasLevyTriplet (P.map (X 1)) T) (t : ℝ≥0) (f : 𝓢(ℝ, E)) (x : ℝ) :
    ‖(t : ℝ)⁻¹ • (∫ ω, f (x + X t ω) ∂P - f x) - levyGenerator T f x‖ ≤
      ∫ ξ, ‖symbolError T t ξ‖ * ‖𝓕 f ξ‖ := by
  have hcont : Continuous fun ξ : ℝ ↦ T.exponent (2 * π * ξ) :=
    T.continuous_exponent.comp (by fun_prop)
  have hψ := T.integrable_exponent_two_pi_mul_smul_fourier f
  -- `e` is the frequency side of `x ↦ E f (x + X t)`.
  set e : ℝ → E := fun ξ ↦ Complex.exp (t * T.exponent (2 * π * ξ)) • 𝓕 f ξ
  have he : Integrable e := by
    have := (hX.hasLevyTriplet_map hT t).isProbabilityMeasure
    refine (𝓕 f).integrable.bdd_smul 1
      (continuous_const.mul hcont).cexp.aestronglyMeasurable (ae_of_all _ fun ξ ↦ ?_)
    rw [← hX.charFun_map hT]
    exact norm_charFun_le_one _
  have hsymbol : (fun ξ ↦ symbolError T t ξ • 𝓕 f ξ) =
      (t : ℂ)⁻¹ • (e - 𝓕 f) - fun ξ : ℝ ↦ T.exponent (2 * π * ξ) • 𝓕 f ξ := by
    ext ξ
    simp only [symbolError, e, Pi.sub_apply, Pi.smul_apply]
    module
  have hquot : (t : ℝ)⁻¹ • (∫ ω, f (x + X t ω) ∂P - f x) = 𝓕⁻ ((t : ℂ)⁻¹ • (e - 𝓕 f)) x := by
    have hinv : 𝓕⁻ ⇑(𝓕 f : 𝓢(ℝ, E)) x = f x := by
      rw [← SchwartzMap.fourierInv_coe, FourierTransform.fourierInv_fourier_eq]
    rw [Real.fourierInv_const_smul, he.fourierInv_sub (𝓕 f).integrable, Pi.smul_apply,
      Pi.sub_apply, hinv, hX.integral_comp_add_eq_fourierInv hT, ← Complex.coe_smul,
      Complex.ofReal_inv]
  have hrepr : (t : ℝ)⁻¹ • (∫ ω, f (x + X t ω) ∂P - f x) - levyGenerator T f x =
      𝓕⁻ (fun ξ ↦ symbolError T t ξ • 𝓕 f ξ) x := by
    rw [hquot, levyGenerator_eq_fourierInv, hsymbol,
      ((he.sub (𝓕 f).integrable).smul _).fourierInv_sub hψ, Pi.sub_apply]
  rw [hrepr, Real.fourierInv_eq_fourier_neg]
  simpa only [norm_smul] using
    Real.norm_fourier_le_integral_norm (fun ξ ↦ symbolError T t ξ • 𝓕 f ξ) (-x)

/-- **The generator of a Lévy process.** Let `X` be a Lévy process in law whose law at time `1` has
triplet `T`. For every Schwartz function `f` with values in a real Banach space, the difference
quotient `t⁻¹ (E f (x + X t) - f x)` of the transition semigroup tends to `levyGenerator T f x` as
`t ↓ 0`, uniformly in `x`. -/
theorem tendstoUniformly_generator {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (hX : IsLevyProcessInLaw X P) (hT : HasLevyTriplet (P.map (X 1)) T)
    (f : 𝓢(ℝ, E)) :
    TendstoUniformly (fun (t : ℝ≥0) (x : ℝ) ↦ (t : ℝ)⁻¹ • (∫ ω, f (x + X t ω) ∂P - f x))
      (levyGenerator T f) (𝓝[>] 0) := by
  have := hX.isProbabilityMeasure
  -- `K` controls the decay of the Fourier transform of `ℓ ∘ f`, for every linear form `ℓ`.
  set K := (∫ x, ‖f x‖) + ((2 * π) ^ 4)⁻¹ * ∫ x, ‖iteratedDeriv 4 f x‖
  have hlim : Tendsto (fun t ↦ K * ∫ ξ : ℝ, ‖symbolError T t ξ‖ * (1 + ξ ^ 4)⁻¹)
      (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_integral_norm_symbolError_mul T).const_mul K
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  filter_upwards [hlim.eventually_lt_const hε] with t ht x
  rw [dist_comm, dist_eq_norm]
  refine (NormedSpace.norm_le_dual_bound ℝ _ (by positivity) fun φ ↦ ?_).trans_lt ht
  set L : E →L[ℝ] ℂ := Complex.ofRealCLM ∘L φ
  have hL : ‖L‖ ≤ ‖φ‖ :=
    L.opNorm_le_bound (norm_nonneg φ) fun v ↦
      (Complex.norm_real (φ v)).trans_le (φ.le_opNorm v)
  have hdecay (ξ : ℝ) : ‖𝓕 (f.postcompCLM L) ξ‖ ≤ ‖φ‖ * K * (1 + ξ ^ 4)⁻¹ := by
    have h := f.one_add_pow_mul_norm_fourier_postcompCLM_le L 4 ξ
    rw [pow_abs, abs_of_nonneg (by positivity : 0 ≤ ξ ^ 4)] at h
    rw [← div_eq_mul_inv, le_div_iff₀' (by positivity)]
    exact h.trans (by gcongr)
  have hint : Integrable (fun ω ↦ f (x + X t ω)) P :=
    Integrable.of_bound ((f.continuous.comp (continuous_const_add x)).comp_aestronglyMeasurable
      (hX.aemeasurable t).aestronglyMeasurable) _ (ae_of_all _ fun ω ↦ f.norm_le_seminorm ℝ _)
  have hcomm : L ((t : ℝ)⁻¹ • (∫ ω, f (x + X t ω) ∂P - f x) - levyGenerator T f x) =
      (t : ℝ)⁻¹ • (∫ ω, f.postcompCLM L (x + X t ω) ∂P - f.postcompCLM L x) -
        levyGenerator T (f.postcompCLM L) x := by
    rw [f.coe_postcompCLM L, L.levyGenerator_comp_left (f.smooth 2).contDiffAt
        (T.integrable_schwartzMap_sub_sub_truncate_smul_deriv f x)]
    simp only [map_sub, map_smul, Function.comp_apply, L.integral_comp_comm hint]
  calc ‖φ _‖ = ‖L _‖ := (Complex.norm_real _).symm
    _ ≤ ∫ ξ, ‖symbolError T t ξ‖ * ‖𝓕 (f.postcompCLM L) ξ‖ := by
        rw [hcomm]
        exact hX.norm_inv_smul_sub_sub_levyGenerator_le hT t _ x
    _ ≤ ∫ ξ : ℝ, ‖φ‖ * K * (‖symbolError T t ξ‖ * (1 + ξ ^ 4)⁻¹) := by
        refine integral_mono_of_nonneg (ae_of_all _ fun ξ ↦ by positivity)
          ((integrable_norm_symbolError_mul T t).const_mul _) (ae_of_all _ fun ξ ↦ ?_)
        dsimp only
        rw [mul_left_comm]
        gcongr
        exact hdecay ξ
    _ = _ := by rw [integral_const_mul]; ring

end IsLevyProcessInLaw

end TauCeti
