/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.LinearAlgebra.Trace
public import TauCeti.InformationTheory.DifferentialEntropy.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.EulerLagrange
import TauCeti.Analysis.Calculus.FDeriv.Det.Log
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Trace
import TauCeti.Geometry.Manifold.Diffeomorph.Perturbation
import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.CurvatureDimension.Basic
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.BoltzmannEntropy
import TauCeti.Topology.Algebra.Module.Determinant

/-!
# The first variation of the Boltzmann entropy

Let `E` be a finite-dimensional real normed space with an additive Haar measure `volume`,
such as Lebesgue measure on `ℝⁿ`, let `μ` be a measure on `E` finite on compact sets, for
instance a probability measure, and let `ξ : E → E` be a compactly supported `C¹` vector field.
For a small real `h`, the map `T_h x = x + h ξ(x)` is a differentiable bijection of `E` with
Jacobian `1 + h Dξ`, which is invertible, and the change of variables formula for the entropy
gives, with `Ent = Ent_{volume}` the Boltzmann entropy,

`Ent (T_h₊ μ) = Ent μ - ∫ log |det (1 + h Dξ(x))| dμ(x)`

(`TauCeti.boltzmannEntropy_map_add_smul`). Since `log det (1 + h A) = h tr A + O(h²)`, the
entropy along the perturbation has derivative

`d/dh Ent (T_h₊ μ) |_{h = 0} = -∫ tr Dξ dμ`

whenever `Ent μ` is finite (`TauCeti.hasDerivAt_toReal_boltzmannEntropy_map_add_smul`). This is
the first variation of the entropy in the direction `ξ`: the Wasserstein gradient of the entropy
at a smooth positive density `ρ` is `∇ log ρ`, and `∫ ⟪∇ log ρ, ξ⟫ ρ dx = -∫ div ξ ρ dx` after an
integration by parts. The formula needs no regularity of `μ` at all. When `E` is an inner product
space and `ξ = ∇ψ` is the gradient field of a compactly supported `C²` function, `tr D∇ψ = Δψ`
and the derivative is `-∫ Δψ dμ`
(`TauCeti.hasDerivAt_toReal_boltzmannEntropy_map_add_smul_gradient`).

Fed into the Euler–Lagrange equation of a step of the Jordan–Kinderlehrer–Otto scheme
(`TauCeti.integral_inner_eq_neg_mul_of_mem_moreauYosidaResolvent`), it yields the discrete heat
equation satisfied by a JKO step `ν` of time step `τ` from `μ` for the entropy, with `γ` an optimal
coupling of `ν` and `μ`:

`∫ ⟪x - y, ξ x⟫ dγ(x, y) = τ ∫ tr Dξ dν`

(`TauCeti.integral_inner_eq_mul_integral_trace_fderiv_of_mem_moreauYosidaResolvent`), which for
`ξ = ∇ψ` reads `∫ ⟪x - y, ∇ψ x⟫ dγ(x, y) = τ ∫ Δψ dν`
(`TauCeti.integral_inner_eq_mul_integral_laplacian_of_mem_moreauYosidaResolvent`). Since
`∫ ψ dν - ∫ ψ dμ = ∫ (ψ x - ψ y) dγ` agrees with the left side up to `O(‖x - y‖²)`, this is the
weak form of `(ν - μ)/τ = Δν` up to the squared transport cost, the identity from which Jordan,
Kinderlehrer and Otto pass to the limit `τ → 0`. Adding a potential energy `∫ V dν` whose
gradient grows at most linearly adds `-τ ∫ ⟪∇V, ξ⟫ dν` to the right side, the discrete form of the
Fokker–Planck equation `∂ₜρ = Δρ + div (ρ ∇V)`
(`TauCeti.integral_inner_eq_mul_integral_trace_fderiv_sub_of_mem_moreauYosidaResolvent` and
`TauCeti.integral_inner_eq_mul_integral_laplacian_sub_of_mem_moreauYosidaResolvent`).

The expansion of the Jacobian term is `TauCeti.hasDerivAt_integral_log_abs_det_one_add_smul`: for a
bounded family `A x` of endomorphisms and a finite measure, `h ↦ ∫ log |det (1 + h A x)| dμ` has
derivative `∫ tr (A x) dμ` at `0`.

## Main results

* `TauCeti.boltzmannEntropy_map_add_smul`: the entropy of the perturbed measure, for small `h`.
* `TauCeti.hasDerivAt_toReal_boltzmannEntropy_map_add_smul`: its derivative at `0` is
  `-∫ tr Dξ dμ`; `TauCeti.hasDerivAt_toReal_boltzmannEntropy_map_add_smul_gradient`: for
  `ξ = ∇ψ` it is `-∫ Δψ dμ`.
* `TauCeti.boltzmannEntropy_ne_top_of_mem_moreauYosidaResolvent`: a JKO step for the
  Fokker–Planck energy has finite entropy.
* `TauCeti.integral_inner_eq_mul_integral_trace_fderiv_sub_of_mem_moreauYosidaResolvent` and
  `TauCeti.integral_inner_eq_mul_integral_trace_fderiv_of_mem_moreauYosidaResolvent`: the
  Euler–Lagrange equations of the JKO step for the Fokker–Planck energy and for the entropy,
  tested against a compactly supported `C¹` vector field; their gradient forms
  `TauCeti.integral_inner_eq_mul_integral_laplacian_sub_of_mem_moreauYosidaResolvent` and
  `TauCeti.integral_inner_eq_mul_integral_laplacian_of_mem_moreauYosidaResolvent`.

## References

* R. Jordan, D. Kinderlehrer and F. Otto, *The variational formulation of the Fokker–Planck
  equation*, SIAM J. Math. Anal. 29 (1998), 1–17, for the variation of the entropy along the flow
  of a vector field and the Euler–Lagrange equation of the discrete scheme.
* L. Ambrosio, N. Gigli and G. Savaré, *Gradient Flows in Metric Spaces and in the Space of
  Probability Measures*, 2nd ed., Birkhäuser 2008, Section 10.4, for the first variation of
  internal energies along perturbations of the identity.
* F. Santambrogio, *Optimal Transport for Applied Mathematicians*, Birkhäuser 2015, Section 8.3.
-/

public section

open MeasureTheory Filter Set InnerProductSpace
open scoped ENNReal NNReal Topology RealInnerProductSpace Gradient Laplacian

namespace TauCeti

section Perturbation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {ξ : E → E}

variable [MeasureSpace E] [BorelSpace E]

variable [(volume : Measure E).IsAddHaarMeasure]

/-- **The entropy along a perturbation of the identity.** For a measure `μ` finite on compact sets
and a compactly supported `C¹` vector field `ξ`, for every `h` close to `0` the image of `μ` under
`x ↦ x + h ξ(x)` has Boltzmann entropy relative to `volume`
`Ent μ - ∫ log |det (1 + h Dξ(x))| dμ(x)`, including the infinite values. -/
theorem boltzmannEntropy_map_add_smul (hξ : ContDiff ℝ 1 ξ) (hξc : HasCompactSupport ξ)
    (μ : Measure E) [IsFiniteMeasureOnCompacts μ] :
    ∀ᶠ h in 𝓝 (0 : ℝ), boltzmannEntropy volume (μ.map fun x ↦ x + h • ξ x) =
      boltzmannEntropy volume μ -
        ((∫ x, Real.log |(1 + h • fderiv ℝ ξ x).det| ∂μ : ℝ) : EReal) := by
  -- The derivative `Dξ` is continuous with compact support, hence bounded.
  have hDc : Continuous (fderiv ℝ ξ) := hξ.continuous_fderiv one_ne_zero
  have hDs : HasCompactSupport (fderiv ℝ ξ) := hξc.fderiv ℝ
  obtain ⟨L, hL⟩ : ∃ L : ℝ≥0, ∀ x, ‖fderiv ℝ ξ x‖ ≤ L :=
    let ⟨C, hC⟩ := hDc.bounded_above_of_compact_support hDs
    ⟨C.toNNReal, fun x ↦ (hC x).trans (Real.le_coe_toNNReal C)⟩
  have hdiff : Differentiable ℝ ξ := hξ.differentiable one_ne_zero
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by positivity : (0 : ℝ) < 1 / (L + 1))] with h hh
  rw [Metric.mem_ball, dist_zero_right] at hh
  have hhL : ‖h‖ * L < 1 := by
    calc ‖h‖ * L ≤ 1 / (L + 1) * L := by gcongr
      _ < 1 := by
        rw [div_mul_eq_mul_div, one_mul, div_lt_one (by positivity)]
        linarith
  have hT : ∀ x, HasFDerivAt (fun x ↦ x + h • ξ x) (1 + h • fderiv ℝ ξ x) x := fun x ↦
    (hasFDerivAt_id x).add ((hdiff x).hasFDerivAt.const_smul h)
  have hdet : ∀ x, (1 + h • fderiv ℝ ξ x).det ≠ 0 := fun x ↦
    ContinuousLinearMap.det_one_add_ne_zero <| (norm_smul h _).trans_lt <|
      (mul_le_mul_of_nonneg_left (hL x) (norm_nonneg h)).trans_lt hhL
  -- `log |det (1 + h Dξ)|` is continuous and vanishes off the support of `Dξ`.
  have hint : Integrable (fun x ↦ Real.log |(1 + h • fderiv ℝ ξ x).det|) μ := by
    have hcd : Continuous fun x ↦ (1 + h • fderiv ℝ ξ x).det :=
      ContinuousLinearMap.continuous_det.comp (continuous_const.add (hDc.const_smul h))
    refine Continuous.integrable_of_hasCompactSupport (Continuous.log ?_ fun x ↦ ?_) ?_
    · exact hcd.abs
    · exact abs_ne_zero.2 (hdet x)
    · exact hDs.comp_left (g := fun B : E →L[ℝ] E ↦ Real.log |(1 + h • B).det|)
        (by simp [ContinuousLinearMap.one_def, ContinuousLinearMap.det_id])
  -- For `‖h‖ L < 1` the perturbation is a homeomorphism, hence a measurable equivalence.
  have hlip : LipschitzWith (‖h‖₊ * L) fun x ↦ h • ξ x :=
    (lipschitzWith_smul h).comp (lipschitzWith_of_nnNorm_fderiv_le hdiff fun x ↦ by
      exact_mod_cast hL x)
  obtain ⟨e, he⟩ : ∃ e : E ≃ᵐ E, ⇑e = fun x ↦ x + h • ξ x :=
    ⟨(hlip.idAddHomeomorph ℝ (by rw [← NNReal.coe_lt_coe]; simpa using hhL)).toMeasurableEquiv,
      by simp⟩
  have hfd : fderiv ℝ e = fun x ↦ 1 + h • fderiv ℝ ξ x := by
    rw [he]
    exact funext fun x ↦ (hT x).fderiv
  have key := differentialEntropy_map_of_differentiable μ e
    (by rw [he]; exact fun x ↦ (hT x).differentiableAt)
    (ae_of_all _ fun x ↦ by rw [hfd]; exact hdet x) (by rw [hfd]; exact hint)
  rw [hfd, he, differentialEntropy_eq_neg_boltzmannEntropy,
    differentialEntropy_eq_neg_boltzmannEntropy] at key
  rw [← neg_neg (boltzmannEntropy volume _), key,
    EReal.neg_add (.inr (EReal.coe_ne_top _)) (.inr (EReal.coe_ne_bot _)), neg_neg]

/-- **The first variation of the Boltzmann entropy.** For a measure `μ`, finite on compact sets and
of finite entropy relative to `volume`, and a compactly supported `C¹` vector field `ξ`, the
entropy of the image of `μ` under `x ↦ x + h ξ(x)` has derivative `-∫ tr Dξ dμ` at `h = 0`. The
entropy is finite for `h` close to `0` by `TauCeti.boltzmannEntropy_map_add_smul`, so nothing is
lost in passing to the real part. -/
theorem hasDerivAt_toReal_boltzmannEntropy_map_add_smul (hξ : ContDiff ℝ 1 ξ)
    (hξc : HasCompactSupport ξ) (μ : Measure E) [IsFiniteMeasureOnCompacts μ]
    (hent : boltzmannEntropy volume μ ≠ ⊤) (hent' : boltzmannEntropy volume μ ≠ ⊥) :
    HasDerivAt (fun h : ℝ ↦ (boltzmannEntropy volume (μ.map fun x ↦ x + h • ξ x)).toReal)
      (-∫ x, LinearMap.trace ℝ E (fderiv ℝ ξ x : E →ₗ[ℝ] E) ∂μ) 0 := by
  have hDc : Continuous (fderiv ℝ ξ) := hξ.continuous_fderiv one_ne_zero
  have hDs : HasCompactSupport (fderiv ℝ ξ) := hξc.fderiv ℝ
  obtain ⟨L, hL⟩ := hDc.bounded_above_of_compact_support hDs
  -- Both integrands vanish off the compact support `K` of `Dξ`, so `μ` may be restricted to `K`.
  set K := tsupport (fderiv ℝ ξ)
  have : Fact (μ K < ⊤) := ⟨hDs.isCompact.measure_lt_top⟩
  have hK : ∀ x ∉ K, fderiv ℝ ξ x = 0 := fun x hx ↦ image_eq_zero_of_notMem_tsupport hx
  have hD := hasDerivAt_integral_log_abs_det_one_add_smul (μ := μ.restrict K)
    hDc.aestronglyMeasurable (ae_of_all _ hL)
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
    rw [hK x hx, ContinuousLinearMap.toLinearMap_zero, map_zero]] at hD
  obtain ⟨r, hr⟩ : ∃ r : ℝ, boltzmannEntropy volume μ = r :=
    ⟨_, (EReal.coe_toReal hent hent').symm⟩
  refine (hD.const_sub r).congr_of_eventuallyEq ?_
  filter_upwards [boltzmannEntropy_map_add_smul hξ hξc μ] with h hh
  rw [hh, hr, ← EReal.coe_sub, EReal.toReal_coe, setIntegral_eq_integral_of_forall_compl_eq_zero
    fun x hx ↦ by simp [hK x hx, ContinuousLinearMap.one_def, ContinuousLinearMap.det_id]]

/-- **A JKO step has finite entropy.** Let `V` be a potential that is integrable against every law
of finite second moment. Every step `ν` of time step `τ > 0` of the Jordan–Kinderlehrer–Otto scheme
for the energy `ρ ↦ Ent ρ + ∫ V dρ`, with the Boltzmann entropy relative to `volume`, has
`Ent ν ≠ ⊤`: the normalised restriction of `volume` to a ball has finite energy, so the penalized
energy of the step is finite. -/
theorem boltzmannEntropy_ne_top_of_mem_moreauYosidaResolvent {V : E → ℝ}
    (hV : ∀ ρ : WassersteinSpace 2 E, Integrable V ((ρ : ProbabilityMeasure E) : Measure E))
    {τ : ℝ≥0} (hτ : 0 < τ) {μ ν : WassersteinSpace 2 E}
    (hν : ν ∈ moreauYosidaResolvent (fun ρ : WassersteinSpace 2 E ↦
      boltzmannEntropy volume ((ρ : ProbabilityMeasure E) : Measure E) +
        potentialEnergy V ((ρ : ProbabilityMeasure E) : Measure E)) τ μ) :
    boltzmannEntropy volume ((ν : ProbabilityMeasure E) : Measure E) ≠ ⊤ := by
  have hpot : ∀ ρ : WassersteinSpace 2 E,
      potentialEnergy V ((ρ : ProbabilityMeasure E) : Measure E) =
        ((∫ x, V x ∂((ρ : ProbabilityMeasure E) : Measure E) : ℝ) : EReal) := fun ρ ↦
    potentialEnergy_of_integrable (hV ρ)
  obtain ⟨ρ₀, h₀, -, -⟩ := exists_boltzmannEntropy_ne_top_and_ne_bot_and_wassersteinEDist_dirac_le
    (m := volume) (p := 2) (x := (0 : E)) (by simp [Measure.support_eq_univ]) one_pos
  have hmy := moreauYosida_le (fun ρ : WassersteinSpace 2 E ↦
      boltzmannEntropy volume ((ρ : ProbabilityMeasure E) : Measure E) +
        potentialEnergy V ((ρ : ProbabilityMeasure E) : Measure E)) τ (edist_ne_top μ ρ₀)
  have hfin : edist μ ρ₀ ^ 2 / (2 * τ) ≠ ⊤ :=
    ENNReal.div_ne_top (ENNReal.pow_ne_top (edist_ne_top μ ρ₀))
      (mul_ne_zero two_ne_zero (by exact_mod_cast hτ.ne'))
  have hν' := apply_ne_top_of_mem_moreauYosidaResolvent hν <| ne_top_of_le_ne_top
    (EReal.add_ne_top (EReal.add_ne_top h₀ (by simp [hpot])) (by simpa using hfin)) hmy
  intro h
  rw [h, hpot, EReal.top_add_coe] at hν'
  exact hν' rfl

end Perturbation

section InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {ξ : E → E} {ψ : E → ℝ}

variable [MeasureSpace E] [BorelSpace E]

variable [(volume : Measure E).IsAddHaarMeasure]

/-- **The first variation of the Boltzmann entropy along a gradient field.** For a measure `μ`,
finite on compact sets and of finite entropy relative to `volume`, and a compactly supported `C²`
function `ψ`, the entropy of the image of `μ` under `x ↦ x + h ∇ψ(x)` has derivative `-∫ Δψ dμ` at
`h = 0`: the case `ξ = ∇ψ` of `TauCeti.hasDerivAt_toReal_boltzmannEntropy_map_add_smul`, since the
trace of the Hessian endomorphism `D∇ψ` is the Laplacian. -/
theorem hasDerivAt_toReal_boltzmannEntropy_map_add_smul_gradient (hψ : ContDiff ℝ 2 ψ)
    (hψc : HasCompactSupport ψ) (μ : Measure E) [IsFiniteMeasureOnCompacts μ]
    (hent : boltzmannEntropy volume μ ≠ ⊤) (hent' : boltzmannEntropy volume μ ≠ ⊥) :
    HasDerivAt (fun h : ℝ ↦ (boltzmannEntropy volume (μ.map fun x ↦ x + h • ∇ ψ x)).toReal)
      (-∫ x, Δ ψ x ∂μ) 0 := by
  simpa only [laplacian_eq_trace_fderiv_gradient] using
    hasDerivAt_toReal_boltzmannEntropy_map_add_smul
      (hψ.gradient_right (m := 1) (by norm_num)) hψc.gradient μ hent hent'

/-- **The Euler–Lagrange equation of the JKO step for the Fokker–Planck energy.** Let `V` be a
differentiable potential whose gradient grows at most linearly, `‖∇V x‖ ≤ C (1 + ‖x‖)`. Let `ν` be
a step of time step `τ > 0` from `μ` of the Jordan–Kinderlehrer–Otto scheme for the energy
`ρ ↦ Ent ρ + ∫ V dρ`, with the Boltzmann entropy relative to `volume`, and let `γ` be an optimal
coupling of `ν` and `μ`. Then for every compactly supported `C¹` vector field `ξ`,

`∫ ⟪x - y, ξ x⟫ dγ(x, y) = τ (∫ tr Dξ dν - ∫ ⟪∇V, ξ⟫ dν)`,

a weak form of the implicit Euler step `(ν - μ) / τ = Δν + div (ν ∇V)` of the Fokker–Planck
equation. -/
theorem integral_inner_eq_mul_integral_trace_fderiv_sub_of_mem_moreauYosidaResolvent
    (hξ : ContDiff ℝ 1 ξ) (hξc : HasCompactSupport ξ) {V : E → ℝ} {C : ℝ}
    (hV : Differentiable ℝ V) (hV' : ∀ x, ‖∇ V x‖ ≤ C * (1 + ‖x‖)) {τ : ℝ≥0} (hτ : 0 < τ)
    {μ ν : WassersteinSpace 2 E} {γ : Measure (E × E)}
    (hν : ν ∈ moreauYosidaResolvent (fun ρ : WassersteinSpace 2 E ↦
      boltzmannEntropy volume ((ρ : ProbabilityMeasure E) : Measure E) +
        potentialEnergy V ((ρ : ProbabilityMeasure E) : Measure E)) τ μ)
    (hγ : IsOptimalCoupling (fun z : E × E ↦ edist z.1 z.2 ^ (2 : ℝ)) γ
      ((ν : ProbabilityMeasure E) : Measure E) ((μ : ProbabilityMeasure E) : Measure E)) :
    ∫ z, ⟪z.1 - z.2, ξ z.1⟫ ∂γ =
      τ * (∫ x, LinearMap.trace ℝ E (fderiv ℝ ξ x : E →ₗ[ℝ] E)
          ∂((ν : ProbabilityMeasure E) : Measure E) -
        ∫ x, ⟪∇ V x, ξ x⟫ ∂((ν : ProbabilityMeasure E) : Measure E)) := by
  set ρ := ((ν : ProbabilityMeasure E) : Measure E)
  have hρ : MemLp id 2 ρ := ν.hasFiniteMoment.memLp_id
  have hent : boltzmannEntropy volume ρ ≠ ⊤ :=
    boltzmannEntropy_ne_top_of_mem_moreauYosidaResolvent
      (fun ρ' ↦ integrable_comp_of_norm_gradient_le hV hV' ρ'.hasFiniteMoment.memLp_id) hτ hν
  have hent' : boltzmannEntropy volume ρ ≠ ⊥ :=
    WassersteinSpace.boltzmannEntropy_volume_ne_bot (by simp) ν
  have hξ2 : MemLp ξ 2 ρ := hξ.continuous.memLp_of_hasCompactSupport hξc
  obtain ⟨r, hr⟩ : ∃ r : ℝ, boltzmannEntropy volume ρ = r :=
    ⟨_, (EReal.coe_toReal hent hent').symm⟩
  -- Along the perturbation, the energy is the real function `f_ent + f_pot` near `h = 0`.
  have hf : ∀ᶠ h in 𝓝 (0 : ℝ), ∀ ν' : WassersteinSpace 2 E,
      ((ν' : ProbabilityMeasure E) : Measure E) = ρ.map (fun x ↦ x + h • ξ x) →
      boltzmannEntropy volume ((ν' : ProbabilityMeasure E) : Measure E) +
          potentialEnergy V ((ν' : ProbabilityMeasure E) : Measure E) =
        (((boltzmannEntropy volume (ρ.map fun x ↦ x + h • ξ x)).toReal +
          ∫ x, V (x + h • ξ x) ∂ρ : ℝ) : EReal) := by
    filter_upwards [boltzmannEntropy_map_add_smul hξ hξc ρ] with h hh ν' hν'
    have hT : AEMeasurable (fun x ↦ x + h • ξ x) ρ :=
      aemeasurable_id.add (hξ2.aestronglyMeasurable.aemeasurable.const_smul h)
    rw [hν', hh, hr, ← EReal.coe_sub, EReal.toReal_coe, potentialEnergy_of_integrable
      ((integrable_map_measure hV.continuous.aestronglyMeasurable hT).2
        (integrable_comp_of_norm_gradient_le (V := V) hV hV' (hρ.add (hξ2.const_smul h)))),
      integral_map hT hV.continuous.aestronglyMeasurable, ← EReal.coe_add]
  rw [integral_inner_eq_neg_mul_of_mem_moreauYosidaResolvent hτ hν hγ hξ2 hf
    ((hasDerivAt_toReal_boltzmannEntropy_map_add_smul hξ hξc ρ hent hent').add
      (hasDerivAt_integral_comp_add_smul hV hV' hρ hξ2))]
  ring

/-- **The Euler–Lagrange equation of the JKO step for the Fokker–Planck energy, gradient form.**
With `V`, `ν`, `μ` and `γ` as in
`TauCeti.integral_inner_eq_mul_integral_trace_fderiv_sub_of_mem_moreauYosidaResolvent`, for every
compactly supported `C²` function `ψ`,

`∫ ⟪x - y, ∇ψ x⟫ dγ(x, y) = τ (∫ Δψ dν - ∫ ⟪∇V, ∇ψ⟫ dν)`. -/
theorem integral_inner_eq_mul_integral_laplacian_sub_of_mem_moreauYosidaResolvent
    (hψ : ContDiff ℝ 2 ψ) (hψc : HasCompactSupport ψ) {V : E → ℝ} {C : ℝ}
    (hV : Differentiable ℝ V) (hV' : ∀ x, ‖∇ V x‖ ≤ C * (1 + ‖x‖)) {τ : ℝ≥0} (hτ : 0 < τ)
    {μ ν : WassersteinSpace 2 E} {γ : Measure (E × E)}
    (hν : ν ∈ moreauYosidaResolvent (fun ρ : WassersteinSpace 2 E ↦
      boltzmannEntropy volume ((ρ : ProbabilityMeasure E) : Measure E) +
        potentialEnergy V ((ρ : ProbabilityMeasure E) : Measure E)) τ μ)
    (hγ : IsOptimalCoupling (fun z : E × E ↦ edist z.1 z.2 ^ (2 : ℝ)) γ
      ((ν : ProbabilityMeasure E) : Measure E) ((μ : ProbabilityMeasure E) : Measure E)) :
    ∫ z, ⟪z.1 - z.2, ∇ ψ z.1⟫ ∂γ =
      τ * (∫ x, Δ ψ x ∂((ν : ProbabilityMeasure E) : Measure E) -
        ∫ x, ⟪∇ V x, ∇ ψ x⟫ ∂((ν : ProbabilityMeasure E) : Measure E)) := by
  simpa only [laplacian_eq_trace_fderiv_gradient] using
    integral_inner_eq_mul_integral_trace_fderiv_sub_of_mem_moreauYosidaResolvent
      (hψ.gradient_right (m := 1) (by norm_num)) hψc.gradient hV hV' hτ hν hγ

/-- **The Euler–Lagrange equation of the JKO step for the entropy.** Let `ν` be a step of time step
`τ > 0` from `μ` of the Jordan–Kinderlehrer–Otto scheme for the Boltzmann entropy relative to
`volume`, and `γ` an optimal coupling of `ν` and `μ`. Then for every compactly supported `C¹`
vector field `ξ`, `∫ ⟪x - y, ξ x⟫ dγ(x, y) = τ ∫ tr Dξ dν`: a weak form of the implicit Euler step
`(ν - μ) / τ = Δν` of the heat equation. -/
theorem integral_inner_eq_mul_integral_trace_fderiv_of_mem_moreauYosidaResolvent
    (hξ : ContDiff ℝ 1 ξ) (hξc : HasCompactSupport ξ) {τ : ℝ≥0} (hτ : 0 < τ)
    {μ ν : WassersteinSpace 2 E} {γ : Measure (E × E)}
    (hν : ν ∈ moreauYosidaResolvent (fun ρ : WassersteinSpace 2 E ↦
      boltzmannEntropy volume ((ρ : ProbabilityMeasure E) : Measure E)) τ μ)
    (hγ : IsOptimalCoupling (fun z : E × E ↦ edist z.1 z.2 ^ (2 : ℝ)) γ
      ((ν : ProbabilityMeasure E) : Measure E) ((μ : ProbabilityMeasure E) : Measure E)) :
    ∫ z, ⟪z.1 - z.2, ξ z.1⟫ ∂γ =
      τ * ∫ x, LinearMap.trace ℝ E (fderiv ℝ ξ x : E →ₗ[ℝ] E)
        ∂((ν : ProbabilityMeasure E) : Measure E) := by
  -- This is the case `V = 0` of the Fokker–Planck energy.
  have hφ : (fun ρ : WassersteinSpace 2 E ↦
      boltzmannEntropy volume ((ρ : ProbabilityMeasure E) : Measure E) +
        potentialEnergy (fun _ ↦ (0 : ℝ)) ((ρ : ProbabilityMeasure E) : Measure E)) =
      fun ρ : WassersteinSpace 2 E ↦
        boltzmannEntropy volume ((ρ : ProbabilityMeasure E) : Measure E) := by
    funext ρ
    rw [potentialEnergy_of_integrable (V := fun _ ↦ (0 : ℝ)) (integrable_zero _ _ _),
      integral_zero, EReal.coe_zero, add_zero]
  have h := integral_inner_eq_mul_integral_trace_fderiv_sub_of_mem_moreauYosidaResolvent hξ hξc
    (V := fun _ ↦ 0) (C := 0) (differentiable_const 0) (fun x ↦ by simp) hτ (hφ ▸ hν) hγ
  simpa using h

/-- **The Euler–Lagrange equation of the JKO step for the entropy, gradient form.** With `ν`, `μ`
and `γ` as in `TauCeti.integral_inner_eq_mul_integral_trace_fderiv_of_mem_moreauYosidaResolvent`,
for every compactly supported `C²` function `ψ`, `∫ ⟪x - y, ∇ψ x⟫ dγ(x, y) = τ ∫ Δψ dν`. -/
theorem integral_inner_eq_mul_integral_laplacian_of_mem_moreauYosidaResolvent
    (hψ : ContDiff ℝ 2 ψ) (hψc : HasCompactSupport ψ) {τ : ℝ≥0} (hτ : 0 < τ)
    {μ ν : WassersteinSpace 2 E} {γ : Measure (E × E)}
    (hν : ν ∈ moreauYosidaResolvent (fun ρ : WassersteinSpace 2 E ↦
      boltzmannEntropy volume ((ρ : ProbabilityMeasure E) : Measure E)) τ μ)
    (hγ : IsOptimalCoupling (fun z : E × E ↦ edist z.1 z.2 ^ (2 : ℝ)) γ
      ((ν : ProbabilityMeasure E) : Measure E) ((μ : ProbabilityMeasure E) : Measure E)) :
    ∫ z, ⟪z.1 - z.2, ∇ ψ z.1⟫ ∂γ =
      τ * ∫ x, Δ ψ x ∂((ν : ProbabilityMeasure E) : Measure E) := by
  simpa only [laplacian_eq_trace_fderiv_gradient] using
    integral_inner_eq_mul_integral_trace_fderiv_of_mem_moreauYosidaResolvent
      (hψ.gradient_right (m := 1) (by norm_num)) hψc.gradient hτ hν hγ

end InnerProductSpace

end TauCeti
