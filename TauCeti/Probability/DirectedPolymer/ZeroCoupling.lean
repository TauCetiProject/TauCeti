/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.BrownianMotion.Bridge.Interval
public import TauCeti.Probability.DirectedPolymer.Continuum
import TauCeti.Analysis.PDE.HeatKernel.CauchyPotential.Gaussian
import TauCeti.Probability.BrownianMotion.Bridge.Density

/-!
# The continuum directed random polymer at zero coupling

For the coupling `β = 0` the noise does not act. The heat kernel
`p_(t-s)(y, x) = (2πκ(t-s))^(-1/2) exp (-(y - x)² / (2κ(t-s)))` is an environment, every environment
almost surely equals it at all its arguments, and the point-to-point polymer from `(x, s)` to
`(y, t)` is the Brownian bridge of rate `κ` between these points, almost surely.

## Main results

* `TauCeti.isPolymerEnvironment_heatKernel`: for `κ > 0` the heat kernel is an environment.
* `TauCeti.isChapmanKolmogorov_heatKernel`: it satisfies the Chapman–Kolmogorov identity.
* `TauCeti.IsPolymerEnvironment.ae_eq_heatKernel`: every environment with `β = 0` is almost surely
  the heat kernel.
* `TauCeti.IsPolymerEnvironment.isPointToPointPolymer_intervalBrownianBridgeMeasure`: the law of the
  Brownian bridge, for every noise, is a polymer.
* `TauCeti.IsPolymerEnvironment.ae_eq_intervalBrownianBridgeMeasure`: every polymer is almost surely
  the law of the Brownian bridge.

## References

* T. Alberts, K. Khanin, J. Quastel, *The continuum directed random polymer*, J. Stat. Phys. 154
  (2014), arXiv:1202.4403, §4 and §5.1.
-/

public section

open MeasureTheory ProbabilityTheory Set Function
open scoped ENNReal NNReal

namespace TauCeti

open DirectedPolymer

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {κ : ℝ}
  {W : Lp ℝ 2 ((volume : Measure ℝ).prod (volume : Measure ℝ)) → Ω → ℝ}
  {Z : ForwardPair ℝ → Ω → ℝ} {q : ForwardPair ℝ}

/-- The time argument of the heat kernel between the points of a forward pair is positive. -/
private theorem heatKernel_time_pos (hκ : 0 < κ) (q : ForwardPair ℝ) :
    0 < κ * (q.val.2.2 - q.val.1.2) / 2 :=
  half_pos (mul_pos hκ (sub_pos.2 q.property))

/-- The heat kernel between two space-time points is continuous in the points. -/
private theorem continuous_heatKernel_forwardPair (hκ : 0 < κ) :
    Continuous fun q : ForwardPair ℝ ↦
      heatKernel (κ * (q.val.2.2 - q.val.1.2) / 2) (q.val.2.1 - q.val.1.1) :=
  continuous_iff_continuousAt.2 fun q ↦
    (contDiffAt_heatKernel_uncurry (E := ℝ)
      (p := (κ * (q.val.2.2 - q.val.1.2) / 2, q.val.2.1 - q.val.1.1))
      (heatKernel_time_pos hκ q) (k := 0)).continuousAt.comp
        (f := fun q : ForwardPair ℝ ↦ (κ * (q.val.2.2 - q.val.1.2) / 2, q.val.2.1 - q.val.1.1))
        (by fun_prop)

/-- **The environment at zero coupling.** For `κ > 0` the heat kernel is an environment with the
coupling `β = 0`. -/
theorem isPolymerEnvironment_heatKernel (hW : IsIsonormal W P) (hκ : 0 < κ) :
    IsPolymerEnvironment κ 0 W P
      fun q _ ↦ heatKernel (κ * (q.val.2.2 - q.val.1.2) / 2) (q.val.2.1 - q.val.1.1) where
  __ := isLineFourParameterField_heatKernel hW κ
  ae_continuous := .of_forall fun _ ↦ continuous_heatKernel_forwardPair hκ
  ae_pos := .of_forall fun _ q ↦ heatKernel_pos (heatKernel_time_pos hκ q) _

/-- The heat kernel satisfies the Chapman–Kolmogorov identity. For `κ ≤ 0` it is zero by
convention. -/
theorem isChapmanKolmogorov_heatKernel (κ : ℝ) :
    IsChapmanKolmogorov volume fun q : ForwardPair ℝ ↦
      heatKernel (κ * (q.val.2.2 - q.val.1.2) / 2) (q.val.2.1 - q.val.1.1) :=
  isChapmanKolmogorov_iff.2 fun p _ h₁ h₂ ↦
    integral_heatKernel_mul_heatKernel h₁ h₂ p.val.1.1 p.val.2.1

/-- In the environment of the heat kernel, the polymer density is the density of the Brownian bridge
of rate `κ`, a quotient of Gaussian densities. -/
private theorem pointToPointDensity_heatKernel (hκ : 0 < κ) {p q : ℝ × ℝ} (hpq : p.2 < q.2) {k : ℕ}
    {τ : Fin k → ℝ} (hτ : StrictMono τ) (hmem : ∀ i, τ i ∈ Ioo p.2 q.2) (u : Fin k → ℝ) :
    (pointToPointDensity (fun q : ForwardPair ℝ ↦
        heatKernel (κ * (q.val.2.2 - q.val.1.2) / 2) (q.val.2.1 - q.val.1.1)) p q τ u : ℝ) =
      (∏ j, gaussianPDFReal 0 (κ * tupleSpacings p.2 q.2 τ j).toNNReal
        (tupleSpacings p.1 q.1 u j)) /
          gaussianPDFReal 0 (κ * (q.2 - p.2)).toNNReal (q.1 - p.1) := by
  rw [coe_pointToPointDensity (fun q ↦ (heatKernel_pos (heatKernel_time_pos hκ q) _).le) hpq hτ
    hmem]
  simp only [heatKernel_half_eq_gaussianPDFReal, snd_vertices, fst_vertices, tupleSpacings_apply]

namespace IsPolymerEnvironment

/-- An environment with the coupling `β = 0` has a positive diffusivity `κ`, because the heat kernel
vanishes for `κ ≤ 0` by convention. -/
theorem pos_of_zero_coupling (hZ : IsPolymerEnvironment κ 0 W P Z) : 0 < κ := by
  by_contra! hκ
  have := hZ.toIsIsonormal.isProbabilityMeasure
  let q : ForwardPair ℝ := ⟨((0, 0), (0, 1)), zero_lt_one⟩
  obtain ⟨ω, h, hpos⟩ := ((hZ.ae_eq_kernel q (mem_univ _) (mem_univ _)).and hZ.ae_pos).exists
  refine (hpos q).ne' (h.trans (heatKernel_real_of_nonpos ?_ _))
  simp only [q]
  linarith

/-- **Every environment at zero coupling is the heat kernel**: almost surely
`Z(x, s; y, t) = p_(t-s)(y, x)` for all `x`, `y` and `s < t`. -/
theorem ae_eq_heatKernel (hZ : IsPolymerEnvironment κ 0 W P Z) :
    ∀ᵐ ω ∂P, ∀ q : ForwardPair ℝ,
      Z q ω = heatKernel (κ * (q.val.2.2 - q.val.1.2) / 2) (q.val.2.1 - q.val.1.1) := by
  obtain ⟨D, hD, hDd⟩ := TopologicalSpace.exists_countable_dense (ForwardPair ℝ)
  have h := (ae_ball_iff hD).2 fun q _ ↦ hZ.ae_eq_kernel q (mem_univ _) (mem_univ _)
  filter_upwards [h, hZ.ae_continuous] with ω h hc
  exact congrFun (hc.ext_on hDd (continuous_heatKernel_forwardPair hZ.pos_of_zero_coupling) h)

/-- **The polymer at zero coupling.** The law of the Brownian bridge of rate `κ` from `(x, s)` to
`(y, t)`, the same for every noise, is the polymer between these points in every environment with
the coupling `β = 0`. -/
theorem isPointToPointPolymer_intervalBrownianBridgeMeasure
    (hZ : IsPolymerEnvironment κ 0 W P Z) (q : ForwardPair ℝ) :
    IsPointToPointPolymer W P Z q fun _ ↦
      intervalBrownianBridgeMeasure q.val.1.2 q.val.2.2 κ q.val.1.1 q.val.2.1 where
  measurable := measurable_const
  isProbabilityMeasure _ := inferInstance
  ae_ae_eval_eq := .of_forall fun _ ↦
    (ae_eval_left_intervalBrownianBridgeMeasure q.property.le ..).and
      (ae_eval_right_intervalBrownianBridgeMeasure q.property ..)
  ae_map_eval_eq := by
    filter_upwards [hZ.ae_eq_heatKernel] with ω h k τ hτ hmem
    have hκ := hZ.pos_of_zero_coupling
    rw [map_eval_intervalBrownianBridgeMeasure_eq_withDensity hκ q.property _ _ hτ hmem, funext h]
    congr with u
    rw [← pointToPointDensity_heatKernel hκ q.property (fun _ _ h ↦ hτ h) hmem,
      ENNReal.ofReal_coe_nnreal]

/-- Every polymer in an environment with the coupling `β = 0` is almost surely the law of the
Brownian bridge of rate `κ` between its end points. -/
theorem ae_eq_intervalBrownianBridgeMeasure (hZ : IsPolymerEnvironment κ 0 W P Z)
    {Q : Ω → Measure C(Icc q.val.1.2 q.val.2.2, ℝ)} (hQ : IsPointToPointPolymer W P Z q Q) :
    Q =ᵐ[P] fun _ ↦ intervalBrownianBridgeMeasure q.val.1.2 q.val.2.2 κ q.val.1.1 q.val.2.1 :=
  hQ.ae_eq (hZ.isPointToPointPolymer_intervalBrownianBridgeMeasure q)

end IsPolymerEnvironment

end TauCeti
