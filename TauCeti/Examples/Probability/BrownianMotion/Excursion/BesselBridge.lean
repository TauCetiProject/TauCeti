/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.BrownianMotion.Excursion.BesselBridge

/-!
# Examples: the normalized excursion as the norm of three Brownian bridges

Every normalized excursion has the law, on the space of continuous paths, of the Euclidean norm of
three independent Brownian bridges. In particular the two have the same law at each time.
-/

public section

open MeasureTheory ProbabilityTheory TauCeti unitInterval

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {e : Ω → C(I, ℝ)}
  {P : Measure Ω} {P' : Measure Ω'} {b : Fin 3 → Ω' → C(I, ℝ)}

/-- A normalized excursion has the law of the norm of three independent Brownian bridges. -/
example (he : IsNormalizedExcursion e P) (hindep : iIndepFun b P')
    (hb : ∀ i, IsBrownianBridge (b i) P') :
    IdentDistrib e (fun ω ↦ (⟨fun s ↦ ‖(WithLp.toLp 2 fun i ↦ b i ω s : EuclideanSpace ℝ (Fin 3))‖,
      by fun_prop⟩ : C(I, ℝ))) P P' :=
  have h := hindep.isNormalizedExcursion_norm_brownianBridge hb
  ⟨he.aemeasurable, h.aemeasurable, he.map_eq h he.aemeasurable h.aemeasurable⟩

/-- At each time `s` of `[0, 1]`, a normalized excursion has the law of the Euclidean norm of the
values at `s` of three independent Brownian bridges. -/
example (he : IsNormalizedExcursion e P) (hindep : iIndepFun b P')
    (hb : ∀ i, IsBrownianBridge (b i) P') (s : I) :
    IdentDistrib (fun ω ↦ e ω s)
      (fun ω ↦ ‖(WithLp.toLp 2 fun i ↦ b i ω s : EuclideanSpace ℝ (Fin 3))‖) P P' := by
  have h := hindep.isNormalizedExcursion_norm_brownianBridge hb
  exact (IdentDistrib.mk he.aemeasurable h.aemeasurable
    (he.map_eq h he.aemeasurable h.aemeasurable)).comp (ContinuousMap.measurable_eval s)
