/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Topology.Algebra.Module.Determinant
import Mathlib.Topology.Metrizable.Urysohn
import TauCeti.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import TauCeti.MeasureTheory.Measure.Disintegration.Weighted
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Probability.Independence.Integration

/-!
# Conditioning on the value of a vector at every point

The conditional law of `D` given `U = u` is determined only for almost every `u`. This file
computes it at every `u`, in a situation where two continuous versions are available.

Let `ξ` be a random vector with a bounded continuous density `p`, independent of `V`, and let the
random vector `U` solve `a U = ξ + y V`, with `a` a linear automorphism. Given `V`, the vector `U`
has density `u ↦ |det a| p(a u - y V)`, so for `D = Ψ U V` with `Ψ` continuous in its first
argument, the weighted conditional law of `D` at `u` is given by
`h ↦ E[|det a| p(a u - y V) h(Ψ u V)]`. If on the other hand `U` has a continuous density `q`
and `D - R U` is independent of `U` for a continuous function `R` (a regression of `D` on `U`),
it is given by `h ↦ q(u) E[h(D - R U + R u)]`. Both depend continuously on `u`, so they agree for
every `u` and not only for almost every one.

For Gaussian vectors, `R` is the linear regression. The identity then evaluates the integrand of
the Kac–Rice formula at a fixed level, where a statement for almost every level is of no use.

## Main results

* `TauCeti.lintegral_comp_prodMk_eq_lintegral_abs_det_mul_comp_sub_mul`: the joint law of `U` and
  `D = Ψ U V`, by conditioning on `V`.
* `TauCeti.lintegral_abs_det_mul_comp_sub_mul_eq_mul_lintegral`: the two versions agree at
  every point.
-/

public section

open Function MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace TauCeti

variable {Ω 𝓧 E F : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝓧] [MeasurableSpace F]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E]

/-- The joint law of `U` and `D = Ψ U V`, when `a U = ξ + y V` for `ξ` of density `p`
independent of `V`: given `V`, the vector `U` has density `u ↦ |det a| p(a u - y V)`, so
`E[H(U, D)] = ∫ E[|det a| p(a u - y V) H(u, Ψ u V)] dμ(u)`. -/
theorem lintegral_comp_prodMk_eq_lintegral_abs_det_mul_comp_sub_mul {P : Measure Ω}
    [IsFiniteMeasure P] {μ : Measure E} [μ.IsAddHaarMeasure] {ξ U : Ω → E} {V : Ω → 𝓧} {D : Ω → F}
    (hV : AEMeasurable V P) {p : E → ℝ≥0∞} (hp : Measurable p)
    (hξ : HasLaw ξ (μ.withDensity p) P) (hind : IndepFun V ξ P) {a : E ≃L[ℝ] E} {y : 𝓧 → E}
    (hy : Measurable y) (hU : ∀ᵐ ω ∂P, a (U ω) = ξ ω + y (V ω)) {Ψ : E → 𝓧 → F}
    (hΨ : Measurable (uncurry Ψ)) (hD : ∀ᵐ ω ∂P, D ω = Ψ (U ω) (V ω)) {H : E × F → ℝ≥0∞}
    (hH : Measurable H) :
    ∫⁻ ω, H (U ω, D ω) ∂P = ∫⁻ u, ∫⁻ ω, ENNReal.ofReal |(a : E →L[ℝ] E).det| *
      p (a u - y (V ω)) * H (u, Ψ u (V ω)) ∂P ∂μ := by
  have := FiniteDimensional.proper ℝ E
  -- `(U, D)` as a function of `(V, ξ)`.
  let T : 𝓧 × E → E × F := fun z ↦ (a.symm (z.2 + y z.1), Ψ (a.symm (z.2 + y z.1)) z.1)
  have hT : Measurable T := by
    have h : Measurable fun z : 𝓧 × E ↦ a.symm (z.2 + y z.1) :=
      a.symm.continuous.measurable.comp (by fun_prop)
    exact h.prodMk (hΨ.comp (h.prodMk measurable_fst))
  have hUD : ∀ᵐ ω ∂P, H (U ω, D ω) = H (T (V ω, ξ ω)) := by
    filter_upwards [hU, hD] with ω h₁ h₂
    simp only [T, h₂, ← h₁, a.symm_apply_apply]
  have hW : Measurable fun z : E × 𝓧 ↦ ENNReal.ofReal |(a : E →L[ℝ] E).det| *
      p (a z.1 - y z.2) * H (z.1, Ψ z.1 z.2) :=
    (measurable_const.mul (hp.comp (by fun_prop))).mul
      (hH.comp (measurable_fst.prodMk (hΨ.comp (measurable_fst.prodMk measurable_snd))))
  calc
    _ = ∫⁻ v, ∫⁻ x, p x * H (T (v, x)) ∂μ ∂P.map V := by
      rw [lintegral_congr_ae hUD, hind.lintegral_comp_prodMk_eq_lintegral_lintegral hV
        hξ.aemeasurable (G := fun z ↦ H (T z)) (hH.comp hT), hξ.map_eq]
      refine lintegral_congr fun v ↦ ?_
      exact lintegral_withDensity_eq_lintegral_mul _ hp ((hH.comp hT).comp measurable_prodMk_left)
    _ = ∫⁻ v, ∫⁻ u, ENNReal.ofReal |(a : E →L[ℝ] E).det| * p (a u - y v) *
          H (u, Ψ u v) ∂μ ∂P.map V := by
      refine lintegral_congr fun v ↦ ?_
      rw [lintegral_eq_lintegral_abs_det_mul_comp_sub μ a (y v)
        fun x ↦ p x * H (T (v, x))]
      simp only [T, sub_add_cancel, a.symm_apply_apply, mul_assoc]
    _ = ∫⁻ u, ∫⁻ v, ENNReal.ofReal |(a : E →L[ℝ] E).det| * p (a u - y v) *
          H (u, Ψ u v) ∂P.map V ∂μ :=
      lintegral_lintegral_swap (hW.comp measurable_swap).aemeasurable
    _ = _ := lintegral_congr fun u ↦
      lintegral_map' (hW.comp measurable_prodMk_left).aemeasurable hV

/-- **Conditioning on the value of a vector at every point.** Let `ξ` have a bounded continuous
density `p` and be independent of `V`, let `a U = ξ + y V` for a linear automorphism `a`, and let
`D = Ψ U V` with `Ψ` continuous in its first argument. If `U` has a continuous density `q` and
`D - R U` is independent of `U` for a continuous function `R`, then at every point `u`, and for
every measurable `h ≥ 0`,
`E[|det a| p(a u - y V) h(Ψ u V)] = q(u) E[h(D - R U + R u)]`.
Both sides are the density of `U` at `u` times the conditional mean of `h D` given `U = u`. The
vector `D` may take its values in any second countable topological group, written additively. -/
theorem lintegral_abs_det_mul_comp_sub_mul_eq_mul_lintegral [AddGroup F] [TopologicalSpace F]
    [IsTopologicalAddGroup F] [SecondCountableTopology F] [BorelSpace F] {P : Measure Ω}
    [IsFiniteMeasure P] {μ : Measure E} [μ.IsAddHaarMeasure] {ξ U : Ω → E} {V : Ω → 𝓧} {D : Ω → F}
    (hV : AEMeasurable V P) {p : E → ℝ≥0∞} (hp : Continuous p) {C : ℝ≥0∞} (hC : C ≠ ∞)
    (hpC : ∀ x, p x ≤ C) (hξ : HasLaw ξ (μ.withDensity p) P) (hind : IndepFun V ξ P)
    {a : E ≃L[ℝ] E} {y : 𝓧 → E} (hy : Measurable y) (hU : ∀ᵐ ω ∂P, a (U ω) = ξ ω + y (V ω))
    {Ψ : E → 𝓧 → F} (hΨ : ∀ u, Measurable (Ψ u)) (hΨc : ∀ v, Continuous (Ψ · v))
    (hD : ∀ᵐ ω ∂P, D ω = Ψ (U ω) (V ω)) {q : E → ℝ≥0∞} (hq : Continuous q)
    (hUq : HasLaw U (μ.withDensity q) P) {R : E → F} (hR : Continuous R)
    (hres : IndepFun (fun ω ↦ D ω - R (U ω)) U P) (u : E) {h : F → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ ω, ENNReal.ofReal |(a : E →L[ℝ] E).det| * p (a u - y (V ω)) * h (Ψ u (V ω)) ∂P =
      q u * ∫⁻ ω, h (D ω - R (U ω) + R u) ∂P := by
  have := FiniteDimensional.proper ℝ E
  have hΨm : Measurable (uncurry Ψ) := measurable_uncurry_of_continuous_of_measurable hΨc hΨ
  have hDm : AEMeasurable D P := AEMeasurable.congr
    (hΨm.comp_aemeasurable (hUq.aemeasurable.prodMk hV)) (hD.mono fun ω hω ↦ hω.symm)
  have hZ : AEMeasurable (fun ω ↦ D ω - R (U ω)) P :=
    hDm.sub (hR.measurable.comp_aemeasurable hUq.aemeasurable)
  let c := ENNReal.ofReal |(a : E →L[ℝ] E).det|
  let W : E → Ω → ℝ≥0∞ := fun u ω ↦ c * p (a u - y (V ω))
  have hW (u : E) : AEMeasurable (W u) P :=
    (hp.measurable.comp_aemeasurable (by fun_prop)).const_mul _
  have hWC (u : E) : ∀ᵐ ω ∂P, W u ω ≤ c * C := .of_forall fun ω ↦ mul_le_mul_right (hpC _) _
  have hWc (u : E) : ∀ᵐ ω ∂P, ContinuousAt (W · ω) u := .of_forall fun ω ↦
    ((ENNReal.continuous_const_mul ENNReal.ofReal_ne_top).comp (hp.comp (by fun_prop))).continuousAt
  have hCfin : ∫⁻ _, c * C ∂P ≠ ∞ :=
    (lintegral_const_lt_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hC)).ne
  have hlevel {H : E × F → ℝ≥0∞} (hH : Measurable H) :=
    lintegral_comp_prodMk_eq_lintegral_abs_det_mul_comp_sub_mul (μ := μ) hV hp.measurable hξ hind hy
      hU hΨm hD hH
  -- The density of `U` is the mean of the weights: the continuous versions agree.
  have hqW : q = fun u ↦ ∫⁻ ω, W u ω ∂P := by
    have hWcont := continuous_lintegral_of_dominated hW hWC hCfin hWc
    refine Measure.eq_of_ae_eq (μ := μ) (ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite
      hq.measurable hWcont.measurable fun s hs _ ↦ ?_) hq hWcont
    have h₂ : ∫⁻ ω, s.indicator (1 : E → ℝ≥0∞) (U ω) ∂P = ∫⁻ u in s, q u ∂μ := by
      rw [hUq.lintegral_comp (by fun_prop), lintegral_indicator_one hs, withDensity_apply _ hs]
    rw [← h₂, hlevel (H := fun z ↦ s.indicator 1 z.1) (by fun_prop), ← lintegral_indicator hs]
    refine lintegral_congr fun u ↦ ?_
    by_cases hu : u ∈ s <;> simp [hu, W, c]
  have hqC (u : E) : q u ≤ ∫⁻ _, c * C ∂P := by
    rw [hqW]
    exact lintegral_mono_ae (hWC u)
  have hUD := hUq.aemeasurable.prodMk hDm
  have hconst (u : E) (g : Ω → ℝ≥0∞) : ∫⁻ ω, q u * g ω ∂P = q u * ∫⁻ ω, g ω ∂P :=
    lintegral_const_mul' _ _ (ne_top_of_le_ne_top hCfin (hqC u))
  rw [← hconst]
  refine lintegral_mul_comp_eq_of_disintegration (μ := μ) (ρ := P.map fun ω ↦ (U ω, D ω))
    (Φ := fun u ω ↦ Ψ u (V ω)) (W' := fun u _ ↦ q u) (Φ' := fun u ω ↦ D ω - R (U ω) + R u)
    hW hWC hCfin hWc (fun u ↦ (hΨ u).comp_aemeasurable hV)
    (fun u ↦ .of_forall fun ω ↦ (hΨc _).continuousAt) (fun u ↦ aemeasurable_const)
    (fun u ↦ .of_forall fun _ ↦ hqC u) (lintegral_const_lt_top hCfin).ne
    (fun u ↦ .of_forall fun _ ↦ hq.continuousAt) (fun u ↦ hZ.add_const _)
    (fun u ↦ .of_forall fun ω ↦ by fun_prop) (fun H hH ↦ ?_) (fun H hH ↦ ?_) u hh
  · rw [lintegral_map' hH.aemeasurable hUD, hlevel hH]
  · rw [lintegral_map' hH.aemeasurable hUD,
      hres.lintegral_comp_prodMk_eq_lintegral_mul_lintegral_sub_add hDm
        hq.measurable.aemeasurable hUq hR.measurable hH]
    simp only [hconst]

end TauCeti
