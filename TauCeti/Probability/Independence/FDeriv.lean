/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import Mathlib.Probability.Independence.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecificLimits.Normed
import TauCeti.Analysis.Calculus.FDeriv.DifferenceQuotient
import TauCeti.Probability.Independence.Limit

/-!
# Independence of the derivative of a random function

Let the values of a random function `Y` on a neighbourhood `V` of a point `t` be independent of a
random variable `ξ`. The derivative of `Y` at `t`, where it exists almost surely, is the limit of
difference quotients at points of `V`, so it is independent of `ξ` too, jointly with any further
random variable `Z` that was independent of `ξ` jointly with the values of `Y`. The derivative may
be taken over any complete nontrivially normed field.

## Main results

* `ProbabilityTheory.IndepFun.prodMk_fderiv`: `(Z, DY(t))` is independent of `ξ`.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace ProbabilityTheory

variable {𝕜 Ω 𝓧 𝓩 E F : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} [MeasurableSpace 𝓧]
  [TopologicalSpace 𝓩] [TopologicalSpace.PseudoMetrizableSpace 𝓩]
  [MeasurableSpace 𝓩] [BorelSpace 𝓩] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [FiniteDimensional 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] [SecondCountableTopology F]
  [MeasurableSpace F] [BorelSpace F]

/-- If the values of a random function `Y` on a neighbourhood `V` of `t`, jointly with `Z`, are
independent of `ξ`, and `Y` is almost surely differentiable at `t`, then the derivative of `Y` at
`t` is independent of `ξ`, jointly with `Z`. -/
theorem IndepFun.prodMk_fderiv [IsZeroOrProbabilityMeasure P] {Y : E → Ω → F} {Z : Ω → 𝓩}
    {ξ : Ω → 𝓧} {V : Set E} {t : E} (hV : V ∈ 𝓝 t) (hYm : ∀ s ∈ V, AEMeasurable (Y s) P)
    (hZ : AEMeasurable Z P) (hξ : AEMeasurable ξ P)
    (hd : ∀ᵐ ω ∂P, DifferentiableAt 𝕜 (Y · ω) t)
    (hind : IndepFun (fun ω ↦ (Z ω, fun s : V ↦ Y s ω)) ξ P) :
    IndepFun (fun ω ↦ (Z ω, fderiv 𝕜 (Y · ω) t)) ξ P := by
  classical
  let b := Module.finBasis 𝕜 E
  obtain ⟨r, hr⟩ := NormedField.exists_one_lt_norm 𝕜
  have hrn : Tendsto (fun n : ℕ ↦ ‖r ^ n‖) atTop atTop := by
    simpa only [norm_pow] using tendsto_pow_atTop_atTop_of_one_lt hr
  -- The evaluation at `s ∈ V`, extended by zero, and the difference quotients of a path.
  let ev (s : E) (p : V → F) : F := if h : s ∈ V then p ⟨s, h⟩ else 0
  have hev (s : E) : Measurable (ev s) := by
    by_cases h : s ∈ V
    · simpa only [ev, h, dite_true] using measurable_pi_apply (⟨s, h⟩ : V)
    · simpa only [ev, h, dite_false] using measurable_const
  let G (n : ℕ) (p : V → F) : E →L[𝕜] F := ∑ i, ContinuousLinearMap.smulRightL 𝕜 𝕜 𝕜 E F
    (LinearMap.toContinuousLinearMap (b.coord i))
      (r ^ n • (ev (t + (r ^ n)⁻¹ • b i) p - ev t p))
  have hG (n : ℕ) : Measurable (G n) := Finset.measurable_fun_sum _ fun i _ ↦
    (ContinuousLinearMap.measurable _).comp (((hev _).sub (hev t)).const_smul _)
  have hevY (s : E) : AEMeasurable (fun ω ↦ ev s fun r : V ↦ Y r ω) P := by
    by_cases h : s ∈ V
    · simpa only [ev, h, dite_true] using hYm s h
    · simpa only [ev, h, dite_false] using aemeasurable_const
  have hGY (n : ℕ) : AEMeasurable (fun ω ↦ G n fun r : V ↦ Y r ω) P :=
    Finset.aemeasurable_fun_sum _ fun i _ ↦ (ContinuousLinearMap.measurable _).comp_aemeasurable
      (((hevY _).sub (hevY t)).const_smul _)
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun n ↦ G n fun s : V ↦ Y s ω) atTop
      (𝓝 (fderiv 𝕜 (Y · ω) t)) := by
    filter_upwards [hd] with ω hω
    refine (hω.hasFDerivAt.tendsto_sum_coord_smulRight_smul_sub b hrn).congr' ?_
    have hstep (i) : Tendsto (fun n : ℕ ↦ t + (r ^ n)⁻¹ • b i) atTop (𝓝 t) := by
      simpa using tendsto_const_nhds.add
        ((tendsto_inv₀_cobounded.comp (tendsto_norm_atTop_iff_cobounded.1 hrn)).smul_const (b i))
    filter_upwards [eventually_all.2 fun i ↦ (hstep i).eventually_mem hV] with n hn
    simp only [G, ev, hn, mem_of_mem_nhds hV, dite_true,
      ContinuousLinearMap.smulRightL_apply_apply]
  have hDm : AEMeasurable (fun ω ↦ fderiv 𝕜 (Y · ω) t) P :=
    aemeasurable_of_tendsto_metrizable_ae atTop hGY hlim
  -- Independence passes to the limit of the difference quotients.
  refine IndepFun.congr (f := fun ω ↦ (Z ω, fderiv 𝕜 (Y · ω) t)) (g := hξ.mk ξ) ?_ .rfl
    hξ.ae_eq_mk.symm
  rw [IndepFun_iff_Indep]
  refine (indep_comap_of_ae_tendsto (X := fun n ω ↦ (Z ω, G n fun s : V ↦ Y s ω))
    hξ.measurable_mk.comap_le (fun n ↦ hZ.prodMk (hGY n))
    (hZ.prodMk hDm) (fun n ↦ ?_) (hlim.mono fun ω hω ↦ tendsto_const_nhds.prodMk_nhds hω)).symm
  exact (IndepFun_iff_Indep _ _ _).1 (IndepFun.congr
    (hind.comp (measurable_fst.prodMk ((hG n).comp measurable_snd)) measurable_id)
    .rfl hξ.ae_eq_mk).symm

end ProbabilityTheory
