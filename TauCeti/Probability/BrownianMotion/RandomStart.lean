/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.BrownianMotion.Filtered
public import TauCeti.Probability.BrownianMotion.WienerMeasure
public import TauCeti.Probability.Process.PathLaw.Continuous.Filtration
import Mathlib.Probability.Independence.Process.Basic
import TauCeti.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import TauCeti.Probability.BrownianMotion.Enlargement
import TauCeti.Probability.BrownianMotion.Map

/-!
# The path law of a Brownian motion started at an independent random point

Let `ν` be a probability measure on `ℝ`. The image `MeasureTheory.Measure.brownianPathLaw ν` of
`ν.prod wienerMeasure` under `(x, γ) ↦ x + γ` is the law of the paths of a Brownian motion started
at an independent random point with law `ν`. Under this law the path minus its initial value is a
pre-Brownian motion relative to the canonical filtration, which also contains the initial value.
Conversely, let `W` be a pre-Brownian motion relative to a filtration for which `ξ` is measurable at
time `0`, and let `f` be a random continuous path which is a modification of `ξ + W`. Then the law
of `f` is the law above, where `ν` is the law of `ξ`. The paths of `W` itself need not be
continuous.

## Main definition

* `MeasureTheory.Measure.brownianPathLaw`: the law of a Brownian path started at an independent
  point with a given law.

## Main results

* `MeasureTheory.Measure.hasLaw_eval_zero_brownianPathLaw`: the initial law.
* `MeasureTheory.Measure.isFilteredPreBrownianReal_eval_sub_eval_zero`: the increments from the
  initial value.
* `TauCeti.Probability.IsFilteredPreBrownianReal.map_eq_brownianPathLaw`: the law of a continuous
  modification of `ξ + W`.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped NNReal

namespace MeasureTheory.Measure

open TauCeti TauCeti.Probability

/-- The law of a Brownian path started at an independent random point with law `ν`. -/
noncomputable def brownianPathLaw (ν : Measure ℝ) : Measure C(ℝ≥0, ℝ) :=
  (ν.prod wienerMeasure).map fun p ↦ .const ℝ≥0 p.1 + p.2

/-- The law of a Brownian path started at an independent random point with law `ν` is the image of
`ν.prod wienerMeasure` under `(x, γ) ↦ x + γ`. -/
theorem brownianPathLaw_def (ν : Measure ℝ) :
    ν.brownianPathLaw = (ν.prod wienerMeasure).map fun p ↦ .const ℝ≥0 p.1 + p.2 :=
  (rfl)

instance (ν : Measure ℝ) [IsProbabilityMeasure ν] : IsProbabilityMeasure ν.brownianPathLaw := by
  rw [brownianPathLaw_def]
  infer_instance

/-- A Brownian path started at an independent point with law `ν` has initial law `ν`. -/
theorem hasLaw_eval_zero_brownianPathLaw (ν : Measure ℝ) :
    HasLaw (fun γ : C(ℝ≥0, ℝ) ↦ γ 0) ν ν.brownianPathLaw := by
  refine ⟨(ContinuousMap.measurable_eval 0).aemeasurable, ?_⟩
  rw [brownianPathLaw_def, Measure.map_map (ContinuousMap.measurable_eval 0)
    ContinuousMap.measurable_const_fst_add_snd]
  have h : (fun p : ℝ × C(ℝ≥0, ℝ) ↦ (ContinuousMap.const ℝ≥0 p.1 + p.2) 0)
      =ᵐ[ν.prod wienerMeasure] Prod.fst := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae ae_eval_zero_wienerMeasure] with p hp
    simp [hp]
  exact (Measure.map_congr h).trans (by rw [Measure.map_fst_prod, measure_univ, one_smul])

/-- **Brownian motion from an independent random starting point.** Under the law of a Brownian path
started at an independent random point, the path minus its initial value is a pre-Brownian motion
relative to the canonical filtration. In particular it is independent of the initial value. -/
theorem isFilteredPreBrownianReal_eval_sub_eval_zero (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    IsFilteredPreBrownianReal (ContinuousMap.canonicalFiltration ℝ≥0 ℝ)
      (fun t γ ↦ γ t - γ 0) ν.brownianPathLaw := by
  rw [brownianPathLaw_def]
  set 𝒢 := ContinuousMap.canonicalFiltration ℝ≥0 ℝ
  have h𝒢a : Adapted 𝒢 fun t (γ : C(ℝ≥0, ℝ)) ↦ γ t :=
    ContinuousMap.adapted_canonicalFiltration ℝ≥0 ℝ
  have hY : Adapted 𝒢 fun t (γ : C(ℝ≥0, ℝ)) ↦ γ t - γ 0 := fun t ↦
    (h𝒢a t).sub ((h𝒢a 0).mono (𝒢.mono zero_le) le_rfl)
  -- on the product space, the path stays Brownian if the starting point is known from time `0`
  have hsnd : MeasurePreserving (Prod.snd : ℝ × C(ℝ≥0, ℝ) → _) (ν.prod wienerMeasure)
    wienerMeasure := measurePreserving_snd
  have hm (t : ℝ≥0) : Measurable fun p : ℝ × C(ℝ≥0, ℝ) ↦ p.2 t :=
    (ContinuousMap.measurable_eval t).comp measurable_snd
  have hB : IsPreBrownianReal (fun t (p : ℝ × C(ℝ≥0, ℝ)) ↦ p.2 t) (ν.prod wienerMeasure) :=
    hasLaw_wienerMeasure_iff.1 hsnd.hasLaw
  have hind : IndepFun (fun (p : ℝ × C(ℝ≥0, ℝ)) t ↦ p.2 t) Prod.fst (ν.prod wienerMeasure) :=
    (indepFun_prod measurable_id ContinuousMap.measurable_coeFun).symm
  have hF := hB.isFilteredPreBrownianReal_natural_sup_const
    (fun t ↦ (hm t).stronglyMeasurable) measurable_fst hind
  set ℱ := Filtration.natural (fun t (p : ℝ × C(ℝ≥0, ℝ)) ↦ p.2 t)
    (fun t ↦ (hm t).stronglyMeasurable) ⊔ Filtration.const ℝ≥0
      (MeasurableSpace.comap Prod.fst inferInstance) measurable_fst.comap_le
  have hfst (t : ℝ≥0) : Measurable[ℱ t] (Prod.fst : ℝ × C(ℝ≥0, ℝ) → ℝ) :=
    Measurable.of_comap_le (le_sup_right (a := Filtration.natural _ _ t))
  have hstart (t : ℝ≥0) : Measurable[ℱ t, 𝒢 t]
      fun p : ℝ × C(ℝ≥0, ℝ) ↦ ContinuousMap.const ℝ≥0 p.1 + p.2 :=
    ContinuousMap.measurable_canonicalFiltration_iff.2 fun s hs ↦
      (hfst t).add ((hF.adapted s).mono (ℱ.mono hs) le_rfl)
  have hFY : IsFilteredPreBrownianReal ℱ (fun t (p : ℝ × C(ℝ≥0, ℝ)) ↦
      (ContinuousMap.const ℝ≥0 p.1 + p.2) t - (ContinuousMap.const ℝ≥0 p.1 + p.2) 0)
      (ν.prod wienerMeasure) := by
    refine hF.congr (fun t ↦ (hY t).comp (hstart t)) fun t ↦ ?_
    filter_upwards [hsnd.quasiMeasurePreserving.ae ae_eval_zero_wienerMeasure] with p hp
    simp [hp]
  exact hFY.of_comp_measurePreserving (W := fun t γ ↦ γ t - γ 0)
    (ContinuousMap.measurable_const_fst_add_snd.measurePreserving _) hstart hY

end MeasureTheory.Measure

namespace TauCeti.Probability

/-- **The law of a Brownian path started at a known random point.** Let `W` be a pre-Brownian motion
relative to `ℱ`, and let `ξ` be measurable at time `0`. If `f` is a random continuous path
with `f t = ξ + W t` almost surely for every `t`, then the law of `f` is the law of a Brownian path
started at an independent point whose law is that of `ξ`. The paths of `W` need not be continuous,
and the exceptional null set may depend on `t`. -/
theorem IsFilteredPreBrownianReal.map_eq_brownianPathLaw {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) {ξ : Ω → ℝ} (hξ : Measurable[ℱ 0] ξ)
    {f : Ω → C(ℝ≥0, ℝ)} (hfW : ∀ t, ∀ᵐ ω ∂P, f ω t = ξ ω + W t ω) :
    P.map f = (P.map ξ).brownianPathLaw := by
  rw [Measure.brownianPathLaw_def]
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hξm : Measurable ξ := hξ.mono (ℱ.le 0) le_rfl
  have hf : AEMeasurable f P := ContinuousMap.aemeasurable_iff_eval.2 fun t ↦
    (hξm.add hW.adapted.measurable).aemeasurable.congr ((hfW t).mono fun _ hω ↦ hω.symm)
  -- the path of `W`
  let g (ω : Ω) : C(ℝ≥0, ℝ) := f ω - .const ℝ≥0 (ξ ω)
  have hg : AEMeasurable g P := ContinuousMap.aemeasurable_iff_eval.2 fun t ↦
    ((ContinuousMap.measurable_eval t).comp_aemeasurable hf).sub hξm.aemeasurable
  have hgW (t : ℝ≥0) : ∀ᵐ ω ∂P, g ω t = W t ω := by
    filter_upwards [hfW t] with ω hω
    simp [g, hω]
  have hglaw : P.map g = wienerMeasure := IsPreBrownianReal.map_eq_wienerMeasure
    (hW.toIsPreBrownianReal.congr fun t ↦ (hgW t).mono fun _ hω ↦ hω.symm)
  have hind : IndepFun ξ g P := by
    have h : IndepFun (fun ω t ↦ W (0 + t) ω - W 0 ω) ξ P :=
      indep_of_indep_of_le_right (hW.indep_shift 0) hξ.comap_le
    have h' : IndepFun (fun ω ↦ (g ω : ℝ≥0 → ℝ)) ξ P := by
      refine h.process_congr_left fun t ↦ ?_
      filter_upwards [hgW t, hW.eval_zero_ae_eq_zero] with ω hω h0
      simp [hω, h0]
    rw [IndepFun_iff_Indep] at h' ⊢
    rw [ContinuousMap.measurableSpace_eq_comap_coe, MeasurableSpace.comap_comp]
    exact h'.symm
  rw [← hglaw, ← hind.map_prod_eq_prod_map_map hξm.aemeasurable hg,
    AEMeasurable.map_map_of_aemeasurable ContinuousMap.measurable_const_fst_add_snd.aemeasurable
      (hξm.aemeasurable.prodMk hg)]
  congr 1
  ext ω t
  simp [g]

end TauCeti.Probability
