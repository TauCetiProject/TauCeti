/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Process.Predictable
public import TauCeti.MeasureTheory.Measure.NNReal
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.MeasureTheory.Integral.Cadlag
import TauCeti.Probability.Process.Predictable.Field
import TauCeti.Probability.RandomMeasure.Intensity

/-!
# The compensation formula of a random measure on time and marks

Let `N` be an almost everywhere measurable random measure on `ℝ≥0 × E`, defined on a finite measure
space `(Ω, P)`, such as the measure counting the marked points of a process in time. Let `𝓕` be a
filtration and `ν` a σ-finite measure on `E`. Suppose that `N` almost surely does not charge time
`0`, and that on every window `(s, t] × B` with `ν B < ∞` its mean, on every event `A` of `𝓕 s`, is
that of the deterministic measure `ds ν(dy)`:

`E[1_A N((s, t] × B)] = P(A) (t - s) ν(B)`.

Then the same holds for every predictable integrand `H ≥ 0`, that is, for every `H` measurable for
the product of the predictable σ-algebra of `𝓕` on `ℝ≥0 × Ω` with the σ-algebra of `E`:

`E ∫ H((t, ω), y) N(dt, dy) = E ∫ dt ∫ ν(dy) H((t, ω), y)`.

So the compensation formula has to be checked on one window at a time. Both sides are integrals of
`H` against measures on `(ℝ≥0 × Ω) × E`. The hypothesis says that these measures agree on the
products of an elementary predictable set and a set of finite measure, which form a π-system
generating the σ-algebra for which `H` is measurable
(`MeasureTheory.Filtration.ext_predictable_prod`). Nothing is assumed on the law of `N`, and no
integrability is needed: both sides may be infinite. A predictable integrand `W` with values in a
real normed space, integrable for `dt ν(dy) P(dω)`, is almost surely integrable for `N`, and the
formula holds for its Bochner integrals.

## Main results

* `AEMeasurable.lintegral_lintegral_eq_of_forall_Ioc_prod`: the compensation formula for predictable
  integrands follows from the one on windows.
* `AEMeasurable.ae_integrable_of_forall_Ioc_prod`,
  `AEMeasurable.integrable_integral_of_forall_Ioc_prod` and
  `AEMeasurable.integral_integral_eq_of_forall_Ioc_prod`: the same for Bochner integrals.

## References

* J. Jacod and A. N. Shiryaev, *Limit Theorems for Stochastic Processes*, second edition,
  Springer, 2003, Chapter II, §1.
-/

public section

open MeasureTheory Set TauCeti
open scoped ENNReal NNReal

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} {mE : MeasurableSpace E} {P : Measure Ω}
  {ν : Measure E} {N : Ω → Measure (ℝ≥0 × E)} {𝓕 : Filtration ℝ≥0 mΩ}

open Measure

/-- The family of images of the measures `N ω` under `(t, y) ↦ ((t, ω), y)` is almost everywhere
measurable, if the intensity of `N` is σ-finite. -/
private theorem aemeasurable_map_prodMk_prodMk [SigmaFinite (intensity P N)]
    (hN : AEMeasurable N P) :
    AEMeasurable (fun ω ↦ (N ω).map fun p ↦ ((p.1, ω), p.2)) P := by
  have h : Measurable fun q : (ℝ≥0 × E) × Ω ↦ ((q.1.1, q.2), q.1.2) := by fun_prop
  refine ((measurable_map _ h).comp_aemeasurable (hN.map_prodMk aemeasurable_id')).congr
    (.of_forall fun ω ↦ ?_)
  exact map_map h measurable_prodMk_right

/-- The mixture of the measures `N ω`, placed over `ω`, gives `(K × A) × B` the mass
`E[1_A N(K × B)]`. -/
private theorem bind_map_apply_prod [SigmaFinite (intensity P N)] (hN : AEMeasurable N P)
    {K : Set ℝ≥0} (hK : MeasurableSet K) {A : Set Ω} (hA : MeasurableSet A) {B : Set E}
    (hB : MeasurableSet B) :
    P.bind (fun ω ↦ (N ω).map fun p ↦ ((p.1, ω), p.2)) ((K ×ˢ A) ×ˢ B) =
      ∫⁻ ω in A, N ω (K ×ˢ B) ∂P := by
  have h : Measurable fun q : (ℝ≥0 × E) × Ω ↦ ((q.1.1, q.2), q.1.2) := by fun_prop
  have hbind : P.bind (fun ω ↦ (N ω).map fun p ↦ ((p.1, ω), p.2)) =
      (P.bind fun ω ↦ (N ω).map fun p ↦ (p, ω)).map fun q ↦ ((q.1.1, q.2), q.1.2) := by
    rw [map_bind (hN.map_prodMk aemeasurable_id') h.aemeasurable]
    exact congrArg P.bind <| funext fun ω ↦ (map_map h measurable_prodMk_right).symm
  have hpre : (fun q : (ℝ≥0 × E) × Ω ↦ ((q.1.1, q.2), q.1.2)) ⁻¹' ((K ×ˢ A) ×ˢ B) =
      (K ×ˢ B) ×ˢ A := by
    ext q
    simp only [mem_preimage, mem_prod, and_right_comm]
  rw [hbind, map_apply h ((hK.prod hA).prod hB), hpre,
    hN.bind_map_prodMk_apply_prod aemeasurable_id' (hK.prod hB) hA, preimage_id']

/-- The assumptions of the compensation formula make the intensity σ-finite. -/
private theorem sigmaFinite_intensity_of_forall_Ioc_prod [IsFiniteMeasure P] [SigmaFinite ν]
    (hN : AEMeasurable N P) (h0 : ∀ᵐ ω ∂P, N ω ({0} ×ˢ univ) = 0)
    (h : ∀ ⦃s t : ℝ≥0⦄, s ≤ t → ∀ (A : Set Ω) (B : Set E), MeasurableSet[𝓕 s] A →
      MeasurableSet B → ν B < ∞ →
        ∫⁻ ω in A, N ω (Ioc s t ×ˢ B) ∂P = P A * ((t - s : ℝ≥0) * ν B)) :
    SigmaFinite (intensity P N) := by
  have h0' := (hN.intensity_apply_eq_zero_iff
    ((measurableSet_singleton 0).prod .univ).nullMeasurableSet).2 h0
  refine sigmaFinite_of_measure_Iic_prod_lt_top (ν := ν) fun t B hB hνB ↦ ?_
  rw [measure_Iic_prod_eq_measure_Ioc_prod_sdiff (N := ∅) h0' (by simp), sdiff_empty,
    intensity_apply hN (measurableSet_Ioc.prod hB), ← setLIntegral_univ,
    h (zero_le (a := t)) univ B .univ hB hνB]
  finiteness

/-- Under the assumptions of the compensation formula, the mixture of the measures `N ω`, placed
over `ω`, is `dt P(dω) ν(dy)` on the σ-algebra of the predictable integrands. -/
private theorem trim_bind_map_eq [IsFiniteMeasure P] [SigmaFinite ν]
    [SigmaFinite (intensity P N)]
    (hN : AEMeasurable N P) (h0 : ∀ᵐ ω ∂P, N ω ({0} ×ˢ univ) = 0)
    (h : ∀ ⦃s t : ℝ≥0⦄, s ≤ t → ∀ (A : Set Ω) (B : Set E), MeasurableSet[𝓕 s] A →
      MeasurableSet B → ν B < ∞ →
        ∫⁻ ω in A, N ω (Ioc s t ×ˢ B) ∂P = P A * ((t - s : ℝ≥0) * ν B)) :
    (P.bind fun ω ↦ (N ω).map fun p ↦ ((p.1, ω), p.2)).trim
        (MeasurableSpace.prod_mono 𝓕.predictable_le_prod (le_refl mE)) =
      ((nnvolume.prod P).prod ν).trim
        (MeasurableSpace.prod_mono 𝓕.predictable_le_prod (le_refl mE)) := by
  set μ := P.bind fun ω ↦ (N ω).map fun p ↦ ((p.1, ω), p.2)
  have hle := MeasurableSpace.prod_mono 𝓕.predictable_le_prod (le_refl mE)
  have heq (R) (hR : R ∈ 𝓕.elementarySets) (B) (hB : MeasurableSet B) (hνB : ν B < ∞) :
      ((nnvolume.prod P).prod ν).trim hle (R ×ˢ B) ≠ ∞ ∧
        ((nnvolume.prod P).prod ν).trim hle (R ×ˢ B) = μ.trim hle (R ×ˢ B) := by
    have hRB := (𝓕.measurableSet_predictable_of_mem_elementarySets hR).prod hB
    rw [trim_measurableSet_eq hle hRB, trim_measurableSet_eq hle hRB, prod_prod]
    rcases 𝓕.mem_elementarySets_iff.1 hR with ⟨A, hA, rfl⟩ | ⟨s, t, A, hA, rfl⟩
    · have hz : ∫⁻ ω in A, N ω ({0} ×ˢ B) ∂P = 0 := lintegral_eq_zero_of_ae_eq_zero <|
        ae_restrict_of_ae <| h0.mono fun ω ↦ measure_mono_null (prod_mono_right (subset_univ B))
      simp [μ, bind_map_apply_prod hN (measurableSet_singleton 0) (𝓕.le 0 A hA) hB, hz]
    · rw [bind_map_apply_prod hN measurableSet_Ioc (𝓕.le s A hA) hB, prod_prod, nnvolume_Ioc]
      rcases le_total s t with hst | hst
      · exact ⟨by finiteness, by rw [h hst A B hA hB hνB]; ring⟩
      · simp [Ioc_eq_empty_of_le hst, tsub_eq_zero_of_le hst]
  exact (𝓕.ext_predictable_prod ν (fun R hR B hB hνB ↦ (heq R hR B hB hνB).1)
    fun R hR B hB hνB ↦ (heq R hR B hB hνB).2).symm

/-- **The compensation formula for predictable integrands follows from the one on windows.** Let `P`
be a finite measure, let `N` be an almost everywhere measurable random measure on `ℝ≥0 × E` which
almost surely does not charge time `0`, and let `𝓕` be a filtration and `ν` a σ-finite measure on
`E`. If `E[1_A N((s, t] × B)] = P(A) (t - s) ν(B)` for all `s ≤ t`, all `A` in `𝓕 s` and all
measurable `B` with `ν B < ∞`, then `E ∫ H((t, ω), y) N(dt, dy) = E ∫ dt ∫ ν(dy) H((t, ω), y)` for
every `H ≥ 0` measurable for the product of the predictable σ-algebra with the σ-algebra of `E`.
Both sides may be infinite. -/
theorem AEMeasurable.lintegral_lintegral_eq_of_forall_Ioc_prod [IsFiniteMeasure P] [SigmaFinite ν]
    (hN : AEMeasurable N P) (h0 : ∀ᵐ ω ∂P, N ω ({0} ×ˢ univ) = 0)
    (h : ∀ ⦃s t : ℝ≥0⦄, s ≤ t → ∀ (A : Set Ω) (B : Set E), MeasurableSet[𝓕 s] A →
      MeasurableSet B → ν B < ∞ →
        ∫⁻ ω in A, N ω (Ioc s t ×ˢ B) ∂P = P A * ((t - s : ℝ≥0) * ν B))
    {H : (ℝ≥0 × Ω) × E → ℝ≥0∞} (hH : Measurable[𝓕.predictable.prod mE] H) :
    ∫⁻ ω, ∫⁻ p, H ((p.1, ω), p.2) ∂N ω ∂P =
      ∫⁻ ω, ∫⁻ t, ∫⁻ y, H ((t, ω), y) ∂ν ∂nnvolume ∂P := by
  have := sigmaFinite_intensity_of_forall_Ioc_prod hN h0 h
  have hle := MeasurableSpace.prod_mono 𝓕.predictable_le_prod (le_refl mE)
  have hH' : Measurable H := hH.mono hle le_rfl
  rw [← lintegral_bind_map (aemeasurable_map_prodMk_prodMk hN)
    (.of_forall fun _ ↦ by fun_prop) hH'.aemeasurable, ← lintegral_trim hle hH,
    trim_bind_map_eq hN h0 h, lintegral_trim hle hH, lintegral_prod _ hH'.aemeasurable,
    lintegral_prod_symm' _ hH'.lintegral_prod_right']

section Bochner

variable {G : Type*} [NormedAddCommGroup G] [IsFiniteMeasure P] [SigmaFinite ν]
  (hN : AEMeasurable N P) (h0 : ∀ᵐ ω ∂P, N ω ({0} ×ˢ univ) = 0)
  (h : ∀ ⦃s t : ℝ≥0⦄, s ≤ t → ∀ (A : Set Ω) (B : Set E), MeasurableSet[𝓕 s] A →
    MeasurableSet B → ν B < ∞ →
      ∫⁻ ω in A, N ω (Ioc s t ×ˢ B) ∂P = P A * ((t - s : ℝ≥0) * ν B))
  {W : (ℝ≥0 × Ω) × E → G} (hW : StronglyMeasurable[𝓕.predictable.prod mE] W)
  (hint : Integrable W ((nnvolume.prod P).prod ν))

include hN h0 h hW hint

/-- A predictable integrand which is integrable for `dt P(dω) ν(dy)` is integrable for the mixture
of the measures `N ω`, placed over `ω`. -/
private theorem integrable_bind_map [SigmaFinite (intensity P N)] :
    Integrable W (P.bind fun ω ↦ (N ω).map fun p ↦ ((p.1, ω), p.2)) := by
  have hle := MeasurableSpace.prod_mono 𝓕.predictable_le_prod (le_refl mE)
  refine integrable_of_integrable_trim hle ?_
  rw [trim_bind_map_eq hN h0 h]
  exact hint.trim hle hW

/-- Under the assumptions of `AEMeasurable.lintegral_lintegral_eq_of_forall_Ioc_prod`, a predictable
integrand which is integrable for `dt P(dω) ν(dy)` is almost surely integrable for `N`. -/
theorem AEMeasurable.ae_integrable_of_forall_Ioc_prod :
    ∀ᵐ ω ∂P, Integrable (fun p ↦ W ((p.1, ω), p.2)) (N ω) := by
  have := sigmaFinite_intensity_of_forall_Ioc_prod hN h0 h
  exact ae_integrable_comp_of_bind_map (aemeasurable_map_prodMk_prodMk hN)
    (.of_forall fun _ ↦ by fun_prop) (integrable_bind_map hN h0 h hW hint)

variable [NormedSpace ℝ G]

/-- Under the assumptions of `AEMeasurable.lintegral_lintegral_eq_of_forall_Ioc_prod`, the integral
against `N` of a predictable integrand which is integrable for `dt P(dω) ν(dy)` is integrable. -/
theorem AEMeasurable.integrable_integral_of_forall_Ioc_prod :
    Integrable (fun ω ↦ ∫ p, W ((p.1, ω), p.2) ∂N ω) P := by
  have := sigmaFinite_intensity_of_forall_Ioc_prod hN h0 h
  exact integrable_integral_comp_of_bind_map (aemeasurable_map_prodMk_prodMk hN)
    (.of_forall fun _ ↦ by fun_prop) (integrable_bind_map hN h0 h hW hint)

/-- **The compensation formula for Bochner integrals.** Under the assumptions of
`AEMeasurable.lintegral_lintegral_eq_of_forall_Ioc_prod`,
`E ∫ W((t, ω), y) N(dt, dy) = ∫ W((t, ω), y) dt P(dω) ν(dy)` for every predictable `W` with values
in a real normed space which is integrable for `dt P(dω) ν(dy)`. -/
theorem AEMeasurable.integral_integral_eq_of_forall_Ioc_prod :
    ∫ ω, ∫ p, W ((p.1, ω), p.2) ∂N ω ∂P = ∫ q, W q ∂(nnvolume.prod P).prod ν := by
  have := sigmaFinite_intensity_of_forall_Ioc_prod hN h0 h
  have hle := MeasurableSpace.prod_mono 𝓕.predictable_le_prod (le_refl mE)
  rw [← integral_bind_map (aemeasurable_map_prodMk_prodMk hN) (.of_forall fun _ ↦ by fun_prop)
    (integrable_bind_map hN h0 h hW hint), integral_trim hle hW, trim_bind_map_eq hN h0 h,
    ← integral_trim hle hW]

end Bochner
