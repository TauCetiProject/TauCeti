/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Process.Predictable
public import TauCeti.MeasureTheory.Measure.NNReal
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
integrability is needed: both sides may be infinite.

## Main results

* `AEMeasurable.lintegral_lintegral_eq_of_forall_Ioc_prod`: the compensation formula for predictable
  integrands follows from the one on windows.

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
  have hσ : SigmaFinite (intensity P N) := by
    have h0' := (hN.intensity_apply_eq_zero_iff
      ((measurableSet_singleton 0).prod .univ).nullMeasurableSet).2 h0
    refine sigmaFinite_of_measure_Iic_prod_lt_top (ν := ν) fun t B hB hνB ↦ ?_
    rw [measure_Iic_prod_eq_measure_Ioc_prod_sdiff (N := ∅) h0' (by simp), sdiff_empty,
      intensity_apply hN (measurableSet_Ioc.prod hB), ← setLIntegral_univ,
      h (zero_le (a := t)) univ B .univ hB hνB]
    finiteness
  -- The left side is the integral of `H` against the following measure `μ`.
  let μ : Measure ((ℝ≥0 × Ω) × E) :=
    (P.bind fun ω ↦ (N ω).map fun p ↦ (p, ω)).map fun q ↦ ((q.1.1, q.2), q.1.2)
  have hμ {K : Set ℝ≥0} (hK : MeasurableSet K) {A : Set Ω} (hA : MeasurableSet A) {B : Set E}
      (hB : MeasurableSet B) : μ ((K ×ˢ A) ×ˢ B) = ∫⁻ ω in A, N ω (K ×ˢ B) ∂P := by
    have hpre : (fun q : (ℝ≥0 × E) × Ω ↦ ((q.1.1, q.2), q.1.2)) ⁻¹' ((K ×ˢ A) ×ˢ B) =
        (K ×ˢ B) ×ˢ A := by
      ext q
      simp only [mem_preimage, mem_prod, and_right_comm]
    rw [map_apply (by fun_prop) ((hK.prod hA).prod hB), hpre,
      hN.bind_map_prodMk_apply_prod aemeasurable_id' (hK.prod hB) hA, preimage_id']
  have hle := MeasurableSpace.prod_mono 𝓕.predictable_le_prod (le_refl mE)
  have htrim : μ.trim hle = ((nnvolume.prod P).prod ν).trim hle := by
    have heq (R) (hR : R ∈ 𝓕.elementarySets) (B) (hB : MeasurableSet B) (hνB : ν B < ∞) :
        ((nnvolume.prod P).prod ν).trim hle (R ×ˢ B) ≠ ∞ ∧
          ((nnvolume.prod P).prod ν).trim hle (R ×ˢ B) = μ.trim hle (R ×ˢ B) := by
      have hRB := (𝓕.measurableSet_predictable_of_mem_elementarySets hR).prod hB
      rw [trim_measurableSet_eq hle hRB, trim_measurableSet_eq hle hRB, prod_prod]
      rcases 𝓕.mem_elementarySets_iff.1 hR with ⟨A, hA, rfl⟩ | ⟨s, t, A, hA, rfl⟩
      · have hz : ∫⁻ ω in A, N ω ({0} ×ˢ B) ∂P = 0 := lintegral_eq_zero_of_ae_eq_zero <|
          ae_restrict_of_ae <| h0.mono fun ω ↦ measure_mono_null (prod_mono_right (subset_univ B))
        simp [hμ (measurableSet_singleton 0) (𝓕.le 0 A hA) hB, hz]
      · rw [hμ measurableSet_Ioc (𝓕.le s A hA) hB, prod_prod, nnvolume_Ioc]
        rcases le_total s t with hst | hst
        · exact ⟨by finiteness, by rw [h hst A B hA hB hνB]; ring⟩
        · simp [Ioc_eq_empty_of_le hst, tsub_eq_zero_of_le hst]
    exact (𝓕.ext_predictable_prod ν (fun R hR B hB hνB ↦ (heq R hR B hB hνB).1)
      fun R hR B hB hνB ↦ (heq R hR B hB hνB).2).symm
  have hH' : Measurable H := hH.mono hle le_rfl
  calc ∫⁻ ω, ∫⁻ p, H ((p.1, ω), p.2) ∂N ω ∂P
      = ∫⁻ q, H q ∂μ := by
        rw [lintegral_map hH' (by fun_prop),
          hN.lintegral_bind_map_prodMk aemeasurable_id' (Measurable.aemeasurable (by fun_prop))]
    _ = ∫⁻ q, H q ∂(nnvolume.prod P).prod ν := by
        rw [← lintegral_trim hle hH, htrim, lintegral_trim hle hH]
    _ = ∫⁻ ω, ∫⁻ t, ∫⁻ y, H ((t, ω), y) ∂ν ∂nnvolume ∂P := by
        rw [lintegral_prod _ hH'.aemeasurable, lintegral_prod_symm' _ hH'.lintegral_prod_right']
