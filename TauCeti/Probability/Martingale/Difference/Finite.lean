/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Process.Filtration
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import TauCeti.Probability.Process.Filtration.Comap

/-!
# Finite Lᵖ martingale difference sequences

`TauCeti.LpDifferences` expresses adaptedness, Lᵖ membership and local mean zero for a finite
sequence in a Banach space over a σ-finite filtration. Local integrability and zero integral
are tested on finite-measure events at the preceding level, so the differences need not be
globally integrable.
Continuous real linear maps between Banach spaces preserve these conditions, as do
measure-preserving measurable embeddings when the filtration is pulled back.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  §4.2, pp. 281–286.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace TauCeti

variable {Ω E G : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {F : Filtration ℕ m} {p : ℝ≥0∞} {n : ℕ} {d : Fin n → Ω → E}

/-- A finite sequence of Lᵖ martingale differences in a Banach space over a σ-finite filtration:
term `i` is measurable at level `i + 1` and is integrable with zero integral on every
finite-measure event at level `i`. -/
def LpDifferences [CompleteSpace E] (μ : Measure Ω) (F : Filtration ℕ m) (p : ℝ≥0∞)
    {n : ℕ} (d : Fin n → Ω → E) : Prop :=
  SigmaFiniteFiltration μ F ∧
    ∀ i, AEStronglyMeasurable[F (i.val + 1)] (d i) μ ∧ MemLp (d i) p μ ∧
      ∀ A : Set Ω, MeasurableSet[F i.val] A → μ A < ∞ →
        -- The L¹ integral requires both completeness and an integrability witness.
        ∃ h : IntegrableOn (d i) A μ, L1.integral (h.toL1 (d i)) = 0

variable [CompleteSpace E]

/-- A finite Lᵖ difference sequence has a σ-finite filtration. -/
theorem LpDifferences.sigmaFiniteFiltration (hd : LpDifferences μ F p d) :
    SigmaFiniteFiltration μ F := hd.1

/-- The adaptedness, membership and local centering conditions for a finite difference sequence. -/
theorem lpDifferences_iff [SigmaFiniteFiltration μ F] : LpDifferences μ F p d ↔
    ∀ i, AEStronglyMeasurable[F (i.val + 1)] (d i) μ ∧ MemLp (d i) p μ ∧
      ∀ A : Set Ω, MeasurableSet[F i.val] A → μ A < ∞ →
        IntegrableOn (d i) A μ ∧ ∫ ω in A, d i ω ∂μ = 0 := by
  simp only [LpDifferences, IntegrableOn, ← integral_eq, exists_prop,
    and_iff_right (inferInstance : SigmaFiniteFiltration μ F)]

/-- Continuous real linear maps between Banach spaces preserve finite Lᵖ difference
sequences at every exponent. -/
theorem LpDifferences.map [CompleteSpace G] (hd : LpDifferences μ F p d)
    (T : E →L[ℝ] G) : LpDifferences μ F p (fun i ω ↦ T (d i ω)) := by
  let : SigmaFiniteFiltration μ F := hd.sigmaFiniteFiltration
  rw [lpDifferences_iff] at hd ⊢
  intro i
  refine ⟨T.continuous.comp_aestronglyMeasurable (hd i).1,
    T.comp_memLp' (hd i).2.1, fun A hA hμA ↦ ?_⟩
  obtain ⟨hint, hzero⟩ := (hd i).2.2 A hA hμA
  refine ⟨T.integrable_comp hint, ?_⟩
  rw [T.integral_comp_comm hint, hzero, map_zero]

/-- Pulling back a finite Lᵖ difference sequence along a measure-preserving measurable
embedding preserves adaptedness, Lᵖ membership and local centering for the pullback filtration. -/
theorem LpDifferences.comap_of_measurePreserving {Ω' : Type*} [MeasurableSpace Ω']
    {μ' : Measure Ω'} {f : Ω' → Ω} (hd : LpDifferences μ F p d)
    (hf : MeasurePreserving f μ' μ) (hemb : MeasurableEmbedding f) :
    LpDifferences μ' (F.comap hf.measurable) p (fun i ↦ d i ∘ f) := by
  let : SigmaFiniteFiltration μ F := hd.sigmaFiniteFiltration
  let : SigmaFiniteFiltration μ' (F.comap hf.measurable) := ⟨fun j ↦ by
    refine ⟨⟨{
      set := fun k ↦ f ⁻¹' spanningSets (μ.trim (F.le j)) k
      set_mem := fun _ ↦ Set.mem_univ _
      finite := fun k ↦ ?_
      spanning := by simp [← Set.preimage_iUnion] }⟩⟩
    have hset : MeasurableSet[(F.comap hf.measurable) j]
        (f ⁻¹' spanningSets (μ.trim (F.le j)) k) := by
      rw [Filtration.comap_apply]
      exact ⟨_, measurableSet_spanningSets _ _, rfl⟩
    rw [trim_measurableSet_eq _ hset, hf.measure_preimage_emb hemb]
    exact measure_spanningSets_trim_lt_top (F.le j) μ k⟩
  rw [lpDifferences_iff] at hd ⊢
  intro i
  refine ⟨?_, (hd i).2.1.comp_measurePreserving hf, ?_⟩
  · rw [Filtration.comap_apply]
    obtain ⟨g, hg, heq⟩ := (hd i).1
    exact ⟨g ∘ f, hg.comp_measurable (comap_measurable f),
      hf.quasiMeasurePreserving.ae_eq_comp heq⟩
  · intro A hA hμA
    rw [Filtration.comap_apply] at hA
    obtain ⟨B, hB, rfl⟩ := hA
    rw [hf.measure_preimage_emb hemb] at hμA
    obtain ⟨hint, hzero⟩ := (hd i).2.2 B hB hμA
    exact ⟨(hf.integrableOn_comp_preimage hemb).mpr hint,
      (hf.setIntegral_preimage_emb hemb (d i) B).trans hzero⟩

end TauCeti
