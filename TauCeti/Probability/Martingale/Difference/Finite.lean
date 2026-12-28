/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Process.Filtration
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Probability.Martingale.Basic
public import TauCeti.Probability.Process.Filtration.Comap
import TauCeti.Probability.Process.Filtration.Comp

/-!
# Finite Lᵖ martingale difference sequences

`TauCeti.LpDifferences` expresses adaptedness, Lᵖ membership and local mean zero for a finite
sequence in a Banach space over a σ-finite filtration. Local integrability and zero integral
are tested on finite-measure events at the preceding level, so the differences need not be
globally integrable.
Continuous real linear maps between Banach spaces preserve these conditions, as do
measure-preserving maps when the filtration is pulled back.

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

/-- Multiplying each term by a fixed real scalar preserves finite Lᵖ difference sequences
at every exponent. -/
theorem LpDifferences.smul (hd : LpDifferences μ F p d) (c : Fin n → ℝ) :
    LpDifferences μ F p (fun i ω ↦ c i • d i ω) := by
  let : SigmaFiniteFiltration μ F := hd.sigmaFiniteFiltration
  rw [lpDifferences_iff]
  intro i
  simpa only [smul_apply, ContinuousLinearMap.id_apply] using
    (lpDifferences_iff.mp (hd.map (c i • ContinuousLinearMap.id ℝ E))) i

/-- Scaling the measure by a finite constant preserves finite Lᵖ differences. -/
theorem LpDifferences.smul_measure (hd : LpDifferences μ F p d) {c : ℝ≥0∞} (hc : c ≠ ∞) :
    LpDifferences (c • μ) F p d := by
  let := hd.sigmaFiniteFiltration
  have : SigmaFiniteFiltration (c • μ) F := by
    rw [← ENNReal.coe_toNNReal hc, Measure.coe_nnreal_smul]
    infer_instance
  rw [lpDifferences_iff] at hd ⊢
  intro i
  refine ⟨(hd i).1.mono_ac Measure.smul_absolutelyContinuous,
    (hd i).2.1.smul_measure hc, fun A hA hμA ↦ ?_⟩
  by_cases hc₀ : c = 0
  · simp [hc₀, IntegrableOn]
  have hfin : μ A < ∞ := ENNReal.lt_top_of_mul_ne_top_right hμA.ne hc₀
  obtain ⟨hint, hzero⟩ := (hd i).2.2 A hA hfin
  rw [IntegrableOn, Measure.restrict_smul, integral_smul_measure, hzero, smul_zero]
  exact ⟨hint.smul_measure hc, rfl⟩

/-- The first `n` increments of a martingale form an Lᵖ difference sequence whenever its
levels through time `n` belong to Lᵖ and its filtration is sigma-finite. -/
theorem _root_.MeasureTheory.Martingale.lpDifferences [SigmaFiniteFiltration μ F]
    {f : ℕ → Ω → E} (hf : Martingale f F μ)
    (hL : ∀ j ≤ n, MemLp (f j) p μ) :
    LpDifferences μ F p (fun i : Fin n ↦ f (i + 1) - f i) := by
  rw [lpDifferences_iff]
  intro i
  refine ⟨((hf.stronglyAdapted (i + 1)).sub
    ((hf.stronglyAdapted i).mono (F.mono i.val.le_succ))).aestronglyMeasurable,
    (hL (i + 1) i.isLt).sub (hL i (Nat.le_of_lt i.isLt)), fun A hA _ ↦ ?_⟩
  refine ⟨((hf.integrable (i + 1)).sub (hf.integrable i)).integrableOn, ?_⟩
  simp only [Pi.sub_apply]
  rw [integral_sub ((hf.integrable (i + 1)).integrableOn) (hf.integrable i).integrableOn,
    hf.setIntegral_eq i.val.le_succ hA, sub_self]

/-- Pulling back a finite Lᵖ difference sequence along a measure-preserving map preserves
adaptedness, Lᵖ membership and local centering for the pullback filtration. -/
theorem LpDifferences.comap_of_measurePreserving {Ω' : Type*} [MeasurableSpace Ω']
    {μ' : Measure Ω'} {f : Ω' → Ω} (hd : LpDifferences μ F p d)
    (hf : MeasurePreserving f μ' μ) :
    LpDifferences μ' (F.comap hf.measurable) p (fun i ↦ d i ∘ f) := by
  let : SigmaFiniteFiltration μ F := hd.sigmaFiniteFiltration
  let : SigmaFiniteFiltration μ' (F.comap hf.measurable) :=
    hd.sigmaFiniteFiltration.comap_of_measurePreserving hf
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
    have hB' : MeasurableSet B := F.le i.val B hB
    rw [hf.measure_preimage hB'.nullMeasurableSet] at hμA
    obtain ⟨hint, hzero⟩ := (hd i).2.2 B hB hμA
    refine ⟨(hf.restrict_preimage hB').integrable_comp_of_integrable hint, ?_⟩
    have hmap := setIntegral_map hB'
      (hf.map_eq.symm ▸ (hd i).2.1.aestronglyMeasurable) hf.aemeasurable
    rw [hf.map_eq] at hmap
    exact hmap.symm.trans hzero

end TauCeti
