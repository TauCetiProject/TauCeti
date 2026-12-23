/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-!
# Lévy–Prokhorov distance of pushforwards, and first countability of finite measures

Mathlib's `MeasureTheory.left_measure_le_of_levyProkhorovEDist_lt` compares the masses of a set and
of its thickening under two measures on the same space. This file restates it for the images
`μ.map T` and `ν.map S` of measures on two measurable spaces `X` and `Y` under a.e.-measurable maps
into a common extended pseudometric space `Z`, in terms of sets of `X` and `Y`. The file also proves
that Borel measures at zero Lévy–Prokhorov edistance are equal when the first measure is finite.

## Main declarations

* `TauCeti.measure_le_of_levyProkhorovEDist_map_lt`: if `d_LP (T_# μ, S_# ν) < δ`, then
  `μ A ≤ ν {y | ∃ x ∈ A, edist (T x) (S y) < δ} + δ` for every set `A ⊆ X`, measurable or not.
* `MeasureTheory.Measure.levyProkhorovEDist_map_le_of_edist_le`: if two a.e.-measurable maps are
  almost everywhere at distance at most `δ`, then the Lévy–Prokhorov distance between the
  pushforwards of a measure along them is at most `δ`.
* `LipschitzWith.levyProkhorovEDist_map_le`: pushforward along an a.e.-measurable `K`-Lipschitz
  map multiplies the Lévy–Prokhorov edistance by at most `max K 1`; for `K = 1` it does not
  increase it.
* `MeasureTheory.eq_of_levyProkhorovEDist_eq_zero`: Borel measures at zero Lévy–Prokhorov
  edistance are equal when the first measure is finite.
* `MeasureTheory.FiniteMeasure.instFirstCountableTopology`: on a separable pseudo-metrizable
  space with measurable open sets, the topology of weak convergence of finite measures is first
  countable.

## Implementation notes

The zero-edistance argument uses that closed sets generate the Borel σ-algebra, and that zero
Lévy–Prokhorov edistance gives equality on them.

Mathlib's Lévy–Prokhorov metrization makes `ProbabilityMeasure X` pseudo-metrizable when `X` is
separable and pseudo-metrizable with measurable open sets. A finite measure is determined by its
mass and, away from zero, by its normalization, so `FiniteMeasure X` is first countable too: in
particular, cluster points of sequences of finite measures are limits of subsequences
(`MapClusterPt.tendsto_subseq`).
-/

public section

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal NNReal

namespace TauCeti

variable {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [PseudoEMetricSpace Z]
  [MeasurableSpace Z] [OpensMeasurableSpace Z] {μ : Measure X} {ν : Measure Y} {δ : ℝ≥0∞}

/-- A Lévy–Prokhorov bound between images of `μ` and `ν` in a common space `Z` moves every set
`A ⊆ X` into the points of `Y` whose image is close to the image of `A`. -/
theorem measure_le_of_levyProkhorovEDist_map_lt {T : X → Z} {S : Y → Z}
    (hT : AEMeasurable T μ) (hS : AEMeasurable S ν)
    (h : levyProkhorovEDist (μ.map T) (ν.map S) < δ) (A : Set X) :
    μ A ≤ ν {y | ∃ x ∈ A, edist (T x) (S y) < δ} + δ := by
  rcases eq_or_ne δ ∞ with rfl | hδ
  · exact le_top.trans_eq (add_top _).symm
  calc μ A ≤ μ.map T (closure (T '' A)) :=
        (Measure.le_map_apply_image hT A).trans (measure_mono subset_closure)
    _ ≤ ν.map S (thickening δ.toReal (closure (T '' A))) + δ :=
        left_measure_le_of_levyProkhorovEDist_lt h isClosed_closure.measurableSet
    _ = ν (S ⁻¹' thickening δ.toReal (T '' A)) + δ := by
        rw [thickening_closure, Measure.map_apply_of_aemeasurable hS
          isOpen_thickening.measurableSet]
    _ ≤ ν {y | ∃ x ∈ A, edist (T x) (S y) < δ} + δ := by
        refine add_le_add_left (measure_mono fun y hy ↦ ?_) _
        rw [mem_preimage, mem_thickening_iff_exists_edist_lt] at hy
        obtain ⟨_, ⟨x, hx, rfl⟩, hxy⟩ := hy
        rw [edist_comm, ENNReal.ofReal_toReal hδ] at hxy
        exact ⟨x, hx, hxy⟩

end TauCeti

namespace MeasureTheory.Measure

/-- If two almost-everywhere measurable maps into a common extended pseudometric space are
almost everywhere at distance at most `δ`, then their pushforwards are at most `δ` apart in the
Lévy–Prokhorov extended distance. For the identity and a self-map `F`, this bounds the distance
from a measure to its pushforward by the displacement of `F`. -/
theorem levyProkhorovEDist_map_le_of_edist_le
    {X Z : Type*} [MeasurableSpace X] [PseudoEMetricSpace Z] [MeasurableSpace Z]
    (ρ : Measure X) {F G : X → Z} (hF : AEMeasurable F ρ) (hG : AEMeasurable G ρ)
    {δ : ℝ≥0∞} (hδ : ∀ᵐ x ∂ρ, edist (F x) (G x) ≤ δ) :
    levyProkhorovEDist (ρ.map F) (ρ.map G) ≤ δ := by
  -- Both inequalities have the same shape, with the roles of `F` and `G` swapped.
  have key {F G : X → Z} (hF : AEMeasurable F ρ) (hG : AEMeasurable G ρ)
      (hδ : ∀ᵐ x ∂ρ, edist (F x) (G x) ≤ δ) {ε : ℝ≥0∞} (hδε : δ < ε) (hε : ε < ∞)
      {B : Set Z} (hB : MeasurableSet B) :
      ρ.map F B ≤ ρ.map G (thickening ε.toReal B) + ε := by
    rw [Measure.map_apply_of_aemeasurable hF hB]
    refine (measure_mono_ae ?_).trans ((Measure.le_map_apply hG _).trans le_self_add)
    filter_upwards [hδ] with x hx hxB
    refine (mem_thickening_iff_exists_edist_lt _ _).2 ⟨F x, hxB, ?_⟩
    rw [edist_comm, ENNReal.ofReal_toReal hε.ne]
    exact hx.trans_lt hδε
  have hδ' : ∀ᵐ x ∂ρ, edist (G x) (F x) ≤ δ := by
    filter_upwards [hδ] with x hx using edist_comm (F x) (G x) ▸ hx
  exact levyProkhorovEDist_le_of_forall _ _ _ fun ε B hδε hε hB ↦
    ⟨key hF hG hδ hδε hε hB, key hG hF hδ' hδε hε hB⟩

end MeasureTheory.Measure

namespace MeasureTheory.FiniteMeasure

variable {X : Type*} [MeasurableSpace X] [TopologicalSpace X] [OpensMeasurableSpace X]
  [TopologicalSpace.PseudoMetrizableSpace X] [TopologicalSpace.SeparableSpace X]

/-- On a separable pseudo-metrizable space with measurable open sets, the topology of weak
convergence of finite measures is first countable. In particular, a cluster point of a sequence of
finite measures is the limit of a subsequence (`MapClusterPt.tendsto_subseq`). -/
instance instFirstCountableTopology : FirstCountableTopology (FiniteMeasure X) where
  nhds_generated_countable μ := by
    by_cases hzero : μ = 0
    · -- Weak convergence to `0` is convergence of the mass to `0`.
      subst hzero
      have h : 𝓝 (0 : FiniteMeasure X) = Filter.comap mass (𝓝 0) := by
        refine le_antisymm ?_ (tendsto_zero_of_tendsto_zero_mass (μs := id) tendsto_comap)
        simpa only [zero_mass] using (continuous_mass.tendsto (0 : FiniteMeasure X)).le_comap
      rw [h]
      infer_instance
    · -- Away from `0`, weak convergence is convergence of the mass and of the normalization.
      -- Normalization needs `X` nonempty, which the nonzero measure `μ` provides.
      have : NeZero (μ : Measure X) :=
        ⟨fun h ↦ hzero <| toMeasure_injective <| h.trans toMeasure_zero.symm⟩
      have : Nonempty X := Measure.nonempty_of_neZero (μ : Measure X)
      let p : FiniteMeasure X → ℝ≥0 × ProbabilityMeasure X := fun ν ↦ (ν.mass, ν.normalize)
      have h : 𝓝 μ = Filter.comap p (𝓝 (p μ)) := by
        refine le_antisymm (Tendsto.le_comap <| continuous_mass.continuousAt.prodMk_nhds
          (tendsto_normalize_of_tendsto tendsto_id hzero)) ?_
        have hp : Tendsto p (Filter.comap p (𝓝 (p μ))) (𝓝 (p μ)) := tendsto_comap
        exact tendsto_of_tendsto_normalize_testAgainstNN_of_tendsto_mass (μs := id) hp.snd_nhds
          hp.fst_nhds
      rw [h]
      infer_instance

end MeasureTheory.FiniteMeasure

namespace LipschitzWith

/-- An a.e.-measurable `K`-Lipschitz map multiplies the Lévy–Prokhorov edistance between two
measures by at most `max K 1`. For `K < 1` the constant `K` would not do: a contraction shrinks the
radii of thickenings, but not the masses that the edistance also controls. -/
theorem levyProkhorovEDist_map_le {Z W : Type*} [PseudoEMetricSpace Z]
    [MeasurableSpace Z] [PseudoEMetricSpace W] [MeasurableSpace W] {φ : Z → W} {K : ℝ≥0}
    (hφ : LipschitzWith K φ) {μ ν : Measure Z} (hμ : AEMeasurable φ μ) (hν : AEMeasurable φ ν) :
    levyProkhorovEDist (μ.map φ) (ν.map φ) ≤ max (K : ℝ≥0∞) 1 * levyProkhorovEDist μ ν := by
  have hM0 : max (K : ℝ≥0∞) 1 ≠ 0 := by positivity
  have hMtop : max (K : ℝ≥0∞) 1 ≠ ∞ := by finiteness
  refine (ENNReal.div_le_iff' hM0 hMtop).1 (le_of_forall_gt_imp_ge_of_dense fun r hr ↦
    ENNReal.div_le_of_le_mul' (levyProkhorovEDist_le_of_forall _ _ _ fun ε B hrε hε hB ↦ ?_))
  have hrM : r ≤ max (K : ℝ≥0∞) 1 * r := le_mul_of_one_le_left' (le_max_right _ _)
  have hsub : thickening r.toReal (φ ⁻¹' B) ⊆ φ ⁻¹' thickening ε.toReal B := by
    intro z hz
    rw [mem_thickening_iff_exists_edist_lt,
      ENNReal.ofReal_toReal ((hrM.trans_lt hrε).trans hε).ne] at hz
    rw [mem_preimage, mem_thickening_iff_exists_edist_lt, ENNReal.ofReal_toReal hε.ne]
    obtain ⟨w, hw, hzw⟩ := hz
    refine ⟨φ w, hw, ((hφ.edist_le_mul z w).trans ?_).trans_lt hrε⟩
    gcongr
    exact le_max_left _ _
  have key {ρ σ : Measure Z} (hρ : AEMeasurable φ ρ) (hσ : AEMeasurable φ σ)
      (h : levyProkhorovEDist ρ σ < r) : ρ.map φ B ≤ σ.map φ (thickening ε.toReal B) + ε := by
    obtain ⟨A, hAB, hA, hAe⟩ := (hρ.nullMeasurableSet_preimage hB).exists_measurable_subset_ae_eq
    calc
      ρ.map φ B = ρ A := by rw [Measure.map_apply_of_aemeasurable hρ hB, measure_congr hAe]
      _ ≤ σ (thickening r.toReal A) + r := left_measure_le_of_levyProkhorovEDist_lt h hA
      _ ≤ σ (φ ⁻¹' thickening ε.toReal B) + ε :=
        add_le_add (measure_mono ((thickening_subset_of_subset _ hAB).trans hsub))
          (hrM.trans hrε.le)
      _ ≤ σ.map φ (thickening ε.toReal B) + ε := add_le_add_left (Measure.le_map_apply hσ _) _
  exact ⟨key hμ hν hr, key hν hμ (by rwa [levyProkhorovEDist_comm])⟩

end LipschitzWith

namespace MeasureTheory

/-- Borel measures at zero Lévy–Prokhorov edistance are equal when the first measure is finite;
the second measure is then finite as well. Adapted from the proof of Mathlib's
`MeasureTheory.LevyProkhorov.levyProkhorovDist_metricSpace_probabilityMeasure`
(probability measures). -/
theorem eq_of_levyProkhorovEDist_eq_zero {Ω : Type*} [PseudoEMetricSpace Ω]
    [MeasurableSpace Ω] [BorelSpace Ω] {μ ν : Measure Ω} [IsFiniteMeasure μ]
    (h : levyProkhorovEDist μ ν = 0) : μ = ν := by
  have : IsFiniteMeasure ν := by
    have hb : ν univ ≤ μ (Metric.thickening 1 univ) + 1 :=
      right_measure_le_of_levyProkhorovEDist_lt (h ▸ (zero_lt_one)) MeasurableSet.univ
    exact ⟨hb.trans_lt (by finiteness)⟩
  have hclosed (F : Set Ω) (hF : IsClosed F) : μ F = ν F :=
    measure_eq_measure_of_levyProkhorovEDist_eq_zero_of_isClosed h hF
      ⟨1, zero_lt_one, measure_ne_top _ _⟩ ⟨1, zero_lt_one, measure_ne_top _ _⟩
  apply MeasureTheory.ext_of_generate_finite {s : Set Ω | IsClosed s} ?_
    isPiSystem_isClosed (fun s hs ↦ hclosed s hs) (hclosed univ isClosed_univ)
  rw [BorelSpace.measurable_eq (X := Ω), borel_eq_generateFrom_isClosed]

end MeasureTheory
