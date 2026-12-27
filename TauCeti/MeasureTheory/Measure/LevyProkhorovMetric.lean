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
* `TauCeti.levyProkhorovEDist_map_le_of_forall`: conversely, such inequalities for measurable sets
  of `X` and of `Y` give `d_LP (T_# μ, S_# ν) ≤ δ`.
* `MeasureTheory.ProbabilityMeasure.tendsto_iff_tendsto_levyProkhorovEDist`: on a separable
  pseudometric space, weak convergence of probability measures is convergence to `0` of the
  Lévy–Prokhorov edistances to the limit.
* `Filter.Tendsto.of_tendsto_levyProkhorovEDist`: on any pseudometric space with measurable open
  sets, convergence to `0` of the Lévy–Prokhorov edistances implies weak convergence.
* `MeasureTheory.Measure.levyProkhorovEDist_le_of_forall_le_of_measure_univ_le`: when `ν` is finite
  and its mass is at most that of `μ`, one of the two inequalities defining `d_LP (μ, ν) ≤ δ`
  implies the other, whether or not open sets are measurable.
* `MeasureTheory.Measure.levyProkhorovEDist_map_le_of_edist_le`: if two a.e.-measurable maps are
  almost everywhere at distance at most `δ`, then the Lévy–Prokhorov distance between the
  pushforwards of a measure along them is at most `δ`.
* `MeasureTheory.Measure.levyProkhorovEDist_smul_add_smul_le`: a convex combination
  `s • μ + t • ν` of measures of mass at most one is at Lévy–Prokhorov distance at most `t`
  from `μ`.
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

omit [OpensMeasurableSpace Z] in
/-- One of the two symmetric inequalities behind `TauCeti.levyProkhorovEDist_map_le_of_forall`. -/
private theorem map_le_map_thickening_add {T : X → Z} {S : Y → Z}
    (hT : AEMeasurable T μ) (hS : AEMeasurable S ν)
    (h : ∀ A, MeasurableSet A → μ A ≤ ν {y | ∃ x ∈ A, edist (T x) (S y) < δ} + δ)
    {ε : ℝ≥0∞} (hδε : δ < ε) {B : Set Z} (hB : MeasurableSet B) :
    μ.map T B ≤ ν.map S (thickening ε.toReal B) + ε := by
  obtain rfl | hε := eq_or_ne ε ∞
  · simp
  obtain ⟨A, hAB, hA, hAe⟩ := (hT.nullMeasurableSet_preimage hB).exists_measurable_subset_ae_eq
  rw [Measure.map_apply_of_aemeasurable hT hB, ← measure_congr hAe]
  refine (h A hA).trans (add_le_add ((measure_mono ?_).trans (Measure.le_map_apply hS _)) hδε.le)
  rintro y ⟨x, hx, hxy⟩
  rw [mem_preimage, mem_thickening_iff_exists_edist_lt]
  refine ⟨T x, hAB hx, ?_⟩
  rw [edist_comm, ENNReal.ofReal_toReal hε]
  exact hxy.trans hδε

omit [OpensMeasurableSpace Z] in
/-- Converse of `TauCeti.measure_le_of_levyProkhorovEDist_map_lt`: if every measurable set `A ⊆ X`
has mass at most `δ` more than the set of points of `Y` whose image is closer than `δ` to the image
of `A`, and symmetrically, then the images of `μ` and `ν` in the common space `Z` are within
Lévy–Prokhorov edistance `δ`. -/
theorem levyProkhorovEDist_map_le_of_forall {T : X → Z} {S : Y → Z}
    (hT : AEMeasurable T μ) (hS : AEMeasurable S ν)
    (h₁ : ∀ A, MeasurableSet A → μ A ≤ ν {y | ∃ x ∈ A, edist (T x) (S y) < δ} + δ)
    (h₂ : ∀ C, MeasurableSet C → ν C ≤ μ {x | ∃ y ∈ C, edist (S y) (T x) < δ} + δ) :
    levyProkhorovEDist (μ.map T) (ν.map S) ≤ δ :=
  levyProkhorovEDist_le_of_forall _ _ _ fun _ _ hδε _ hB ↦
    ⟨map_le_map_thickening_add hT hS h₁ hδε hB, map_le_map_thickening_add hS hT h₂ hδε hB⟩

end TauCeti

namespace MeasureTheory.ProbabilityMeasure

/-- On a pseudometric space with measurable open sets, separable or not, probability measures `μ i`
whose Lévy–Prokhorov edistances to `ν` tend to `0` converge weakly to `ν`. -/
theorem _root_.Filter.Tendsto.of_tendsto_levyProkhorovEDist {Ω ι : Type*} [PseudoMetricSpace Ω]
    [MeasurableSpace Ω] [OpensMeasurableSpace Ω] {l : Filter ι} {μ : ι → ProbabilityMeasure Ω}
    {ν : ProbabilityMeasure Ω}
    (h : Tendsto (fun i ↦ levyProkhorovEDist (μ i : Measure Ω) ν) l (𝓝 0)) : Tendsto μ l (𝓝 ν) := by
  have hLP : Tendsto (fun i ↦ LevyProkhorov.ofMeasure (μ i)) l (𝓝 (.ofMeasure ν)) := by
    simpa only [tendsto_iff_edist_tendsto_0, LevyProkhorov.edist_probabilityMeasure_def] using h
  exact (LevyProkhorov.continuous_toMeasure_probabilityMeasure.tendsto _).comp hLP

/-- **The Lévy–Prokhorov edistance metrizes weak convergence.** On a separable pseudometric space
with measurable open sets, probability measures `μ i` converge weakly to `ν` exactly when their
Lévy–Prokhorov edistances to `ν` tend to `0`. -/
theorem tendsto_iff_tendsto_levyProkhorovEDist {Ω ι : Type*} [PseudoMetricSpace Ω]
    [TopologicalSpace.SeparableSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
    {l : Filter ι} {μ : ι → ProbabilityMeasure Ω} {ν : ProbabilityMeasure Ω} :
    Tendsto μ l (𝓝 ν) ↔
      Tendsto (fun i ↦ levyProkhorovEDist (μ i : Measure Ω) ν) l (𝓝 0) :=
  (LevyProkhorov.probabilityMeasureHomeomorph (Ω := Ω)).isInducing.tendsto_nhds_iff.trans
    tendsto_iff_edist_tendsto_0

end MeasureTheory.ProbabilityMeasure

namespace MeasureTheory.Measure

/-- If `ν` is finite and its total mass is at most that of `μ`, then the inequalities
`μ B ≤ ν (thickening ε B) + ε` for measurable `B` and `δ < ε < ∞` are enough to bound the
Lévy–Prokhorov edistance of `μ` and `ν` by `δ`. Open sets need not be measurable.

This extends Mathlib's `MeasureTheory.levyProkhorovEDist_le_of_forall_le`, for probability measures
on a space with measurable open sets. The proof is the same, with a measurable hull in place of the
thickening. -/
theorem levyProkhorovEDist_le_of_forall_le_of_measure_univ_le
    {Ω : Type*} [PseudoEMetricSpace Ω] [MeasurableSpace Ω] (μ ν : Measure Ω) [IsFiniteMeasure ν]
    (huniv : ν univ ≤ μ univ) (δ : ℝ≥0∞)
    (h : ∀ ε B, δ < ε → ε < ∞ → MeasurableSet B → μ B ≤ ν (thickening ε.toReal B) + ε) :
    levyProkhorovEDist μ ν ≤ δ := by
  refine levyProkhorovEDist_le_of_forall μ ν δ fun ε B hδε hε hB ↦ ⟨h ε B hδε hε hB, ?_⟩
  -- Apply `h` to the complement of a measurable hull `C` of the thickening of `B`.
  let C := toMeasurable μ (thickening ε.toReal B)
  have hC : MeasurableSet C := measurableSet_toMeasurable _ _
  have hCB : thickening ε.toReal Cᶜ ⊆ Bᶜ :=
    (thickening_subset_of_subset _ (compl_subset_compl.2 (subset_toMeasurable _ _))).trans
      (thickening_compl_thickening_self_subset_compl _ _)
  refine (ENNReal.add_le_add_iff_right (measure_ne_top ν Bᶜ)).1 ?_
  calc ν B + ν Bᶜ = ν univ := measure_add_measure_compl hB
    _ ≤ μ C + μ Cᶜ := huniv.trans_eq (measure_add_measure_compl hC).symm
    _ ≤ μ C + (ν Bᶜ + ε) := by
        gcongr
        exact (h ε Cᶜ hδε hε hC.compl).trans (by gcongr)
    _ = μ (thickening ε.toReal B) + ε + ν Bᶜ := by
        rw [measure_toMeasurable, add_comm (ν Bᶜ), add_assoc]

/-- If two almost-everywhere measurable maps into a common extended pseudometric space are
almost everywhere at distance at most `δ`, then their pushforwards are at most `δ` apart in the
Lévy–Prokhorov extended distance. For the identity and a self-map `F`, this bounds the distance
from a measure to its pushforward by the displacement of `F`. -/
theorem levyProkhorovEDist_map_le_of_edist_le
    {X Z : Type*} [MeasurableSpace X] [PseudoEMetricSpace Z] [MeasurableSpace Z]
    (ρ : Measure X) {F G : X → Z} (hF : AEMeasurable F ρ) (hG : AEMeasurable G ρ)
    {δ : ℝ≥0∞} (hδ : ∀ᵐ x ∂ρ, edist (F x) (G x) ≤ δ) :
    levyProkhorovEDist (ρ.map F) (ρ.map G) ≤ δ := by
  refine le_of_forall_gt_imp_ge_of_dense fun ε hδε ↦
    TauCeti.levyProkhorovEDist_map_le_of_forall hF hG (fun A _ ↦ ?_) fun A _ ↦ ?_
  · refine (measure_mono_ae ?_).trans le_self_add
    exact hδ.mono fun x hx hxA ↦ ⟨x, hxA, hx.trans_lt hδε⟩
  · refine (measure_mono_ae ?_).trans le_self_add
    exact hδ.mono fun x hx hxA ↦ ⟨x, hxA, edist_comm (F x) (G x) ▸ hx.trans_lt hδε⟩

/-- A convex combination `s • μ + t • ν` of two measures of total mass at most one is at
Lévy–Prokhorov edistance at most `t` from `μ`. -/
theorem levyProkhorovEDist_smul_add_smul_le {Z : Type*} [PseudoEMetricSpace Z] [MeasurableSpace Z]
    {μ ν : Measure Z} (hμ : μ univ ≤ 1) (hν : ν univ ≤ 1) {s t : ℝ≥0∞} (h : s + t = 1) :
    levyProkhorovEDist (s • μ + t • ν) μ ≤ t := by
  refine levyProkhorovEDist_le_of_forall _ _ _ fun ε B hε hε' _ ↦ ?_
  have hB : B ⊆ thickening ε.toReal B :=
    self_subset_thickening (ENNReal.toReal_pos (pos_of_gt hε).ne' hε'.ne) B
  simp only [add_apply, smul_apply, smul_eq_mul]
  constructor
  · calc s * μ B + t * ν B ≤ 1 * μ B + t * 1 := by
          gcongr
          exacts [le_self_add.trans_eq h, (measure_mono (subset_univ B)).trans hν]
      _ ≤ μ (thickening ε.toReal B) + ε := by
          rw [one_mul, mul_one]
          gcongr
  · calc μ B = s * μ B + t * μ B := by rw [← add_mul, h, one_mul]
      _ ≤ s * μ (thickening ε.toReal B) + t * 1 := by
          gcongr
          exact (measure_mono (subset_univ B)).trans hμ
      _ ≤ s * μ (thickening ε.toReal B) + t * ν (thickening ε.toReal B) + ε := by
          rw [mul_one]
          exact add_le_add le_self_add hε.le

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
    ENNReal.div_le_of_le_mul' ?_)
  have key {ρ σ : Measure Z} (h : levyProkhorovEDist ρ σ < r) (A : Set Z) (hA : MeasurableSet A) :
      ρ A ≤ σ {w | ∃ z ∈ A, edist (φ z) (φ w) < max (K : ℝ≥0∞) 1 * r} + max (K : ℝ≥0∞) 1 * r := by
    refine (left_measure_le_of_levyProkhorovEDist_lt h hA).trans
      (add_le_add (measure_mono fun w hw ↦ ?_) (le_mul_of_one_le_left' (le_max_right _ _)))
    obtain ⟨z, hz, hwz⟩ := (mem_thickening_iff_exists_edist_lt _ _).1 hw
    refine ⟨z, hz, ((hφ.edist_le_mul z w).trans (mul_le_mul_left (le_max_left _ 1) _)).trans_lt ?_⟩
    rw [edist_comm]
    exact ENNReal.mul_lt_mul_right hM0 hMtop (hwz.trans_le ENNReal.ofReal_toReal_le)
  exact TauCeti.levyProkhorovEDist_map_le_of_forall hμ hν (key hr)
    (key (by rwa [levyProkhorovEDist_comm]))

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
