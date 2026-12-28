/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Hausdorff
public import TauCeti.Geometry.Manifold.RegularValue
import TauCeti.Analysis.Normed.Module.CoveringNumber
import TauCeti.Geometry.Manifold.RegularValue.LocalEquations
import TauCeti.MeasureTheory.Measure.Hausdorff.Prod

/-!
# Hausdorff measure of preimages at regular points

Let `F : V → M` be a map from a finite-dimensional real normed space to a manifold modelled on `E`,
of class `C¹` at a regular point `x`. Near `x` the map is, in suitable coordinates, a linear
projection with fibres of dimension `dim V - dim E`, so taking the preimage of a set raises its
Hausdorff dimension by at most that number. This file proves the measure form of this statement: for
`s ≥ 0` and a neighbourhood `U` of `F x` there are a neighbourhood `W` of `x` and a constant `C`
such that

`μH[s + (dim V - dim E)] (F⁻¹(S) ∩ W) ≤ C * μH[s] (S ∩ U)`

for every `S ⊆ M`, the measure of `S ∩ U` being read in the extended chart at `F x`
(`TauCeti.IsRegularPoint.exists_mem_nhds_hausdorffMeasure_preimage_inter_le`). In particular
preimages of sets of locally finite, or locally zero, `s`-dimensional measure have locally finite,
or locally zero, `s + (dim V - dim E)`-dimensional measure at the regular points of `F`.

The proof straightens `F` by a slice chart (`ContMDiffOn.exists_sliceChart_of_isRegularPoint`),
whose inverse is Lipschitz near the image of `x`, and bounds the Hausdorff measure of the product of
`S ∩ U` with a ball (`TauCeti.hausdorffMeasure_prod_le`).

## Main results

* `TauCeti.IsRegularPoint.exists_mem_nhds_hausdorffMeasure_preimage_inter_le`: the measure bound for
  preimages near a regular point.

## References

* H. Federer, *Geometric Measure Theory*, 2.10.45.
* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Graduate Texts in Mathematics 218,
  Springer, 2013, Theorem 4.12 (the rank theorem).
-/

public section

open Filter MeasureTheory Measure Metric Module Set Topology
open scoped ContDiff ENNReal Manifold NNReal

namespace TauCeti

/-- The Hausdorff measure of the product of a set `A` with a closed ball of radius `1` in a
finite-dimensional space of dimension `k`, in dimension `s + k`, is at most a constant times the
`s`-dimensional measure of `A`. -/
private theorem exists_hausdorffMeasure_prod_closedBall_le {X K : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] [NormedAddCommGroup K] [NormedSpace ℝ K]
    [FiniteDimensional ℝ K] [MeasurableSpace (X × K)] [BorelSpace (X × K)] (c : K) {s : ℝ}
    (hs : 0 ≤ s) :
    ∃ C : ℝ≥0, ∀ A : Set X, μH[s + finrank ℝ K] (A ×ˢ closedBall c 1) ≤ C * μH[s] A := by
  set k := finrank ℝ K
  have hcov : ∀ᶠ ε : ℝ≥0 in 𝓝[>] 0, (coveringNumber ε (closedBall c 1) : ℝ≥0∞) ≤
      ((3 ^ k : ℝ≥0) : ℝ≥0∞) * (ε : ℝ≥0∞)⁻¹ ^ ((k : ℝ≥0) : ℝ) := by
    filter_upwards [Ioc_mem_nhdsGT one_pos] with ε ⟨_, hε1⟩
    have hε' : (1 : ℝ≥0∞) ≤ (ε : ℝ≥0∞)⁻¹ := by
      simpa using ENNReal.inv_le_inv.2 (ENNReal.coe_le_coe.2 hε1)
    calc (coveringNumber ε (closedBall c 1) : ℝ≥0∞)
        ≤ (1 + 2 * (1 : ℝ≥0) / ε) ^ k :=
          coveringNumber_le_of_subset_closedBall (x := c) (by simp)
      _ ≤ (3 * (ε : ℝ≥0∞)⁻¹) ^ k := by
          gcongr
          calc (1 + 2 * (1 : ℝ≥0) / ε : ℝ≥0∞) ≤ (ε : ℝ≥0∞)⁻¹ + 2 * (ε : ℝ≥0∞)⁻¹ := by
                rw [ENNReal.coe_one, mul_one, div_eq_mul_inv]
                gcongr
            _ = 3 * (ε : ℝ≥0∞)⁻¹ := by ring
      _ = _ := by simp [mul_pow]
  refine ⟨3 ^ k * 2 ^ (s + k), fun A ↦ ?_⟩
  have h := hausdorffMeasure_prod_le A s hcov
  rw [NNReal.coe_natCast] at h
  refine h.trans_eq ?_
  rw [ENNReal.coe_mul, ENNReal.coe_rpow_of_nonneg _ (by positivity), ENNReal.coe_ofNat]

variable {V E H M : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M]

omit [MeasurableSpace V] [BorelSpace V] [MeasurableSpace E] [BorelSpace E] in
/-- Near a regular point `x` of a `C¹` map `F`, some chart of the source with `C¹` inverse has as
second coordinate the map `F` read in the extended chart at `F x`. -/
private theorem IsRegularPoint.exists_openPartialHomeomorph_snd_eq {F : V → M} {x : V}
    (hreg : IsRegularPoint 𝓘(ℝ, V) I F x) (hF : ContMDiffAt 𝓘(ℝ, V) I 1 F x) {U : Set M}
    (hU : U ∈ 𝓝 (F x)) :
    finrank ℝ E ≤ finrank ℝ V ∧
      ∃ e : OpenPartialHomeomorph V ((Fin (finrank ℝ V - finrank ℝ E) → ℝ) × E),
        x ∈ e.source ∧ (∀ y ∈ e.source, F y ∈ U ∧ (e y).2 = extChartAt I (F x) (F y)) ∧
        ContDiffAt ℝ 1 e.symm (e x) := by
  -- The coordinate expression `g` of `F` is `C¹` near `x` and regular at `x`.
  set g : V → E := extChartAt I (F x) ∘ F
  have hg : ContDiffAt ℝ 1 g x := by
    rw [← contMDiffAt_iff_contDiffAt]
    exact (contMDiffAt_extChartAt (I := I) (x := F x)).comp x hF
  have hgreg : IsRegularPoint 𝓘(ℝ, V) 𝓘(ℝ, E) g x := by
    rw [isRegularPoint_iff_surjective_fderiv]
    simpa [g, extChartAt, Function.comp_assoc] using
      (isRegularPoint_iff_surjective_fderiv_extChartAt 𝓘(ℝ, V) I (x₀ := x)
        (y₀ := F x) hF.continuousAt (mem_chart_source V x) (mem_chart_source H (F x))).1 hreg
  obtain ⟨O, hOsub, hO, hxO⟩ := _root_.mem_nhds_iff.1
    ((hg.eventually (by simp)).and (hF.continuousAt.preimage_mem_nhds hU))
  obtain ⟨e, hxe, heO, -, hesymm, he2, -⟩ :=
    ContMDiffOn.exists_sliceChart_of_isRegularPoint (I := 𝓘(ℝ, V)) (g := g) (U := O) (r := 1)
      (fun y hy ↦ (contMDiffAt_iff_contDiffAt.2 (hOsub hy).1).contMDiffWithinAt) hO hxO le_rfl hgreg
  refine ⟨hgreg.finrank_le, e, hxe, fun y hy ↦ ⟨(hOsub (heO hy)).2, he2 y hy⟩, ?_⟩
  rw [← contMDiffAt_iff_contDiffAt]
  exact hesymm.contMDiffAt (e.open_target.mem_nhds (e.map_source hxe))

/-- **Hausdorff measure of preimages near a regular point.** Let `F : V → M` be `C¹` at a regular
point `x`, let `U` be a neighbourhood of `F x`, and let `s ≥ 0`. There are a neighbourhood `W` of
`x` and a constant `C` such that for every `S ⊆ M` the `(s + (dim V - dim E))`-dimensional Hausdorff
measure of `F⁻¹(S) ∩ W` is at most `C` times the `s`-dimensional measure of `S ∩ U`, read in the
extended chart at `F x`. -/
theorem IsRegularPoint.exists_mem_nhds_hausdorffMeasure_preimage_inter_le {F : V → M} {x : V}
    (hreg : IsRegularPoint 𝓘(ℝ, V) I F x) (hF : ContMDiffAt 𝓘(ℝ, V) I 1 F x) {U : Set M}
    (hU : U ∈ 𝓝 (F x)) {s : ℝ} (hs : 0 ≤ s) :
    ∃ W ∈ 𝓝 x, ∃ C : ℝ≥0, ∀ S : Set M,
      μH[s + (finrank ℝ V - finrank ℝ E)] (F ⁻¹' S ∩ W) ≤
        C * μH[s] (extChartAt I (F x) '' (S ∩ U)) := by
  -- In the chart `e` the map `F` is the second coordinate.
  obtain ⟨hdim, e, hxe, he, hc⟩ := hreg.exists_openPartialHomeomorph_snd_eq hF hU
  obtain ⟨K, T, hT, hKT⟩ := hc.exists_lipschitzOnWith
  -- The product estimate, for the fibre coordinate in a ball.
  obtain ⟨C, hC⟩ := exists_hausdorffMeasure_prod_closedBall_le (X := E) (e x).1 hs
  have hk : ((finrank ℝ (Fin (finrank ℝ V - finrank ℝ E) → ℝ) : ℕ) : ℝ) =
      finrank ℝ V - finrank ℝ E := by
    rw [finrank_fin_fun, Nat.cast_sub hdim]
  rw [hk] at hC
  set d : ℝ := s + (finrank ℝ V - finrank ℝ E)
  have hd : 0 ≤ d := by
    have : (finrank ℝ E : ℝ) ≤ finrank ℝ V := by exact_mod_cast hdim
    linarith
  have hW : e.source ∩ e ⁻¹' (T ∩ closedBall (e x) 1) ∈ 𝓝 x :=
    inter_mem (e.open_source.mem_nhds hxe) ((e.continuousAt hxe).preimage_mem_nhds
      (inter_mem hT (closedBall_mem_nhds _ one_pos)))
  refine ⟨_, hW, K ^ d * C, fun S ↦ ?_⟩
  set A := extChartAt I (F x) '' (S ∩ U)
  set B := closedBall (e x).1 1
  have hsub : F ⁻¹' S ∩ (e.source ∩ e ⁻¹' (T ∩ closedBall (e x) 1)) ⊆
      e.symm '' (T ∩ Prod.swap '' (A ×ˢ B)) := by
    rintro y ⟨hyS, hye, hyT, hyB⟩
    refine ⟨e y, ⟨hyT, ((e y).2, (e y).1), ⟨?_, ?_⟩, rfl⟩, e.left_inv hye⟩
    · exact ⟨F y, ⟨hyS, (he y hye).1⟩, (he y hye).2.symm⟩
    · rw [← closedBall_prod_same] at hyB
      exact hyB.1
  calc μH[d] (F ⁻¹' S ∩ (e.source ∩ e ⁻¹' (T ∩ closedBall (e x) 1)))
      ≤ μH[d] (e.symm '' (T ∩ Prod.swap '' (A ×ˢ B))) := measure_mono hsub
    _ ≤ K ^ d * μH[d] (T ∩ Prod.swap '' (A ×ˢ B)) :=
        (hKT.mono inter_subset_left).hausdorffMeasure_image_le hd
    _ ≤ K ^ d * μH[d] (A ×ˢ B) := by
        gcongr
        refine (measure_mono inter_subset_right).trans ?_
        have h := (LipschitzWith.prod_snd.prodMk
          LipschitzWith.prod_fst).hausdorffMeasure_image_le hd (A ×ˢ B)
        rwa [max_self, ENNReal.coe_one, ENNReal.one_rpow, one_mul] at h
    _ ≤ K ^ d * (C * μH[s] A) := by
        gcongr
        exact hC A
    _ = _ := by rw [ENNReal.coe_mul, ENNReal.coe_rpow_of_nonneg _ hd, mul_assoc]

end TauCeti
