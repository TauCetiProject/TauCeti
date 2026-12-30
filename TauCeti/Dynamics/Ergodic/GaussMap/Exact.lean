/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.Exact
public import TauCeti.Dynamics.Ergodic.GaussMap.Distortion
import TauCeti.Analysis.SpecificLimits.Fibonacci

/-!
# Exactness, mixing and ergodicity of the Gauss map

The Gauss map `T x = fract (1 / x)` is exact for the Gauss measure `μ_G`: every event of its
tail σ-algebra `⨅ n, MeasurableSpace.comap (T^[n])` has Gauss measure `0` or `1`
(`TauCeti.isExact_gaussMap`). Consequently the Gauss map is strongly mixing
(`TauCeti.isMixingOfOrder_one_gaussMap`) and ergodic (`TauCeti.ergodic_gaussMap`) for the Gauss
measure. Ergodicity is what turns Birkhoff's pointwise ergodic theorem into the metric laws of
continued fraction digits.

Write `m` for Lebesgue measure on `(0, 1)` and `C_w` for the cylinder of a word `w`. The proof
combines three facts.

* *Density along cylinders.* Cylinders of length `n` partition the irrational points of `(0, 1)`
  and have diameter at most `1 / fib (n + 1) ^ 2`, so every open set meets the irrational points
  in an increasing union of disjoint unions of cylinders. By outer regularity, a Borel set `E`
  with `c m (C_w) ≤ m (E ∩ C_w)` for every word `w` and some `c ≠ 0` is conull for `m`
  (`TauCeti.volume_restrict_compl_eq_zero_of_forall_gaussCylinder`).
* *Distortion.* A tail event `E` is `T^[n] ⁻¹' B` for a Borel set `B`, for every `n`. For a
  word `w` of length `n`, the constant-four cylinder distortion gives
  `m (C_w) m (B) ≤ 4 m (E ∩ C_w)`.
* *Invariance.* `μ_G (B) = μ_G (E)`, and the Gauss density is at most `1 / log 2`, so
  `log 2 · μ_G (E) ≤ m (B)`.

Together, a tail event of positive Gauss measure has density at least `log 2 · μ_G (E) / 4` in
every cylinder, so it is conull.

## Main statements

* `TauCeti.exists_mem_gaussCylinder_subset`: every neighbourhood of an irrational point of
  `(0, 1)` contains a cylinder containing the point.
* `TauCeti.volume_restrict_compl_eq_zero_of_forall_gaussCylinder`: a Borel set of uniformly
  positive relative Lebesgue measure in every cylinder is Lebesgue-conull in `(0, 1)`.
* `TauCeti.isExact_gaussMap`: the Gauss map is exact for the Gauss measure.
* `TauCeti.isMixingOfOrder_one_gaussMap`, `TauCeti.ergodic_gaussMap`: the Gauss map is strongly
  mixing and ergodic for the Gauss measure.

## References

* O. Sarig, *Introduction to the transfer operator method*, HMI/Bonn lecture notes (2020 file),
  Appendix A.2.
* A. Ya. Khinchin, *Continued fractions*, University of Chicago Press, 1964, Chapter III.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TauCeti

/-! ### Density along cylinders -/

/-- **Cylinders shrink to points.** Every neighbourhood of an irrational point `x` of `(0, 1)`
contains a cylinder that contains `x`. -/
theorem exists_mem_gaussCylinder_subset {x : ℝ} (hx : x ∈ gaussCylinder []) {V : Set ℝ}
    (hV : V ∈ 𝓝 x) : ∃ w, x ∈ gaussCylinder w ∧ gaussCylinder w ⊆ V := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hV
  obtain ⟨n, hn⟩ := (Nat.tendsto_inv_fib_add_one_sq_atTop_nhds_zero.eventually
    (gt_mem_nhds hr)).exists
  have hxn := mem_gaussCylinder_map_range_gaussDigit hx n
  refine ⟨_, hxn, fun y hy => hball ?_⟩
  have hxy := abs_sub_le_of_mem_gaussCylinder hy hxn
  rw [List.length_map, List.length_range] at hxy
  rw [Metric.mem_ball, Real.dist_eq]
  exact hxy.trans_lt hn

/-- If a Borel set `E` satisfies `c m (C_w) ≤ m (E ∩ C_w)` for every word `w`, where `m` is
Lebesgue measure on `(0, 1)`, then the same holds for every union of cylinders of words of one
length `n`. -/
private theorem mul_volume_restrict_biUnion_le {E : Set ℝ} (hE : MeasurableSet E) {c : ℝ≥0∞}
    (h : ∀ w, c * volume.restrict (Ioo 0 1) (gaussCylinder w) ≤
      volume.restrict (Ioo 0 1) (E ∩ gaussCylinder w))
    {n : ℕ} {S : Set (List ℕ)} (hS : ∀ w ∈ S, w.length = n) :
    c * volume.restrict (Ioo 0 1) (⋃ w ∈ S, gaussCylinder w) ≤
      volume.restrict (Ioo 0 1) (E ∩ ⋃ w ∈ S, gaussCylinder w) := by
  have hcount : S.Countable := Set.to_countable _
  have hdisj : S.PairwiseDisjoint gaussCylinder := (pairwiseDisjoint_gaussCylinder n).subset hS
  rw [measure_biUnion hcount hdisj fun w _ => measurableSet_gaussCylinder w, inter_iUnion₂,
    measure_biUnion hcount (hdisj.mono fun w => inter_subset_right)
      fun w _ => hE.inter (measurableSet_gaussCylinder w), ← ENNReal.tsum_mul_left]
  exact tsum_le_tsum fun w => h w

/-- If a Borel set `E` satisfies `c m (C_w) ≤ m (E ∩ C_w)` for every word `w`, where `m` is
Lebesgue measure on `(0, 1)`, then `c m (V) ≤ m (E ∩ V)` for every open set `V`. -/
private theorem mul_volume_restrict_le_inter_of_isOpen {E V : Set ℝ} (hE : MeasurableSet E)
    {c : ℝ≥0∞} (h : ∀ w, c * volume.restrict (Ioo 0 1) (gaussCylinder w) ≤
      volume.restrict (Ioo 0 1) (E ∩ gaussCylinder w)) (hV : IsOpen V) :
    c * volume.restrict (Ioo 0 1) V ≤ volume.restrict (Ioo 0 1) (E ∩ V) := by
  -- `A n` is the union of the cylinders of length `n` contained in `V`.
  set A : ℕ → Set ℝ := fun n => ⋃ w ∈ {w : List ℕ | w.length = n ∧ gaussCylinder w ⊆ V},
    gaussCylinder w with hA
  have hmemA {n : ℕ} {x : ℝ} : x ∈ A n ↔
      x ∈ gaussCylinder [] ∧ gaussCylinder ((List.range n).map x.gaussDigit) ⊆ V := by
    simp only [hA, mem_iUnion₂, mem_ofPred_eq, exists_prop]
    constructor
    · rintro ⟨w, ⟨rfl, hwV⟩, hx⟩
      rw [mem_gaussCylinder_iff_map_range_gaussDigit] at hx
      refine ⟨hx.1, ?_⟩
      rw [hx.2]
      exact hwV
    · rintro ⟨hx, hxV⟩
      exact ⟨_, ⟨by rw [List.length_map, List.length_range], hxV⟩,
        mem_gaussCylinder_map_range_gaussDigit hx n⟩
  have hmono : Monotone A := by
    refine monotone_nat_of_le_succ fun n x hx => ?_
    rw [hmemA] at hx ⊢
    refine ⟨hx.1, subset_trans ?_ hx.2⟩
    rw [List.range_succ, List.map_append]
    exact gaussCylinder_append_subset _ _
  -- Cylinders shrink to points, so the `A n` exhaust the irrational points of `V`.
  have hiUnion : ⋃ n, A n = V ∩ gaussCylinder [] := by
    ext x
    simp only [mem_iUnion, hmemA, mem_inter_iff]
    refine ⟨fun ⟨n, hx, hxV⟩ => ⟨hxV (mem_gaussCylinder_map_range_gaussDigit hx n), hx⟩,
      fun ⟨hxV, hx⟩ => ?_⟩
    obtain ⟨w, hxw, hwV⟩ := exists_mem_gaussCylinder_subset hx (hV.mem_nhds hxV)
    rw [mem_gaussCylinder_iff_map_range_gaussDigit] at hxw
    refine ⟨w.length, hx, ?_⟩
    rw [hxw.2]
    exact hwV
  -- The irrational points of `V` have the full Lebesgue measure of `V`.
  have hconull : volume.restrict (Ioo 0 1) (V ∩ gaussCylinder []) =
      volume.restrict (Ioo 0 1) V := by
    rw [← volume_gaussCylinder_nil_inter, ← volume_gaussCylinder_nil_inter, ← inter_assoc,
      inter_comm _ V, inter_assoc, inter_self]
  calc c * volume.restrict (Ioo 0 1) V
      = ⨆ n, c * volume.restrict (Ioo 0 1) (A n) := by
        rw [← hconull, ← hiUnion, hmono.measure_iUnion, ENNReal.mul_iSup]
    _ ≤ ⨆ n, volume.restrict (Ioo 0 1) (E ∩ A n) :=
        iSup_mono fun n => mul_volume_restrict_biUnion_le hE h fun _ hw => hw.1
    _ ≤ volume.restrict (Ioo 0 1) (E ∩ V) :=
        iSup_le fun n => measure_mono (inter_subset_inter_right E
          ((subset_iUnion A n).trans (hiUnion.subset.trans inter_subset_left)))

/-- **Density along cylinders.** Let `m` be Lebesgue measure on `(0, 1)`. If a Borel set `E`
satisfies `c m (C_w) ≤ m (E ∩ C_w)` for every Gauss cylinder `C_w` and some `c ≠ 0`, then `E` is
`m`-conull. -/
theorem volume_restrict_compl_eq_zero_of_forall_gaussCylinder {E : Set ℝ} (hE : MeasurableSet E)
    {c : ℝ≥0∞} (hc : c ≠ 0) (h : ∀ w, c * volume.restrict (Ioo 0 1) (gaussCylinder w) ≤
      volume.restrict (Ioo 0 1) (E ∩ gaussCylinder w)) :
    volume.restrict (Ioo 0 1) Eᶜ = 0 := by
  -- By outer regularity, `c m (Eᶜ) ≤ c m (V) ≤ m (E ∩ V) = m (V) - m (Eᶜ) ≤ ε` for an open
  -- `V ⊇ Eᶜ` of measure less than `m (Eᶜ) + ε`.
  have hle : c * volume.restrict (Ioo 0 1) Eᶜ ≤ 0 := by
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    obtain ⟨V, hEV, hV, hVlt⟩ := Eᶜ.exists_isOpen_lt_of_lt _
      (ENNReal.lt_add_right (measure_ne_top (volume.restrict (Ioo (0 : ℝ) 1)) Eᶜ)
        (ENNReal.coe_ne_zero.2 hε.ne'))
    calc c * volume.restrict (Ioo 0 1) Eᶜ
        ≤ c * volume.restrict (Ioo 0 1) V := by gcongr
      _ ≤ volume.restrict (Ioo 0 1) (E ∩ V) := mul_volume_restrict_le_inter_of_isOpen hE h hV
      _ = volume.restrict (Ioo 0 1) V - volume.restrict (Ioo 0 1) Eᶜ := by
          rw [← measure_sdiff hEV hE.compl.nullMeasurableSet (measure_ne_top _ _), sdiff_compl,
            inter_comm]
      _ ≤ 0 + ε := by
          rw [zero_add, tsub_le_iff_left]
          exact hVlt.le
  exact (mul_eq_zero.1 (nonpos_iff_eq_zero.1 hle)).resolve_left hc

/-! ### Exactness -/

/-- **The Gauss map is exact.** Every event of the tail σ-algebra
`⨅ n, MeasurableSpace.comap (gaussMap^[n])` has Gauss measure `0` or `1`. -/
theorem isExact_gaussMap : IsExact gaussMap gaussMeasure := by
  refine ⟨measurePreserving_gaussMap, fun E hE => ?_⟩
  have hrep (n : ℕ) : ∃ B, MeasurableSet B ∧ gaussMap^[n] ⁻¹' B = E :=
    MeasurableSpace.measurableSet_iInf.1 hE n
  have hEm : MeasurableSet E := by
    obtain ⟨B, hB, hBE⟩ := hrep 0
    rw [← hBE]
    exact measurable_gaussMap.iterate 0 hB
  have hIoo : volume.restrict (Ioo (0 : ℝ) 1) = volume.restrict (Ioc 0 1) :=
    Measure.restrict_congr_set Ioo_ae_eq_Ioc
  rcases eq_or_ne (gaussMeasure E) 0 with h0 | h0
  · exact Or.inl h0
  refine Or.inr (gaussMeasure_absolutelyContinuous ?_)
  rw [← hIoo]
  -- `E` has relative Lebesgue measure at least `log 2 · μ_G (E) / 4` in every cylinder.
  refine volume_restrict_compl_eq_zero_of_forall_gaussCylinder hEm
    (c := ENNReal.ofReal (Real.log 2) * gaussMeasure E / 4)
    (ENNReal.div_ne_zero.2 ⟨mul_ne_zero (ENNReal.ofReal_pos.2 (Real.log_pos one_lt_two)).ne' h0,
      ENNReal.ofNat_ne_top⟩) fun w => ?_
  obtain ⟨B, hB, hBE⟩ := hrep w.length
  have hmass : gaussMeasure B = gaussMeasure E := by
    rw [← hBE, (measurePreserving_gaussMap.iterate _).measure_preimage hB.nullMeasurableSet]
  have hdens : ENNReal.ofReal (Real.log 2) * gaussMeasure E ≤ volume.restrict (Ioo 0 1) B := by
    rw [← hmass, hIoo]
    exact ofReal_log_two_mul_gaussMeasure_le B
  rw [div_eq_mul_inv, mul_right_comm, ← div_eq_mul_inv]
  refine ENNReal.div_le_of_le_mul ?_
  calc ENNReal.ofReal (Real.log 2) * gaussMeasure E * volume.restrict (Ioo 0 1) (gaussCylinder w)
      ≤ volume.restrict (Ioo 0 1) (gaussCylinder w) * volume.restrict (Ioo 0 1) B := by
        rw [mul_comm]
        gcongr
    _ ≤ 4 * volume.restrict (Ioo 0 1) (gaussCylinder w ∩ gaussMap^[w.length] ⁻¹' B) :=
        volume_restrict_gaussCylinder_mul_le w hB
    _ = volume.restrict (Ioo 0 1) (E ∩ gaussCylinder w) * 4 := by
        rw [hBE, inter_comm, mul_comm]

/-- **The Gauss map is strongly mixing.** For all Borel sets `A` and `B`, the Gauss measure of
`A ∩ gaussMap^[n] ⁻¹' B` tends to `gaussMeasure A * gaussMeasure B`. -/
theorem isMixingOfOrder_one_gaussMap : IsMixingOfOrder gaussMap gaussMeasure 1 :=
  isExact_gaussMap.isMixingOfOrder_one

/-- **The Gauss map is ergodic** for the Gauss measure. -/
theorem ergodic_gaussMap : Ergodic gaussMap gaussMeasure :=
  isExact_gaussMap.ergodic

end TauCeti
