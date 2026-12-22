/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.OrbitCutoff.Stages
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Bounds for quotient integrals from support transporters

A uniform bound on the integral along the smaller subgroup `H₀` controls the integral along
`H` if the elements of `H` that connect two nonzero points of the integrand project to a set
of bounded volume in `H₀ \ H`. One may bound that volume in real coordinates, for example by
putting all the coordinates of the connecting elements in a cube. This separates the support
calculation from unfolding against an invariant weight on the ambient group.

The support argument follows `New.lintegral_mul_le_of_frameMatrix_le` in
[`New/Spanning/Bessel/SobolevBound.lean`][short-proof] of lsernau/grh-lean, where the bounded
coordinates come from the unipotent group's action on the Bessel frame.

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/Bessel/SobolevBound.lean
-/

public section

open scoped ENNReal
open Set Topology

namespace MeasureTheory.Measure

/-- Bound an orbit integral by a uniform slice bound times the volume of the coordinate set
containing all transporters between nonzero points. The chart unfolds the orbit measure as
`m × ν₀`, with the smaller group acting on the left. -/
theorem lintegral_smul_le_of_transporter {H X H₀ Z : Type*} [Group H] [MulAction H X]
    [MeasurableSpace H] [MeasurableMul H] [MeasurableSpace X] [MeasurableSMul₂ H X]
    [MeasurableSpace H₀] [MeasurableSpace Z] (ν : Measure H) [ν.IsMulRightInvariant]
    {ν₀ : Measure H₀} [SFinite ν₀] {m : Measure Z} {i : H₀ → H} {t : Z → H}
    (hchart : MeasurePreserving (fun p : Z × H₀ ↦ i p.2 * t p.1) (m.prod ν₀) ν)
    {φ : X → ℝ≥0∞} (hφ : Measurable φ) {S : Set Z} {K : ℝ≥0∞}
    (hslice : ∀ x, ∫⁻ a, φ (i a • x) ∂ν₀ ≤ K)
    (hsupp : ∀ x, φ x ≠ 0 → ∀ z a, φ ((i a * t z) • x) ≠ 0 → z ∈ S) (x : X) :
    ∫⁻ u, φ (u • x) ∂ν ≤ K * m S := by
  by_cases hx : ∃ u : H, φ (u • x) ≠ 0
  · obtain ⟨u, hu⟩ := hx
    calc
      (∫⁻ v, φ (v • x) ∂ν) = ∫⁻ v, φ (v • (u • x)) ∂ν := by
        simp only [← mul_smul, lintegral_mul_right_eq_self (fun v : H ↦ φ (v • x)) u]
      _ = ∫⁻ z, ∫⁻ a, φ ((i a * t z) • (u • x)) ∂ν₀ ∂m := by
        rw [← hchart.lintegral_comp (by fun_prop : Measurable (fun v : H ↦ φ (v • (u • x))))]
        exact lintegral_prod _ (hφ.comp (measurable_smul.comp (hchart.measurable.prodMk
          measurable_const))).aemeasurable
      _ ≤ ∫⁻ z, S.indicator (fun _ ↦ K) z ∂m := by
        refine lintegral_mono fun z ↦ ?_
        by_cases hz : z ∈ S
        · simpa only [indicator_of_mem hz, mul_smul] using hslice (t z • (u • x))
        · have hz₀ (a : H₀) : φ ((i a * t z) • (u • x)) = 0 :=
            not_not.mp (fun ha ↦ hz (hsupp (u • x) hu z a ha))
          simp [hz, hz₀]
      _ ≤ _ := lintegral_indicator_const_le S K
  · have hx₀ (u : H) : φ (u • x) = 0 := not_not.mp (fun hu ↦ hx ⟨u, hu⟩)
    simp [hx₀]

/-- Unfold a weighted integral over `G` along `H`. If the smaller-group slice is bounded by `K`
and the support transporters have chart coordinates in `S`, the resulting bound is `K * m S`
times the integral of the invariant weight over `j(H) \ G` (against `μ.cosetMeasure ν j`). -/
theorem lintegral_mul_le_cosetMeasure_of_transporter
    {G H H₀ Z : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
    [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    [MeasurableSpace H₀] [MeasurableSpace Z] (μ : Measure G) [μ.IsHaarMeasure]
    {ν : Measure H} [ν.IsHaarMeasure] [ν.IsMulRightInvariant]
    {j : H →* G} (hj : IsClosedEmbedding j) {ν₀ : Measure H₀} [SFinite ν₀]
    {m : Measure Z} {i : H₀ → H} {t : Z → H}
    (hchart : MeasurePreserving (fun p : Z × H₀ ↦ i p.2 * t p.1) (m.prod ν₀) ν)
    {φ w : G → ℝ≥0∞} (hφ : Measurable φ) (hw : Measurable w)
    (hwinv : ∀ u y, w (j u * y) = w y) {S : Set Z} {K : ℝ≥0∞}
    (hslice : ∀ y, ∫⁻ a, φ (j (i a) * y) ∂ν₀ ≤ K)
    (hsupp : ∀ y, φ y ≠ 0 → ∀ z a, φ (j (i a * t z) * y) ≠ 0 → z ∈ S) :
    ∫⁻ y, φ y * w y ∂μ ≤ K * m S * ∫⁻ y, w y ∂μ.cosetMeasure ν j := by
  -- For this action, `u • y` is definitionally `j u * y`, both for measurability
  -- and for the application of the orbit bound below.
  let := MulAction.compHom G j
  have : MeasurableSMul₂ H G :=
    ⟨((hj.continuous.comp continuous_fst).mul continuous_snd).measurable⟩
  have hbound (y : G) : ∫⁻ u, φ (j u * y) ∂ν ≤ K * m S :=
    ν.lintegral_smul_le_of_transporter hchart hφ hslice hsupp y
  have hprod : Measurable (fun p : G × H ↦ φ (j p.2 * p.1) * w (j p.2 * p.1)) :=
    (hφ.mul hw).comp (((hj.continuous.comp continuous_snd).mul continuous_fst).measurable)
  calc
    (∫⁻ y, φ y * w y ∂μ) = ∫⁻ p : G × H, φ (j p.2 * p.1) * w (j p.2 * p.1)
        ∂(μ.cosetMeasure ν j).prod ν :=
      ((measurePreserving_cosetMeasure μ ν hj).lintegral_comp (hφ.mul hw)).symm
    _ = ∫⁻ y, (∫⁻ u, φ (j u * y) ∂ν) * w y ∂μ.cosetMeasure ν j := by
      rw [lintegral_prod _ hprod.aemeasurable]
      refine lintegral_congr fun y ↦ ?_
      simp only [hwinv]
      exact lintegral_mul_const _ (hφ.comp ((hj.continuous.mul_const y).measurable))
    _ ≤ ∫⁻ y, (K * m S) * w y ∂μ.cosetMeasure ν j :=
      lintegral_mono fun y ↦ by gcongr; exact hbound y
    _ = _ := lintegral_const_mul _ hw

/-- In a Lebesgue chart, an entrywise bound on support transporters gives an explicit cube-volume
factor. For complex entries the real and imaginary parts are counted separately. -/
theorem lintegral_mul_le_cosetMeasure_of_transporter_cube
    {G H H₀ ι : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
    [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    [MeasurableSpace H₀] [Fintype ι] (μ : Measure G) [μ.IsHaarMeasure]
    {ν : Measure H} [ν.IsHaarMeasure] [ν.IsMulRightInvariant]
    {j : H →* G} (hj : IsClosedEmbedding j) {ν₀ : Measure H₀} [SFinite ν₀]
    {i : H₀ → H} {t : (ι → ℝ) → H}
    (hchart : MeasurePreserving (fun p : (ι → ℝ) × H₀ ↦ i p.2 * t p.1) (volume.prod ν₀) ν)
    {φ w : G → ℝ≥0∞} (hφ : Measurable φ) (hw : Measurable w)
    (hwinv : ∀ u y, w (j u * y) = w y) {K : ℝ≥0∞} {R : ℝ}
    (hslice : ∀ y, ∫⁻ a, φ (j (i a) * y) ∂ν₀ ≤ K)
    (hsupp : ∀ y, φ y ≠ 0 → ∀ z a, φ (j (i a * t z) * y) ≠ 0 → ∀ l, |z l| ≤ R) :
    ∫⁻ y, φ y * w y ∂μ ≤
      K * ENNReal.ofReal (2 * R) ^ Fintype.card ι * ∫⁻ y, w y ∂μ.cosetMeasure ν j := by
  have h := lintegral_mul_le_cosetMeasure_of_transporter μ hj hchart hφ hw hwinv
    (S := Icc (fun _ ↦ -R) (fun _ ↦ R)) hslice
    (fun y hy z a hz ↦ ⟨fun l ↦ (abs_le.mp (hsupp y hy z a hz l)).1,
      fun l ↦ (abs_le.mp (hsupp y hy z a hz l)).2⟩)
  simpa only [Real.volume_Icc_pi, sub_neg_eq_add, ← two_mul, Finset.prod_const,
    Finset.card_univ] using h

end MeasureTheory.Measure
