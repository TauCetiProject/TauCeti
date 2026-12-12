/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.MvPolynomial.PolynomialSpace
public import TauCeti.NumericalAnalysis.FiniteElement.Cell
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import TauCeti.Analysis.Calculus.IteratedFDeriv.InverseEstimate
import TauCeti.Analysis.Calculus.IteratedFDeriv.Lp
import TauCeti.Geometry.Euclidean.Volume.Measure
import TauCeti.MeasureTheory.Measure.Hausdorff

/-!
# Intrinsic Lᵖ norms of polynomials on simplices

Degree-bounded polynomials provide Lᵖ representatives on closed simplices for moment
reproduction and inverse estimates. For `1 ≤ p ≤ ∞`, their intrinsic Lᵖ norm also controls
pointwise evaluation, including on the boundary. The reference bound uses
`TauCeti.exists_eLpNorm_iteratedFDeriv_le_mul_eLpNorm_iteratedFDeriv` at derivative order zero.
The transfer uses `AntilipschitzWith.eLpNorm_comp_restrict_smul_hausdorffMeasure_le`.
-/

public section

open MeasureTheory Set TauCeti
open scoped ENNReal NNReal

namespace Affine.Simplex

variable {ι : Type*} [Fintype ι] {n : ℕ}

/-- A polynomial of bounded total degree lies in every Lᵖ on a closed simplex for Hausdorff
measure in the dimension of the simplex. -/
theorem memLp_hausdorffMeasure_of_mem_polynomialsDegLE
    (K : Simplex ℝ (EuclideanSpace ℝ ι) n) {k : ℕ} {f : EuclideanSpace ℝ ι → ℝ}
    (hf : f ∈ polynomialsDegLE ι k) (p : ℝ≥0∞) :
    MemLp f p (μH[(n : ℝ)].restrict K.closedInterior) :=
  K.memLp_hausdorffMeasure_of_continuousOn_closedInterior
    (contDiff_of_mem_polynomialsDegLE (n := 0) hf).continuous.continuousOn p

/-- A polynomial of bounded total degree lies in every Lᵖ on a closed simplex for
normalized Euclidean Hausdorff measure in the dimension of the simplex. -/
theorem memLp_euclideanHausdorffMeasure_of_mem_polynomialsDegLE
    (K : Simplex ℝ (EuclideanSpace ℝ ι) n) {k : ℕ} {f : EuclideanSpace ℝ ι → ℝ}
    (hf : f ∈ polynomialsDegLE ι k) (p : ℝ≥0∞) :
    MemLp f p (μHE[n].restrict K.closedInterior) := by
  rw [Measure.euclideanHausdorffMeasure_def, Measure.restrict_smul]
  exact (K.memLp_hausdorffMeasure_of_mem_polynomialsDegLE hf p).smul_measure_nnreal

/-- A bound on pointwise polynomial evaluation by the intrinsic Lᵖ seminorm on a closed
`n`-simplex with constant `C` gives the bound with constant `C * (L ^ n) ^ (1 / p).toReal`
on its image under an affine map with inverse Lipschitz constant `L`. -/
theorem norm_apply_le_lpNorm_map {κ : Type*} [Fintype κ]
    (K : Simplex ℝ (EuclideanSpace ℝ ι) n) {k : ℕ} {p : ℝ≥0∞}
    {A : EuclideanSpace ℝ ι →ᵃ[ℝ] EuclideanSpace ℝ κ} {L : ℝ≥0}
    (hA : AntilipschitzWith L A) {C : ℝ} (hC : 0 ≤ C)
    (href : ∀ f ∈ polynomialsDegLE ι k, ∀ x ∈ K.closedInterior,
      ‖f x‖ ≤ C * (eLpNorm f p (μHE[n].restrict K.closedInterior)).toReal)
    {f : EuclideanSpace ℝ κ → ℝ} (hf : f ∈ polynomialsDegLE κ k)
    {x : EuclideanSpace ℝ κ} (hx : x ∈ (K.map A hA.injective).closedInterior) :
    ‖f x‖ ≤ C * ((L : ℝ) ^ (n : ℕ)) ^ (1 / p).toReal *
      (eLpNorm f p (μHE[n].restrict (K.map A hA.injective).closedInterior)).toReal := by
  let c := Measure.addHaarScalarFactor (volume : Measure (EuclideanSpace ℝ (Fin n))) μH[(n : ℝ)]
  have hnorm : eLpNorm (f ∘ A) p (μHE[n].restrict K.closedInterior) ≤
      ((L : ℝ≥0∞) ^ (n : ℝ)) ^ (1 / p).toReal *
        eLpNorm f p (μHE[n].restrict (K.map A hA.injective).closedInterior) := by
    simp only [Measure.euclideanHausdorffMeasure_def, closedInterior_map]
    exact (hA.domRestrict K.closedInterior).eLpNorm_comp_restrict_smul_hausdorffMeasure_le
      (c := c) A.continuous_of_finiteDimensional.aemeasurable n.cast_nonneg p
  have hfin : eLpNorm f p (μHE[n].restrict (K.map A hA.injective).closedInterior) ≠ ∞ :=
    MemLp.eLpNorm_ne_top
      ((K.map A hA.injective).memLp_euclideanHausdorffMeasure_of_mem_polynomialsDegLE hf p)
  have hr := ENNReal.toReal_mono (ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg
      (ENNReal.rpow_ne_top_of_nonneg n.cast_nonneg ENNReal.coe_ne_top)) hfin) hnorm
  rw [closedInterior_map] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  calc
    ‖f (A y)‖ ≤ C * (eLpNorm (f ∘ A) p (μHE[n].restrict K.closedInterior)).toReal :=
      href _ (comp_affineMap_mem_polynomialsDegLE hf A) y hy
    _ ≤ _ := by
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ hC
      simpa only [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.coe_toReal,
        Real.rpow_natCast] using hr

/-- On a fixed closed simplex of any dimension, the intrinsic Hausdorff Lᵖ norm for
`1 ≤ p ≤ ∞` bounds pointwise evaluation. The constant is uniform over polynomials of
degree at most `k` and all points of the closed simplex. -/
theorem exists_norm_apply_le_lpNorm (K : Simplex ℝ (EuclideanSpace ℝ ι) n) (k : ℕ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f ∈ polynomialsDegLE ι k, ∀ x ∈ K.closedInterior,
      ‖f x‖ ≤ C * (eLpNorm f p (μHE[n].restrict K.closedInterior)).toReal := by
  obtain ⟨C, hC⟩ := exists_eLpNorm_iteratedFDeriv_le_mul_eLpNorm_iteratedFDeriv
    (V := polynomialsDegLE (Fin n) k) (fun _ hv ↦ analyticOnNhd_of_mem_polynomialsDegLE hv)
    (m := 0) (l := 0) le_rfl hp le_top (μ := volume) (nonempty_interior_fullSimplex n)
    (ν := volume) (isCompact_fullSimplex n).isBounded (isCompact_fullSimplex n).measure_lt_top.ne
  let R := refSimplex n
  let μ := (μHE[n] : Measure (EuclideanSpace ℝ (Fin n))).restrict R.closedInterior
  have href : ∀ f ∈ polynomialsDegLE (Fin n) k, ∀ x ∈ R.closedInterior,
      ‖f x‖ ≤ (C : ℝ) * (eLpNorm f p μ).toReal := by
    intro f hf x hx
    have hnorm : eLpNorm f ∞ μ ≤ C * eLpNorm f p μ := by
      simpa only [μ, R, EuclideanSpace.euclideanHausdorffMeasure_eq_volume,
        closedInterior_refSimplex, eLpNorm_iteratedFDeriv_zero] using hC f hf
    have htop := ae_le_lpNorm_exponent_top
      (R.memLp_euclideanHausdorffMeasure_of_mem_polynomialsDegLE hf ∞)
    have hpoint := R.leOn_closedInterior_of_ae_le_euclideanHausdorffMeasure
      (contDiff_of_mem_polynomialsDegLE (n := 0) hf).continuous.norm.continuousOn
      continuousOn_const htop x hx
    have hfin := (R.memLp_euclideanHausdorffMeasure_of_mem_polynomialsDegLE hf p).eLpNorm_ne_top
    exact hpoint.trans (by
      simpa only [← toReal_eLpNorm, ENNReal.toReal_mul, ENNReal.coe_toReal] using
        ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top hfin) hnorm)
  obtain ⟨L, hL⟩ := AffineMap.antilipschitzWith_of_finiteDimensional K.cellMap_injective
  refine ⟨(C : ℝ) * ((L : ℝ) ^ n) ^ (1 / p).toReal, by positivity, fun f hf x hx ↦ ?_⟩
  have hmap : R.map K.cellMap hL.injective = K := K.refSimplex_map_cellMap
  rw [← hmap] at hx ⊢
  exact R.norm_apply_le_lpNorm_map hL C.coe_nonneg href hf hx

end Affine.Simplex
