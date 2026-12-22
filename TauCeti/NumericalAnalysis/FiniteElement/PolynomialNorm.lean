/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Euclidean.Volume.Measure
public import TauCeti.Analysis.MvPolynomial.PolynomialSpace
public import TauCeti.NumericalAnalysis.FiniteElement.Cell
import TauCeti.Analysis.Calculus.IteratedFDeriv.InverseEstimate
import TauCeti.Analysis.Calculus.IteratedFDeriv.Lp
import TauCeti.Geometry.Euclidean.Volume.Measure
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.LpSeminorm.ContinuousOn

/-!
# Intrinsic Lᵖ norms of polynomials on simplices

Degree-bounded polynomials provide Lᵖ representatives on closed simplices for moment
reproduction and inverse estimates. For `1 ≤ p ≤ ∞`, their intrinsic Lᵖ norm also controls
pointwise evaluation, including on the boundary. Under an injective affine change of
variables the bound scales with the inverse Lipschitz constant. At `p = 2`, this
also bounds squared polynomial values by the integral of the square.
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
    MemLp f p (μHE[n].restrict K.closedInterior) :=
  K.memLp_euclideanHausdorffMeasure_of_continuousOn_closedInterior
    (contDiff_of_mem_polynomialsDegLE (n := 0) hf).continuous.continuousOn p

/-- A bound on pointwise polynomial evaluation by the intrinsic Lᵖ seminorm on a closed
`n`-simplex with constant `C` gives the bound with constant `C * (L ^ n) ^ (1 / p).toReal`
on its image under an affine map with inverse Lipschitz constant `L`. -/
theorem norm_apply_le_mul_lpNorm_map {κ : Type*} [Fintype κ]
    (K : Simplex ℝ (EuclideanSpace ℝ ι) n) {k : ℕ} {p : ℝ≥0∞}
    {A : EuclideanSpace ℝ ι →ᵃ[ℝ] EuclideanSpace ℝ κ} {L : ℝ≥0}
    (hA : AntilipschitzWith L A) {C : ℝ} (hC : 0 ≤ C)
    (href : ∀ f ∈ polynomialsDegLE ι k, ∀ x ∈ K.closedInterior,
      ‖f x‖ ≤ C * lpNorm f p (μHE[n].restrict K.closedInterior))
    {f : EuclideanSpace ℝ κ → ℝ} (hf : f ∈ polynomialsDegLE κ k)
    {x : EuclideanSpace ℝ κ} (hx : x ∈ (K.map A hA.injective).closedInterior) :
    ‖f x‖ ≤ C * ((L : ℝ) ^ (n : ℕ)) ^ (1 / p).toReal *
      lpNorm f p (μHE[n].restrict (K.map A hA.injective).closedInterior) := by
  have hnorm : eLpNorm (f ∘ A) p (μHE[n].restrict K.closedInterior) ≤
      ((L : ℝ≥0∞) ^ (n : ℝ)) ^ (1 / p).toReal *
        eLpNorm f p (μHE[n].restrict (K.map A hA.injective).closedInterior) := by
    rw [closedInterior_map]
    exact (hA.domRestrict K.closedInterior).eLpNorm_comp_restrict_euclideanHausdorffMeasure_le
      n A.continuous_of_finiteDimensional.aemeasurable p
  have hfin : eLpNorm f p (μHE[n].restrict (K.map A hA.injective).closedInterior) ≠ ∞ :=
    MemLp.eLpNorm_ne_top
      ((K.map A hA.injective).memLp_euclideanHausdorffMeasure_of_mem_polynomialsDegLE hf p)
  have hr := ENNReal.toReal_mono (ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg
      (ENNReal.rpow_ne_top_of_nonneg n.cast_nonneg ENNReal.coe_ne_top)) hfin) hnorm
  rw [closedInterior_map] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  calc
    ‖f (A y)‖ ≤ C * lpNorm (f ∘ A) p (μHE[n].restrict K.closedInterior) :=
      href _ (comp_affineMap_mem_polynomialsDegLE hf A) y hy
    _ ≤ _ := by
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ hC
      simpa only [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.coe_toReal,
        Real.rpow_natCast, toReal_eLpNorm] using hr

/-- On a fixed closed simplex of any dimension, the intrinsic Hausdorff Lᵖ norm for
`1 ≤ p ≤ ∞` bounds pointwise evaluation. The constant is uniform over polynomials of
degree at most `k` and all points of the closed simplex. -/
theorem exists_norm_apply_le_mul_lpNorm (K : Simplex ℝ (EuclideanSpace ℝ ι) n) (k : ℕ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f ∈ polynomialsDegLE ι k, ∀ x ∈ K.closedInterior,
      ‖f x‖ ≤ C * lpNorm f p (μHE[n].restrict K.closedInterior) := by
  obtain ⟨C, hC⟩ := exists_eLpNorm_iteratedFDeriv_le_mul_eLpNorm_iteratedFDeriv
    (V := polynomialsDegLE (Fin n) k) (fun _ hv ↦ analyticOnNhd_of_mem_polynomialsDegLE hv)
    (m := 0) (l := 0) le_rfl hp le_top (μ := volume) (nonempty_interior_fullSimplex n)
    (ν := volume) (isCompact_fullSimplex n).isBounded (isCompact_fullSimplex n).measure_lt_top.ne
  let R := refSimplex n
  let μ := (μHE[n] : Measure (EuclideanSpace ℝ (Fin n))).restrict R.closedInterior
  have href : ∀ f ∈ polynomialsDegLE (Fin n) k, ∀ x ∈ R.closedInterior,
      ‖f x‖ ≤ (C : ℝ) * lpNorm f p μ := by
    intro f hf x hx
    have hnorm : eLpNorm f ∞ μ ≤ C * eLpNorm f p μ := by
      simpa only [μ, R, EuclideanSpace.euclideanHausdorffMeasure_eq_volume,
        closedInterior_refSimplex, eLpNorm_iteratedFDeriv_zero] using hC f hf
    have hx' : x ∈ closure (interior (fullSimplex n)) := by
      rwa [closure_interior_fullSimplex, ← closedInterior_refSimplex]
    have hpoint : ‖f x‖ₑ ≤ eLpNorm f ∞ μ := by
      simpa only [μ, R, EuclideanSpace.euclideanHausdorffMeasure_eq_volume,
        closedInterior_refSimplex] using
        (contDiff_of_mem_polynomialsDegLE (n := 0) hf).continuous.continuousWithinAt
          |>.eNorm_le_eLpNorm_top_restrict_of_mem_closure_interior (μ := volume) hx'
    have hfin := (R.memLp_euclideanHausdorffMeasure_of_mem_polynomialsDegLE hf p).eLpNorm_ne_top
    simpa only [toReal_eNorm, ENNReal.toReal_mul, ENNReal.coe_toReal, toReal_eLpNorm] using
      ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top hfin) (hpoint.trans hnorm)
  obtain ⟨L, hL⟩ := AffineMap.antilipschitzWith_of_finiteDimensional K.cellMap_injective
  refine ⟨(C : ℝ) * ((L : ℝ) ^ n) ^ (1 / p).toReal, by positivity, fun f hf x hx ↦ ?_⟩
  have hmap : R.map K.cellMap hL.injective = K := K.refSimplex_map_cellMap
  rw [← hmap] at hx ⊢
  exact R.norm_apply_le_mul_lpNorm_map hL C.coe_nonneg href hf hx

/-- On a closed simplex of dimension `m`, the square of the value of a polynomial of degree at
most `k` at any point is bounded by a constant multiple of its squared `L²` norm for
`m`-dimensional Hausdorff measure. -/
theorem exists_sq_le_mul_setIntegral_sq (S : Simplex ℝ (EuclideanSpace ℝ ι) m) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q ∈ polynomialsDegLE ι k, ∀ x ∈ S.closedInterior,
      q x ^ 2 ≤ C * ∫ y in S.closedInterior, q y ^ 2 ∂μH[(m : ℝ)] := by
  obtain ⟨C, _, hbound⟩ := S.exists_norm_apply_le_mul_lpNorm k (p := 2) (by norm_num)
  let c := Measure.addHaarScalarFactor (volume : Measure (EuclideanSpace ℝ (Fin m))) μH[(m : ℝ)]
  refine ⟨C ^ 2 * c, by positivity, fun q hq x hx ↦ ?_⟩
  have hq₂ := S.memLp_euclideanHausdorffMeasure_of_mem_polynomialsDegLE hq 2
  calc
    q x ^ 2 = ‖q x‖ ^ 2 := by rw [Real.norm_eq_abs, sq_abs]
    _ ≤ (C * lpNorm q 2 (μHE[m].restrict S.closedInterior)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hbound q hq x hx) 2
    _ = _ := by
      rw [mul_pow, ← toReal_eLpNorm,
        ← integral_norm_sq_eq_toReal_eLpNorm_sq hq₂.aestronglyMeasurable]
      simp only [Measure.euclideanHausdorffMeasure_def, Measure.restrict_smul,
        integral_smul_nnreal_measure, Real.norm_eq_abs, sq_abs, NNReal.smul_def, smul_eq_mul,
        mul_assoc, c]

/-- A real function continuous on a closed simplex has zero squared intrinsic L² norm
exactly when it vanishes everywhere on the simplex, including on the boundary.
The simplex need not span the ambient space. -/
theorem setIntegral_sq_eq_zero_iff {V P : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P]
    [MeasurableSpace P] [BorelSpace P] (K : Simplex ℝ P n) {f : P → ℝ}
    (hf : ContinuousOn f K.closedInterior) :
    (∫ x in K.closedInterior, f x ^ 2 ∂μHE[n]) = 0 ↔ EqOn f 0 K.closedInterior := by
  have h₂ : MemLp f 2 (μHE[n].restrict K.closedInterior) := by
    rw [Measure.euclideanHausdorffMeasure_def, Measure.restrict_smul]
    exact (K.memLp_hausdorffMeasure_of_continuousOn_closedInterior hf 2).smul_measure_nnreal
  rw [integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) h₂.integrable_sq]
  simp only [Filter.EventuallyEq, Pi.zero_apply, sq_eq_zero_iff,
    Measure.ae_restrict_euclideanHausdorffMeasure]
  exact ⟨K.eqOn_closedInterior_of_ae_eq_hausdorffMeasure hf continuousOn_const,
    fun h ↦ h.aeEq_restrict K.isClosed_closedInterior.measurableSet⟩

end Affine.Simplex
