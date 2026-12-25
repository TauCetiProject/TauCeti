/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Euclidean.Volume.Measure
public import TauCeti.Analysis.MvPolynomial.RaviartThomasTrace
public import TauCeti.NumericalAnalysis.FiniteElement.Cell
import TauCeti.Analysis.Calculus.IteratedFDeriv.InverseEstimate
import TauCeti.Analysis.Convex.Topology
import TauCeti.Analysis.Calculus.IteratedFDeriv.Lp
import TauCeti.Geometry.Euclidean.Volume.Measure
import TauCeti.LinearAlgebra.BilinearForm.Prod
import TauCeti.MeasureTheory.Function.L2Space.BilinForm
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.LpSeminorm.ContinuousOn

/-!
# Intrinsic Lᵖ norms of polynomials on simplices

Degree-bounded polynomials provide Lᵖ representatives on closed simplices for moment
reproduction and inverse estimates. For `1 ≤ p ≤ ∞`, their intrinsic Lᵖ norm also controls
pointwise evaluation, including on the boundary. Under an injective affine change of
variables the bound scales with the inverse Lipschitz constant. At `p = 2`, this
also bounds squared polynomial values by the integral of the square. The intrinsic
`polynomialL2` pairing integrates products on cells and lower-dimensional faces alike; on the
diagonal it vanishes exactly for polynomials vanishing on the closed simplex, and on a spanning
simplex the gradient form vanishes on the diagonal exactly for polynomials with zero gradient.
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

section Pairing

open MvPolynomial
open scoped Gradient InnerProductSpace

variable (K : Simplex ℝ (EuclideanSpace ℝ ι) n)

/-- A polynomial trace belongs to every Lᵖ for the intrinsic measure on the simplex. -/
theorem memLp_euclideanHausdorffMeasure_polynomialEvalₗ (r : MvPolynomial ι ℝ) (p : ℝ≥0∞) :
    MemLp (polynomialEvalₗ ι r) p (μHE[n].restrict K.closedInterior) :=
  K.memLp_euclideanHausdorffMeasure_of_mem_polynomialsDegLE
    ((polynomialEvalₗ_mem_polynomialsDegLE_iff ι _ r).2 le_rfl) p

/-- Products of polynomial traces are integrable for the intrinsic measure. -/
theorem integrableOn_polynomialEvalₗ_mul (p q : MvPolynomial ι ℝ) :
    IntegrableOn (fun x ↦ polynomialEvalₗ ι p x * polynomialEvalₗ ι q x)
      K.closedInterior μHE[n] :=
  (K.memLp_euclideanHausdorffMeasure_polynomialEvalₗ p 2).integrable_mul
    (K.memLp_euclideanHausdorffMeasure_polynomialEvalₗ q 2)

/-- The intrinsic `L²` pairing of polynomials on a closed simplex. On a lower-dimensional
simplex this is only semidefinite, since it sees just the traces. -/
noncomputable def polynomialL2 : LinearMap.BilinForm ℝ (MvPolynomial ι ℝ) :=
  (polynomialEvalₗ ι).integralMulBilinForm fun r ↦
    K.memLp_euclideanHausdorffMeasure_polynomialEvalₗ r 2

theorem polynomialL2_apply (p q : MvPolynomial ι ℝ) :
    K.polynomialL2 p q = ∫ x in K.closedInterior,
      polynomialEvalₗ ι p x * polynomialEvalₗ ι q x ∂μHE[n] := by
  rw [polynomialL2, LinearMap.integralMulBilinForm_apply]

theorem polynomialL2_comm (p q : MvPolynomial ι ℝ) :
    K.polynomialL2 p q = K.polynomialL2 q p := by
  simp only [polynomialL2_apply, mul_comm]

theorem polynomialL2_self_nonneg (p : MvPolynomial ι ℝ) : 0 ≤ K.polynomialL2 p p := by
  rw [polynomialL2_apply]
  exact integral_nonneg fun _ ↦ mul_self_nonneg _

/-- The cell integral of the scalar product of two polynomial gradients, computed
componentwise with the intrinsic measure on the simplex. -/
noncomputable def polynomialGradientForm : LinearMap.BilinForm ℝ (MvPolynomial ι ℝ) :=
  (LinearMap.BilinForm.pi fun _ : ι ↦ K.polynomialL2).compl₁₂ polyGradient polyGradient

theorem polynomialGradientForm_apply (p q : MvPolynomial ι ℝ) :
    K.polynomialGradientForm p q = ∑ l, K.polynomialL2 (pderiv l p) (pderiv l q) := by
  simp only [polynomialGradientForm, LinearMap.compl₁₂_apply, LinearMap.BilinForm.pi_apply,
    polyGradient_apply]

theorem polynomialGradientForm_self_nonneg (p : MvPolynomial ι ℝ) :
    0 ≤ K.polynomialGradientForm p p := by
  rw [polynomialGradientForm_apply]
  exact Finset.sum_nonneg fun _ _ ↦ K.polynomialL2_self_nonneg _

/-- The componentwise gradient form integrates the scalar product of the ambient
gradients against the intrinsic measure. -/
theorem polynomialGradientForm_eq_setIntegral (p q : MvPolynomial ι ℝ) :
    K.polynomialGradientForm p q = ∫ x in K.closedInterior,
      ⟪∇ (polynomialEvalₗ ι p) x, ∇ (polynomialEvalₗ ι q) x⟫_ℝ ∂μHE[n] := by
  classical
  simp only [polynomialGradientForm_apply, polynomialL2_apply, q.gradient_polynomialEvalₗ,
    inner_sum, inner_smul_right, inner_gradient_left, p.fderiv_polynomialEvalₗ_single,
    mul_comm (polynomialEvalₗ ι (pderiv _ q) _)]
  exact (integral_finsetSum _ fun _ _ ↦ K.integrableOn_polynomialEvalₗ_mul _ _).symm

variable [NeZero n]

/-- The derivative in the direction of the outward unit normal opposite vertex `a`,
as an ambient polynomial. -/
noncomputable def normalDerivPoly (a : Fin (n + 1)) : Module.End ℝ (MvPolynomial ι ℝ) :=
  ∑ l, K.facetNormal a l • (pderiv l).toLinearMap

theorem normalDerivPoly_apply (a : Fin (n + 1)) (p : MvPolynomial ι ℝ) :
    K.normalDerivPoly a p = ∑ l, K.facetNormal a l • pderiv l p := by
  simp only [normalDerivPoly, LinearMap.sum_apply, LinearMap.smul_apply, Derivation.coeFn_coe]

@[simp]
theorem polynomialEvalₗ_normalDerivPoly (a : Fin (n + 1)) (p : MvPolynomial ι ℝ) :
    polynomialEvalₗ ι (K.normalDerivPoly a p) =
      normalComp (polyGradient p) (K.facetNormal a) := by
  ext x
  simp only [normalDerivPoly_apply, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, normalComp_def, polyGradient_apply]

end Pairing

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

section Definite

open MvPolynomial

/-- The intrinsic `L²` pairing of a polynomial with itself vanishes exactly when the polynomial
vanishes on the closed simplex, in every dimension of the simplex. -/
theorem polynomialL2_self_eq_zero_iff (S : Simplex ℝ (EuclideanSpace ℝ ι) m)
    (p : MvPolynomial ι ℝ) :
    S.polynomialL2 p p = 0 ↔ EqOn (polynomialEvalₗ ι p) 0 S.closedInterior := by
  refine ⟨fun h x hx ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨C, -, hC⟩ := S.exists_sq_le_mul_setIntegral_sq p.totalDegree
    have h0 : ∫ y in S.closedInterior, polynomialEvalₗ ι p y ^ 2 ∂μH[(m : ℝ)] = 0 := by
      rw [polynomialL2_apply, Measure.euclideanHausdorffMeasure_def, Measure.restrict_smul,
        integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul, mul_eq_zero,
        NNReal.coe_eq_zero] at h
      simpa only [sq] using
        h.resolve_left (Measure.addHaarScalarFactor_volume_hausdorffMeasure_ne_zero m)
    have hx2 := hC _ ((polynomialEvalₗ_mem_polynomialsDegLE_iff ι _ p).2 le_rfl) x hx
    rw [h0, mul_zero] at hx2
    exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm hx2 (sq_nonneg _))
  · rw [polynomialL2_apply]
    exact setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by simp [h hx]

/-- On a simplex spanning the space, the gradient form of a polynomial with itself vanishes
exactly when the gradient of the polynomial is zero. -/
theorem polynomialGradientForm_self_eq_zero_iff (K : Simplex ℝ (EuclideanSpace ℝ ι) n)
    (hK : affineSpan ℝ (range K.points) = ⊤) (p : MvPolynomial ι ℝ) :
    K.polynomialGradientForm p p = 0 ↔ polyGradient p = 0 := by
  rw [polynomialGradientForm_apply, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
    K.polynomialL2_self_nonneg _, funext_iff]
  refine forall_congr' fun l ↦ ?_
  simp only [Finset.mem_univ, true_implies, polyGradient_apply, Pi.zero_apply,
    polynomialL2_self_eq_zero_iff]
  refine ⟨fun h ↦ polynomialEvalₗ_injective ι ?_, fun h ↦ by rw [h, map_zero]; exact eqOn_refl _ _⟩
  rw [map_zero]
  exact eq_of_mem_polynomialsDegLE_of_eqOn_isOpen
    ((polynomialEvalₗ_mem_polynomialsDegLE_iff ι _ _).2 le_rfl) (polynomialsDegLE ι 0).zero_mem
    isOpen_interior (K.interior_closedInterior_nonempty_iff_affineSpan_eq_top.2 hK)
    (h.mono interior_subset)

end Definite

end Affine.Simplex
