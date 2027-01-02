/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.MeasureTheory.Integral.Average
public import TauCeti.Analysis.MvPolynomial.RaviartThomas.Trace
public import TauCeti.NumericalAnalysis.FiniteElement.Cell.Basic
import Mathlib.Geometry.Euclidean.Volume.Basic
import Mathlib.Geometry.Euclidean.Volume.MeasureSimplex
import TauCeti.Analysis.Calculus.IteratedFDeriv.InverseEstimate
import TauCeti.Analysis.Calculus.IteratedFDeriv.Lp
import TauCeti.Geometry.Euclidean.Volume.Affine
import TauCeti.Geometry.Euclidean.Volume.Measure
import TauCeti.LinearAlgebra.BilinearForm.Prod
import TauCeti.MeasureTheory.Function.L2Space.BilinForm
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.LpSeminorm.ContinuousOn
import TauCeti.NumericalAnalysis.FiniteElement.AffineScaling

/-!
# Intrinsic Lᵖ norms of polynomials on simplices

Degree-bounded polynomials provide Lᵖ representatives on closed simplices for moment
reproduction and inverse estimates. For `1 ≤ p ≤ ∞`, their intrinsic Lᵖ norm also controls
pointwise evaluation, including on the boundary. Under an injective affine change of
variables the bound scales with the inverse Lipschitz constant. At `p = 2`, this
also bounds squared polynomial values by the integral of the square, and by a multiple of the
mean of the square in which the factor is the same for all simplices of a given dimension
(`Affine.Simplex.exists_sq_le_mul_setAverage_sq`). The intrinsic
`polynomialL2` pairing integrates products on cells and lower-dimensional faces alike.
For a function `f` integrable on the simplex, `polynomialMoment` is the linear functional
`q ↦ ∫ f q` of its polynomial moments.

A polynomial given on a facet extends to the whole simplex with the same degree and without new
values (`Affine.Simplex.exists_polynomial_extension_of_faceOpposite`), so that bounds on the facet
carry over to the extension.
-/

public section

open MeasureTheory Set TauCeti
open scoped ENNReal NNReal RealInnerProductSpace

namespace Affine.Simplex

variable {ι : Type*} [Fintype ι] {n : ℕ}

/-- Multiplication by a polynomial preserves integrability on a closed simplex.
This applies both to volume moments and to facet moments. -/
theorem _root_.MeasureTheory.IntegrableOn.mul_polynomialEvalₗ
    {S : Simplex ℝ (EuclideanSpace ℝ ι) n}
    {μ : Measure (EuclideanSpace ℝ ι)} {f : EuclideanSpace ℝ ι → ℝ}
    (hf : IntegrableOn f S.closedInterior μ) (q : MvPolynomial ι ℝ) :
    IntegrableOn (fun x ↦ f x * polynomialEvalₗ ι q x) S.closedInterior μ :=
  hf.mul_continuousOn (q.contDiff_polynomialEvalₗ (n := 0)).continuous.continuousOn
    S.isCompact_closedInterior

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

section Moment

variable {μ : Measure (EuclideanSpace ℝ ι)} {f : EuclideanSpace ℝ ι → ℝ}

/-- The polynomial moments `q ↦ ∫ f q` over a closed simplex of a function `f` integrable on it,
as a linear functional on all polynomials. -/
noncomputable def polynomialMoment (hf : IntegrableOn f K.closedInterior μ) :
    MvPolynomial ι ℝ →ₗ[ℝ] ℝ where
  toFun q := ∫ x in K.closedInterior, f x * polynomialEvalₗ ι q x ∂μ
  map_add' q r := by
    simp only [map_add, Pi.add_apply, mul_add]
    exact integral_add (hf.mul_polynomialEvalₗ q) (hf.mul_polynomialEvalₗ r)
  map_smul' a q := by
    simp [mul_left_comm, integral_const_mul]

theorem polynomialMoment_apply (hf : IntegrableOn f K.closedInterior μ) (q : MvPolynomial ι ℝ) :
    K.polynomialMoment hf q = ∫ x in K.closedInterior, f x * polynomialEvalₗ ι q x ∂μ := (rfl)

end Moment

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

/-- On a spanning simplex the intrinsic L² pairing detects the formal polynomial. -/
@[simp] theorem polynomialL2_self_eq_zero_iff (hK : affineSpan ℝ (range K.points) = ⊤)
    {p : MvPolynomial ι ℝ} : K.polynomialL2 p p = 0 ↔ p = 0 := by
  rw [polynomialL2_apply]
  simp_rw [← sq]
  rw [K.setIntegral_sq_eq_zero_iff (p.contDiff_polynomialEvalₗ (n := 0)).continuous.continuousOn]
  refine ⟨fun h ↦ polynomialEvalₗ_eq_of_eqOn_isOpen K.cellOpen.isOpen
    (K.cellOpen_nonempty hK) ?_, ?_⟩
  · rw [map_zero]
    exact h.mono K.cellOpen_subset_closedInterior
  · rintro rfl
    rw [map_zero]
    exact Set.eqOn_refl _ _

/-- The sum of the component mass forms integrates the squared Euclidean norm of
a polynomial field, also on lower-dimensional faces. -/
theorem sum_polynomialL2_eq_setIntegral_norm_sq {κ : Type*} [Fintype κ]
    (v : κ → MvPolynomial ι ℝ) :
    ∑ l, K.polynomialL2 (v l) (v l) =
      ∫ x in K.closedInterior,
        ‖(WithLp.toLp 2 fun l ↦ polynomialEvalₗ ι (v l) x : EuclideanSpace ℝ κ)‖ ^ 2 ∂μHE[n] := by
  simp only [polynomialL2_apply, PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs,
    sq_abs]
  simp only [sq]
  exact (integral_finsetSum _ fun _ _ ↦ K.integrableOn_polynomialEvalₗ_mul _ _).symm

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
    (m := 0) (l := 0) le_rfl hp le_top (μ := MeasureTheory.volume) (nonempty_interior_fullSimplex n)
    (ν := MeasureTheory.volume) (isCompact_fullSimplex n).isBounded
    (isCompact_fullSimplex n).measure_lt_top.ne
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
          |>.eNorm_le_eLpNorm_top_restrict_of_mem_closure_interior (μ := MeasureTheory.volume) hx'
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
  let c := Measure.addHaarScalarFactor
    (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin m))) μH[(m : ℝ)]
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

/-- **Scale-invariant pointwise bound.** The square of a polynomial of degree at most `k` at a point
of a closed `m`-simplex is at most a constant times its mean square over the simplex. The constant
depends on `m` and `k` only: neither the shape of the simplex nor the dimension of the ambient
space enters, since affine maps preserve mean values. -/
theorem exists_sq_le_mul_setAverage_sq (m k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {ι : Type*} [Fintype ι] (S : Simplex ℝ (EuclideanSpace ℝ ι) m),
      ∀ q ∈ polynomialsDegLE ι k, ∀ x ∈ S.closedInterior,
        q x ^ 2 ≤ C * ⨍ y in S.closedInterior, q y ^ 2 ∂μHE[m] := by
  obtain ⟨C, _, hbound⟩ := (refSimplex m).exists_norm_apply_le_mul_lpNorm k (p := 2) (by norm_num)
  refine ⟨C ^ 2 * MeasureTheory.volume.real (fullSimplex m), by positivity,
    fun {ι} _ S q hq x hx ↦ ?_⟩
  -- The cell map scales the `m`-dimensional measure by a constant factor.
  let D := S.cellMap.linear.normDet
  have hint (g : EuclideanSpace ℝ ι → ℝ) : ∫ y in S.closedInterior, g y ∂μHE[m] =
      D * ∫ y in fullSimplex m, g (S.cellMap y) :=
    S.setIntegral_euclideanHausdorffMeasure_closedInterior g
  have hvol : S.volume = D * MeasureTheory.volume.real (fullSimplex m) := by
    simpa [volume_eq_euclideanHausdorffMeasure_real_closedInterior] using hint fun _ ↦ 1
  have hD : D ≠ 0 := fun h ↦ S.volume_pos.ne' (by rw [hvol, h, zero_mul])
  have hV : MeasureTheory.volume.real (fullSimplex m) ≠ 0 := fun h ↦ S.volume_pos.ne' (by
    rw [hvol, h, mul_zero])
  rw [← S.cellMap_image_fullSimplex] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  have hq' := comp_affineMap_mem_polynomialsDegLE hq S.cellMap
  have hq₂ := (refSimplex m).memLp_euclideanHausdorffMeasure_of_mem_polynomialsDegLE hq' 2
  have h := hbound _ hq' y (closedInterior_refSimplex ▸ hy)
  rw [EuclideanSpace.euclideanHausdorffMeasure_eq_volume, closedInterior_refSimplex] at h hq₂
  calc
    q (S.cellMap y) ^ 2 = ‖(q ∘ S.cellMap) y‖ ^ 2 := by
      rw [Real.norm_eq_abs, sq_abs, Function.comp_apply]
    _ ≤ (C * lpNorm (q ∘ S.cellMap) 2 (MeasureTheory.volume.restrict (fullSimplex m))) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h 2
    _ = C ^ 2 * ∫ y in fullSimplex m, q (S.cellMap y) ^ 2 := by
      rw [mul_pow, ← toReal_eLpNorm,
        ← integral_norm_sq_eq_toReal_eLpNorm_sq hq₂.aestronglyMeasurable]
      simp only [Real.norm_eq_abs, sq_abs, Function.comp_apply]
    _ = _ := by
      rw [setAverage_eq, ← volume_eq_euclideanHausdorffMeasure_real_closedInterior, hint, hvol,
        smul_eq_mul]
      field_simp

/-- A polynomial can be extended from a facet of a simplex to the simplex without new values and
without raising its degree: compose it with the projection onto the facet along an edge that is not
contained in it. -/
theorem exists_polynomial_extension_of_faceOpposite [NeZero n]
    (K : Simplex ℝ (EuclideanSpace ℝ ι) n) (a : Fin (n + 1)) {k : ℕ} {g : MvPolynomial ι ℝ}
    (hg : g.totalDegree ≤ k) :
    ∃ r : MvPolynomial ι ℝ, r.totalDegree ≤ k ∧
      (∀ x ∈ (K.faceOpposite a).closedInterior, polynomialEvalₗ ι r x = polynomialEvalₗ ι g x) ∧
      ∀ x ∈ K.closedInterior, ∃ y ∈ (K.faceOpposite a).closedInterior,
        polynomialEvalₗ ι r x = polynomialEvalₗ ι g y := by
  obtain ⟨b, hb⟩ := exists_ne a
  -- The affine function `l` is one at the vertex `a` and zero at the other vertices.
  let l : EuclideanSpace ℝ ι →ᵃ[ℝ] ℝ := (K.height a ^ 2)⁻¹ •
    (innerₛₗ ℝ (K.points a - K.altitudeFoot a)).toAffineMap.comp
      (AffineMap.id ℝ _ - AffineMap.const ℝ _ (K.altitudeFoot a))
  have hl (x) : l x = (K.height a ^ 2)⁻¹ *
      ⟪K.points a - K.altitudeFoot a, x - K.altitudeFoot a⟫ := by
    simp [l, inner_sub_left]
  have hla : l (K.points a) = 1 := by
    rw [hl, real_inner_self_eq_norm_sq, ← dist_eq_norm, ← height,
      inv_mul_cancel₀ (pow_pos (K.height_pos a) 2).ne']
  have hlc {c : Fin (n + 1)} (hc : c ≠ a) : l (K.points c) = 0 := by
    rw [hl, real_inner_comm]
    exact mul_eq_zero_of_right _ (K.inner_vsub_altitudeFoot_vsub_altitudeFoot_eq_zero hc.symm)
  let π : EuclideanSpace ℝ ι →ᵃ[ℝ] EuclideanSpace ℝ ι :=
    (LinearMap.toSpanSingleton ℝ _ (K.points b - K.points a)).toAffineMap.comp l +
      AffineMap.id ℝ _
  have hπ (x : EuclideanSpace ℝ ι) : π x = l x • (K.points b - K.points a) + x := by simp [π]
  obtain ⟨r, hr, her⟩ := (mem_polynomialsDegLE_iff ι).mp
    (comp_affineMap_mem_polynomialsDegLE
      ((polynomialEvalₗ_mem_polynomialsDegLE_iff ι k g).mpr hg) π)
  simp only [← convexHull_eq_closedInterior, range_faceOpposite_points]
  refine ⟨r, hr, fun x hx ↦ ?_, fun x hx ↦ ⟨π x, ?_, by rw [her, Function.comp_apply]⟩⟩
  · have h0 : l x = 0 := convexHull_min (t := l ⁻¹' {0})
      (by rintro _ ⟨c, hc, rfl⟩; exact hlc hc) ((convex_singleton 0).affine_preimage l) hx
    rw [her, Function.comp_apply, hπ, h0, zero_smul, zero_add]
  · refine convexHull_min (t := π ⁻¹' convexHull ℝ (K.points '' {a}ᶜ)) ?_
      ((convex_convexHull ℝ _).affine_preimage π) hx
    rintro _ ⟨c, rfl⟩
    refine subset_convexHull ℝ _ ?_
    obtain rfl | hc := eq_or_ne c a
    · exact ⟨b, hb, by rw [hπ, hla, one_smul, sub_add_cancel]⟩
    · exact ⟨c, hc, by rw [hπ, hlc hc, zero_smul, zero_add]⟩

end Affine.Simplex
