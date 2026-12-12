/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.FiniteElement.Lagrange.Moments.Basic
import TauCeti.Analysis.Convex.Combination
import TauCeti.Analysis.Convex.Measure
import TauCeti.Analysis.Normed.Module.FiniteDimension.EquivalentNorms
import TauCeti.Data.ENNReal.Holder
import TauCeti.MeasureTheory.Function.Lp.Duality
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Measure.Hausdorff
import TauCeti.NumericalAnalysis.FiniteElement.AffineScaling

/-!
# Bounds for polynomial moment weights

On a simplex, the value of a polynomial of bounded degree is controlled by its
intrinsic L² norm. On shape-regular cells and their facets, the resulting
bounds on polynomial weights control the averaging moments in the Scott–Zhang
interpolant.

## References

* L. R. Scott and S. Zhang, *Finite element interpolation of nonsmooth functions satisfying
  boundary conditions*, Math. Comp. 54 (1990), Lemma 3.1.
* S. C. Brenner and L. R. Scott, *The Mathematical Theory of Finite Element Methods*,
  3rd ed., Springer, 2008, §4.8.
-/

public section

noncomputable section

open MeasureTheory Set TauCeti
open scoped ENNReal NNReal

namespace Affine.Simplex

variable {ι : Type*} [Fintype ι] {n k : ℕ}

/-- On a fixed closed simplex of any dimension, a polynomial of degree at most `k` is
bounded pointwise by a constant times its intrinsic Hausdorff L² norm. -/
theorem exists_norm_apply_le_lpNorm_two (K : Simplex ℝ (EuclideanSpace ℝ ι) n) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f ∈ polynomialsDegLE ι k, ∀ x ∈ K.closedInterior,
      ‖f x‖ ≤ C * (eLpNorm f 2 (μHE[n].restrict K.closedInterior)).toReal := by
  let μ := (μHE[n] : Measure (EuclideanSpace ℝ ι)).restrict K.closedInterior
  let S := polynomialsDegLE ι k
  let hLp (p : ℝ≥0∞) (f : S) : MemLp (f : EuclideanSpace ℝ ι → ℝ) p μ :=
    K.memLp_euclideanHausdorffMeasure_of_mem_polynomialsDegLE f.property p
  let J (p : ℝ≥0∞) : S →ₗ[ℝ] Lp ℝ p μ :=
    { toFun f := (hLp p f).toLp f
      map_add' f g := MemLp.toLp_add (hLp p f) (hLp p g)
      map_smul' c f := MemLp.toLp_const_smul c (hLp p f) }
  -- The application rule is the toFun field of the locally defined linear map.
  have hJ (p : ℝ≥0∞) (f : S) : J p f = (hLp p f).toLp f := (rfl)
  have hker : ⊤ ⊓ LinearMap.ker (J 2) ≤ LinearMap.ker (J ⊤) := by
    intro f hf
    rw [Submodule.mem_inf, LinearMap.mem_ker] at hf
    rw [LinearMap.mem_ker]
    have ha : (f : EuclideanSpace ℝ ι → ℝ) =ᵐ[μ] 0 :=
      (hLp 2 f).coeFn_toLp.symm.trans (Lp.eq_zero_iff_ae_eq_zero.mp hf.2)
    rw [Lp.eq_zero_iff_ae_eq_zero]
    exact (hLp ⊤ f).coeFn_toLp.trans ha
  obtain ⟨C, hC⟩ := (J ⊤).exists_norm_le_mul_norm_of_inf_ker_le hker
  refine ⟨max C 0, le_max_right _ _, fun f hf x hx ↦ ?_⟩
  have hfcont := (contDiff_of_mem_polynomialsDegLE (n := 0) hf).continuous.norm
  have hbound := hC ⟨f, hf⟩ (Submodule.mem_top)
  let B := ‖J ⊤ ⟨f, hf⟩‖
  have ha : ∀ᵐ y ∂μ, ‖f y‖ ≤ B := by
    filter_upwards [(hLp ⊤ ⟨f, hf⟩).coeFn_toLp,
      Lp.ae_norm_le_norm_top (J ⊤ ⟨f, hf⟩)] with y hy hB
    rw [hJ, hy] at hB
    exact hB
  have heq : (fun y ↦ min (‖f y‖) B) =ᵐ[μ] fun y ↦ ‖f y‖ :=
    ha.mono fun _ hy ↦ min_eq_left hy
  have h := K.eqOn_closedInterior_of_ae_eq_hausdorffMeasure
    (hfcont.min continuous_const).continuousOn hfcont.continuousOn (by
      dsimp only [μ] at heq
      rw [Measure.euclideanHausdorffMeasure_def, Measure.restrict_smul,
        Measure.ae_smul_measure_eq (Measure.addHaarScalarFactor_volume_hausdorffMeasure_ne_zero n)]
        at heq
      exact heq) hx
  calc ‖f x‖ ≤ B := min_eq_left_iff.mp h
    _ ≤ C * (eLpNorm f 2 μ).toReal := by
      simpa only [hJ 2, Lp.norm_toLp] using hbound
    _ ≤ max C 0 * (eLpNorm f 2 μ).toReal :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) ENNReal.toReal_nonneg

/-- A bound for polynomial evaluation in the intrinsic L² norm on a simplex transfers
to its injective affine image. For an inverse-Lipschitz constant `L` of the map, the
constant grows by at most `L ^ (n / 2)`. -/
theorem norm_apply_le_lpNorm_two_map {κ : Type*} [Fintype κ]
    (K : Simplex ℝ (EuclideanSpace ℝ ι) n)
    {A : EuclideanSpace ℝ ι →ᵃ[ℝ] EuclideanSpace ℝ κ} {L : ℝ≥0}
    (hA : AntilipschitzWith L A) {C : ℝ} (hC : 0 ≤ C)
    (href : ∀ f ∈ polynomialsDegLE ι k, ∀ x ∈ K.closedInterior,
      ‖f x‖ ≤ C * (eLpNorm f 2 (μHE[n].restrict K.closedInterior)).toReal)
    {f : EuclideanSpace ℝ κ → ℝ} (hf : f ∈ polynomialsDegLE κ k)
    {x : EuclideanSpace ℝ κ} (hx : x ∈ (K.map A hA.injective).closedInterior) :
    ‖f x‖ ≤ C * ((L : ℝ) ^ (n : ℕ)) ^ (1 / 2 : ℝ) *
      (eLpNorm f 2 (μHE[n].restrict (K.map A hA.injective).closedInterior)).toReal := by
  let c := Measure.addHaarScalarFactor (volume : Measure (EuclideanSpace ℝ (Fin n))) μH[(n : ℝ)]
  have hfc := (contDiff_of_mem_polynomialsDegLE (n := 0) hf).continuous
  have hnorm : eLpNorm (f ∘ A) 2 (μHE[n].restrict K.closedInterior) ≤
      ((L : ℝ≥0∞) ^ (n : ℝ)) ^ (1 / 2 : ℝ≥0∞).toReal *
        eLpNorm f 2 (μHE[n].restrict (K.map A hA.injective).closedInterior) := by
    simp only [Measure.euclideanHausdorffMeasure_def, closedInterior_map]
    exact (hA.domRestrict K.closedInterior).eLpNorm_comp_restrict_smul_hausdorffMeasure_le
      (c := c) A.continuous_of_finiteDimensional.aemeasurable n.cast_nonneg
      hfc.aestronglyMeasurable 2
  have hfin : eLpNorm f 2 (μHE[n].restrict (K.map A hA.injective).closedInterior) ≠ ∞ :=
    MemLp.eLpNorm_ne_top
      ((K.map A hA.injective).memLp_euclideanHausdorffMeasure_of_mem_polynomialsDegLE hf 2)
  have hr := ENNReal.toReal_mono (ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg
      (ENNReal.rpow_ne_top_of_nonneg n.cast_nonneg ENNReal.coe_ne_top)) hfin) hnorm
  rw [closedInterior_map] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  calc
    ‖f (A y)‖ ≤ C * (eLpNorm (f ∘ A) 2 (μHE[n].restrict K.closedInterior)).toReal :=
      href _ (comp_affineMap_mem_polynomialsDegLE hf A) y hy
    _ ≤ _ := by
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ hC
      simpa only [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.coe_toReal,
        Real.rpow_natCast, one_div, ENNReal.toReal_inv, ENNReal.toReal_ofNat] using hr

/-- If polynomial evaluations on a closed simplex are bounded by `D` times the intrinsic
L² norm, every polynomial weight of the same degree bound representing evaluation at a
point of the simplex is bounded pointwise by `D²`. -/
theorem norm_polynomial_moment_weight_le (K : Simplex ℝ (EuclideanSpace ℝ ι) n)
    {D : ℝ} (hD : 0 ≤ D)
    (hbound : ∀ f ∈ polynomialsDegLE ι k, ∀ x ∈ K.closedInterior,
      ‖f x‖ ≤ D * (eLpNorm f 2 (μHE[n].restrict K.closedInterior)).toReal)
    {a : EuclideanSpace ℝ ι} (ha : a ∈ K.closedInterior)
    {g : EuclideanSpace ℝ ι → ℝ} (hg : g ∈ polynomialsDegLE ι k)
    (hrep : ∀ f ∈ polynomialsDegLE ι k,
      (∫ x in K.closedInterior, g x * f x ∂μHE[n]) = f a)
    {x : EuclideanSpace ℝ ι} (hx : x ∈ K.closedInterior) :
    ‖g x‖ ≤ D ^ 2 := by
  let u := (eLpNorm g 2 (μHE[n].restrict K.closedInterior)).toReal
  have hsq : u ^ 2 = g a := by
    rw [← integral_norm_sq_eq_toReal_eLpNorm_sq
      (contDiff_of_mem_polynomialsDegLE (n := 0) hg).continuous.aestronglyMeasurable]
    simpa only [Real.norm_eq_abs, sq_abs, ← pow_two] using hrep g hg
  have hu : u ≤ D := by
    have h := (le_abs_self (g a)).trans (hbound g hg a ha)
    rw [← hsq] at h
    have hu₀ : 0 ≤ u := ENNReal.toReal_nonneg
    nlinarith [mul_nonneg hu₀ hD]
  calc ‖g x‖ ≤ D * u := hbound g hg x hx
    _ ≤ D ^ 2 := by rw [pow_two]; exact mul_le_mul_of_nonneg_left hu hD

/-- Fix a reference simplex of dimension `m` in `d`-dimensional Euclidean space.
For every positive-dimensional shape-regular cell, polynomial weights of degree at most
`k` representing evaluation on the image of the reference simplex under the cell map
are bounded there by `C h⁻ᵐ`. The constant depends on the reference simplex, degree and
shape bound. -/
theorem exists_norm_polynomial_moment_weight_map_cellMap_le {d m : ℕ} [NeZero d]
    (F : Simplex ℝ (EuclideanSpace ℝ (Fin d)) m) (k : ℕ) (σ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (K : Simplex ℝ (EuclideanSpace ℝ (Fin d)) d),
      K.cellDiam ≤ σ * K.cellInball →
      let S := (F.map K.cellMap K.cellMap_injective).closedInterior
      ∀ a ∈ S, ∀ g ∈ polynomialsDegLE (Fin d) k,
        (∀ f ∈ polynomialsDegLE (Fin d) k, (∫ x in S, g x * f x ∂μHE[m]) = f a) →
        ∀ x ∈ S, ‖g x‖ ≤ C / K.cellDiam ^ m := by
  obtain ⟨C, hC, href⟩ := F.exists_norm_apply_le_lpNorm_two k
  let b := 4 * Metric.diam (fullSimplex d) * |σ|
  have hb : 0 ≤ b := by positivity [Metric.diam_nonneg (s := fullSimplex d)]
  refine ⟨C ^ 2 * b ^ m, mul_nonneg (sq_nonneg C) (pow_nonneg hb _),
    fun K hK a ha g hg hrep x hx ↦ ?_⟩
  let L := ‖K.cellJacobian.symm.toContinuousLinearMap‖₊
  have hσ := K.pos_of_cellDiam_le_mul_cellInball hK
  have hL : (L : ℝ) ≤ b / K.cellDiam := by
    simpa only [L, coe_nnNorm, b, abs_of_pos hσ] using K.norm_cellJacobian_symm_le_of_cellDiam_le hK
  have hweight := (F.map K.cellMap K.cellMap_injective).norm_polynomial_moment_weight_le
    (D := C * ((L : ℝ) ^ m) ^ (1 / 2 : ℝ)) (by positivity)
    (fun _ hf _ hx ↦ F.norm_apply_le_lpNorm_two_map K.antilipschitzWith_cellMap hC href hf hx)
    ha hg hrep hx
  calc
    ‖g x‖ ≤ (C * ((L : ℝ) ^ m) ^ (1 / 2 : ℝ)) ^ 2 := hweight
    _ = C ^ 2 * (L : ℝ) ^ m := by
      rw [mul_pow, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
    _ ≤ C ^ 2 * (b / K.cellDiam) ^ m := by gcongr
    _ = _ := by rw [div_pow, mul_div_assoc]

/-- On the image of a fixed reference `m`-simplex under the cell map of a
positive-dimensional shape-regular cell, the intrinsic Lᵠ norm of a polynomial
weight of degree at most `k` representing evaluation is bounded by `C h^(m (1/q - 1))`,
where `h` is the cell diameter. The constant may also depend on the reference
simplex, the exponent, the degree and the shape bound. -/
theorem exists_lpNorm_polynomial_moment_weight_map_cellMap_le {d m : ℕ} [NeZero d]
    (F : Simplex ℝ (EuclideanSpace ℝ (Fin d)) m) (k : ℕ) (σ : ℝ) (q : ℝ≥0∞) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (K : Simplex ℝ (EuclideanSpace ℝ (Fin d)) d),
      K.cellDiam ≤ σ * K.cellInball →
      let S := (F.map K.cellMap K.cellMap_injective).closedInterior
      ∀ a ∈ S, ∀ g ∈ polynomialsDegLE (Fin d) k,
        (∀ f ∈ polynomialsDegLE (Fin d) k, (∫ x in S, g x * f x ∂μHE[m]) = f a) →
        (eLpNorm g q (μHE[m].restrict S)).toReal ≤
          C * K.cellDiam ^ ((m : ℝ) * (q⁻¹.toReal - 1)) := by
  obtain ⟨C, hC, hbound⟩ := F.exists_norm_polynomial_moment_weight_map_cellMap_le k σ
  let B := (d : ℝ) ^ m * (μHE[m] : Measure (EuclideanSpace ℝ (Fin d))).real F.closedInterior
  have hB : 0 ≤ B := by positivity
  let t := q⁻¹.toReal
  refine ⟨B ^ t * C, by positivity, fun K hK a ha g hg hrep ↦ ?_⟩
  let G := F.map K.cellMap K.cellMap_injective
  let μ : Measure (EuclideanSpace ℝ (Fin d)) := μHE[m].restrict G.closedInterior
  have : IsFiniteMeasure μ :=
    isFiniteMeasure_restrict.mpr G.euclideanHausdorffMeasure_closedInterior_lt_top.ne
  have hm : μ.real univ ≤ B * K.cellDiam ^ m := by
    simpa only [μ, G, measureReal_restrict_apply_univ, B, mul_pow, mul_right_comm] using
      K.measureReal_euclideanHausdorffMeasure_closedInterior_map_cellMap_le F
  have hgq := G.memLp_euclideanHausdorffMeasure_of_mem_polynomialsDegLE hg q
  have hae : ∀ᵐ x ∂μ, ‖g x‖ ≤ C / K.cellDiam ^ m :=
    (ae_restrict_mem G.isClosed_closedInterior.measurableSet).mono (hbound K hK a ha g hg hrep)
  have hnorm := hgq.norm_toLp_le_of_ae_bound
    (div_nonneg hC (pow_nonneg K.cellDiam_nonneg _)) hae
  rw [Lp.norm_toLp] at hnorm
  calc
    (eLpNorm g q μ).toReal ≤ (μ.real univ) ^ t * (C / K.cellDiam ^ m) := by
      simpa only [μ, t, measureUnivNNReal, Measure.real, ENNReal.coe_toNNReal_eq_toReal,
        ENNReal.toReal_inv] using hnorm
    _ ≤ (B * K.cellDiam ^ m) ^ t * (C / K.cellDiam ^ m) := by
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow ENNReal.toReal_nonneg hm
        ENNReal.toReal_nonneg) (div_nonneg hC (pow_nonneg K.cellDiam_nonneg _))
    _ = B ^ t * C * K.cellDiam ^ ((m : ℝ) * (t - 1)) := by
      rw [Real.mul_rpow hB (pow_nonneg K.cellDiam_nonneg _),
        ← Real.rpow_natCast_mul K.cellDiam_nonneg]
      simp only [mul_sub, mul_one, Real.rpow_sub K.cellDiam_pos, Real.rpow_natCast]
      ring

/-- For `1 ≤ p ≤ ∞`, a degree-bounded polynomial moment on the image of a
fixed `m`-dimensional reference simplex under the cell map is bounded by
`C h^(-m/p)` times the intrinsic Lᵖ norm. Here `h` is the diameter of the
positive-dimensional shape-regular cell. The constant depends on the reference
simplex, degree, exponent and shape bound. -/
theorem exists_norm_integral_moment_map_cellMap_le {d m : ℕ} [NeZero d]
    (F : Simplex ℝ (EuclideanSpace ℝ (Fin d)) m) (k : ℕ) (σ : ℝ)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (K : Simplex ℝ (EuclideanSpace ℝ (Fin d)) d),
      K.cellDiam ≤ σ * K.cellInball →
      let S := (F.map K.cellMap K.cellMap_injective).closedInterior
      ∀ a ∈ S, ∀ g ∈ polynomialsDegLE (Fin d) k,
        (∀ f ∈ polynomialsDegLE (Fin d) k, (∫ x in S, g x * f x ∂μHE[m]) = f a) →
        ∀ u, MemLp u p (μHE[m].restrict S) →
          ‖∫ x in S, g x * u x ∂μHE[m]‖ ≤
            C * K.cellDiam ^ (-(m : ℝ) * p⁻¹.toReal) *
              (eLpNorm u p (μHE[m].restrict S)).toReal := by
  let q := p.conjExponent
  have hexp : q⁻¹.toReal - 1 = -p⁻¹.toReal := by
    simp only [q, ENNReal.toReal_inv, ENNReal.inv_toReal_conjExponent (Fact.out : 1 ≤ p)]
    ring
  obtain ⟨C, hC, hmoment⟩ := F.exists_lpNorm_polynomial_moment_weight_map_cellMap_le k σ q
  refine ⟨C, hC, fun K hK a ha g hg hrep u hu ↦ ?_⟩
  have hgq := (F.map K.cellMap K.cellMap_injective)
    |>.memLp_euclideanHausdorffMeasure_of_mem_polynomialsDegLE hg q
  have hholder := ENNReal.toReal_mono
    (ENNReal.mul_ne_top hgq.eLpNorm_ne_top hu.eLpNorm_ne_top)
    (enorm_integral_mul_le (p := q) (q := p) (u := g) (v := u))
  have hbound := hmoment K hK a ha g hg hrep
  rw [hexp, mul_neg, ← neg_mul] at hbound
  rw [toReal_eNorm, ENNReal.toReal_mul] at hholder
  exact hholder.trans (mul_le_mul_of_nonneg_right hbound ENNReal.toReal_nonneg)

/-- On a positive-dimensional shape-regular cell of diameter `h`, each degree-bounded
polynomial moment representing evaluation at a point of the closed cell is bounded
by `C h^(-d/p)` times the Lᵖ norm on the open cell. For `1 ≤ p ≤ ∞` the constant
depends only on dimension, degree, exponent and shape bound. -/
theorem exists_norm_integral_cell_moment_le (d : ℕ) [NeZero d] (k : ℕ) (σ : ℝ)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (K : Simplex ℝ (EuclideanSpace ℝ (Fin d)) d),
      K.cellDiam ≤ σ * K.cellInball →
      ∀ a ∈ K.closedInterior, ∀ g ∈ polynomialsDegLE (Fin d) k,
        (∀ f ∈ polynomialsDegLE (Fin d) k, (∫ x in (K.cellOpen : Set _), g x * f x) = f a) →
        ∀ (u : Lp ℝ p (volume.restrict (K.cellOpen : Set _))),
          ‖∫ x in (K.cellOpen : Set _), g x * u x‖ ≤
            C * K.cellDiam ^ (-(d : ℝ) * p⁻¹.toReal) * ‖u‖ := by
  obtain ⟨C, hC, href⟩ := (refSimplex d).exists_norm_integral_moment_map_cellMap_le k σ p
  refine ⟨C, hC, fun K hK a ha g hg hrep u ↦ ?_⟩
  have h := href K hK
  simp only [K.refSimplex_map_cellMap, EuclideanSpace.euclideanHausdorffMeasure_eq_volume,
    K.convex_closedInterior.restrict_eq_restrict_interior volume, ← K.coe_cellOpen] at h
  simpa only [Lp.norm_def] using h a ha g hg hrep u (Lp.memLp u)

end Affine.Simplex
