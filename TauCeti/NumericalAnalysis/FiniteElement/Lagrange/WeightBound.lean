/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.FiniteElement.AffineScaling
public import TauCeti.NumericalAnalysis.FiniteElement.Lagrange.ScottZhang.Basic
public import TauCeti.NumericalAnalysis.FiniteElement.TraceEstimate
import TauCeti.Analysis.Sobolev.W1p.ContDiff
import TauCeti.NumericalAnalysis.FiniteElement.FacetTrace
import TauCeti.Data.ENNReal.Holder
import TauCeti.MeasureTheory.Function.L2Space.Integral
import TauCeti.MeasureTheory.Function.LpSeminorm.Support
import TauCeti.MeasureTheory.Measure.Hausdorff

/-!
# Scaled bounds for polynomial moments on shape-regular cells

The Scott–Zhang degrees of freedom replace the value at a node `a` by a moment `∫_F g u` over a
cell or facet `F` containing `a`, where the weight `g` is a polynomial of degree at most `k` that
reproduces evaluation at `a` on such polynomials. Their stability, and with it the stability and
approximation estimates of the Scott–Zhang operator, rests on the size of these moments on
shape-regular cells. This file proves it for every reproducing weight, without fixing a choice of
weight:

* `Affine.Simplex.exists_abs_le_div_pow_of_forall_setIntegral_mul_eq`: if `F = F_K(S)` is the image
  of a fixed `m`-simplex `S` under the cell map of a cell with `h_K ≤ σ ρ_K`, a reproducing weight
  satisfies `|g| ≤ C h_K⁻ᵐ` on `F`;
* `Affine.Simplex.exists_lpNorm_polynomial_moment_weight_cellMap_image_le`: the Lᵖ norm
  of a reproducing weight for a scalar multiple of intrinsic Hausdorff measure is bounded by
  `C h_K^(m (1/p - 1))`;
* `Affine.Simplex.exists_abs_setIntegral_mul_le`: consequently
  `|∫_F g w| ≤ C h_K^(-m/p) ‖w‖_{Lᵖ(F)}`;
* `TauCeti.exists_abs_setIntegral_mul_facetTrace_le` and
  `TauCeti.exists_abs_setIntegral_cellOpen_mul_le`: the facet moments of traces and the cell
  moments are bounded by `C h_K^(-d/p) (‖u‖_{Lᵖ(K)} + h_K ‖∇u‖_{Lᵖ(K)})` in dimension `d`;
* `TauCeti.SimplicialMesh.exists_abs_le_of_isScottZhangNodeFunctional`: for each Scott–Zhang
  nodal functional, some cell containing the node satisfies this bound whenever that cell
  meets the shape condition; in dimension one every cell containing the node does.

The weight bound uses `g` itself as a test polynomial. Writing `ĝ = g ∘ F_K` and `M = max |ĝ|` on
`S`, the reference estimate gives `M² ≤ C ∫_S ĝ²`, the cell map changes `∫ ĝ²` (the squared `L²`
norm) by at most `‖J_K⁻¹‖ᵐ` because it is `‖J_K⁻¹‖`-antilipschitz, and reproduction gives
`∫_F g² d(c μH[m]) = g(a)`. Since reproduction of the constant polynomial `1` forces
`c > 0`, this gives `∫_F g² dμH[m] = g(a) / c ≤ M / c`. Hence `M ≤ C ‖J_K⁻¹‖ᵐ / c`,
and `‖J_K⁻¹‖ ≲ h_K⁻¹` under shape regularity.

## References

* L. R. Scott and S. Zhang, *Finite element interpolation of nonsmooth functions satisfying
  boundary conditions*, Math. Comp. 54 (1990), 483–493.
* S. C. Brenner and L. R. Scott, *The Mathematical Theory of Finite Element Methods*, 3rd ed.,
  Springer, 2008, Section 4.8.
-/

public section

noncomputable section

open Affine MeasureTheory Set Metric TauCeti
open scoped ENNReal NNReal

namespace Affine.Simplex

variable {m : ℕ}

/-- Composition with the cell map enlarges the squared `L²` norm for `m`-dimensional Hausdorff
measure by at most `‖J_K⁻¹‖ᵐ`: `∫_s (g ∘ F_K)² ≤ ‖J_K⁻¹‖ᵐ ∫_{F_K(s)} g²`. -/
private theorem setIntegral_sq_comp_cellMap_le {d : ℕ} (K : Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (s : Set (EuclideanSpace ℝ (Fin d))) {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hT : MemLp g 2 (μH[(m : ℝ)].restrict (K.cellMap '' s))) :
    ∫ z in s, (g ∘ K.cellMap) z ^ 2 ∂μH[(m : ℝ)] ≤
      ‖(K.cellJacobian.symm : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))‖ ^ m *
        ∫ z in K.cellMap '' s, g z ^ 2 ∂μH[(m : ℝ)] := by
  have hFc : Continuous K.cellMap := K.cellMap.continuous_of_finiteDimensional
  have hmap := (K.antilipschitzWith_cellMap.domRestrict s).map_restrict_hausdorffMeasure_le
    hFc.aemeasurable (d := m) m.cast_nonneg
  rw [show ∫ z in s, (g ∘ K.cellMap) z ^ 2 ∂μH[(m : ℝ)] =
      ∫ z, g z ^ 2 ∂((μH[(m : ℝ)].restrict s).map K.cellMap) from
    (integral_map hFc.aemeasurable ((hT.aestronglyMeasurable.mono_ac
      (Measure.absolutelyContinuous_of_le_smul hmap)).pow 2)).symm]
  refine (integral_mono_measure hmap (ae_of_all _ fun z ↦ sq_nonneg (g z))
    ((MemLp.integrable_sq hT).smul_measure (by simp))).trans_eq ?_
  rw [integral_smul_measure]
  simp

/-- **The weight bound on one cell.** If `q(x)² ≤ C₀ ∫_S q²` on the `m`-simplex `S` for polynomials
`q` of degree at most `k`, then every polynomial weight `g` of degree at most `k` reproducing
evaluation at a point of `F_K(S)` for `c μH[m]` on `F_K(S)` satisfies `|g| ≤ C₀ c⁻¹ ‖J_K⁻¹‖ᵐ` on
`F_K(S)`. -/
private theorem abs_le_mul_norm_cellJacobian_symm_pow {d k : ℕ}
    (S : Simplex ℝ (EuclideanSpace ℝ (Fin d)) m) {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (hS : ∀ q ∈ polynomialsDegLE (Fin d) k, ∀ x ∈ S.closedInterior,
      q x ^ 2 ≤ C₀ * ∫ y in S.closedInterior, q y ^ 2 ∂μH[(m : ℝ)])
    (K : Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) {c : ℝ≥0} {a : EuclideanSpace ℝ (Fin d)}
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (ha : a ∈ S.closedInterior)
    (hg : g ∈ polynomialsDegLE (Fin d) k)
    (hrep : ∀ f ∈ polynomialsDegLE (Fin d) k,
      ∫ x in K.cellMap '' S.closedInterior, g x * f x ∂(c • μH[(m : ℝ)]) = f (K.cellMap a))
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ S.closedInterior) :
    |g (K.cellMap x)| ≤
      C₀ * (c : ℝ)⁻¹ *
        ‖(K.cellJacobian.symm : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))‖ ^ m := by
  let s := S.closedInterior
  let T := K.cellMap '' s
  let J := (K.cellJacobian.symm : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
  have hT : MemLp g 2 (μH[(m : ℝ)].restrict T) := by
    have h := (S.map K.cellMap K.cellMap_injective).memLp_hausdorffMeasure_of_mem_polynomialsDegLE
      hg 2
    rwa [closedInterior_map] at h
  have htransfer := K.setIntegral_sq_comp_cellMap_le s hT
  have hbound (z : EuclideanSpace ℝ (Fin d)) (hz : z ∈ T) :
      g z ^ 2 ≤ (C₀ * (c : ℝ)⁻¹ * ‖J‖ ^ m) * ∫ y in T, g y ^ 2 ∂(c • μH[(m : ℝ)]) := by
    obtain ⟨y, hy, rfl⟩ := hz
    have hc : c ≠ 0 := by
      rintro rfl
      simpa using hrep _ (const_mem_polynomialsDegLE (ι := Fin d) k 1)
    calc
      g (K.cellMap y) ^ 2 ≤ C₀ * ∫ z in s, (g ∘ K.cellMap) z ^ 2 ∂μH[(m : ℝ)] :=
        hS _ (comp_affineMap_mem_polynomialsDegLE hg _) y hy
      _ ≤ C₀ * (‖J‖ ^ m * ∫ z in T, g z ^ 2 ∂μH[(m : ℝ)]) :=
        mul_le_mul_of_nonneg_left htransfer hC₀
      _ = _ := by
        rw [Measure.restrict_smul, integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul]
        field_simp [NNReal.coe_ne_zero.mpr hc]
  exact abs_apply_le_of_setIntegral_sq_eq (by positivity) hbound
    (mem_image_of_mem K.cellMap ha) (by simpa only [pow_two] using hrep g hg)
    (mem_image_of_mem K.cellMap hx)

variable {d : ℕ} [NeZero d]

/-- **Scaling of reproducing weights.** Fix an `m`-simplex `S` of `ℝᵈ`, a degree `k`, a scalar
`c` and `σ`. There is `C ≥ 0` such that for every `d`-simplex `K` of `ℝᵈ` with
`h_K ≤ σ ρ_K`, every point `a` of the image `F_K(S)` of `S` under the cell map, and every
polynomial weight `g` of degree at most `k` reproducing evaluation at `a` on polynomials of
degree at most `k` for `c` times `m`-dimensional Hausdorff measure on `F_K(S)`, we have
`|g x| ≤ C / h_Kᵐ` on `F_K(S)`. For `c = 0` no weight is reproducing. With `S` a face of the
reference simplex, `F_K(S)` is the corresponding face of `K`. -/
theorem exists_abs_le_div_pow_of_forall_setIntegral_mul_eq
    (S : Simplex ℝ (EuclideanSpace ℝ (Fin d)) m) (k : ℕ) (c : ℝ≥0) (σ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ K : Simplex ℝ (EuclideanSpace ℝ (Fin d)) d,
      K.cellDiam ≤ σ * K.cellInball →
      ∀ {a : EuclideanSpace ℝ (Fin d)} {g : EuclideanSpace ℝ (Fin d) → ℝ},
        a ∈ K.cellMap '' S.closedInterior → g ∈ polynomialsDegLE (Fin d) k →
        (∀ f ∈ polynomialsDegLE (Fin d) k,
          ∫ x in K.cellMap '' S.closedInterior, g x * f x ∂(c • μH[(m : ℝ)]) = f a) →
        ∀ x ∈ K.cellMap '' S.closedInterior, |g x| ≤ C / K.cellDiam ^ m := by
  obtain ⟨C₀, hC₀, hS⟩ := S.exists_sq_le_mul_setIntegral_sq k
  set b := 4 * diam (fullSimplex d) * |σ|
  refine ⟨C₀ * (c : ℝ)⁻¹ * b ^ m, by positivity, ?_⟩
  rintro K hK _ g ⟨a, ha, rfl⟩ hg hrep _ ⟨x, hx, rfl⟩
  set J := (K.cellJacobian.symm : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
  have hh := K.cellDiam_pos
  have hJ : ‖J‖ ≤ b / K.cellDiam :=
    (K.norm_cellJacobian_symm_le_of_cellDiam_le hK).trans (by
      gcongr
      exact mul_le_mul_of_nonneg_left (le_abs_self σ)
        (by positivity [diam_nonneg (s := fullSimplex d)]))
  calc |g (K.cellMap x)| ≤ C₀ * (c : ℝ)⁻¹ * ‖J‖ ^ m :=
        S.abs_le_mul_norm_cellJacobian_symm_pow hC₀ hS K ha hg hrep hx
    _ ≤ C₀ * (c : ℝ)⁻¹ * (b / K.cellDiam) ^ m := by gcongr
    _ = C₀ * (c : ℝ)⁻¹ * b ^ m / K.cellDiam ^ m := by rw [div_pow, mul_div_assoc]

/-- On the image of a fixed reference `m`-simplex under the cell map of a
positive-dimensional shape-regular cell, the L^q norm of a polynomial weight `g` of degree
at most `k` is bounded by `C h^(m (q⁻¹.toReal - 1))` when the weight reproduces evaluation
at a point of the image for the measure `c • μH[m]`. Here `h` is the cell diameter, and
`q⁻¹.toReal` is zero at `q = 0` and `q = ∞`. -/
theorem exists_lpNorm_polynomial_moment_weight_cellMap_image_le
    (S : Simplex ℝ (EuclideanSpace ℝ (Fin d)) m) (k : ℕ) (c : ℝ≥0) (σ : ℝ) (q : ℝ≥0∞) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ K : Simplex ℝ (EuclideanSpace ℝ (Fin d)) d,
      K.cellDiam ≤ σ * K.cellInball →
      let T := K.cellMap '' S.closedInterior
      ∀ a ∈ T, ∀ g ∈ polynomialsDegLE (Fin d) k,
        (∀ f ∈ polynomialsDegLE (Fin d) k, (∫ x in T, g x * f x ∂(c • μH[(m : ℝ)])) = f a) →
        lpNorm g q ((c • μH[(m : ℝ)]).restrict T) ≤
          C * K.cellDiam ^ ((m : ℝ) * (q⁻¹.toReal - 1)) := by
  obtain ⟨C, hC, hbound⟩ := S.exists_abs_le_div_pow_of_forall_setIntegral_mul_eq k c σ
  let A := (μH[(m : ℝ)] S.closedInterior).toReal
  let B : ℝ := c * d ^ m * A
  have hB : 0 ≤ B := by positivity
  let t := q⁻¹.toReal
  refine ⟨B ^ t * C, by positivity, fun K hK a ha g hg hrep ↦ ?_⟩
  let T := K.cellMap '' S.closedInterior
  let ν := (c • μH[(m : ℝ)]).restrict T
  have hmass : ν univ ≤ ENNReal.ofReal (B * K.cellDiam ^ m) := by
    have hA := (S.hausdorffMeasure_closedInterior_lt_top le_rfl).ne
    calc ν univ = c * μH[(m : ℝ)] T := by simp [ν]
      _ ≤ c * (ENNReal.ofReal ((d * K.cellDiam) ^ (m : ℝ)) * μH[(m : ℝ)] S.closedInterior) :=
        mul_le_mul_right (K.hausdorffMeasure_cellMap_image_le m.cast_nonneg S.closedInterior) _
      _ = _ := by
        rw [show B * K.cellDiam ^ m = (c : ℝ) * ((d * K.cellDiam) ^ m * A) by
          simp only [B, mul_pow]
          ring]
        simp only [A, Real.rpow_natCast, ENNReal.ofReal_mul c.coe_nonneg,
          ENNReal.ofReal_coe_nnreal,
          ENNReal.ofReal_mul (pow_nonneg (mul_nonneg d.cast_nonneg K.cellDiam_nonneg) m),
          ENNReal.ofReal_toReal hA]
  have hae : ∀ᵐ x ∂ν, ‖g x‖ ≤ C / K.cellDiam ^ m := by
    refine ae_restrict_of_forall_mem ?_ fun x hx ↦
      (Real.norm_eq_abs _).trans_le (hbound K hK ha hg hrep x hx)
    exact (S.isCompact_closedInterior.image K.cellMap.continuous_of_finiteDimensional).isClosed
      |>.measurableSet
  have hnorm := lpNorm_le_of_ae_bound_of_ae_compl_eq_zero (s := univ) (p := q)
    (hmass.trans_lt ENNReal.ofReal_lt_top).ne (ae_of_all ν fun x hx ↦ (hx (mem_univ x)).elim)
    (div_nonneg hC (pow_nonneg K.cellDiam_nonneg _)) hae
  rw [← ENNReal.toReal_rpow, ← ENNReal.toReal_inv] at hnorm
  calc
    lpNorm g q ν ≤ (ν univ).toReal ^ t * (C / K.cellDiam ^ m) := hnorm
    _ ≤ (B * K.cellDiam ^ m) ^ t * (C / K.cellDiam ^ m) := by
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow ENNReal.toReal_nonneg
          (ENNReal.toReal_le_of_le_ofReal (mul_nonneg hB (pow_nonneg K.cellDiam_nonneg _)) hmass)
          ENNReal.toReal_nonneg)
        (div_nonneg hC (pow_nonneg K.cellDiam_nonneg _))
    _ = B ^ t * C * K.cellDiam ^ ((m : ℝ) * (t - 1)) := by
      rw [Real.mul_rpow hB (pow_nonneg K.cellDiam_nonneg _),
        ← Real.rpow_natCast_mul K.cellDiam_nonneg]
      simp only [mul_sub, mul_one, Real.rpow_sub K.cellDiam_pos, Real.rpow_natCast]
      ring

/-- **Scaling of polynomial moments.** Fix an `m`-simplex `S` of `ℝᵈ`, a degree `k`, a scalar
`c`, an exponent `1 ≤ p ≤ ∞` and `σ`. There is `C ≥ 0` such that for every `d`-simplex `K` of
`ℝᵈ` with `h_K ≤ σ ρ_K` and every polynomial weight `g` of degree at most `k` reproducing evaluation
at a point of `F_K(S)` on polynomials of degree at most `k` for `ν = c μH[m]` on `F_K(S)`, the
moment of every `w ∈ Lᵖ(ν, F_K(S))` satisfies
`|∫_{F_K(S)} g w dν| ≤ C h_K^(-m/p) ‖w‖_{Lᵖ(ν, F_K(S))}`. -/
theorem exists_abs_setIntegral_mul_le (S : Simplex ℝ (EuclideanSpace ℝ (Fin d)) m) (k : ℕ)
    (c : ℝ≥0) (p : ℝ≥0∞) [Fact (1 ≤ p)] (σ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ K : Simplex ℝ (EuclideanSpace ℝ (Fin d)) d,
      K.cellDiam ≤ σ * K.cellInball →
      ∀ {a : EuclideanSpace ℝ (Fin d)} {g : EuclideanSpace ℝ (Fin d) → ℝ},
        a ∈ K.cellMap '' S.closedInterior → g ∈ polynomialsDegLE (Fin d) k →
        (∀ f ∈ polynomialsDegLE (Fin d) k,
          ∫ x in K.cellMap '' S.closedInterior, g x * f x ∂(c • μH[(m : ℝ)]) = f a) →
        ∀ {w : EuclideanSpace ℝ (Fin d) → ℝ},
          MemLp w p ((c • μH[(m : ℝ)]).restrict (K.cellMap '' S.closedInterior)) →
          |∫ x in K.cellMap '' S.closedInterior, g x * w x ∂(c • μH[(m : ℝ)])| ≤
            C * K.cellDiam ^ (-(m * (1 / p).toReal)) * (eLpNorm w p
              ((c • μH[(m : ℝ)]).restrict (K.cellMap '' S.closedInterior))).toReal := by
  obtain ⟨C, hC, hweight⟩ :=
    S.exists_lpNorm_polynomial_moment_weight_cellMap_image_le k c σ p.conjExponent
  refine ⟨C, hC, fun K hK a g ha hg hrep w hw ↦ ?_⟩
  let T := K.cellMap '' S.closedInterior
  let ν := (c • μH[(m : ℝ)]).restrict T
  have hgq : MemLp g p.conjExponent ν := by
    have h := (S.map K.cellMap K.cellMap_injective).memLp_hausdorffMeasure_of_mem_polynomialsDegLE
      hg p.conjExponent
    rw [closedInterior_map] at h
    simpa only [ν, Measure.restrict_smul] using h.smul_measure_nnreal (c := c)
  have hweight' := hweight K hK a ha g hg hrep
  rw [ENNReal.toReal_inv, ENNReal.inv_toReal_conjExponent (Fact.out : 1 ≤ p),
    show (m : ℝ) * (1 - p.toReal⁻¹ - 1) = -(m * (1 / p).toReal) by
      rw [one_div, ENNReal.toReal_inv]
      ring] at hweight'
  have hholder := enorm_integral_smul_le (p := p.conjExponent) (q := p) (μ := ν) (a := g) (f := w)
  have hreal := ENNReal.toReal_mono
    (ENNReal.mul_ne_top hgq.eLpNorm_ne_top hw.eLpNorm_ne_top) hholder
  simp only [toReal_eNorm, Real.norm_eq_abs, smul_eq_mul, ENNReal.toReal_mul,
    toReal_eLpNorm] at hreal
  exact hreal.trans (mul_le_mul_of_nonneg_right hweight' ENNReal.toReal_nonneg)

end Affine.Simplex

namespace TauCeti

variable {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Scaled bound for facet moments of traces.** Let `1 ≤ p < ∞`, `k` and `σ` be given. There is
`C ≥ 0` such that for every `(n + 1)`-simplex `K` of `ℝⁿ⁺¹` with `h_K ≤ σ ρ_K`, every facet `F` of
`K`, and every polynomial weight `g` of degree at most `k` reproducing evaluation at a point of `F`
on polynomials of degree at most `k` for the Euclidean-normalised `n`-dimensional Hausdorff measure
`μHE[n]` on `F` (surface measure), the moment of the trace of every `u ∈ W^{1,p}(int K)` satisfies
`|∫_F g u| ≤ C h_K^(-(n + 1)/p) (‖u‖_{Lᵖ} + h_K ‖∇u‖_{Lᵖ})`. -/
theorem exists_abs_setIntegral_mul_facetTrace_le (hp : p ≠ ⊤) (k : ℕ) (σ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ K : Simplex ℝ (EuclideanSpace ℝ (Fin (n + 1))) (n + 1),
      K.cellDiam ≤ σ * K.cellInball → ∀ (j : Fin (n + 2))
      {a : EuclideanSpace ℝ (Fin (n + 1))} {g : EuclideanSpace ℝ (Fin (n + 1)) → ℝ},
        a ∈ (K.faceOpposite j).closedInterior → g ∈ polynomialsDegLE (Fin (n + 1)) k →
        (∀ f ∈ polynomialsDegLE (Fin (n + 1)) k,
          ∫ x in (K.faceOpposite j).closedInterior, g x * f x ∂μHE[n] = f a) →
        ∀ u : W1p volume K.cellOpen p,
          |∫ x in (K.faceOpposite j).closedInterior,
              g x * K.facetTrace finrank_euclideanSpace_fin hp j u x ∂μHE[n]| ≤
            C * K.cellDiam ^ (-((n + 1) * (1 / p).toReal)) *
              (‖W1p.value u‖ + K.cellDiam * ‖W1p.gradient u‖) := by
  set c := Measure.addHaarScalarFactor (volume : Measure (EuclideanSpace ℝ (Fin n))) μH[(n : ℝ)]
  obtain ⟨Ct, hCt, htrace⟩ := exists_norm_facetTrace_le (n := n) hp σ
  choose Cm hCm hmoment using fun j : Fin (n + 2) ↦
    ((refSimplex (n + 1)).faceOpposite j).exists_abs_setIntegral_mul_le k c p σ
  refine ⟨(∑ j, Cm j) * Ct, mul_nonneg (Finset.sum_nonneg fun j _ ↦ hCm j) hCt,
    fun K hK j a g ha hg hrep u ↦ ?_⟩
  set t := (1 / p).toReal
  set h := K.cellDiam
  have hh : 0 < h := K.cellDiam_pos
  set F := (K.faceOpposite j).closedInterior
  have hF : K.cellMap '' ((refSimplex (n + 1)).faceOpposite j).closedInterior = F :=
    K.cellMap_image_closedInterior_faceOpposite j
  have hμ : (μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + 1)))) = c • μH[(n : ℝ)] :=
    Measure.euclideanHausdorffMeasure_def n
  set w := K.facetTrace finrank_euclideanSpace_fin hp j u
  have hw : MemLp w p ((c • μH[(n : ℝ)]).restrict
      (K.cellMap '' ((refSimplex (n + 1)).faceOpposite j).closedInterior)) := by
    simpa only [hF, ← hμ] using Lp.memLp w
  have hm := hmoment j K hK (a := a) (g := g) (hF ▸ ha) hg
    (by simpa only [Nat.add_sub_cancel, hF, ← hμ] using hrep) hw
  simp only [Nat.add_sub_cancel, hF, ← hμ] at hm
  rw [← Lp.norm_def (f := w)] at hm
  have hCj : Cm j ≤ ∑ j, Cm j := Finset.single_le_sum (fun j _ ↦ hCm j) (Finset.mem_univ j)
  calc _ ≤ Cm j * h ^ (-(n * t)) * ‖w‖ := hm
    _ ≤ Cm j * h ^ (-(n * t)) * (Ct * h ^ (-t) * (‖W1p.value u‖ + h * ‖W1p.gradient u‖)) := by
        gcongr
        · exact mul_nonneg (hCm j) (Real.rpow_nonneg hh.le _)
        · exact htrace K hK j u
    _ = Cm j * Ct * h ^ (-((n + 1) * t)) * (‖W1p.value u‖ + h * ‖W1p.gradient u‖) := by
        rw [show -((n + 1) * t) = -(n * t) + -t by ring, Real.rpow_add hh]
        ring
    _ ≤ _ := by gcongr

/-- **Scaled bound for cell moments.** Let `1 ≤ p ≤ ∞`, `k` and `σ` be given and `d ≥ 1`. There is
`C ≥ 0` such that for every `d`-simplex `K` of `ℝᵈ` with `h_K ≤ σ ρ_K` and every polynomial
weight `g` of degree at most `k` reproducing evaluation at a point of `K` on polynomials of degree
at most `k` for Lebesgue measure on `K`, the moment of every `v ∈ Lᵖ(int K)` satisfies
`|∫_K g v| ≤ C h_K^(-d/p) ‖v‖_{Lᵖ}`. -/
theorem exists_abs_setIntegral_cellOpen_mul_le {d : ℕ} [NeZero d] (k : ℕ) (σ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ K : Simplex ℝ (EuclideanSpace ℝ (Fin d)) d,
      K.cellDiam ≤ σ * K.cellInball →
      ∀ {a : EuclideanSpace ℝ (Fin d)} {g : EuclideanSpace ℝ (Fin d) → ℝ},
        a ∈ K.closedInterior → g ∈ polynomialsDegLE (Fin d) k →
        (∀ f ∈ polynomialsDegLE (Fin d) k,
          ∫ x in (K.cellOpen : Set (EuclideanSpace ℝ (Fin d))), g x * f x = f a) →
        ∀ v : Lp ℝ p (volume.restrict (K.cellOpen : Set (EuclideanSpace ℝ (Fin d)))),
          |∫ x in (K.cellOpen : Set (EuclideanSpace ℝ (Fin d))), g x * v x| ≤
            C * K.cellDiam ^ (-(d * (1 / p).toReal)) * ‖v‖ := by
  set c := Measure.addHaarScalarFactor (volume : Measure (EuclideanSpace ℝ (Fin d))) μH[(d : ℝ)]
  obtain ⟨C, hC, hmoment⟩ := (refSimplex d).exists_abs_setIntegral_mul_le k c p σ
  refine ⟨C, hC, fun K hK a g ha hg hrep v ↦ ?_⟩
  -- Lebesgue measure on the open cell is `c μH[d]` on the closed cell `F_K(K̂)`.
  have hμ : volume.restrict (K.cellOpen : Set (EuclideanSpace ℝ (Fin d))) =
      (c • μH[(d : ℝ)]).restrict (K.cellMap '' (refSimplex d).closedInterior) := by
    rw [closedInterior_refSimplex, K.cellMap_image_fullSimplex,
      ← Measure.euclideanHausdorffMeasure_def,
      K.restrict_euclideanHausdorffMeasure_closedInterior_eq_restrict_volume_cellOpen
        finrank_euclideanSpace_fin]
  have hK' : K.closedInterior = K.cellMap '' (refSimplex d).closedInterior := by
    rw [closedInterior_refSimplex, K.cellMap_image_fullSimplex]
  have hm := hmoment K hK (a := a) (g := g) (hK' ▸ ha) hg (fun f hf ↦ by rw [← hμ]; exact hrep f hf)
    (w := v) (hμ ▸ Lp.memLp v)
  rwa [← hμ, ← Lp.norm_def] at hm

/-- A polynomial is, on every open simplex, the value of a first-order Sobolev function. -/
private theorem exists_value_ae_eq_of_mem_polynomialsDegLE {d k : ℕ}
    (K : Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : f ∈ polynomialsDegLE (Fin d) k) :
    ∃ w : W1p volume K.cellOpen p,
      W1p.value w =ᵐ[volume.restrict (K.cellOpen : Set (EuclideanSpace ℝ (Fin d)))] f :=
  (W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact isOpen_univ
    (contDiff_of_mem_polynomialsDegLE hf).contDiffOn K.isCompact_closedInterior
    K.cellOpen_subset_closedInterior (subset_univ _)).imp fun _ h ↦ h.1

namespace SimplicialMesh

/-- **Scott–Zhang functionals as reproducing moments.** A Scott–Zhang nodal functional at a node `a`
integrates a polynomial weight `g` of degree at most `k`, reproducing evaluation at `a` on such
polynomials, either against the trace on a facet containing `a`, or, if no facet contains `a`,
against the function on a cell containing `a`. -/
theorem IsScottZhangNodeFunctional.exists_moment {k : ℕ} {M : SimplicialMesh (n + 1)} {hp : p ≠ ⊤}
    {a : M.globalNodes k} {L : StrongDual ℝ (W1p volume M.domainOpens p)}
    (hL : M.IsScottZhangNodeFunctional hp a L) :
    (∃ i j, a.val ∈ ((M.cell i).faceOpposite j).closedInterior ∧
      ∃ g ∈ polynomialsDegLE (Fin (n + 1)) k,
        (∀ f ∈ polynomialsDegLE (Fin (n + 1)) k,
          ∫ x in ((M.cell i).faceOpposite j).closedInterior, g x * f x ∂μHE[n] = f a) ∧
        ∀ u, L u = ∫ x in ((M.cell i).faceOpposite j).closedInterior, g x *
          (M.cell i).facetTrace finrank_euclideanSpace_fin hp j
            (W1p.restrictL (M.cellOpen_le_domainOpens i) u) x ∂μHE[n]) ∨
    ∃ i, a.val ∈ (M.cell i).closedInterior ∧
      (∀ i' j, a.val ∉ ((M.cell i').faceOpposite j).closedInterior) ∧
      ∃ g ∈ polynomialsDegLE (Fin (n + 1)) k,
        (∀ f ∈ polynomialsDegLE (Fin (n + 1)) k,
          ∫ x in ((M.cell i).cellOpen : Set (EuclideanSpace ℝ (Fin (n + 1)))),
            g x * f x = f a) ∧
        ∀ u, L u = ∫ x in ((M.cell i).cellOpen : Set (EuclideanSpace ℝ (Fin (n + 1)))),
          g x * W1p.value (W1p.restrictL (M.cellOpen_le_domainOpens i) u) x := by
  cases hL with
  | facet i j ha _ g T hT hrep =>
    have hrep' := (a.val.integral_moment_eq_eval_iff
      (R := fun (w : W1p volume (M.cell i).cellOpen p) (f : polynomialsDegLE (Fin (n + 1)) k) ↦
        W1p.value w =ᵐ[volume.restrict ((M.cell i).cellOpen : Set _)] f)
      g.val hT
      (fun _ f hf ↦ (M.cell i).facetTrace_ae_eq_of_continuousOn finrank_euclideanSpace_fin hp j
        (contDiff_of_mem_polynomialsDegLE (n := 0) f.property).continuous.continuousOn hf)
      (fun f ↦ exists_value_ae_eq_of_mem_polynomialsDegLE (M.cell i) f.property)).mpr hrep
    exact .inl ⟨i, j, ha, g, g.property, fun f hf ↦ hrep' ⟨f, hf⟩, fun u ↦ hT _⟩
  | cell i ha hface g T hT hrep =>
    have hrep' := (a.val.integral_moment_eq_eval_iff
      (μ := volume.restrict ((M.cell i).cellOpen : Set _)) (v := fun v x ↦ v x)
      (R := fun (v : Lp ℝ p (volume.restrict ((M.cell i).cellOpen : Set _)))
          (f : polynomialsDegLE (Fin (n + 1)) k) ↦
        v =ᵐ[volume.restrict ((M.cell i).cellOpen : Set _)] f)
      g.val hT (fun _ _ h ↦ h) (fun f ↦ by
        obtain ⟨w, hw⟩ := exists_value_ae_eq_of_mem_polynomialsDegLE (p := p) (M.cell i) f.property
        exact ⟨W1p.value w, hw⟩)).mpr hrep
    exact .inr ⟨i, ha, hface, g, g.property, fun f hf ↦ hrep' ⟨f, hf⟩, fun u ↦ hT _⟩

/-- **Stability of the Scott–Zhang degrees of freedom.** Let `1 ≤ p < ∞`, `k` and `σ` be given.
There is `C ≥ 0` such that on every mesh of `ℝⁿ⁺¹`, each Scott–Zhang nodal functional `L`
at a node `a` admits a cell `K` containing `a` such that, whenever `K` satisfies the shape
bound, `|L u| ≤ C h_K^(-(n + 1)/p) (‖u‖_{Lᵖ(K)} + h_K ‖∇u‖_{Lᵖ(K)})` for every
`u ∈ W^{1,p}`. In dimension one every cell `K` containing `a` has this property: a facet is a
point, and the traces of `u` at `a` from the two cells containing it agree. -/
theorem exists_abs_le_of_isScottZhangNodeFunctional (hp : p ≠ ⊤) (k : ℕ) (σ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M : SimplicialMesh (n + 1),
      ∀ {a : M.globalNodes k} {L : StrongDual ℝ (W1p volume M.domainOpens p)},
        M.IsScottZhangNodeFunctional hp a L → ∃ i₀, a.val ∈ (M.cell i₀).closedInterior ∧
          ∀ i, a.val ∈ (M.cell i).closedInterior → i = i₀ ∨ n = 0 →
          (M.cell i).cellDiam ≤ σ * (M.cell i).cellInball → ∀ u : W1p volume M.domainOpens p,
            let v := W1p.restrictL (M.cellOpen_le_domainOpens i) u
            let h := (M.cell i).cellDiam
            |L u| ≤ C * h ^ (-((n + 1) * (1 / p).toReal)) *
              (‖W1p.value v‖ + h * ‖W1p.gradient v‖) := by
  obtain ⟨Cf, hCf, hfacet⟩ := exists_abs_setIntegral_mul_facetTrace_le (n := n) hp k σ
  obtain ⟨Cc, hCc, hcell⟩ := exists_abs_setIntegral_cellOpen_mul_le (d := n + 1) (p := p) k σ
  refine ⟨Cf + Cc, by positivity, fun M a L hL ↦ ?_⟩
  obtain ⟨i₀, j, ha, g, hg, hrep, hLu⟩ | ⟨i₀, ha, hface, g, hg, hrep, hLu⟩ := hL.exists_moment
  · refine ⟨i₀, (M.cell i₀).closedInterior_faceOpposite_subset_closedInterior j ha,
      fun i hai hi hshape u ↦ ?_⟩
    -- The facet is also a facet of `i`, and the moment may be taken from `i`.
    obtain ⟨b, hb, hu⟩ : ∃ b, ((M.cell i).faceOpposite b).closedInterior =
        ((M.cell i₀).faceOpposite j).closedInterior ∧
        L u = ∫ x in ((M.cell i).faceOpposite b).closedInterior, g x *
          (M.cell i).facetTrace finrank_euclideanSpace_fin hp b
            (W1p.restrictL (M.cellOpen_le_domainOpens i) u) x ∂μHE[n] := by
      by_cases hii : i = i₀
      · subst hii
        exact ⟨j, rfl, hLu u⟩
      obtain ⟨b, hb⟩ := M.exists_neighborFacet_eq_some_of_mem (hi.resolve_left hii) hii ha hai
      exact ⟨b, M.closedInterior_faceOpposite_eq_of_neighborFacet_eq_some hb,
        (hLu u).trans (M.setIntegral_mul_facetTrace_eq_of_neighborFacet hp hb u g)⟩
    rw [hu]
    refine (hfacet _ hshape b (hb ▸ ha) hg (hb ▸ hrep) _).trans ?_
    have hh := (M.cell i).cellDiam_nonneg
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith)
      (Real.rpow_nonneg hh _)) (by positivity)
  · refine ⟨i₀, ha, fun i hai _ hshape u ↦ ?_⟩
    -- A point on no facet lies in one cell only.
    obtain rfl : i = i₀ := by
      by_contra hii
      obtain ⟨b, hb⟩ := M.exists_closedInterior_inter_subset_faceOpposite hii
      exact hface i b (hb ⟨hai, ha⟩)
    set v := W1p.restrictL (M.cellOpen_le_domainOpens i) u
    have h := hcell _ hshape ha hg hrep (W1p.value v)
    push_cast at h
    rw [hLu]
    refine h.trans ?_
    have hh := (M.cell i).cellDiam_nonneg
    have : 0 ≤ (M.cell i).cellDiam ^ (-((n + 1) * (1 / p).toReal)) := Real.rpow_nonneg hh _
    calc Cc * (M.cell i).cellDiam ^ (-((n + 1) * (1 / p).toReal)) * ‖W1p.value v‖
        ≤ (Cf + Cc) * (M.cell i).cellDiam ^ (-((n + 1) * (1 / p).toReal)) *
          (‖W1p.value v‖ + (M.cell i).cellDiam * ‖W1p.gradient v‖) := by
          gcongr
          · linarith
          · exact le_add_of_nonneg_right (by positivity)

end SimplicialMesh

end TauCeti
