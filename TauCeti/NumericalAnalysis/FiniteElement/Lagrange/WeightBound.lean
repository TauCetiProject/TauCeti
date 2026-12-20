/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.FiniteElement.AffineScaling
public import TauCeti.NumericalAnalysis.FiniteElement.Lagrange.Moments.Basic
public import TauCeti.NumericalAnalysis.FiniteElement.Lagrange.ScottZhang
public import TauCeti.NumericalAnalysis.FiniteElement.TraceEstimate
import TauCeti.Analysis.Convex.Combination
import TauCeti.Analysis.Convex.Measure
import TauCeti.Analysis.Sobolev.W1p.ContDiff
import TauCeti.Data.ENNReal.Inv
import TauCeti.Geometry.Euclidean.Volume.Measure
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Measure.Hausdorff

/-!
# Scaled bounds for polynomial moments on shape-regular cells

The Scott–Zhang degrees of freedom replace the value at a node `a` by a moment `∫_F g u` over a
cell or facet `F` containing `a`, where the weight `g` is a polynomial of degree at most `k` that
reproduces evaluation at `a` on such polynomials. Their stability, and with it the stability and
approximation estimates of the Scott–Zhang operator, rests on the size of these moments on
shape-regular cells. This file proves it for every reproducing weight, without fixing a choice of
weight:

* `Affine.Simplex.exists_sq_le_mul_setIntegral_sq`: on a closed `m`-simplex, `q(x)² ≤ C ∫ q²` for
  polynomials `q` of degree at most `k`, with `m`-dimensional Hausdorff measure;
* `Affine.Simplex.exists_abs_le_div_pow_of_forall_setIntegral_mul_eq`: if `F = F_K(S)` is the image
  of a fixed `m`-simplex `S` under the cell map of a cell with `h_K ≤ σ ρ_K`, a reproducing weight
  satisfies `|g| ≤ C h_K⁻ᵐ` on `F`;
* `Affine.Simplex.exists_lpNorm_polynomial_moment_weight_map_cellMap_le`: the intrinsic Lᵖ
  norm of a reproducing weight is bounded by `C h_K^(m (1/p - 1))`;
* `Affine.Simplex.exists_abs_setIntegral_mul_le`: consequently
  `|∫_F g w| ≤ C h_K^(-m/p) ‖w‖_{Lᵖ(F)}`;
* `TauCeti.exists_abs_setIntegral_mul_facetTrace_le` and
  `TauCeti.exists_abs_setIntegral_cellOpen_mul_le`: the facet moments of traces and the cell
  moments are bounded by `C h_K^(-d/p) (‖u‖_{Lᵖ(K)} + h_K ‖∇u‖_{Lᵖ(K)})` in dimension `d`;
* `TauCeti.SimplicialMesh.exists_abs_le_of_isScottZhangNodeFunctional`: hence every Scott–Zhang
  nodal functional obeys this bound if the cell supporting its moment satisfies the shape bound.

The weight bound uses `g` itself as a test polynomial. Writing `ĝ = g ∘ F_K` and `M = max |ĝ|` on
`S`, the reference estimate gives `M² ≤ C ∫_S ĝ²`, the cell map changes `∫ ĝ²` (the squared `L²`
norm) by at most `‖J_K⁻¹‖ᵐ` because it is `‖J_K⁻¹‖`-antilipschitz, and reproduction gives
`∫_F g² = g(a) / c ≤ M / c` for the measure `c μH[m]`. Hence `M ≤ C ‖J_K⁻¹‖ᵐ / c`, and
`‖J_K⁻¹‖ ≲ h_K⁻¹` under shape regularity.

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

namespace TauCeti

/-- Suppose the squared absolute value of a real function on a set is bounded by
`C` times its squared integral over that set. If the integral of its square is its
value at a point of the set, the absolute value is everywhere at most `C`. -/
theorem abs_apply_le_of_setIntegral_sq_eq {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {s : Set X} {g : X → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ x ∈ s, (g x) ^ 2 ≤ C * ∫ y in s, (g y) ^ 2 ∂μ)
    {a : X} (ha : a ∈ s) (hrep : (∫ x in s, (g x) ^ 2 ∂μ) = g a)
    {x : X} (hx : x ∈ s) : |g x| ≤ C := by
  have ha' := hbound a ha
  have hga := mul_le_mul_of_nonneg_left (le_abs_self (g a)) hC
  rw [hrep, ← sq_abs] at ha'
  have haC : |g a| ≤ C := by nlinarith [abs_nonneg (g a)]
  apply (sq_le_sq₀ (abs_nonneg _) hC).mp
  rw [sq_abs]
  calc
    (g x) ^ 2 ≤ C * g a := hrep ▸ hbound x hx
    _ ≤ C * |g a| := hga
    _ ≤ C ^ 2 := by rw [pow_two]; exact mul_le_mul_of_nonneg_left haC hC

end TauCeti

namespace Affine.Simplex

variable {ι : Type*} [Fintype ι] {m : ℕ}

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
    _ ≤ (C * (eLpNorm q 2 (μHE[m].restrict S.closedInterior)).toReal) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hbound q hq x hx) 2
    _ = _ := by
      rw [mul_pow, ← integral_norm_sq_eq_toReal_eLpNorm_sq hq₂.aestronglyMeasurable]
      simp only [Measure.euclideanHausdorffMeasure_def, Measure.restrict_smul,
        integral_smul_nnreal_measure, Real.norm_eq_abs, sq_abs, NNReal.smul_def, smul_eq_mul,
        mul_assoc, c]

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
positive-dimensional shape-regular cell, the real value `(eLpNorm g q _).toReal` for a polynomial
weight `g` of degree at most `k` is bounded by `C h^(m (q⁻¹.toReal - 1))` when the weight reproduces
evaluation of degree-at-most-`k` polynomials at a point of that mapped closed simplex.
Here `h` is the cell diameter and `q⁻¹.toReal` is zero at `q = 0` and `q = ∞`. The constant depends
on the reference simplex, the exponent, the degree and the shape bound. -/
theorem exists_lpNorm_polynomial_moment_weight_map_cellMap_le {d m : ℕ} [NeZero d]
    (F : Simplex ℝ (EuclideanSpace ℝ (Fin d)) m) (k : ℕ) (σ : ℝ) (q : ℝ≥0∞) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (K : Simplex ℝ (EuclideanSpace ℝ (Fin d)) d),
      K.cellDiam ≤ σ * K.cellInball →
      let S := (F.map K.cellMap K.cellMap_injective).closedInterior
      ∀ a ∈ S, ∀ g ∈ polynomialsDegLE (Fin d) k,
        (∀ f ∈ polynomialsDegLE (Fin d) k, (∫ x in S, g x * f x ∂μHE[m]) = f a) →
        (eLpNorm g q (μHE[m].restrict S)).toReal ≤
          C * K.cellDiam ^ ((m : ℝ) * (q⁻¹.toReal - 1)) := by
  obtain ⟨C, hC, hbound⟩ := F.exists_abs_le_div_pow_of_forall_setIntegral_mul_eq k
    (Measure.addHaarScalarFactor (volume : Measure (EuclideanSpace ℝ (Fin m))) μH[(m : ℝ)]) σ
  simp only [← Measure.euclideanHausdorffMeasure_def] at hbound
  let B := (d : ℝ) ^ m * (μHE[m] : Measure (EuclideanSpace ℝ (Fin d))).real F.closedInterior
  have hB : 0 ≤ B := by positivity
  let t := q⁻¹.toReal
  refine ⟨B ^ t * C, by positivity, fun K hK a ha g hg hrep ↦ ?_⟩
  let G := F.map K.cellMap K.cellMap_injective
  let μ : Measure (EuclideanSpace ℝ (Fin d)) := μHE[m].restrict G.closedInterior
  have : IsFiniteMeasure μ :=
    isFiniteMeasure_restrict.mpr (Measure.euclideanHausdorffMeasure_lt_top_iff.mpr
      (G.hausdorffMeasure_closedInterior_lt_top le_rfl)).ne
  have hm : μ.real univ ≤ B * K.cellDiam ^ m := by
    simpa only [μ, G, measureReal_restrict_apply_univ, B, mul_pow, mul_right_comm] using
      K.measureReal_euclideanHausdorffMeasure_closedInterior_map_cellMap_le F
  have hgq := G.memLp_euclideanHausdorffMeasure_of_mem_polynomialsDegLE hg q
  have hae : ∀ᵐ x ∂μ, ‖g x‖ ≤ C / K.cellDiam ^ m :=
    (ae_restrict_mem G.isClosed_closedInterior.measurableSet).mono (fun x hx ↦ by
      rw [Real.norm_eq_abs]
      rw [closedInterior_map] at ha hrep hx
      exact hbound K hK ha hg hrep x hx)
  have hnorm := hgq.norm_toLp_le_of_ae_bound
    (div_nonneg hC (pow_nonneg K.cellDiam_nonneg _)) hae
  have hμreal : (measureUnivNNReal μ : ℝ) = μ.real univ := by
    rw [Measure.real, ← coe_measureUnivNNReal μ, ENNReal.coe_toReal]
  rw [Lp.norm_toLp, hμreal, ← ENNReal.toReal_inv] at hnorm
  calc
    (eLpNorm g q μ).toReal ≤ (μ.real univ) ^ t * (C / K.cellDiam ^ m) := hnorm
    _ ≤ (B * K.cellDiam ^ m) ^ t * (C / K.cellDiam ^ m) := by
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow ENNReal.toReal_nonneg hm
        ENNReal.toReal_nonneg) (div_nonneg hC (pow_nonneg K.cellDiam_nonneg _))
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
  obtain ⟨C₁, hC₁, hW⟩ := S.exists_abs_le_div_pow_of_forall_setIntegral_mul_eq k c σ
  set t := (1 / p).toReal
  have ht : t ≤ 1 := by
    simpa [t] using ENNReal.toReal_inv_sub_toReal_inv_le_one (Fact.out : 1 ≤ p) ⊤
  set A := (μH[(m : ℝ)] S.closedInterior).toReal
  refine ⟨C₁ * (c * d ^ m * A) ^ (1 - t), by positivity, ?_⟩
  intro K hK a g ha hg hrep w hw
  set T := K.cellMap '' S.closedInterior
  set ν := (c • μH[(m : ℝ)]).restrict T
  set h := K.cellDiam
  have hh : 0 < h := K.cellDiam_pos
  have hT : MeasurableSet T :=
    (S.isCompact_closedInterior.image K.cellMap.continuous_of_finiteDimensional).isClosed
      |>.measurableSet
  have hνT : ν univ ≤ ENNReal.ofReal (c * (d * h) ^ m * A) := by
    have hA := (S.hausdorffMeasure_closedInterior_lt_top le_rfl).ne
    calc ν univ = c * μH[(m : ℝ)] T := by simp [ν]
      _ ≤ c * (ENNReal.ofReal ((d * h) ^ (m : ℝ)) * μH[(m : ℝ)] S.closedInterior) := by
        gcongr
        exact K.hausdorffMeasure_cellMap_image_le m.cast_nonneg _
      _ = ENNReal.ofReal (c * (d * h) ^ m * A) := by
        simp only [A, Real.rpow_natCast, mul_assoc, ENNReal.ofReal_mul c.coe_nonneg,
          ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (d * h) ^ m),
          ENNReal.ofReal_toReal hA]
  have : IsFiniteMeasure ν := ⟨hνT.trans_lt ENNReal.ofReal_lt_top⟩
  -- `(h ^ m) ^ (1 - t) / h ^ m = h ^ (-m t)`.
  have hconst : C₁ / h ^ m * (c * (d * h) ^ m * A) ^ (1 - t) =
      C₁ * (c * d ^ m * A) ^ (1 - t) * h ^ (-(m * t)) := by
    rw [show (c : ℝ) * (d * h) ^ m * A = c * d ^ m * A * h ^ (m : ℝ) by
        rw [Real.rpow_natCast]; ring,
      Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hh.le,
      show -((m : ℝ) * t) = m * (1 - t) - m by ring, Real.rpow_sub hh, Real.rpow_natCast]
    ring
  -- Bound `|g|` on `T`, then compare `L¹(ν)` with `Lᵖ(ν)` on the finite measure `ν`.
  have hgw : ∀ᵐ x ∂ν, ‖g x * w x‖ ≤ C₁ / h ^ m * ‖hw.toLp w x‖ := by
    filter_upwards [hw.coeFn_toLp,
      (ae_restrict_iff' hT).2 (ae_of_all _ fun x hx ↦ hW K hK ha hg hrep x hx)] with x hx hgx
    rw [hx, norm_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hgx (norm_nonneg _)
  have hint := Lp.norm_integral_le_of_ae_norm_le_mul (hw.toLp w) hgw
  rw [Real.norm_eq_abs, Lp.norm_toLp, ← ENNReal.toReal_rpow,
    show 1 / p.toReal = t by simp [t]] at hint
  refine hint.trans ?_
  rw [← hconst]
  gcongr
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) hνT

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
    rw [closedInterior_refSimplex, K.cellMap_image_fullSimplex, Simplex.coe_cellOpen,
      ← K.convex_closedInterior.restrict_eq_restrict_interior volume,
      ← EuclideanSpace.euclideanHausdorffMeasure_eq_volume, Measure.euclideanHausdorffMeasure_def]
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

/-- **Stability of the Scott–Zhang degrees of freedom.** Let `1 ≤ p < ∞`, `k` and `σ` be given.
There is `C ≥ 0` such that on every mesh of `ℝⁿ⁺¹`, each Scott–Zhang nodal functional `L`
at a node `a` is controlled by a cell `K ∋ a` carrying its
moment: `|L u| ≤ C h_K^(-(n + 1)/p) (‖u‖_{Lᵖ(K)} + h_K ‖∇u‖_{Lᵖ(K)})` for every `u ∈ W^{1,p}`,
provided that the supporting cell satisfies the shape bound. -/
theorem exists_abs_le_of_isScottZhangNodeFunctional (hp : p ≠ ⊤) (k : ℕ) (σ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M : SimplicialMesh (n + 1),
      ∀ {a : M.globalNodes k} {L : StrongDual ℝ (W1p volume M.domainOpens p)},
        M.IsScottZhangNodeFunctional hp a L → ∃ i, a.val ∈ (M.cell i).closedInterior ∧
          ∀ (_ : (M.cell i).cellDiam ≤ σ * (M.cell i).cellInball) (u : W1p volume M.domainOpens p),
            let v := W1p.restrictL (M.cellOpen_le_domainOpens i) u
            let h := (M.cell i).cellDiam
            |L u| ≤ C * h ^ (-((n + 1) * (1 / p).toReal)) *
              (‖W1p.value v‖ + h * ‖W1p.gradient v‖) := by
  obtain ⟨Cf, hCf, hfacet⟩ := exists_abs_setIntegral_mul_facetTrace_le (n := n) hp k σ
  obtain ⟨Cc, hCc, hcell⟩ := exists_abs_setIntegral_cellOpen_mul_le (d := n + 1) (p := p) k σ
  refine ⟨Cf + Cc, by positivity, fun M a L hL ↦ ?_⟩
  cases hL with
  | facet i j ha _ g T hT hrep =>
    refine ⟨i, (M.cell i).closedInterior_faceOpposite_subset_closedInterior j ha, fun hshape u ↦ ?_⟩
    set F := ((M.cell i).faceOpposite j).closedInterior
    -- The weight reproduces polynomial values at `a` on the facet.
    have hrep' (f) (hf : f ∈ polynomialsDegLE (Fin (n + 1)) k) :
        ∫ x in F, g.val x * f x ∂μHE[n] = f a := by
      obtain ⟨w, hw⟩ := exists_value_ae_eq_of_mem_polynomialsDegLE (p := p) (M.cell i) hf
      have htr := (M.cell i).facetTrace_ae_eq_of_continuousOn finrank_euclideanSpace_fin hp j
        (contDiff_of_mem_polynomialsDegLE (n := 0) hf).continuous.continuousOn hw
      exact (integral_congr_ae (htr.mono fun x hx ↦ by rw [hx])).trans
        ((hT w).symm.trans (hrep ⟨f, hf⟩ w hw))
    rw [ContinuousLinearMap.comp_apply, hT]
    refine (hfacet _ hshape j ha g.property hrep' _).trans ?_
    have hh := (M.cell i).cellDiam_nonneg
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith)
      (Real.rpow_nonneg hh _)) (by positivity)
  | cell i ha _ g T hT hrep =>
    refine ⟨i, ha, fun hshape u ↦ ?_⟩
    have hrep' (f) (hf : f ∈ polynomialsDegLE (Fin (n + 1)) k) :
        ∫ x in ((M.cell i).cellOpen : Set (EuclideanSpace ℝ (Fin (n + 1)))), g.val x * f x =
          f a := by
      obtain ⟨w, hw⟩ := exists_value_ae_eq_of_mem_polynomialsDegLE (p := p) (M.cell i) hf
      exact (integral_congr_ae (hw.mono fun x hx ↦ by rw [hx])).trans
        ((hT (W1p.value w)).symm.trans (hrep ⟨f, hf⟩ (W1p.value w) hw))
    set v := W1p.restrictL (M.cellOpen_le_domainOpens i) u
    simp only [ContinuousLinearMap.comp_apply]
    rw [hT]
    have h := hcell _ hshape ha g.property hrep' (W1p.value v)
    push_cast at h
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
