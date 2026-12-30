/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.LipschitzDomain.Trace.Simplex
public import TauCeti.NumericalAnalysis.FiniteElement.AffineScaling
import TauCeti.Analysis.Sobolev.Wkp.ChangeOfVariables.Affine
import TauCeti.Geometry.Euclidean.Volume.Measure

/-!
# Scaled Sobolev trace bounds on simplex facets

On a shape-regular simplex, the Sobolev trace on each facet is bounded by the sum of
the cell's value norm and its diameter times the gradient norm, multiplied by a
uniform constant and the diameter to the power `-1/p`. This is the facet estimate
used to control averaged interpolation coefficients and to compare neighbouring
cell polynomial approximants across their common facet.

## References

* L. R. Scott and S. Zhang, *Finite element interpolation of nonsmooth functions
  satisfying boundary conditions*, Math. Comp. 54 (1990), pp. 488–489, (3.5)–(3.6).
* S. C. Brenner and L. R. Scott, *The Mathematical Theory of Finite Element Methods*,
  3rd ed., Springer, 2008, §4.8.
-/

public section

noncomputable section

open Affine MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped Distributions ENNReal

variable {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

local notation "𝔼" => EuclideanSpace ℝ (Fin (n + 1))
local notation "K̂" => refSimplex (n + 1)

namespace Affine.Simplex

private theorem norm_facetTrace_le_of_continuous (K : Simplex ℝ 𝔼 (n + 1))
    (hp : p ≠ ⊤) (i : Fin (n + 2)) {f : 𝔼 → ℝ} (hf : Continuous f)
    {u : W1p volume K.cellOpen p} {v : W1p volume K̂.cellOpen p}
    (hu : W1p.value u =ᵐ[volume.restrict (K.cellOpen : Set 𝔼)] f)
    (hv : W1p.value v =ᵐ[volume.restrict (K̂.cellOpen : Set 𝔼)] f ∘ K.cellMap) :
    ‖K.facetTrace finrank_euclideanSpace_fin hp i u‖ ≤
      (‖K.cellJacobian.toContinuousLinearMap‖ ^ n) ^ (1 / p).toReal *
        ‖K̂.facetTrace finrank_euclideanSpace_fin hp i v‖ := by
  have ht := K.facetTrace_ae_eq_of_continuousOn finrank_euclideanSpace_fin hp i hf.continuousOn hu
  have ht₀ := K̂.facetTrace_ae_eq_of_continuousOn finrank_euclideanSpace_fin hp i
    (hf.comp K.cellMap.continuous_of_finiteDimensional).continuousOn hv
  simp only [Lp.norm_def]
  rw [eLpNorm_congr_ae ht, eLpNorm_congr_ae ht₀]
  have hLip := K.lipschitzWith_cellMap.lipschitzOnWith (s := (K̂.faceOpposite i).closedInterior)
  have h := hLip.eLpNorm_restrict_image_euclideanHausdorffMeasure_le n
    K.cellMap.continuous_of_finiteDimensional.aemeasurable hf.aestronglyMeasurable p
  rw [K.cellMap_image_closedInterior_faceOpposite] at h
  have hfinite := Lp.eLpNorm_ne_top (K̂.facetTrace finrank_euclideanSpace_fin hp i v)
  rw [eLpNorm_congr_ae ht₀] at hfinite
  have hfactor : ((‖K.cellJacobian.toContinuousLinearMap‖₊ : ℝ≥0∞) ^ (n : ℝ)) ^
      (1 / p).toReal ≠ ⊤ := by
    exact ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg
      (ENNReal.rpow_ne_top_of_nonneg n.cast_nonneg ENNReal.coe_ne_top)
  simpa only [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.coe_toReal, coe_nnNorm,
    Real.rpow_natCast] using ENNReal.toReal_mono (ENNReal.mul_ne_top hfactor hfinite) h

private theorem norm_facetTrace_le_of_cellMap (K : Simplex ℝ 𝔼 (n + 1)) (hp : p ≠ ⊤)
    (i : Fin (n + 2)) {C : ℝ} (hC : 0 ≤ C)
    (htrace : ∀ v : W1p volume K̂.cellOpen p,
      ‖K̂.facetTrace finrank_euclideanSpace_fin hp i v‖ ≤ C * ‖v‖)
    (u : W1p volume K.cellOpen p) :
    ‖K.facetTrace finrank_euclideanSpace_fin hp i u‖ ≤
      (‖K.cellJacobian.toContinuousLinearMap‖ ^ n * |K.cellJacobian.toContinuousLinearMap.det|⁻¹) ^
        (1 / p).toReal * C *
          (‖W1p.value u‖ + ‖K.cellJacobian.toContinuousLinearMap‖ * ‖W1p.gradient u‖) := by
  let J := K.cellJacobian.toContinuousLinearMap
  have hmaps : MapsTo (fun x : 𝔼 ↦ K.cellJacobian x + K.points 0) K̂.cellOpen K.cellOpen := by
    simpa only [K.coe_cellMap_eq_comp, Function.comp_def] using K.mapsTo_cellMap_cellOpen
  let h := Wkp.IsChangeOfVariables.continuousLinearEquiv_add (k := 1)
    K.cellJacobian (K.points 0) hmaps
  let P := Wkp.compL (mu := volume) (p := p) h
  -- Extend the estimate from test functions by density in the Sobolev norm.
  refine (W1p.denseRange_restrictL_ofTestFunctionₗ_top_of_isLipschitzDomain
    (E := EuclideanSpace ℝ (Fin n)) hp
    (by simpa only [coe_cellOpen] using
      K.isLipschitzDomain_interior_closedInterior finrank_euclideanSpace_fin)
    (by simpa only [coe_cellOpen] using K.isBounded_interior_closedInterior)).induction_on u ?_ ?_
  · apply isClosed_le <;> fun_prop
  · intro φ
    let w := W1p.restrictL (le_top : K.cellOpen ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ p φ)
    have hw := W1p.value_restrictL_ofTestFunctionₗ_ae (mu := volume) (p := p)
      (le_top : K.cellOpen ≤ ⊤) φ
    have hvalue := Wkp.value_compL_ae h w
    have hval := Wkp.norm_value_compL_le h w
    rw [Wkp.value_one w, Wkp.value_one (P w)] at hvalue hval
    have hPw : W1p.value (P w) =ᵐ[volume.restrict (K̂.cellOpen : Set 𝔼)] φ ∘ K.cellMap := by
      simpa only [K.cellMap_eq_cellJacobian_add, Function.comp_def] using
        hvalue.trans (h.ae_comp hw)
    have hgrad := Wkp.norm_gradient_firstOrder_compL_le h (norm_nonneg J) w
    rw [Wkp.firstOrder_zero w, Wkp.firstOrder_zero (P w)] at hgrad
    have hP : ‖P w‖ ≤ |J.det|⁻¹ ^ (1 / p).toReal *
        (‖W1p.value w‖ + ‖J‖ * ‖W1p.gradient w‖) := by
      refine (W1p.norm_le_norm_value_add_norm_gradient _).trans
        ((add_le_add hval hgrad).trans_eq (by ring))
    calc
      _ ≤ (‖J‖ ^ n) ^ (1 / p).toReal * (C * ‖P w‖) :=
        (K.norm_facetTrace_le_of_continuous hp i φ.continuous hw hPw).trans
          (mul_le_mul_of_nonneg_left (htrace _) (by positivity))
      _ ≤ (‖J‖ ^ n) ^ (1 / p).toReal * (C * (|J.det|⁻¹ ^ (1 / p).toReal *
          (‖W1p.value w‖ + ‖J‖ * ‖W1p.gradient w‖))) := by gcongr
      _ = _ := by rw [Real.mul_rpow (by positivity) (by positivity)]; ring

end Affine.Simplex

namespace TauCeti

/-- Let `1 ≤ p < ∞` and let a full-dimensional simplex of dimension `n + 1` have cell
diameter `h` and inscribed ball diameter `ρ` with `h ≤ σ * ρ`. The `Lᵖ` norm of the trace
on each facet, for normalized Hausdorff measure, is bounded by
`C h^(-1/p) (‖u‖_{Lᵖ} + h ‖∇u‖_{Lᵖ})`, with the two norms on the right taken on the open cell.
The constant depends only on `n`, `p` and `σ`. -/
theorem exists_norm_facetTrace_le (hp : p ≠ ⊤) (σ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ K : Simplex ℝ 𝔼 (n + 1), K.cellDiam ≤ σ * K.cellInball →
      ∀ (i : Fin (n + 2)) (u : W1p volume K.cellOpen p),
        ‖K.facetTrace finrank_euclideanSpace_fin hp i u‖ ≤
          C * K.cellDiam ^ (-(1 / p).toReal) *
            (‖W1p.value u‖ + K.cellDiam * ‖W1p.gradient u‖) := by
  let C₀ (i : Fin (n + 2)) := ‖K̂.facetTrace (μ := volume) finrank_euclideanSpace_fin hp i‖₊
  let C₁ : ℝ := ↑(Finset.univ.sup C₀ : NNReal)
  let D : ℝ := ((n + 1 : ℕ) : ℝ) ^ n * (4 * diam (fullSimplex (n + 1)) * |σ|) ^ (n + 1)
  let t := (1 / p).toReal
  have hC₁ : 0 ≤ C₁ := NNReal.coe_nonneg _
  have hD : 0 ≤ D := by dsimp [D]; positivity
  refine ⟨D ^ t * C₁ * (n + 1), by positivity, fun K hK i u ↦ ?_⟩
  have hre (v : W1p volume K̂.cellOpen p) :
      ‖K̂.facetTrace finrank_euclideanSpace_fin hp i v‖ ≤ C₁ * ‖v‖ :=
    (K̂.facetTrace finrank_euclideanSpace_fin hp i).le_opNorm v |>.trans
      (mul_le_mul_of_nonneg_right
        (NNReal.coe_le_coe.mpr (Finset.le_sup (f := C₀) (Finset.mem_univ i))) (norm_nonneg _))
  have hh := K.cellDiam_nonneg
  have hscale : (‖K.cellJacobian.toContinuousLinearMap‖ ^ n *
      |K.cellJacobian.toContinuousLinearMap.det|⁻¹) ^ t ≤ (D * K.cellDiam⁻¹) ^ t :=
    Real.rpow_le_rpow (by positivity) (K.pow_norm_cellJacobian_mul_inv_abs_det_le hK)
      ENNReal.toReal_nonneg
  have hcomponents : ‖W1p.value u‖ + ‖K.cellJacobian.toContinuousLinearMap‖ * ‖W1p.gradient u‖ ≤
      (n + 1) * (‖W1p.value u‖ + K.cellDiam * ‖W1p.gradient u‖) := by
    calc
      _ ≤ ‖W1p.value u‖ + ((n + 1 : ℕ) : ℝ) * K.cellDiam * ‖W1p.gradient u‖ :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_right K.norm_cellJacobian_le (norm_nonneg _))
      _ ≤ _ := by
        push_cast
        nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (norm_nonneg (W1p.value u))]
  refine (K.norm_facetTrace_le_of_cellMap hp i hC₁ hre u).trans ?_
  calc
    _ ≤ (D * K.cellDiam⁻¹) ^ t * C₁ *
        ((n + 1) * (‖W1p.value u‖ + K.cellDiam * ‖W1p.gradient u‖)) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hscale hC₁) hcomponents (by positivity) (by positivity)
    _ = _ := by
      rw [Real.mul_rpow hD (inv_nonneg.mpr hh), Real.inv_rpow hh, Real.rpow_neg hh]
      ring

/-- Squared L² trace estimate on a shape-regular simplex. Multiplying the squared
facet norm by the cell diameter gives a bound uniform in the cell and facet. -/
theorem exists_cellDiam_mul_norm_facetTrace_sq_le (σ : ℝ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ K : Simplex ℝ 𝔼 (n + 1),
      K.cellDiam ≤ σ * K.cellInball → ∀ (a : Fin (n + 2)) (v : W1p volume K.cellOpen 2),
        K.cellDiam * ‖K.facetTrace finrank_euclideanSpace_fin ENNReal.ofNat_ne_top a v‖ ^ 2 ≤
          (D * (‖W1p.value v‖ + K.cellDiam * ‖W1p.gradient v‖)) ^ 2 := by
  obtain ⟨D, hD, htrace⟩ := exists_norm_facetTrace_le (n := n) (p := 2)
    ENNReal.ofNat_ne_top σ
  refine ⟨D, hD, fun K hK a v ↦ ?_⟩
  have hh := K.cellDiam_pos
  have h := htrace K hK a v
  simp only [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat,
    Real.rpow_neg hh.le, ← Real.sqrt_eq_rpow] at h
  rw [← div_eq_mul_inv, div_mul_eq_mul_div] at h
  conv_lhs => rw [← Real.sq_sqrt hh.le, ← mul_pow]
  exact pow_le_pow_left₀ (by positivity) ((mul_comm _ _).trans_le
    ((le_div_iff₀ (Real.sqrt_pos.2 hh)).1 h)) 2

end TauCeti
