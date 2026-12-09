/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.FiniteElement.Lagrange.Conformity
import TauCeti.NumericalAnalysis.FiniteElement.InverseEstimate
import TauCeti.Analysis.Calculus.IteratedFDeriv.Lp
import TauCeti.MeasureTheory.Function.LpSeminorm.AddMeasure

/-!
# Global inverse estimate for Lagrange finite element functions

On a shape-regular, quasi-uniform family of simplicial meshes, the weak gradient of a Lagrange
finite element function satisfies the inverse estimate
`‖∇v‖_{Lᵖ} ≤ C h⁻¹ ‖v‖_{Lᵖ}`, where `h` is the largest cell diameter and the constant is
independent of the mesh. This holds also for `p = ∞`: the same cellwise bounds combine in the
essential supremum rather than in the sum of the integrals.

## References

* S. C. Brenner and L. R. Scott, *The Mathematical Theory of Finite Element Methods*, 3rd ed.,
  Springer, 2008, (4.5.11), p. 112.
-/

public section

open MeasureTheory
open scoped ENNReal Gradient

namespace TauCeti

variable {d : ℕ} [NeZero d] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Global inverse estimate.** For a positive dimension, `1 ≤ p ≤ ∞`, a polynomial degree bound
`k`, and real shape-regularity and quasi-uniformity parameters `σ` and `τ`, there is a nonnegative
constant `C` such that on every mesh of every family satisfying these two bounds,
`‖∇u‖_{Lᵖ} ≤ C h⁻¹ ‖u‖_{Lᵖ}` for every Sobolev Lagrange function of degree at most `k`,
where `h` is the mesh size. -/
theorem exists_global_inverse_estimate (σ τ : ℝ) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℕ → SimplicialMesh d, IsShapeRegular T σ → IsQuasiUniform T τ →
      ∀ n, ∀ u ∈ (T n).lagrangeSubmoduleW1p k (T n).domainOpens p,
        ‖W1p.gradient u‖ ≤ C * (T n).meshSize⁻¹ * ‖W1p.value u‖ := by
  obtain ⟨C, hC, hlocal⟩ := exists_inverse_estimate (d := d) k (m := 0) (l := 1)
    (by omega) (p := p) (q := p) Fact.out Fact.out σ
  simp only [Nat.cast_zero, Nat.cast_one, zero_sub, sub_self, mul_zero, add_zero,
    Real.rpow_neg_one, eLpNorm_iteratedFDeriv_zero] at hlocal
  refine ⟨C * |τ|, by positivity, fun T hT hτ n u hu => ?_⟩
  have hbound : eLpNorm (W1p.gradient u) p (volume.restrict (T n).domainOpens) ≤
      ENNReal.ofReal (C * |τ| * (T n).meshSize⁻¹) *
        eLpNorm (W1p.value u) p (volume.restrict (T n).domainOpens) := by
    have hm := (T n).restrict_domainOpens.trans (T n).restrict_domain
    -- Rewrite only the measure of each seminorm, keeping the Sobolev representatives fixed.
    simp only [hm]
    apply eLpNorm_sum_measure_le_mul_of_forall_le
    intro i
    obtain ⟨q, hq, hv, hg⟩ := (T n).exists_cellPolynomial_ae_eq_value_gradient hu i
    let hK := (T n).cell i
    have hlocal' := hlocal hK (by simpa only [Affine.Simplex.cellDiam_def,
      Affine.Simplex.cellInball_def] using isShapeRegular_iff.mp hT n i) q hq
    have hdiff := contDiff_of_mem_polynomialsDegLE (n := 1) hq
    rw [eLpNorm_congr_ae hg, eLpNorm_congr_ae hv,
      eLpNorm_congr_norm_ae (hdiff.continuous_gradient one_ne_zero).aestronglyMeasurable
        (hdiff.continuous_iteratedFDeriv le_rfl).aestronglyMeasurable
        (ae_of_all _ fun x => by simp [norm_gradient_eq_norm_fderiv])]
    refine hlocal'.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
    have hh : 0 < (T n).meshSize := hK.cellDiam_pos.trans_le
      (by simpa only [Affine.Simplex.cellDiam_def] using (T n).diam_le_meshSize i)
    have hcomp : (T n).meshSize ≤ |τ| * hK.cellDiam :=
      (isQuasiUniform_iff.mp hτ n i).trans (by
        rw [Affine.Simplex.cellDiam_def]
        gcongr
        exact le_abs_self τ)
    have hinv : hK.cellDiam⁻¹ ≤ |τ| * (T n).meshSize⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ hh, inv_mul_le_iff₀ hK.cellDiam_pos]
      simpa [mul_comm] using hcomp
    calc C * hK.cellDiam⁻¹ ≤ C * (|τ| * (T n).meshSize⁻¹) := by gcongr
      _ = C * |τ| * (T n).meshSize⁻¹ := (mul_assoc ..).symm
  have hnonneg : 0 ≤ C * |τ| * (T n).meshSize⁻¹ := by
    positivity [(T n).meshSize_nonneg]
  rw [Lp.norm_def, Lp.norm_def]
  calc _ ≤ (ENNReal.ofReal (C * |τ| * (T n).meshSize⁻¹) *
        eLpNorm (W1p.value u) p (volume.restrict (T n).domainOpens)).toReal :=
      ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top _)) hbound
    _ = _ := by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hnonneg]

end TauCeti
