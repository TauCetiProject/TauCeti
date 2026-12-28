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
# Inverse estimates for Lagrange finite element functions

On a shape-regular, quasi-uniform family of simplicial meshes, the weak gradient of a Lagrange
finite element function satisfies the inverse estimate
`‖∇v‖_{Lᵖ} ≤ C h⁻¹ ‖v‖_{Lᵖ}`, where `h` is the mesh size (the largest cell diameter for a nonempty
mesh, and zero for an empty mesh) and the constant is independent of the mesh. This holds also
for `p = ∞`: the same cellwise bounds combine in the essential supremum rather than in the sum
of the integrals.

On a union `V` of closed cells `K` whose diameters `h_K` are at least `h`, with inscribed balls of
diameter `ρ_K ≥ h_K / σ`, the gradient also satisfies the inverse estimate from `Lᵖ` to the maximum
norm, `‖∇v‖_{L^∞(V)} ≤ C h ^ (-d/p) ‖∇v‖_{Lᵖ(V)}`. This is the case `g = ∇v` of
`TauCeti.exists_eLpNorm_top_le_of_ae_eq_gradient`.

## Main declarations

* `TauCeti.exists_eLpNorm_gradient_top_le`: the estimate of the gradient in the maximum norm on a
  union of cells.
* `TauCeti.exists_global_inverse_estimate`: the estimate of the gradient by the function on the
  whole mesh.

## References

* S. C. Brenner and L. R. Scott, *The Mathematical Theory of Finite Element Methods*, 3rd ed.,
  Springer, 2008, (4.5.11), p. 112.
-/

public section

open MeasureTheory Set
open scoped ENNReal Gradient

namespace TauCeti

variable {d : ℕ}

variable [NeZero d]

/-- **Inverse estimate for the gradient in the maximum norm.** For `1 ≤ p ≤ ∞` there is a constant
`C`, depending only on `d`, `k`, `p` and `σ`, such that
`‖∇v‖_{L^∞(V)} ≤ C h ^ (-d/p) ‖∇v‖_{Lᵖ(V)}` for every Lagrange function `v` of degree at most `k`
on a mesh and every union `V` of closed cells with `h_K ≤ σ ρ_K` and `h ≤ h_K`. -/
theorem exists_eLpNorm_gradient_top_le (k : ℕ) {p : ℝ≥0∞} (hp : 1 ≤ p) (σ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (M : SimplicialMesh d) (s : Set (Fin M.numCells)),
      (∀ i ∈ s, (M.cell i).cellDiam ≤ σ * (M.cell i).cellInball) →
      ∀ h : ℝ, 0 < h → (∀ i ∈ s, h ≤ (M.cell i).cellDiam) → ∀ v ∈ M.lagrangeSpace k,
        eLpNorm (∇ v) ∞ (volume.restrict (⋃ i ∈ s, (M.cell i).closedInterior)) ≤
          ENNReal.ofReal (C * h ^ (-((d : ℝ) / p.toReal))) *
            eLpNorm (∇ v) p (volume.restrict (⋃ i ∈ s, (M.cell i).closedInterior)) := by
  obtain ⟨C, hC, hCM⟩ := exists_eLpNorm_top_le_of_ae_eq_gradient (d := d) k hp σ
  exact ⟨C, hC, fun M s hσ h hh hhs v hv => hCM M s hσ h hh hhs _ fun i _ =>
    ⟨_, (M.cellPolynomial k i ⟨v, hv⟩).property,
      M.gradient_coe_ae_eq_gradient_cellPolynomial ⟨v, hv⟩ i⟩⟩

/-- **Global inverse estimate.** For a positive dimension, `1 ≤ p ≤ ∞`, a polynomial degree bound
`k`, and real shape-regularity and quasi-uniformity parameters `σ` and `τ`, there is a nonnegative
constant `C` such that on every mesh of every family satisfying these two bounds,
`‖∇u‖_{Lᵖ} ≤ C h⁻¹ ‖u‖_{Lᵖ}` for every Sobolev Lagrange function of degree at most `k`,
where `h` is the mesh size. -/
theorem exists_global_inverse_estimate {p : ℝ≥0∞} [Fact (1 ≤ p)] (σ τ : ℝ) (k : ℕ) :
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
    have hinv : hK.cellDiam⁻¹ ≤ |τ| * (T n).meshSize⁻¹ := by
      simpa only [Affine.Simplex.cellDiam_def] using hτ.inv_diam_le_mul_inv_meshSize n i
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
