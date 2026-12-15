/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import TauCeti.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-!
# The commutator of the Laplacian with a multiplication

The commutator of the Laplacian `Δ` with multiplication by a scalar `C²` function `f` is a
first-order operator: by the Leibniz rule `ContDiffAt.laplacian_fun_smul`,

`Δ (f g) - f Δg = (Δf) g + 2 ∂_{∇f} g`.

Hence, if `‖∇f‖ ≤ K` and `‖g‖ ≤ M`, then for every measure and every `1 ≤ p`,

`‖Δ (f g) - f Δg‖_p ≤ M ‖Δf‖_p + 2 K ‖∇g‖_p`

(`TauCeti.eLpNorm_laplacian_smul_sub_smul_laplacian_le`): no more than one derivative falls on
`g`, and no more than two on `f`. This is the Kato–Ponce commutator estimate
(`TemperedDistribution.exists_besselPotential_smul_eq_and_norm_sub_smul_le`) at `s = 2`, with
`J²` replaced by `Δ` and with explicit constants.

## References

* T. Kato and G. Ponce, *Commutator estimates and the Euler and Navier–Stokes equations*, Comm.
  Pure Appl. Math. **41** (1988), 891–907.
-/

public section

namespace TauCeti

open MeasureTheory
open scoped ENNReal Gradient Laplacian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **The commutator of the Laplacian with a multiplication.** Let `f : E → ℝ` and `g : E → F`
be of class `C²`, with `‖∇f‖ ≤ K` and `‖g‖ ≤ M` everywhere. For every measure `μ` and `1 ≤ p`,
the commutator `Δ (f g) - f Δg = (Δf) g + 2 ∂_{∇f} g` satisfies

`‖Δ (f g) - f Δg‖_p ≤ M ‖Δf‖_p + 2 K ‖∇g‖_p`,

the Kato–Ponce estimate at `s = 2` with `J²` replaced by `Δ`. -/
theorem eLpNorm_laplacian_smul_sub_smul_laplacian_le {f : E → ℝ} {g : E → F}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) {K M : ℝ} (hfK : ∀ x, ‖∇ f x‖ ≤ K)
    (hgM : ∀ x, ‖g x‖ ≤ M) {p : ℝ≥0∞} (hp : 1 ≤ p) (μ : Measure E) :
    eLpNorm (fun x ↦ Δ (fun y ↦ f y • g y) x - f x • Δ g x) p μ ≤
      ENNReal.ofReal M * eLpNorm (Δ f) p μ + ENNReal.ofReal (2 * K) * eLpNorm (fderiv ℝ g) p μ := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (hgM 0)
  have hK : 0 ≤ K := (norm_nonneg _).trans (hfK 0)
  have hΔf : AEStronglyMeasurable (Δ f) μ := hf.continuous_laplacian.aestronglyMeasurable
  have hDg : AEStronglyMeasurable (fderiv ℝ g) μ :=
    (hg.continuous_fderiv (by norm_num)).aestronglyMeasurable
  -- The pointwise bound `‖(Δf) g + 2 ∂_{∇f} g‖ ≤ M |Δf| + 2 K ‖∇g‖`.
  have hpt : ∀ x, ‖Δ (fun y ↦ f y • g y) x - f x • Δ g x‖ ≤
      M * ‖Δ f x‖ + 2 * K * ‖fderiv ℝ g x‖ := fun x ↦ by
    rw [hf.contDiffAt.laplacian_fun_smul hg.contDiffAt,
      show ∀ a b c : F, a + b + c - a = c + b from fun a b c ↦ by abel]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hgM x) (norm_nonneg _)
    · have h := ((fderiv ℝ g x).le_opNorm (∇ f x)).trans
        (mul_le_mul_of_nonneg_left (hfK x) (norm_nonneg _))
      rw [norm_smul, Real.norm_two]
      linarith
  exact eLpNorm_le_mul_add_mul_of_ae_norm_le
    (f := fun x ↦ Δ (fun y ↦ f y • g y) x - f x • Δ g x) (A := M.toNNReal)
    (B := (2 * K).toNNReal) hp ((hf.smul hg).continuous_laplacian.sub
      (hf.continuous.smul hg.continuous_laplacian)).aestronglyMeasurable hΔf hDg
    (Filter.Eventually.of_forall fun x ↦ by
      simpa [Real.coe_toNNReal _ hM, Real.coe_toNNReal _ (by positivity : 0 ≤ 2 * K)] using hpt x)

end TauCeti
