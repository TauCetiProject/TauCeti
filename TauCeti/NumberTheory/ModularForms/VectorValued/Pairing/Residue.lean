/-
Copyright (c) 2026 Guujincheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Guujincheng
-/
module
public import TauCeti.NumberTheory.ModularForms.QExpansion.Basic
public import TauCeti.Analysis.Normed.Algebra.MatrixExponential
/-!
# Cusp gauge cancellation for vector-valued functions

Opposite matrix-exponential gauges cancel before taking the cusp expansion. No complex
conjugation enters this bilinear pairing.

## References

* Terry Gannon, *The theory of vector-valued modular forms for the modular group*,
  arXiv:1310.4458v1, Section 3.5.
-/
public noncomputable section
open scoped ComplexConjugate Manifold Matrix MatrixGroups ModularForm Real Topology
  UpperHalfPlane
open Complex Filter Matrix MulAction NormedSpace Set Topology UpperHalfPlane
namespace TauCeti.VectorValuedModularForm
section Gauge
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
/-- Opposite cusp gauges cancel before passing to the native cusp function, including for nonzero
nilpotent blocks; eventual equality at `im z → +∞` suffices near the puncture `q = 0`. -/
theorem cuspFunction_dotProduct_eventuallyEq_of_exp_gauges (A : Matrix ι ι ℂ)
    (width : ℝ) (hwidth : 0 < width) (F G a b : ℂ → ι → ℂ)
    (hF : ∀ᶠ z in Filter.comap Complex.im atTop,
      F z = exp ((2 * π * I * z / (width : ℂ)) • A) *ᵥ
        a (Function.Periodic.qParam width z))
    (hG : ∀ᶠ z in Filter.comap Complex.im atTop,
      G z = exp (-((2 * π * I * z / (width : ℂ)) • A)ᵀ) *ᵥ
        b (Function.Periodic.qParam width z)) :
    Function.Periodic.cuspFunction width (fun y ↦ F y ⬝ᵥ G y) =ᶠ[𝓝[≠] 0]
      (fun y ↦ a y ⬝ᵥ b y) := by
  have hfg := (Function.Periodic.invQParam_tendsto hwidth).eventually (hF.and hG)
  filter_upwards [hfg, self_mem_nhdsWithin] with q hq hq0
  simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hq0
  rw [Function.Periodic.cuspFunction_eq_of_ne_zero _ _ hq0]
  rw [hq.1, hq.2]
  rw [dotProduct_exp_mulVec_exp_neg_transpose_mulVec,
    Function.Periodic.qParam_right_inv hwidth.ne' hq0]
end Gauge

end TauCeti.VectorValuedModularForm
