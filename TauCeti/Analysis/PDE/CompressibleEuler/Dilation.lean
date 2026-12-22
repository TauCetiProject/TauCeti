/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.CompressibleEuler.AcousticalFunction
import TauCeti.Analysis.Calculus.FDeriv.ConstSMul

/-!
# Dilations and translations of solutions and acoustical functions

The maps `q ↦ k q + b`, `k ≠ 0`, of the Galilean spacetime `ℝ × ℝⁿ` preserve velocities, and the
compressible Euler system is homogeneous of degree one in the derivatives. So the pullback
`q ↦ U (k q + b)` of a classical solution is a classical solution with the same states. For `k > 0`
the pullback of an acoustical function is an acoustical function of the pulled back field.

The main results are:

* `TauCeti.CompressibleEuler.EquationOfState.IsSolution.comp_smul_add`;
* `TauCeti.CompressibleEuler.IsAcousticalFunction.comp_smul_add`.
-/

public section

open Set
open scoped RealInnerProductSpace

namespace TauCeti.CompressibleEuler

/-- The pullback `q ↦ U (k q + b)`, `k ≠ 0`, of a classical solution on `D` is a classical solution
on the preimage of `D`. -/
theorem EquationOfState.IsSolution.comp_smul_add {e : EquationOfState} {n : ℕ}
    {D : Set (ℝ × EuclideanSpace ℝ (Fin n))}
    {U : ℝ × EuclideanSpace ℝ (Fin n) → ℝ × EuclideanSpace ℝ (Fin n) × ℝ} (h : e.IsSolution D U)
    {k : ℝ} (hk : k ≠ 0) (b : ℝ × EuclideanSpace ℝ (Fin n)) :
    e.IsSolution ((fun q ↦ k • q + b) ⁻¹' D) (fun q ↦ U (k • q + b)) := by
  have hU (q) (hq : k • q + b ∈ D) := fderivWithin_comp_smul_add h.uniqueDiffOn hk hq
    (h.contDiffOn.differentiableOn one_ne_zero _ hq)
  have hP (q) (hq : k • q + b ∈ D) := fderivWithin_comp_smul_add
    (f := fun r ↦ e.pressure ((U r).1, (U r).2.2)) h.uniqueDiffOn hk hq
    (h.contDiffOn_pressure.differentiableOn one_ne_zero _ hq)
  refine ⟨h.uniqueDiffOn.preimage_smul_add hk b,
    h.contDiffOn.comp (by fun_prop) (mapsTo_preimage _ _), fun q hq ↦ h.mem_domain _ hq,
    fun q hq ↦ ?_, fun q hq w ↦ ?_, fun q hq ↦ ?_⟩
  · simp only [hU q hq, smul_apply, Prod.smul_fst, Prod.smul_snd, PiLp.smul_apply, h.mass _ hq,
      smul_eq_mul, ← Finset.mul_sum]
    ring
  · simp only [hU q hq, hP q hq, smul_apply, Prod.smul_fst, Prod.smul_snd, real_inner_smul_left,
      h.momentum _ hq, smul_eq_mul]
    ring
  · simp only [hU q hq, smul_apply, Prod.smul_snd, h.entropy _ hq, smul_zero]

/-- The pullback `q ↦ u (k q + b)`, `k > 0`, of an acoustical function on `W` is an acoustical
function of the pulled back cone field on the preimage of `W`. -/
theorem IsAcousticalFunction.comp_smul_add {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {κ : ℝ × E → ℝ × E} {W : Set (ℝ × E)} {u : ℝ × E → ℝ}
    (hu : IsAcousticalFunction κ W u) (hW : UniqueDiffOn ℝ W) {k : ℝ} (hk : 0 < k) (b : ℝ × E) :
    IsAcousticalFunction (fun q ↦ κ (k • q + b)) ((fun q ↦ k • q + b) ⁻¹' W)
      (fun q ↦ u (k • q + b)) := by
  have hdu (q) (hq : k • q + b ∈ W) := fderivWithin_comp_smul_add hW hk.ne' hq
    (hu.contDiffOn.differentiableOn one_ne_zero _ hq)
  refine ⟨hu.contDiffOn.comp (by fun_prop) (mapsTo_preimage _ _), fun q hq ↦ ?_, fun q hq ↦ ?_⟩
  · rw [hdu q hq, ContinuousLinearMap.smul_comp]
    exact smul_ne_zero hk.ne' (hu.fderivWithin_comp_inr_ne_zero _ hq)
  · rw [hdu q hq, ContinuousLinearMap.smul_comp, norm_smul, Real.norm_of_nonneg hk.le, smul_apply,
      hu.fderivWithin_apply_eq _ hq, smul_eq_mul]
    ring

end TauCeti.CompressibleEuler
