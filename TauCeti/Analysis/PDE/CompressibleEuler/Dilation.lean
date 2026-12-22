/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.CompressibleEuler.AcousticalFunction
import TauCeti.Analysis.Calculus.FDeriv.Comp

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

section Preimage

variable {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
  [NormedSpace ℝ G] {D : Set F} {k : ℝ} {b q : F}

/-- The preimage of a set of unique differentiability under `q ↦ k q + b`, `k ≠ 0`, is a set of
unique differentiability. -/
theorem uniqueDiffOn_preimage_smul_add (hD : UniqueDiffOn ℝ D) (hk : k ≠ 0) (b : F) :
    UniqueDiffOn ℝ ((fun q ↦ k • q + b) ⁻¹' D) := by
  have himage : (fun q ↦ k • q + b) ⁻¹' D = (fun q ↦ k⁻¹ • (q - b)) '' D := by
    ext q
    refine ⟨fun h ↦ ⟨_, h, by simp [smul_smul, hk]⟩, ?_⟩
    rintro ⟨r, hr, rfl⟩
    simpa [smul_smul, hk] using hr
  rw [himage]
  refine hD.image (f' := fun _ ↦ k⁻¹ • ContinuousLinearMap.id ℝ F)
    (fun q _ ↦ (((hasFDerivAt_id q).sub_const b).const_smul k⁻¹).hasFDerivWithinAt) fun _ _ ↦ ?_
  exact Function.Surjective.denseRange fun y ↦ ⟨k • y, by simp [smul_smul, hk]⟩

/-- The derivative of `q ↦ f (k q + b)` within the preimage of `D`. -/
theorem fderivWithin_comp_smul_add {f : F → G} (hD : UniqueDiffOn ℝ D) (hk : k ≠ 0)
    (hq : k • q + b ∈ D) (hf : DifferentiableWithinAt ℝ f D (k • q + b)) :
    fderivWithin ℝ (fun r ↦ f (k • r + b)) ((fun r ↦ k • r + b) ⁻¹' D) q =
      k • fderivWithin ℝ f D (k • q + b) := by
  have h := uniqueDiffOn_preimage_smul_add hD hk b q hq
  simp only [add_comm _ b] at h hf ⊢
  exact fderivWithin_comp_add_smul hf (mapsTo_preimage _ _) h

end Preimage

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
  refine ⟨uniqueDiffOn_preimage_smul_add h.uniqueDiffOn hk b,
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
