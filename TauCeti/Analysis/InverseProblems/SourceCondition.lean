/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InverseProblems.SingularSystem
public import TauCeti.Analysis.InnerProductSpace.ContinuousFunctionalCalculus

/-!
# Source conditions in singular coordinates

The right singular vectors of `K` only span the orthogonal complement of its kernel.
For a real function `f` continuous on the spectrum of `K* K`, subtracting `f 0 • w`
from `f(K* K) w` removes the kernel component. The remainder has an expansion in the
right singular vectors with coefficients `(f(σᵢ²) - f(0)) ⟪eᵢ, w⟫`.

For the power source condition `x = (K* K)^ν w` with `ν > 0`, the correction vanishes.
In particular `x` is orthogonal to the kernel even when `w` is not.

## References

* H. W. Engl, M. Hanke, A. Neubauer, *Regularization of Inverse Problems*, Kluwer,
  1996, §4.1.
-/

public section

open ContinuousLinearMap
open scoped InnerProductSpace

variable {𝕜 X Y : Type*} [RCLike 𝕜]
  [NormedAddCommGroup X] [InnerProductSpace 𝕜 X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace 𝕜 Y] [CompleteSpace Y]
  [Algebra ℝ (X →L[𝕜] X)] [IsScalarTower ℝ 𝕜 (X →L[𝕜] X)]

/-- The real functional calculus multiplies the coordinate along an eigenvector of a
self-adjoint operator by the value of the function at the eigenvalue. -/
theorem IsSelfAdjoint.inner_cfc_apply_of_apply_eq_smul {A : X →L[𝕜] X} (hA : IsSelfAdjoint A)
    {x : X} {μ : ℝ} (hx : A x = (μ : 𝕜) • x) (f : ℝ → ℝ) (w : X)
    (hf : ContinuousOn f (spectrum ℝ A) := by cfc_cont_tac) :
    ⟪x, cfc f A w⟫_𝕜 = (f μ : 𝕜) * ⟪x, w⟫_𝕜 := by
  rw [← adjoint_inner_left, IsSelfAdjoint.cfc.adjoint_eq,
    hA.cfc_apply_of_apply_eq_smul f hx hf, inner_smul_left, RCLike.conj_ofReal]

/-- Subtracting the action at zero removes the kernel component of `f(K* K) w`.
No singular system is needed. -/
theorem ContinuousLinearMap.cfc_adjoint_comp_self_sub_mem_orthogonal_ker (K : X →L[𝕜] Y)
    (f : ℝ → ℝ) (w : X) (hf : ContinuousOn f (spectrum ℝ (adjoint K ∘L K)) := by cfc_cont_tac) :
    cfc f (adjoint K ∘L K) w - (f 0 : 𝕜) • w ∈ (LinearMap.ker (K : X →ₗ[𝕜] Y))ᗮ := by
  rw [Submodule.mem_orthogonal]
  intro x hx
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hx
  have h0 : (adjoint K ∘L K) x = ((0 : ℝ) : 𝕜) • x := by simp [hx]
  rw [inner_sub_right, inner_smul_right,
    K.isPositive_adjoint_comp_self.isSelfAdjoint.inner_cfc_apply_of_apply_eq_smul h0 f w hf,
    sub_self]

namespace TauCeti.IsSingularSystem

variable {ι : Type*} {K : X →L[𝕜] Y} {σ : ι → ℝ} {e : ι → X} {g : ι → Y}

/-- Singular coordinate of a continuous function of the Gram operator. -/
theorem inner_cfc_adjoint_comp_self (h : IsSingularSystem K σ e g)
    (f : ℝ → ℝ) (w : X) (i : ι)
    (hf : ContinuousOn f (spectrum ℝ (adjoint K ∘L K)) := by cfc_cont_tac) :
    ⟪e i, cfc f (adjoint K ∘L K) w⟫_𝕜 = (f (σ i ^ 2) : 𝕜) * ⟪e i, w⟫_𝕜 :=
  K.isPositive_adjoint_comp_self.isSelfAdjoint.inner_cfc_apply_of_apply_eq_smul
    (h.adjoint_comp_self.apply_e i) f w hf

/-- **Singular expansion of a function of the Gram operator.** The correction by `f 0`
allows arbitrary input, including a component in the kernel of `K`. -/
theorem hasSum_cfc_sub_smul (h : IsSingularSystem K σ e g) (f : ℝ → ℝ) (w : X)
    (hf : ContinuousOn f (spectrum ℝ (adjoint K ∘L K)) := by cfc_cont_tac) :
    HasSum (fun i ↦ (((f (σ i ^ 2) - f 0 : ℝ) : 𝕜) * ⟪e i, w⟫_𝕜) • e i)
      (cfc f (adjoint K ∘L K) w - (f 0 : 𝕜) • w) := by
  have hs := h.hasSum_inner_smul (K.cfc_adjoint_comp_self_sub_mem_orthogonal_ker f w hf)
  simpa only [inner_sub_right, inner_smul_right, h.inner_cfc_adjoint_comp_self f w _ hf,
    RCLike.ofReal_sub, sub_mul] using hs

/-- **Power source condition.** Positive powers of the Gram operator act by
`σᵢ^(2ν)` in singular coordinates and annihilate the kernel component. -/
theorem inner_cfc_rpow (h : IsSingularSystem K σ e g) {ν : ℝ} (hν : 0 < ν) (w : X) :
    (∀ i, ⟪e i, cfc (fun t : ℝ ↦ t ^ ν) (adjoint K ∘L K) w⟫_𝕜 =
      (((σ i ^ 2) ^ ν : ℝ) : 𝕜) * ⟪e i, w⟫_𝕜) ∧
    cfc (fun t : ℝ ↦ t ^ ν) (adjoint K ∘L K) w ∈ (LinearMap.ker (K : X →ₗ[𝕜] Y))ᗮ := by
  have hf := (Real.continuous_rpow_const hν.le).continuousOn
    (s := spectrum ℝ (adjoint K ∘L K))
  refine ⟨fun i ↦ h.inner_cfc_adjoint_comp_self _ w i hf, ?_⟩
  simpa only [Real.zero_rpow hν.ne', RCLike.ofReal_zero, zero_smul, sub_zero] using
    K.cfc_adjoint_comp_self_sub_mem_orthogonal_ker _ w hf

end TauCeti.IsSingularSystem
