/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import TauCeti.Topology.EMetricSpace.LocalLipschitzConstant

/-!
# The local Lipschitz constant of a differentiable map

At a point where a map between normed spaces is differentiable, its local Lipschitz constant
`TauCeti.localLipschitzConstant` is the operator norm of its Fréchet derivative. Inequalities stated
on metric spaces with the local Lipschitz constant therefore become, for differentiable maps between
normed spaces, inequalities with the operator norm of the derivative. For a scalar-valued function
on a Hilbert space this is the norm of the gradient.

## Main results

* `HasFDerivAt.localLipschitzConstant_eq` and `DifferentiableAt.localLipschitzConstant_eq`.
-/

public section

open Filter TauCeti Topology
open scoped ENNReal NNReal

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {f : E → F} {x : E}

/-- The local Lipschitz constant of a map at a point of differentiability is the operator norm of
the derivative. -/
theorem HasFDerivAt.localLipschitzConstant_eq {f' : E →L[𝕜] F} (hf : HasFDerivAt f f' x) :
    localLipschitzConstant f x = ‖f'‖ₑ := by
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_)
    (ENNReal.le_of_forall_pos_le_add fun ε hε htop ↦ ?_)
  · refine localLipschitzConstant_le_of_eventually_le (nhdsWithin_le_nhds ?_)
    filter_upwards [hf.isLittleO.def (NNReal.coe_pos.2 hε)] with y hy
    have h : ‖f y - f x‖ ≤ (‖f'‖ + ε) * ‖y - x‖ := by
      have h1 := norm_le_norm_add_norm_sub' (f y - f x) (f' (y - x))
      linarith [f'.le_opNorm (y - x)]
    have h' : ‖f y - f x‖₊ ≤ (‖f'‖₊ + ε) * ‖y - x‖₊ := by
      rw [← NNReal.coe_le_coe]
      push_cast
      exact h
    simp only [eDist_eq_eNorm_sub, eNorm_eq_nnNorm]
    exact_mod_cast h'
  · obtain ⟨c, hc⟩ : ∃ c : ℝ≥0, (c : ℝ≥0∞) = localLipschitzConstant f x + ε :=
      ⟨(localLipschitzConstant f x).toNNReal + ε, by
        rw [ENNReal.coe_add, ENNReal.coe_toNNReal htop.ne]⟩
    have hlt : localLipschitzConstant f x < c :=
      hc ▸ ENNReal.lt_add_right htop.ne (ENNReal.coe_pos.2 hε).ne'
    rw [localLipschitzConstant_def] at hlt
    have hle : ‖f'‖ ≤ c := by
      refine hf.le_of_lip' c.coe_nonneg ?_
      filter_upwards [eventually_nhdsWithin_iff.1 (eventually_lt_of_limsup_lt hlt)] with y hy
      rcases eq_or_ne y x with rfl | hyx
      · simp
      have h := (ENNReal.div_le_iff (edist_pos.2 hyx).ne' (edist_ne_top _ _)).1 (hy hyx).le
      simp only [eDist_eq_eNorm_sub, eNorm_eq_nnNorm] at h
      rw [← coe_nnNorm, ← coe_nnNorm, ← NNReal.coe_mul, NNReal.coe_le_coe]
      exact_mod_cast h
    rw [← hc, eNorm_eq_nnNorm, ENNReal.coe_le_coe, ← NNReal.coe_le_coe, coe_nnNorm]
    exact hle

/-- The local Lipschitz constant of a map at a point of differentiability is the operator norm of
its Fréchet derivative. -/
theorem DifferentiableAt.localLipschitzConstant_eq (hf : DifferentiableAt 𝕜 f x) :
    localLipschitzConstant f x = ‖fderiv 𝕜 f x‖ₑ :=
  hf.hasFDerivAt.localLipschitzConstant_eq
