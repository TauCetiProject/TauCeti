/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import TauCeti.Topology.EMetricSpace.LocalLipschitzConstant
import TauCeti.Analysis.SpecialFunctions.Pow.ENorm
import TauCeti.Data.ENNReal.Inv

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
    (ENNReal.le_of_forall_nnreal_gt fun c hlt ↦ ?_)
  · refine localLipschitzConstant_le_of_eventually_le (C := ‖f'‖ₑ + ε) (nhdsWithin_le_nhds ?_)
    filter_upwards [hf.isLittleO.def (NNReal.coe_pos.2 hε)] with y hy
    simp only [eDist_eq_eNorm_sub]
    refine (enorm_le_coe_mul_enorm_iff _ _ (‖f'‖₊ + ε)).2 ?_
    have h := norm_le_norm_add_norm_sub' (f y - f x) (f' (y - x))
    push_cast
    linarith [f'.le_opNorm (y - x)]
  · rw [eNorm_le_coe, ← NNReal.coe_le_coe, coe_nnNorm]
    refine hf.le_of_lip' c.coe_nonneg ?_
    filter_upwards [eventually_edist_le_mul_of_localLipschitzConstant_lt hlt] with y hy
    simp only [eDist_eq_eNorm_sub] at hy
    exact (enorm_le_coe_mul_enorm_iff _ _ c).1 hy

/-- The local Lipschitz constant of a map at a point of differentiability is the operator norm of
its Fréchet derivative. -/
theorem DifferentiableAt.localLipschitzConstant_eq (hf : DifferentiableAt 𝕜 f x) :
    localLipschitzConstant f x = ‖fderiv 𝕜 f x‖ₑ :=
  hf.hasFDerivAt.localLipschitzConstant_eq
