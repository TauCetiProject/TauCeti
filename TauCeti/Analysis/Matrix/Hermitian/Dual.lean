/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Frobenius
public import Mathlib.Analysis.Normed.Group.Submodule
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import TauCeti.Analysis.Matrix.SelfAdjoint
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Matrix.PosDef

/-!
# Trace representation of Hermitian matrix functionals

A real continuous linear functional on Hermitian matrices has a Hermitian representative via
the real Frobenius pairing. This representative is positive definite when the functional is
strictly positive on all nonzero positive rank-one matrices.

In finite dimension every linear functional is continuous, so the representation holds for all
linear functionals (`Module.Dual.exists_isHermitian_forall_apply_eq_re_trace_mul`).
-/

public section

noncomputable section

open scoped ComplexOrder Matrix Matrix.Norms.Frobenius

open Matrix

namespace ContinuousLinearMap

variable {ι 𝕜 : Type*} [Fintype ι] [RCLike 𝕜]

local notation "Hermitian" => selfAdjoint.submodule ℝ (Matrix ι ι 𝕜)

/-- A real linear functional on Hermitian matrices represented via the Frobenius pairing. -/
def hermitianTraceDual (L : Hermitian →L[ℝ] ℝ) : Hermitian :=
  (InnerProductSpace.toDual ℝ Hermitian).symm L

/-- The Hermitian representative evaluates by the real trace of a product. -/
theorem hermitianTraceDual_apply (L : Hermitian →L[ℝ] ℝ) (H : Hermitian) :
    L H = RCLike.re (trace ((L.hermitianTraceDual : Matrix ι ι 𝕜) * (H : Matrix ι ι 𝕜))) :=
  (InnerProductSpace.toDual_symm_apply (x := H) (y := L)).symm.trans
    ((selfAdjoint.inner_eq_rclike_re_trace_mul L.hermitianTraceDual H).trans
      (congrArg RCLike.re (trace_mul_comm _ _)))

/-- A Hermitian matrix is the trace representative of a functional exactly when its trace
pairings recover every value of the functional. -/
theorem hermitianTraceDual_eq_iff (L : Hermitian →L[ℝ] ℝ) (A : Hermitian) :
    L.hermitianTraceDual = A ↔
      ∀ H : Hermitian, L H = RCLike.re (trace ((A : Matrix ι ι 𝕜) * (H : Matrix ι ι 𝕜))) := by
  constructor
  · intro h H
    simpa only [h] using L.hermitianTraceDual_apply H
  · intro h
    refine (InnerProductSpace.toDual ℝ Hermitian).symm_apply_eq.mpr ?_
    exact ContinuousLinearMap.ext fun H ↦
      (h H).trans ((congrArg RCLike.re (trace_mul_comm _ _)).trans
        ((selfAdjoint.inner_eq_rclike_re_trace_mul A H).symm.trans
          InnerProductSpace.toDual_apply_apply.symm))

/-- The trace representative depends continuously on the functional. -/
theorem continuous_hermitianTraceDual : Continuous (hermitianTraceDual (ι := ι) (𝕜 := 𝕜)) :=
  (InnerProductSpace.toDual ℝ Hermitian).symm.continuous

/-- Positivity on nonzero rank-one directions gives a positive definite trace representative. -/
theorem posDef_hermitianTraceDual (L : Hermitian →L[ℝ] ℝ)
    (h : ∀ v : ι → 𝕜, v ≠ 0 →
      0 < L ⟨vecMulVec v (star v), (posSemidef_vecMulVec_self_star v).isHermitian.isSelfAdjoint⟩) :
    (hermitianTraceDual L : Matrix ι ι 𝕜).PosDef := by
  refine posDef_iff_dotProduct_mulVec.mpr ⟨(hermitianTraceDual L).property.isHermitian, ?_⟩
  intro v hv
  have hpos := h v hv
  rw [hermitianTraceDual_apply, mul_vecMulVec, trace_vecMulVec, dotProduct_comm] at hpos
  exact RCLike.pos_iff.mpr ⟨hpos,
    (hermitianTraceDual L).property.isHermitian.im_star_dotProduct_mulVec_self v⟩

end ContinuousLinearMap

namespace Module.Dual

/-- Every real linear functional on Hermitian matrices is the real trace pairing with a Hermitian
matrix. Continuity of the functional is not assumed; for continuous functionals see
`ContinuousLinearMap.hermitianTraceDual_apply`. -/
theorem exists_isHermitian_forall_apply_eq_re_trace_mul {ι 𝕜 : Type*} [Fintype ι] [RCLike 𝕜]
    (f : Module.Dual ℝ (selfAdjoint.submodule ℝ (Matrix ι ι 𝕜))) :
    ∃ H : Matrix ι ι 𝕜, H.IsHermitian ∧ ∀ X, f X = RCLike.re (H * (X : Matrix ι ι 𝕜)).trace :=
  ⟨(LinearMap.toContinuousLinearMap f).hermitianTraceDual,
    (LinearMap.toContinuousLinearMap f).hermitianTraceDual.property.isHermitian, fun X ↦ by
      simpa only [LinearMap.coe_toContinuousLinearMap'] using
        (LinearMap.toContinuousLinearMap f).hermitianTraceDual_apply X⟩

end Module.Dual
