/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Frobenius
public import Mathlib.Analysis.Normed.Group.Submodule
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Matrix.PosDef

/-!
# Trace representation of Hermitian matrix functionals

A real continuous linear functional on Hermitian matrices has a Hermitian representative via
the real Frobenius pairing. This representative is positive definite when the functional is
strictly positive on all nonzero positive rank-one matrices.
-/

public section

noncomputable section

open scoped ComplexOrder Matrix Matrix.Norms.Frobenius

namespace Matrix

variable {ι 𝕜 : Type*} [Fintype ι] [RCLike 𝕜]

local notation "Hermitian" => selfAdjoint.submodule ℝ (Matrix ι ι 𝕜)

/-- A real linear functional on Hermitian matrices represented via the Frobenius pairing. -/
def hermitianTraceDual (L : Hermitian →L[ℝ] ℝ) : Hermitian :=
  (InnerProductSpace.toDual ℝ Hermitian).symm L

/-- The Hermitian representative evaluates by the real trace of a product. -/
theorem hermitianTraceDual_apply (L : Hermitian →L[ℝ] ℝ) (H : Hermitian) :
    L H = RCLike.re (trace ((hermitianTraceDual L : Matrix ι ι 𝕜) * (H : Matrix ι ι 𝕜))) := by
  calc
    L H = inner ℝ (hermitianTraceDual L) H :=
      (InnerProductSpace.toDual_symm_apply (x := H) (y := L)).symm
    _ = _ := by
      -- The inner product on the Hermitian submodule is the inherited real Frobenius pairing.
      change inner ℝ (hermitianTraceDual L : Matrix ι ι 𝕜) (H : Matrix ι ι 𝕜) = _
      rw [frobenius_real_inner_eq_re_inner (𝕜 := 𝕜), frobenius_inner_eq_trace_conjTranspose_mul,
        (hermitianTraceDual L).property.isHermitian.eq]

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

end Matrix
