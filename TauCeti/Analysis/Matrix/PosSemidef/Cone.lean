/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Cone.InnerDual
public import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.Matrix.GramFactorization
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.SelfAdjoint
import TauCeti.LinearAlgebra.Matrix.PosSemidef.LDL

/-!
# The cone of positive semidefinite matrices

Over `𝕜 = ℝ` or `𝕜 = ℂ`, the positive semidefinite matrices form a closed convex cone in the real
vector space of Hermitian matrices. This file computes the interior of this cone and proves that the
cone is its own dual for the real trace pairing `(A, B) ↦ Re tr (A * B)`, which on Hermitian
matrices is the Frobenius inner product.

These are the facts about the cone that conic duality needs in order to give the duality theory of
semidefinite programs.

## Main results

* `Matrix.interior_setOf_posSemidef`: the interior of the cone, relative to the Hermitian matrices,
  consists of the positive definite matrices.
* `Matrix.IsHermitian.posSemidef_iff_forall_re_trace_mul_nonneg` (**Fejér's theorem**): a Hermitian
  matrix `A` is positive semidefinite if and only if `0 ≤ Re tr (A * B)` for every positive
  semidefinite `B`.
* `Matrix.mem_innerDual_setOf_posSemidef`, `Matrix.coe_innerDual_setOf_posSemidef`: the cone is
  self-dual.
* `Matrix.PosSemidef.re_trace_mul_eq_zero_iff`: positive semidefinite matrices `A` and `B` satisfy
  `Re tr (A * B) = 0` if and only if `A * B = 0`.

## References

* S. Boyd and L. Vandenberghe, *Convex Optimization*, Cambridge University Press, 2004,
  Example 2.24, p. 52.
* R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2013,
  §7.5.
-/

public section

open Filter
open scoped ComplexOrder Topology

namespace Matrix

variable {ι 𝕜 : Type*} [RCLike 𝕜]

section Trace

variable [Fintype ι] {A B : Matrix ι ι 𝕜}

/-- **Fejér's theorem.** A Hermitian matrix `A` is positive semidefinite if and only if
`0 ≤ Re tr (A * B)` for every positive semidefinite matrix `B`. -/
theorem IsHermitian.posSemidef_iff_forall_re_trace_mul_nonneg (hA : A.IsHermitian) :
    A.PosSemidef ↔ ∀ B : Matrix ι ι 𝕜, B.PosSemidef → 0 ≤ RCLike.re (A * B).trace := by
  classical
  refine ⟨fun hA B hB ↦ ?_, fun h ↦ .of_dotProduct_mulVec_nonneg hA fun v ↦ ?_⟩
  · have : 0 ≤ (A * B).trace := by
      simpa using hA.trace_conjTranspose_mul_mul_mul_nonneg hB 1
    exact (RCLike.nonneg_iff.1 this).1
  · -- The quadratic form of `A` at `v` is the trace pairing of `A` with `v vᴴ`.
    have hv := h _ (posSemidef_vecMulVec_self_star v)
    rw [mul_vecMulVec, trace_vecMulVec, dotProduct_comm] at hv
    exact RCLike.nonneg_iff.2 ⟨hv, hA.im_star_dotProduct_mulVec_self v⟩

/-- For positive semidefinite matrices `A` and `B`, the trace pairing `Re tr (A * B)` vanishes if
and only if the product `A * B` does. -/
theorem PosSemidef.re_trace_mul_eq_zero_iff (hA : A.PosSemidef) (hB : B.PosSemidef) :
    RCLike.re (A * B).trace = 0 ↔ A * B = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  obtain ⟨S, rfl⟩ := posSemidef_iff_eq_conjTranspose_mul_self.1 hA
  obtain ⟨T, rfl⟩ := posSemidef_iff_eq_conjTranspose_mul_self.1 hB
  have htrace : (S * Tᴴ * (S * Tᴴ)ᴴ).trace = (Sᴴ * S * (Tᴴ * T)).trace := by
    rw [conjTranspose_mul, conjTranspose_conjTranspose, ← Matrix.mul_assoc, trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have hST : S * Tᴴ = 0 := by
    rw [← re_trace_mul_conjTranspose_self_eq_zero_iff, htrace, h]
  calc Sᴴ * S * (Tᴴ * T) = Sᴴ * (S * Tᴴ) * T := by simp only [Matrix.mul_assoc]
    _ = 0 := by rw [hST, Matrix.mul_zero, Matrix.zero_mul]

end Trace

/-- **The interior of the cone of positive semidefinite matrices**, relative to the real vector
space of Hermitian matrices, consists of the positive definite matrices. -/
@[simp]
theorem interior_setOf_posSemidef [Finite ι] :
    interior {A : selfAdjoint.submodule ℝ (Matrix ι ι 𝕜) | (A : Matrix ι ι 𝕜).PosSemidef} =
      {A : selfAdjoint.submodule ℝ (Matrix ι ι 𝕜) | (A : Matrix ι ι 𝕜).PosDef} := by
  classical
  refine Set.Subset.antisymm (fun A hA ↦ ?_)
    (interior_maximal (fun _ hA ↦ PosDef.posSemidef hA) <|
      isOpen_setOfPred_posDef_selfAdjoint.preimage
        (f := fun A : selfAdjoint.submodule ℝ (Matrix ι ι 𝕜) ↦
          (⟨A, A.property⟩ : selfAdjoint (Matrix ι ι 𝕜)))
        (continuous_subtypeVal.subtype_mk _))
  -- If `A` is an interior point, then `A - t • 1` is positive semidefinite for some `t > 0`.
  let I : selfAdjoint.submodule ℝ (Matrix ι ι 𝕜) := ⟨1, isHermitian_one.isSelfAdjoint⟩
  have hcont : Tendsto (fun t : ℝ ↦ A - t • I) (𝓝[>] 0) (𝓝 A) :=
    ((by fun_prop : Continuous fun t : ℝ ↦ A - t • I).tendsto' 0 A (by simp)).mono_left
      nhdsWithin_le_nhds
  obtain ⟨t, hAt, ht⟩ :=
    ((hcont.eventually (mem_interior_iff_mem_nhds.1 hA)).and self_mem_nhdsWithin).exists
  replace hAt : ((A : Matrix ι ι 𝕜) - t • 1).PosSemidef := by simpa [I] using hAt
  simpa using PosDef.posSemidef_add hAt (PosDef.one.smul (Set.mem_Ioi.1 ht))

open scoped Matrix.Norms.Frobenius in
/-- A Hermitian matrix belongs to the dual cone of the cone of positive semidefinite matrices if and
only if it is positive semidefinite. The priority puts this before `ProperCone.mem_innerDual`, which
unfolds membership to a quantified inequality. -/
@[simp high]
theorem mem_innerDual_setOf_posSemidef [Fintype ι]
    {A : selfAdjoint.submodule ℝ (Matrix ι ι 𝕜)} :
    A ∈ ProperCone.innerDual
        {B : selfAdjoint.submodule ℝ (Matrix ι ι 𝕜) | (B : Matrix ι ι 𝕜).PosSemidef} ↔
      (A : Matrix ι ι 𝕜).PosSemidef := by
  have hA : (A : Matrix ι ι 𝕜).IsHermitian := A.property.isHermitian
  rw [ProperCone.mem_innerDual, hA.posSemidef_iff_forall_re_trace_mul_nonneg]
  simp only [selfAdjoint.inner_eq_rclike_re_trace_mul]
  exact ⟨fun h B hB ↦ h (x := ⟨B, hB.isHermitian.isSelfAdjoint⟩) hB, fun h B hB ↦ h B hB⟩

open scoped Matrix.Norms.Frobenius in
/-- **The cone of positive semidefinite matrices is self-dual** for the Frobenius inner product
`(A, B) ↦ Re tr (A * B)` on the real vector space of Hermitian matrices. -/
@[simp]
theorem coe_innerDual_setOf_posSemidef [Fintype ι] :
    (ProperCone.innerDual
        {B : selfAdjoint.submodule ℝ (Matrix ι ι 𝕜) | (B : Matrix ι ι 𝕜).PosSemidef} :
        Set (selfAdjoint.submodule ℝ (Matrix ι ι 𝕜))) =
      {A : selfAdjoint.submodule ℝ (Matrix ι ι 𝕜) | (A : Matrix ι ι 𝕜).PosSemidef} := by
  ext A
  rw [SetLike.mem_coe, mem_innerDual_setOf_posSemidef, Set.mem_ofPred_eq]

end Matrix
