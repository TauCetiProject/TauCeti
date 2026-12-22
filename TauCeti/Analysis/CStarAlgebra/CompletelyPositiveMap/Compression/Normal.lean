/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.CompletelyPositiveMap.Matrix
public import TauCeti.Analysis.VonNeumannAlgebra.NormalFunctional

/-!
# Compressions of `B(H)` to matrices are normal

The compression `CompletelyPositiveMap.compression e : B(H) → M_n`, `T ↦ (⟪e i, T e j⟫)ᵢⱼ`, of a
finite family of vectors is completely positive, and unital for an orthonormal family. This file
proves that it is **normal**: on every von Neumann algebra `M ⊆ B(H)` its composite with any linear
functional on `M_n` preserves limits of increasing nets converging in the strong operator topology
(`VonNeumannAlgebra.isNormalFunctional_comp_compression`), since each entry is a
matrix-coefficient functional.
-/

public section

open scoped InnerProductSpace
open Filter Topology

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {n : Type*} [Fintype n]

namespace VonNeumannAlgebra

/-- **Compressions are normal.** For a finite family `e` of vectors and a linear functional `ω` on
`M_n`, the functional `x ↦ ω (⟪e i, x e j⟫)ᵢⱼ` on a von Neumann algebra `M` is normal. -/
theorem isNormalFunctional_comp_compression (M : VonNeumannAlgebra H) (e : n → H)
    (ω : CStarMatrix n n ℂ →ₗ[ℂ] ℂ) :
    M.IsNormalFunctional (ω ∘ₗ
      (CompletelyPositiveMap.compression e : (H →L[ℂ] H) →ₗ[ℂ] CStarMatrix n n ℂ) ∘ₗ
      M.toStarSubalgebra.toSubalgebra.val.toLinearMap) := by
  rw [isNormalFunctional_def]
  intro ι _ _ _ x y hmono hlim
  -- The inclusion `M.toStarSubalgebra.toSubalgebra.val` is definitionally the coercion
  -- `x ↦ (x : H →L[ℂ] H)`, but `simp` only rewrites it to `M.subtype x`, which no
  -- `StarSubalgebra.subtype_apply` rewrite then reaches, so unfold the composite by `change`.
  change Tendsto (fun k => ω (CompletelyPositiveMap.compression e (x k : H →L[ℂ] H))) atTop
    (𝓝 (ω (CompletelyPositiveMap.compression e (y : H →L[ℂ] H))))
  -- Each entry of the compression is a normal matrix-coefficient functional.
  have hmat : Tendsto
      (fun k => CStarMatrix.ofMatrixL.symm (CompletelyPositiveMap.compression e (x k : H →L[ℂ] H)))
      atTop (𝓝 (CStarMatrix.ofMatrixL.symm
        (CompletelyPositiveMap.compression e (y : H →L[ℂ] H)))) := by
    refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
    simpa only [CStarMatrix.ofMatrixL_symm_apply, CStarMatrix.ofMatrix_symm_apply,
      CompletelyPositiveMap.compression_apply, innerLinearMap_apply] using
      (M.isNormalFunctional_innerLinearMap (e i) (e j)).tendsto hmono hlim
  simpa only [Function.comp_def, ContinuousLinearEquiv.apply_symm_apply] using
    (((LinearMap.continuous_of_finiteDimensional ω).comp
      CStarMatrix.ofMatrixL.continuous).tendsto _).comp hmat

end VonNeumannAlgebra
