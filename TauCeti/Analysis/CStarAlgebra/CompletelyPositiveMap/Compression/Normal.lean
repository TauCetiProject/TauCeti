/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Trace
public import TauCeti.Analysis.CStarAlgebra.CompletelyPositiveMap.Matrix
public import TauCeti.Analysis.VonNeumannAlgebra.NormalFunctional

/-!
# Compressions of `B(H)` to matrices: normality and the trace formula

The compression `CompletelyPositiveMap.compression e : B(H) → M_n`, `T ↦ (⟪e i, T e j⟫)ᵢⱼ`, of a
finite family of vectors is completely positive, and unital for an orthonormal family. This file
proves that it is **normal**: on every von Neumann algebra `M ⊆ B(H)` its composite with any linear
functional on `M_n` preserves limits of increasing nets converging in the strong operator topology
(`VonNeumannAlgebra.isNormalFunctional_comp_compression`), since each entry is a
matrix-coefficient functional.

For an orthonormal basis `b` of a finite-dimensional subspace `K` (the range of a finite-rank
projection `P`), the compression by `b` is the matrix of `PTP` on `K`, and its normalized trace is
`Tr(TP) / Tr(P)`: the trace of `T` compressed to `K`, divided by `dim K`
(`CompletelyPositiveMap.normalizedTrace_compression_orthonormalBasis`).

## References

* AmenableTracesOnCStarAlgebras roadmap, §2.1 (compressions by isometries and by finite-rank
  projections, with their trace formulas).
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
  have hc (T : H →L[ℂ] H) : CompletelyPositiveMap.compression e T =
      CStarMatrix.ofMatrixL (fun i j => ⟪e i, T (e j)⟫_ℂ) := by
    ext i j
    rw [CompletelyPositiveMap.compression_apply]
    rfl
  have hentry (i j : n) : Tendsto (fun k => ⟪e i, (x k : H →L[ℂ] H) (e j)⟫_ℂ) atTop
      (𝓝 ⟪e i, (y : H →L[ℂ] H) (e j)⟫_ℂ) := by
    simpa only [innerLinearMap_apply] using
      (M.isNormalFunctional_innerLinearMap (e i) (e j)).tendsto hmono hlim
  have hmat := (CStarMatrix.ofMatrixL.continuous.tendsto _).comp
    (tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => hentry i j)
  change Tendsto (fun k => ω (CompletelyPositiveMap.compression e (x k : H →L[ℂ] H))) atTop
    (𝓝 (ω (CompletelyPositiveMap.compression e (y : H →L[ℂ] H))))
  simp only [hc]
  exact ((LinearMap.continuous_of_finiteDimensional ω).tendsto _).comp hmat

end VonNeumannAlgebra

namespace CompletelyPositiveMap

/-- **The trace formula for compressions by finite-rank projections.** For an orthonormal basis `b`
of a finite-dimensional subspace `K`, the normalized trace of the compression of `T` by `b` is the
trace of `T` compressed to `K`, divided by `dim K`: with `P` the orthogonal projection onto `K`,
this is `Tr(TP) / Tr(P)`. -/
theorem normalizedTrace_compression_orthonormalBasis (K : Submodule ℂ H) [FiniteDimensional ℂ K]
    (b : OrthonormalBasis n ℂ K) (T : H →L[ℂ] H) :
    CStarMatrix.normalizedTrace (compression (fun i => (b i : H)) T) =
      (Module.finrank ℂ K : ℂ)⁻¹ *
        LinearMap.trace ℂ K (K.orthogonalProjectionOnto ∘L T ∘L K.subtypeL : K →L[ℂ] K) := by
  rw [normalizedTrace_compression, LinearMap.trace_eq_sum_inner _ b,
    Module.finrank_eq_card_basis b.toBasis]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp

end CompletelyPositiveMap
