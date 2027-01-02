/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import TauCeti.Analysis.InnerProductSpace.Compression
public import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Projection
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import TauCeti.Analysis.Normed.Operator.Basic
import TauCeti.Analysis.Normed.Operator.Spectrum

/-!
# Resolvents of the compressions to finitely many coordinates

Let `G` be a bounded operator with `‖G‖ < 1` on a Hilbert space with a Hilbert basis `b`, indexed by
an arbitrary type. For a finite set `S` of indices let `P` be the coordinate projection
`b.projection S`, and let `PGP` be the compression `G.compression (b.projection S)`, an operator on
the whole space. This file studies the resolvents `(1 - PGP)⁻¹`.

In the coordinates indexed by `S` the operator `PGP` is the matrix `Γ = [⟪bᵢ, G bⱼ⟫]`,
`HilbertBasis.coordMatrix`. So the matrix `1 - Γ` is invertible, and the sesquilinear forms of the
resolvents are matrix expressions, `⟪d, (1 - PGP)⁻¹ P c⟫ = ∑ᵢ ⟪d, bᵢ⟫ ((1 - Γ)⁻¹ [⟪bⱼ, c⟫])ᵢ`. As
`S` exhausts the basis they converge to `⟪d, (1 - G)⁻¹ c⟫`, with a bound that is uniform in `S`.

For a basis indexed by `ℕ` and its initial segments, compressions to the Euclidean space of the
first coordinates are treated in
`TauCeti.Analysis.InnerProductSpace.HilbertBasis.FiniteSection.Basic`.

## Main definitions

* `HilbertBasis.coordMatrix`: the matrix `[⟪bᵢ, G bⱼ⟫]`, for `i` and `j` in a finite set.

## Main results

* `HilbertBasis.norm_compression_projection_le`: `‖PGP‖ ≤ ‖G‖`.
* `HilbertBasis.inner_ringInverse_one_sub_compression_projection`: the matrix form of the resolvent.
* `HilbertBasis.tendsto_inner_ringInverse_one_sub_compression_projection`: the convergence of the
  resolvents.
* `ContinuousOn.compression`, `Continuous.compression`: compressions depend continuously on the
  operator.

## References

* A. Böttcher and B. Silbermann, *Introduction to Large Truncated Toeplitz Matrices*,
  for the finite-section method.
-/

public section

open Filter Matrix
open scoped InnerProductSpace Ring Topology

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

section Continuity

variable {F X : Type*} [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace E]
  [CompleteSpace F] [TopologicalSpace X] {A : X → E →L[𝕜] E}

/-- The compressions of a continuous family of operators along a fixed map are continuous. -/
@[fun_prop]
theorem ContinuousOn.compression {s : Set X} (hA : ContinuousOn A s) (Y : F →L[𝕜] E) :
    ContinuousOn (fun x ↦ (A x).compression Y) s := by
  simp only [ContinuousLinearMap.compression_def]
  exact continuousOn_const.clm_comp (hA.clm_comp continuousOn_const)

/-- The compressions of a continuous family of operators along a fixed map are continuous. -/
@[fun_prop]
theorem Continuous.compression (hA : Continuous A) (Y : F →L[𝕜] E) :
    Continuous fun x ↦ (A x).compression Y :=
  continuousOn_univ.1 (hA.continuousOn.compression Y)

end Continuity

namespace HilbertBasis

variable {ι : Type*} (b : HilbertBasis ι 𝕜 E) (S : Finset ι) {G : E →L[𝕜] E}

/-- The matrix `[⟪bᵢ, G bⱼ⟫]` of an operator `G` on the basis vectors indexed by a finite set. -/
noncomputable def coordMatrix (G : E →L[𝕜] E) : Matrix S S 𝕜 :=
  Matrix.of fun i j ↦ ⟪b i, G (b j)⟫_𝕜

@[simp]
theorem coordMatrix_apply (G : E →L[𝕜] E) (i j : S) :
    b.coordMatrix S G i j = ⟪b i, G (b j)⟫_𝕜 := (rfl)

variable {b S}

private theorem inner_linearCombination (y : S → 𝕜) (i : S) :
    ⟪b i, Fintype.linearCombination 𝕜 (fun i : S ↦ b i) y⟫_𝕜 = y i := by
  rw [Fintype.linearCombination_apply]
  exact (b.orthonormal.comp _ Subtype.val_injective).inner_right_fintype y i

private theorem projection_eq_linearCombination (z : E) :
    b.projection S z = Fintype.linearCombination 𝕜 (fun i : S ↦ b i) fun i ↦ ⟪b i, z⟫_𝕜 := by
  rw [b.projection_eq_sum, Fintype.linearCombination_apply, ← Finset.sum_coe_sort]

private theorem projection_linearCombination (y : S → 𝕜) :
    b.projection S (Fintype.linearCombination 𝕜 (fun i : S ↦ b i) y) =
      Fintype.linearCombination 𝕜 (fun i : S ↦ b i) y := by
  simp only [projection_eq_linearCombination, inner_linearCombination]

variable [CompleteSpace E]

variable (b) in
/-- Compressing along a coordinate projection does not increase the operator norm. -/
theorem norm_compression_projection_le (s : Set ι) (G : E →L[𝕜] E) :
    ‖G.compression (b.projection s)‖ ≤ ‖G‖ :=
  (G.norm_compression_le _).trans <| mul_le_of_le_one_left (norm_nonneg G) <|
    pow_le_one₀ (norm_nonneg _) (b.norm_projection_le _)

variable (b) in
/-- If `‖G‖ < 1`, then `1 - PGP` is invertible for every coordinate projection `P`. -/
theorem isUnit_one_sub_compression_projection (s : Set ι) (hG : ‖G‖ < 1) :
    IsUnit (1 - G.compression (b.projection s)) :=
  isUnit_one_sub_of_norm_lt_one ((b.norm_compression_projection_le s G).trans_lt hG)

variable (b) in
/-- The resolvents `(1 - PGP)⁻¹` are bounded uniformly in the coordinate projection `P`. -/
theorem norm_ringInverse_one_sub_compression_projection_le (s : Set ι) (hG : ‖G‖ < 1) :
    ‖(1 - G.compression (b.projection s))⁻¹ʳ‖ ≤ (1 - ‖G‖)⁻¹ := by
  simpa [ContinuousLinearMap.ringInverse_eq_inverse] using
    ContinuousLinearMap.norm_inverse_one_sub_le (b.norm_compression_projection_le s G) hG

variable (b) in
/-- The sesquilinear forms of the resolvents `(1 - PGP)⁻¹` are bounded uniformly in the coordinate
projection `P`. -/
theorem norm_inner_ringInverse_one_sub_compression_projection_le (s : Set ι) (hG : ‖G‖ < 1)
    (c d : E) :
    ‖⟪d, (1 - G.compression (b.projection s))⁻¹ʳ (b.projection s c)⟫_𝕜‖ ≤
      ‖d‖ * ((1 - ‖G‖)⁻¹ * ‖c‖) :=
  (norm_inner_le_norm _ _).trans <| by
    gcongr
    exact ((1 - G.compression (b.projection s))⁻¹ʳ).le_of_opNorm_le_of_le
      (b.norm_ringInverse_one_sub_compression_projection_le s hG) (b.norm_projection_apply_le s c)

/-- In the basis indexed by `S`, the operator `1 - PGP` is the matrix `1 - Γ`. -/
private theorem one_sub_compression_linearCombination [DecidableEq ι] (y : S → 𝕜) :
    (1 - G.compression (b.projection S)) (Fintype.linearCombination 𝕜 (fun i : S ↦ b i) y) =
      Fintype.linearCombination 𝕜 (fun i : S ↦ b i) ((1 - b.coordMatrix S G) *ᵥ y) := by
  have hG (i : S) : ⟪b i, G (Fintype.linearCombination 𝕜 (fun i : S ↦ b i) y)⟫_𝕜 =
      (b.coordMatrix S G *ᵥ y) i := by
    simp only [Fintype.linearCombination_apply, map_sum, map_smul, inner_sum, inner_smul_right,
      mulVec, dotProduct, coordMatrix_apply, mul_comm]
  have hC : G.compression (b.projection S) (Fintype.linearCombination 𝕜 (fun i : S ↦ b i) y) =
      Fintype.linearCombination 𝕜 (fun i : S ↦ b i) (b.coordMatrix S G *ᵥ y) := by
    rw [ContinuousLinearMap.compression_apply, b.adjoint_projection, projection_linearCombination]
    simp only [projection_eq_linearCombination, hG]
  rw [sub_apply, one_apply_eq_self, hC, sub_mulVec, one_mulVec, map_sub]

variable (b S) in
/-- If `‖G‖ < 1`, then the matrix `1 - Γ` with `Γ = [⟪bᵢ, G bⱼ⟫]` is invertible. -/
theorem isUnit_det_one_sub_coordMatrix [DecidableEq ι] (hG : ‖G‖ < 1) :
    IsUnit (1 - b.coordMatrix S G).det := by
  refine isUnit_iff_ne_zero.2 fun h ↦ ?_
  obtain ⟨y, hy, hy0⟩ := exists_mulVec_eq_zero_iff.2 h
  set z := Fintype.linearCombination 𝕜 (fun i : S ↦ b i) y with hz
  have h0 : (1 - G.compression (b.projection S)) z = 0 := by
    rw [one_sub_compression_linearCombination, hy0, map_zero]
  have hz0 : z = 0 := (ContinuousLinearMap.ringInverse_apply_apply
    (b.isUnit_one_sub_compression_projection S hG) z).symm.trans (by rw [h0, map_zero])
  refine hy (funext fun i ↦ ?_)
  rw [← inner_linearCombination (b := b) y i, ← hz, hz0, inner_zero_right, Pi.zero_apply]

variable (b S) in
/-- The sesquilinear form `⟪d, (1 - PGP)⁻¹ P c⟫` of the resolvent of a compression is the matrix
expression `∑ᵢ ⟪d, bᵢ⟫ ((1 - Γ)⁻¹ [⟪bⱼ, c⟫])ᵢ` in the coordinates indexed by `S`, where
`Γ = [⟪bᵢ, G bⱼ⟫]`. -/
theorem inner_ringInverse_one_sub_compression_projection [DecidableEq ι] (hG : ‖G‖ < 1) (c d : E) :
    ⟪d, (1 - G.compression (b.projection S))⁻¹ʳ (b.projection S c)⟫_𝕜 =
      (fun i : S ↦ ⟪d, b i⟫_𝕜) ⬝ᵥ
        ((1 - b.coordMatrix S G)⁻¹ *ᵥ fun i : S ↦ ⟪b i, c⟫_𝕜) := by
  set y := (1 - b.coordMatrix S G)⁻¹ *ᵥ fun i : S ↦ ⟪b i, c⟫_𝕜 with hy
  have h1 : (1 - G.compression (b.projection S))
      (Fintype.linearCombination 𝕜 (fun i : S ↦ b i) y) = b.projection S c := by
    rw [one_sub_compression_linearCombination, hy, mulVec_mulVec,
      mul_nonsing_inv _ (b.isUnit_det_one_sub_coordMatrix S hG), one_mulVec,
      projection_eq_linearCombination]
  rw [← h1, ContinuousLinearMap.ringInverse_apply_apply
    (b.isUnit_one_sub_compression_projection S hG), Fintype.linearCombination_apply]
  simp only [inner_sum, inner_smul_right, dotProduct, mul_comm]

variable (b) in
/-- As `S` exhausts the basis, the sesquilinear forms `⟪d, (1 - PGP)⁻¹ P c⟫` of the resolvents of
the compressions converge to that of `(1 - G)⁻¹`. -/
theorem tendsto_inner_ringInverse_one_sub_compression_projection (hG : ‖G‖ < 1) (c d : E) :
    Tendsto (fun S : Finset ι ↦
      ⟪d, (1 - G.compression (b.projection S))⁻¹ʳ (b.projection S c)⟫_𝕜)
      atTop (𝓝 ⟪d, (1 - G)⁻¹ʳ c⟫_𝕜) := by
  set ψ := (1 - G)⁻¹ʳ c
  have hP (x : E) : Tendsto (fun S : Finset ι ↦ b.projection S x) atTop (𝓝 x) :=
    b.tendsto_projection_apply tendsto_id x
  have hψ : ψ - G ψ = c :=
    ContinuousLinearMap.apply_ringInverse_apply (isUnit_one_sub_of_norm_lt_one hG) c
  -- The compressions converge to `G` on `ψ`.
  have hC : Tendsto (fun S : Finset ι ↦ G.compression (b.projection S) ψ) atTop (𝓝 (G ψ)) := by
    simp only [ContinuousLinearMap.compression_apply, b.adjoint_projection]
    exact ContinuousLinearMap.tendsto_apply_of_eventually_norm_le
      (.of_forall fun S ↦ b.norm_projection_le _) (hP (G ψ))
      ((G.continuous.tendsto ψ).comp (hP ψ))
  -- The error is the resolvent applied to the residual `P c - (1 - PGP) ψ`.
  have hres : Tendsto (fun S : Finset ι ↦ b.projection S c - (ψ - G.compression (b.projection S) ψ))
      atTop (𝓝 0) := by
    simpa [hψ] using (hP c).sub (hC.const_sub ψ)
  have heq (S : Finset ι) : (1 - G.compression (b.projection S))⁻¹ʳ (b.projection S c) - ψ =
      (1 - G.compression (b.projection S))⁻¹ʳ
        (b.projection S c - (ψ - G.compression (b.projection S) ψ)) := by
    have h : (1 - G.compression (b.projection S))⁻¹ʳ (ψ - G.compression (b.projection S) ψ) = ψ :=
      ContinuousLinearMap.ringInverse_apply_apply (b.isUnit_one_sub_compression_projection S hG) ψ
    rw [map_sub _ (b.projection S c), h]
  have herr : Tendsto (fun S : Finset ι ↦
      (1 - G.compression (b.projection S))⁻¹ʳ (b.projection S c) - ψ) atTop (𝓝 0) := by
    simp only [heq]
    exact ContinuousLinearMap.tendsto_apply_of_eventually_norm_le (z := 0) (w := 0)
      (.of_forall fun S ↦ b.norm_ringInverse_one_sub_compression_projection_le S hG)
      (by simp only [map_zero, tendsto_const_nhds]) hres
  exact tendsto_const_nhds.inner (tendsto_sub_nhds_zero_iff.1 herr)

end HilbertBasis
