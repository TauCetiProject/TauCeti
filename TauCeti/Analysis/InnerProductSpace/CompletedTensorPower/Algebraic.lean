/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin Cheng Guu
-/
module

public import TauCeti.Analysis.InnerProductSpace.CompletedTensorPower
public import TauCeti.Analysis.InnerProductSpace.TensorProduct.Completion.Equiv
public import TauCeti.LinearAlgebra.PiTensorProduct.Fin

/-!
# Algebraic embeddings and factor identifications of completed tensor grades

The iterated algebraic Hilbert tensor product embeds isometrically and densely into each
completed tensor grade. The initial and final factor identifications preserve elementary
factor order. Degree one is the completion of the one-particle space; degree two is its
completed binary tensor product, without a completeness assumption on that space.

Prepared with assistance: aided by Muse Spark and Codex.
-/

public section

noncomputable section

open UniformSpace
open scoped TensorProduct InnerProductSpace

namespace TauCeti.CompletedTensorPower

universe u v

private structure AlgebraicData (𝕜 : Type u) [RCLike 𝕜] : Type (max u v + 1) where
  carrier : Type (max u v)
  [normedAddCommGroup : NormedAddCommGroup carrier]
  [innerProductSpace : InnerProductSpace 𝕜 carrier]

attribute [local instance] AlgebraicData.normedAddCommGroup AlgebraicData.innerProductSpace

private def algebraicData (𝕜 : Type u) (H : Type v) [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] : ℕ → AlgebraicData.{u, v} 𝕜
  | 0 => ⟨CompletedTensorPower 𝕜 H 0⟩
  | n + 1 =>
    let previous := algebraicData 𝕜 H n
    ⟨H ⊗[𝕜] previous.carrier⟩

private def AlgebraicPower (𝕜 : Type u) (H : Type v) [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] (n : ℕ) : Type (max u v) :=
  (algebraicData 𝕜 H n).carrier

@[no_expose]
private instance algebraicNormedAddCommGroup {𝕜 : Type u} {H : Type v} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] (n : ℕ) :
    NormedAddCommGroup (AlgebraicPower 𝕜 H n) :=
  (algebraicData 𝕜 H n).normedAddCommGroup

@[no_expose]
private instance algebraicInnerProductSpace {𝕜 : Type u} {H : Type v} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] (n : ℕ) :
    InnerProductSpace 𝕜 (AlgebraicPower 𝕜 H n) :=
  (algebraicData 𝕜 H n).innerProductSpace

variable (𝕜 : Type u) (H : Type v) [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

private def algebraicInclusion : (n : ℕ) →
    AlgebraicPower 𝕜 H n →ₗᵢ[𝕜] CompletedTensorPower 𝕜 H n
  | 0 => LinearIsometry.id
  | n + 1 => (succEquiv 𝕜 H n).symm.toLinearIsometry.comp
      (Completion.toComplₗᵢ.comp
        ((algebraicInclusion n).lTensor H))

private def algebraicEquiv : (n : ℕ) →
    AlgebraicPower 𝕜 H n ≃ₗ[𝕜] ⨂[𝕜] _ : Fin n, H
  | 0 => (zeroEquiv 𝕜 H).toLinearEquiv.trans
      (PiTensorProduct.isEmptyEquiv (Fin 0)).symm
  | n + 1 => ((algebraicEquiv n).lTensor H).trans
      (PiTensorProduct.finConsEquiv 𝕜 (fun _ : Fin (n + 1) => H))

private def algebraicTprod : (n : ℕ) → (Fin n → H) → AlgebraicPower 𝕜 H n
  | 0, _ => (zeroEquiv 𝕜 H).symm 1
  | n + 1, f => (LinearIsometryEquiv.refl 𝕜 (AlgebraicPower 𝕜 H (n + 1))).symm
      (f 0 ⊗ₜ[𝕜] algebraicTprod n (fun i => f i.succ))

private theorem algebraicEquiv_tprod (n : ℕ) (f : Fin n → H) :
    algebraicEquiv 𝕜 H n (algebraicTprod 𝕜 H n f) = ⨂ₜ[𝕜] i, f i := by
  induction n with
  | zero =>
    apply (PiTensorProduct.isEmptyEquiv (Fin 0)).injective
    dsimp only [algebraicEquiv, algebraicTprod]
    -- Restricted unfolding leaves the composition under bundled-map coercions, so
    -- `trans_apply` needs definitional matching to expose the two applications.
    erw [LinearEquiv.trans_apply]
    have he : (zeroEquiv 𝕜 H).toLinearEquiv ((zeroEquiv 𝕜 H).symm 1) = 1 :=
      (zeroEquiv 𝕜 H).apply_symm_apply 1
    -- The goal uses the isometry coercion, while `he` uses `toLinearEquiv`;
    -- these applications are definitionally equal but not syntactically identical.
    erw [he]
    simp
  | succ n ih =>
    -- The recursive carrier at successor degree is the ordinary binary tensor product.
    change ((algebraicEquiv 𝕜 H n).lTensor H).trans
      (PiTensorProduct.finConsEquiv 𝕜 (fun _ : Fin (n + 1) => H))
      (f 0 ⊗ₜ[𝕜] algebraicTprod 𝕜 H n (fun i => f i.succ)) = _
    simp only [LinearEquiv.trans_apply, LinearEquiv.lTensor_tmul, ih,
      PiTensorProduct.finConsEquiv_tmul]
    rw [← Fin.tail_def, Fin.cons_self_tail]

private theorem inner_algebraicTprod (n : ℕ) (f g : Fin n → H) :
    ⟪algebraicTprod 𝕜 H n f, algebraicTprod 𝕜 H n g⟫_𝕜 =
      ∏ i, ⟪f i, g i⟫_𝕜 := by
  induction n with
  | zero =>
    -- Degree zero uses the existing scalar isometry for its Hilbert structure.
    change ⟪(zeroEquiv 𝕜 H).symm 1, (zeroEquiv 𝕜 H).symm 1⟫_𝕜 = 1
    rw [LinearIsometryEquiv.inner_map_map]
    simp
  | succ n ih =>
    -- Unfolding one recursive grade exposes the tensor inner-product computation.
    change ⟪f 0 ⊗ₜ[𝕜] algebraicTprod 𝕜 H n (fun i => f i.succ),
      g 0 ⊗ₜ[𝕜] algebraicTprod 𝕜 H n (fun i => g i.succ)⟫_𝕜 = _
    rw [TensorProduct.inner_tmul, ih, Fin.prod_univ_succ]

private theorem denseRange_algebraicInclusion (n : ℕ) :
    DenseRange (algebraicInclusion 𝕜 H n) := by
  induction n with
  | zero => exact denseRange_id
  | succ n ih =>
    have hf : DenseRange ((algebraicInclusion 𝕜 H n).lTensor H) := by
      simpa only [← LinearIsometry.toContinuousLinearMap_lTensor,
        LinearIsometry.coe_toContinuousLinearMap] using
        ContinuousLinearMap.denseRange_lTensor H
          (g := (algebraicInclusion 𝕜 H n).toContinuousLinearMap) ih
    exact (succEquiv 𝕜 H n).symm.surjective.denseRange.comp
      (Completion.denseRange_coe.comp hf (Completion.continuous_coe _))
      (succEquiv 𝕜 H n).symm.continuous

/-- The algebraic tensor power embeds in the completed Hilbert tensor grade through its
canonical iterated tensor product identification. -/
def algebraicEmbedding (n : ℕ) :
    (⨂[𝕜] _ : Fin n, H) →ₗ[𝕜] CompletedTensorPower 𝕜 H n :=
  (algebraicInclusion 𝕜 H n).toLinearMap.comp (algebraicEquiv 𝕜 H n).symm.toLinearMap

/-- The canonical algebraic tensor embedding is injective in every degree. -/
theorem algebraicEmbedding_injective (n : ℕ) :
    Function.Injective (algebraicEmbedding 𝕜 H n) :=
  (algebraicInclusion 𝕜 H n).injective.comp (algebraicEquiv 𝕜 H n).symm.injective

/-- The canonical algebraic tensor embedding has dense range in every completed grade. -/
theorem denseRange_algebraicEmbedding (n : ℕ) :
    DenseRange (algebraicEmbedding 𝕜 H n) :=
  (denseRange_algebraicInclusion 𝕜 H n).comp
    (algebraicEquiv 𝕜 H n).symm.surjective.denseRange
    (algebraicInclusion 𝕜 H n).continuous

private theorem algebraicEmbedding_tprod (n : ℕ) (f : Fin n → H) :
    algebraicEmbedding 𝕜 H n (⨂ₜ[𝕜] i, f i) =
      algebraicInclusion 𝕜 H n (algebraicTprod 𝕜 H n f) := by
  rw [← algebraicEquiv_tprod 𝕜 H n f]
  simp [algebraicEmbedding]

/-- Inner products of embedded elementary tensors are the products of the factor inner products. -/
@[simp]
theorem inner_algebraicEmbedding_tprod (n : ℕ) (f g : Fin n → H) :
    ⟪algebraicEmbedding 𝕜 H n (⨂ₜ[𝕜] i, f i),
      algebraicEmbedding 𝕜 H n (⨂ₜ[𝕜] i, g i)⟫_𝕜 = ∏ i, ⟪f i, g i⟫_𝕜 := by
  rw [algebraicEmbedding_tprod, algebraicEmbedding_tprod,
    LinearIsometry.inner_map_map, inner_algebraicTprod]

/-- Splitting off the final factor identifies the existing left-recursive grade
with the completion of the previous grade tensored on the right by `H`. -/
def rightSuccEquiv : (n : ℕ) → CompletedTensorPower 𝕜 H (n + 1) ≃ₗᵢ[𝕜]
    Completion (CompletedTensorPower 𝕜 H n ⊗[𝕜] H)
  | 0 => (succEquiv 𝕜 H 0).trans
      (TensorProduct.commIsometry 𝕜 H (CompletedTensorPower 𝕜 H 0)).completion
  | n + 1 => (succEquiv 𝕜 H (n + 1)).trans
      ((((rightSuccEquiv n).lTensor H).completion).trans
        ((TensorProduct.assocIsometryCompletion 𝕜 H (CompletedTensorPower 𝕜 H n) H).symm.trans
          ((succEquiv 𝕜 H n).symm.rTensor H).completion))

/-- The degree-zero embedding agrees with the canonical scalar algebraic tensor identification. -/
@[simp]
theorem zeroEquiv_algebraicEmbedding (x : ⨂[𝕜] _ : Fin 0, H) :
    zeroEquiv 𝕜 H (algebraicEmbedding 𝕜 H 0 x) = PiTensorProduct.isEmptyEquiv (Fin 0) x := by
  dsimp only [algebraicEmbedding, algebraicInclusion, algebraicEquiv]
  -- Restricted unfolding retains the bundled equivalence-to-linear-map coercion;
  -- `comp_apply` needs definitional matching to expose this composition.
  erw [LinearMap.comp_apply]
  -- Unfolding degree zero exposes inverse cancellation of the scalar equivalence.
  change (zeroEquiv 𝕜 H)
    (((zeroEquiv 𝕜 H).toLinearEquiv.trans
      (PiTensorProduct.isEmptyEquiv (Fin 0)).symm).symm x) = _
  -- The outer isometry application hides the inverse composite behind its coercion;
  -- definitional matching exposes the `LinearEquiv.symm_trans_apply` form.
  erw [LinearEquiv.symm_trans_apply]
  exact (zeroEquiv 𝕜 H).apply_symm_apply _

/-- Splitting off the first elementary factor commutes with the canonical completed embedding. -/
@[simp]
theorem succEquiv_algebraicEmbedding_tprod (n : ℕ) (f : Fin (n + 1) → H) :
    succEquiv 𝕜 H n (algebraicEmbedding 𝕜 H (n + 1) (⨂ₜ[𝕜] i, f i)) =
      ((f 0 ⊗ₜ[𝕜] algebraicEmbedding 𝕜 H n (⨂ₜ[𝕜] i, f i.succ) :
        H ⊗[𝕜] CompletedTensorPower 𝕜 H n) : Completion _) := by
  rw [algebraicEmbedding_tprod, algebraicEmbedding_tprod]
  -- The successor embedding is the completion of the tensor lift of its predecessor.
  change (succEquiv 𝕜 H n) ((succEquiv 𝕜 H n).symm
    (((algebraicInclusion 𝕜 H n).lTensor H)
      (f 0 ⊗ₜ[𝕜] algebraicTprod 𝕜 H n (fun i => f i.succ)) : Completion _)) = _
  rw [LinearIsometryEquiv.apply_symm_apply]
  simp only [LinearIsometry.lTensor_apply, LinearMap.lTensor_tmul,
    LinearIsometry.coe_toLinearMap]

/-- In degree one the right-successor identification is the completed flip. -/
@[simp]
theorem rightSuccEquiv_zero_tmul (x : H) (y : CompletedTensorPower 𝕜 H 0) :
    rightSuccEquiv 𝕜 H 0 ((succEquiv 𝕜 H 0).symm
      ((x ⊗ₜ[𝕜] y : H ⊗[𝕜] CompletedTensorPower 𝕜 H 0) : Completion _)) =
      ((y ⊗ₜ[𝕜] x : CompletedTensorPower 𝕜 H 0 ⊗[𝕜] H) : Completion _) := by
  simp [rightSuccEquiv]

/-- Splitting off the final factor agrees with the inverse completed associator
on elementary tensors of the first, middle and final factors. -/
@[simp]
theorem rightSuccEquiv_succ_tmul (n : ℕ) (x : H)
    (y : CompletedTensorPower 𝕜 H n) (z : H) :
    rightSuccEquiv 𝕜 H (n + 1) ((succEquiv 𝕜 H (n + 1)).symm
      ((x ⊗ₜ[𝕜] (rightSuccEquiv 𝕜 H n).symm
        ((y ⊗ₜ[𝕜] z : CompletedTensorPower 𝕜 H n ⊗[𝕜] H) : Completion _) :
        H ⊗[𝕜] CompletedTensorPower 𝕜 H (n + 1)) : Completion _)) =
      (((succEquiv 𝕜 H n).symm
        ((x ⊗ₜ[𝕜] y : H ⊗[𝕜] CompletedTensorPower 𝕜 H n) : Completion _) ⊗ₜ[𝕜] z :
          CompletedTensorPower 𝕜 H (n + 1) ⊗[𝕜] H) : Completion _) := by
  simp [rightSuccEquiv, TensorProduct.assocIsometryCompletion_symm_coe_tmul]

/-- The first tensor grade is canonically the completion of the one-particle space,
without assuming that the one-particle space is complete. -/
def oneCompletionEquiv : CompletedTensorPower 𝕜 H 1 ≃ₗᵢ[𝕜] Completion H :=
  (succEquiv 𝕜 H 0).trans
    (((zeroEquiv 𝕜 H).lTensor H).completion.trans (TensorProduct.ridIsometry 𝕜 H).completion)

private theorem completion_lTensor_coe_tmul {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
    (e : E ≃ₗᵢ[𝕜] F) (x : H) (y : E) :
    (e.lTensor H).completion ((x ⊗ₜ[𝕜] y : H ⊗[𝕜] E) : Completion _) =
      ((x ⊗ₜ[𝕜] e y : H ⊗[𝕜] F) : Completion _) := by
  simp only [LinearIsometryEquiv.completion_apply_coe, LinearIsometryEquiv.lTensor_apply,
    LinearEquiv.lTensor_tmul, LinearIsometryEquiv.coe_toLinearEquiv]

/-- The first-grade completion identification sends a single elementary factor
into the canonical completion of the one-particle space. -/
@[simp]
theorem oneCompletionEquiv_algebraicEmbedding_tprod (f : Fin 1 → H) :
    oneCompletionEquiv 𝕜 H (algebraicEmbedding 𝕜 H 1 (⨂ₜ[𝕜] i, f i)) =
      (f 0 : Completion H) := by
  simp only [oneCompletionEquiv, LinearIsometryEquiv.trans_apply,
    succEquiv_algebraicEmbedding_tprod, completion_lTensor_coe_tmul]
  simp [zeroEquiv_algebraicEmbedding]

/-- The second grade is canonically the completed binary Hilbert tensor product,
including when the one-particle space is not complete. -/
def twoEquiv : CompletedTensorPower 𝕜 H 2 ≃ₗᵢ[𝕜] Completion (H ⊗[𝕜] H) :=
  (succEquiv 𝕜 H 1).trans
    (((oneCompletionEquiv 𝕜 H).lTensor H).completion.trans
      (TensorProduct.completionRightIsometry 𝕜 H H).symm)

/-- For complete `H`, the first completed tensor grade is canonically isometric to `H`,
using the existing completed right scalar identification. -/
def oneEquiv [CompleteSpace H] : CompletedTensorPower 𝕜 H 1 ≃ₗᵢ[𝕜] H :=
  (succEquiv 𝕜 H 0).trans
    (((zeroEquiv 𝕜 H).lTensor H).completion.trans (TensorProduct.ridIsometryCompletion 𝕜 H))

/-- The first-grade identification sends an embedded elementary tensor to its single factor. -/
@[simp]
theorem oneEquiv_algebraicEmbedding_tprod [CompleteSpace H] (f : Fin 1 → H) :
    oneEquiv 𝕜 H (algebraicEmbedding 𝕜 H 1 (⨂ₜ[𝕜] i, f i)) = f 0 := by
  simp [oneEquiv, succEquiv_algebraicEmbedding_tprod,
    TensorProduct.ridIsometryCompletion_tmul, zeroEquiv_algebraicEmbedding]

/-- The second-grade identification sends an embedded elementary tensor to its binary tensor. -/
@[simp]
theorem twoEquiv_algebraicEmbedding_tprod (f : Fin 2 → H) :
    twoEquiv 𝕜 H (algebraicEmbedding 𝕜 H 2 (⨂ₜ[𝕜] i, f i)) =
      ((f 0 ⊗ₜ[𝕜] f 1 : H ⊗[𝕜] H) : Completion _) := by
  simp only [twoEquiv, LinearIsometryEquiv.trans_apply,
    succEquiv_algebraicEmbedding_tprod, completion_lTensor_coe_tmul,
    oneCompletionEquiv_algebraicEmbedding_tprod]
  exact TensorProduct.completionRightIsometry_symm_coe_tmul (f 0) (f 1)

/-- Splitting off the final factor of an embedded elementary tensor preserves the
increasing order of all preceding factors. -/
@[simp]
theorem rightSuccEquiv_algebraicEmbedding_tprod (n : ℕ) (f : Fin (n + 1) → H) :
    rightSuccEquiv 𝕜 H n (algebraicEmbedding 𝕜 H (n + 1) (⨂ₜ[𝕜] i, f i)) =
      ((algebraicEmbedding 𝕜 H n (⨂ₜ[𝕜] i, f i.castSucc) ⊗ₜ[𝕜] f (Fin.last n) :
        CompletedTensorPower 𝕜 H n ⊗[𝕜] H) : Completion _) := by
  have firstSplit (m : ℕ) (g : Fin (m + 1) → H) :
      algebraicEmbedding 𝕜 H (m + 1) (⨂ₜ[𝕜] i, g i) =
        (succEquiv 𝕜 H m).symm
          ((g 0 ⊗ₜ[𝕜] algebraicEmbedding 𝕜 H m (⨂ₜ[𝕜] i, g i.succ) :
            H ⊗[𝕜] CompletedTensorPower 𝕜 H m) : Completion _) := by
    apply (succEquiv 𝕜 H m).injective
    rw [succEquiv_algebraicEmbedding_tprod, LinearIsometryEquiv.apply_symm_apply]
  induction n with
  | zero =>
    have he : (fun i : Fin 0 => f i.succ) = (fun i : Fin 0 => f i.castSucc) :=
      funext fun i => Fin.elim0 i
    rw [firstSplit 0 f, rightSuccEquiv_zero_tmul]
    simp only [he, Fin.last_zero]
  | succ n ih =>
    have ht : algebraicEmbedding 𝕜 H (n + 1) (⨂ₜ[𝕜] i, f i.succ) =
        (rightSuccEquiv 𝕜 H n).symm
          ((algebraicEmbedding 𝕜 H n (⨂ₜ[𝕜] i, f i.castSucc.succ) ⊗ₜ[𝕜]
            f (Fin.last (n + 1)) : CompletedTensorPower 𝕜 H n ⊗[𝕜] H) : Completion _) := by
      apply (rightSuccEquiv 𝕜 H n).injective
      rw [LinearIsometryEquiv.apply_symm_apply]
      simpa only [Fin.succ_last] using ih (fun i => f i.succ)
    -- The step lemma handles the completed associator without unfolding its composite.
    rw [firstSplit (n + 1) f, ht, rightSuccEquiv_succ_tmul]
    have h := firstSplit n (fun i => f i.castSucc)
    simp only [Fin.castSucc_succ, Fin.castSucc_zero] at h
    rw [← h]

end TauCeti.CompletedTensorPower
