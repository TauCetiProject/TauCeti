/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin Cheng Guu
-/
module

public import TauCeti.Analysis.InnerProductSpace.CompletedTensorPower
public import TauCeti.Analysis.InnerProductSpace.TensorProduct.Completion.Equiv
public import TauCeti.RepresentationTheory.Symmetric.TensorAction.Basic

/-!
# Permutations of completed Hilbert tensor powers

The algebraic tensor power is identified with an iterated, uncompleted Hilbert tensor product.
Its canonical inclusion into the completed grade is isometric and dense. This supplies the
algebraic domain for the permutation extension required by OperatorAlgebraDynamics D8.
The index action uses inverse precomposition, as in `PiTensorProduct.reindexRepresentation`.
The binary flip identification does not require completeness of the one-particle space.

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
        ((TensorProduct.mapIsometry (LinearIsometry.id : H →ₗᵢ[𝕜] H)
          (algebraicInclusion n)).comp
          (LinearIsometryEquiv.refl 𝕜 (AlgebraicPower 𝕜 H (n + 1))).toLinearIsometry))

private def algebraicEquiv : (n : ℕ) →
    AlgebraicPower 𝕜 H n ≃ₗ[𝕜] ⨂[𝕜] _ : Fin n, H
  | 0 => (zeroEquiv 𝕜 H).toLinearEquiv.trans
      (PiTensorProduct.isEmptyEquiv (Fin 0)).symm
  | n + 1 => (LinearIsometryEquiv.refl 𝕜 (AlgebraicPower 𝕜 H (n + 1))).toLinearEquiv.trans
      ((TensorProduct.congr
        (PiTensorProduct.subsingletonEquiv (R := 𝕜) (s := fun _ : Fin 1 => H) 0).symm
        (algebraicEquiv n)).trans
        ((PiTensorProduct.tmulEquiv 𝕜 H).trans
          (PiTensorProduct.reindex 𝕜 (fun _ : Fin 1 ⊕ Fin n => H)
            (finSumFinEquiv.trans (finCongr (Nat.one_add n))))))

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
    erw [LinearEquiv.trans_apply]
    have he : (zeroEquiv 𝕜 H).toLinearEquiv ((zeroEquiv 𝕜 H).symm 1) = 1 :=
      (zeroEquiv 𝕜 H).apply_symm_apply 1
    erw [he]
    simp
  | succ n ih =>
    change ((TensorProduct.congr
      (PiTensorProduct.subsingletonEquiv (R := 𝕜) (s := fun _ : Fin 1 => H) 0).symm
      (algebraicEquiv 𝕜 H n)).trans
      ((PiTensorProduct.tmulEquiv 𝕜 H).trans
        (PiTensorProduct.reindex 𝕜 (fun _ : Fin 1 ⊕ Fin n => H)
            (finSumFinEquiv.trans (finCongr (Nat.one_add n))))))
      (f 0 ⊗ₜ[𝕜] algebraicTprod 𝕜 H n (fun i => f i.succ)) = _
    simp only [LinearEquiv.trans_apply,
      TensorProduct.congr_tmul, ih, PiTensorProduct.subsingletonEquiv_symm_apply',
      PiTensorProduct.tmulEquiv_apply, PiTensorProduct.reindex_tprod]
    congr 1
    funext i
    obtain ⟨a, rfl⟩ := (finSumFinEquiv.trans (finCongr (Nat.one_add n))).surjective i
    simp only [Equiv.symm_apply_apply]
    cases a with
    | inl j =>
      have he : (finSumFinEquiv.trans (finCongr (Nat.one_add n))) (Sum.inl j) = 0 := by
        apply Fin.ext
        simp
      simp [he]
    | inr j =>
      have he : (finSumFinEquiv.trans (finCongr (Nat.one_add n))) (Sum.inr j) = j.succ := by
        apply Fin.ext
        simp
      simp [he]

private theorem inner_algebraicTprod (n : ℕ) (f g : Fin n → H) :
    ⟪algebraicTprod 𝕜 H n f, algebraicTprod 𝕜 H n g⟫_𝕜 =
      ∏ i, ⟪f i, g i⟫_𝕜 := by
  induction n with
  | zero =>
    change ⟪(zeroEquiv 𝕜 H).symm 1, (zeroEquiv 𝕜 H).symm 1⟫_𝕜 = 1
    rw [LinearIsometryEquiv.inner_map_map]
    simp
  | succ n ih =>
    change ⟪f 0 ⊗ₜ[𝕜] algebraicTprod 𝕜 H n (fun i => f i.succ),
      g 0 ⊗ₜ[𝕜] algebraicTprod 𝕜 H n (fun i => g i.succ)⟫_𝕜 = _
    rw [TensorProduct.inner_tmul, ih, Fin.prod_univ_succ]

private theorem denseRange_algebraicInclusion (n : ℕ) :
    DenseRange (algebraicInclusion 𝕜 H n) := by
  induction n with
  | zero => exact denseRange_id
  | succ n ih =>
    let f := TensorProduct.mapIsometry (LinearIsometry.id : H →ₗᵢ[𝕜] H)
      (algebraicInclusion 𝕜 H n)
    have hf : DenseRange f := by
      change DenseRange f.toContinuousLinearMap
      dsimp only [f]
      rw [TensorProduct.toContinuousLinearMap_mapIsometry]
      exact (TensorProduct.denseRange_mapL
          (f := (LinearIsometry.id : H →ₗᵢ[𝕜] H).toContinuousLinearMap)
          (g := (algebraicInclusion 𝕜 H n).toContinuousLinearMap) denseRange_id ih)
    exact (succEquiv 𝕜 H n).symm.surjective.denseRange.comp
      (Completion.denseRange_coe.comp
        (hf.comp
          (LinearIsometryEquiv.refl 𝕜 (AlgebraicPower 𝕜 H (n + 1))).surjective.denseRange
          f.continuous)
        (Completion.continuous_coe _)) (succEquiv 𝕜 H n).symm.continuous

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
theorem inner_algebraicEmbedding_tprod (n : ℕ) (f g : Fin n → H) :
    ⟪algebraicEmbedding 𝕜 H n (⨂ₜ[𝕜] i, f i),
      algebraicEmbedding 𝕜 H n (⨂ₜ[𝕜] i, g i)⟫_𝕜 = ∏ i, ⟪f i, g i⟫_𝕜 := by
  rw [algebraicEmbedding_tprod, algebraicEmbedding_tprod,
    LinearIsometry.inner_map_map, inner_algebraicTprod]

/-- Permuting the algebraic factors preserves the inner product after embedding in the
completed grade, with the inverse-precomposition convention of `reindexRepresentation`. -/
theorem inner_algebraicEmbedding_reindex (n : ℕ) (σ : Equiv.Perm (Fin n))
    (x y : ⨂[𝕜] _ : Fin n, H) :
    ⟪algebraicEmbedding 𝕜 H n (PiTensorProduct.reindex 𝕜 (fun _ => H) σ x),
      algebraicEmbedding 𝕜 H n (PiTensorProduct.reindex 𝕜 (fun _ => H) σ y)⟫_𝕜 =
      ⟪algebraicEmbedding 𝕜 H n x, algebraicEmbedding 𝕜 H n y⟫_𝕜 := by
  induction x using PiTensorProduct.induction_on with
  | smul_tprod r f =>
    induction y using PiTensorProduct.induction_on with
    | smul_tprod s g =>
      simp only [map_smul, PiTensorProduct.reindex_tprod, inner_smul_left,
        inner_smul_right, inner_algebraicEmbedding_tprod]
      rw [show (∏ i, ⟪f (σ.symm i), g (σ.symm i)⟫_𝕜) = ∏ i, ⟪f i, g i⟫_𝕜 from
        σ.symm.prod_comp (fun i => ⟪f i, g i⟫_𝕜)]
    | add y z hy hz => simp only [map_add, inner_add_right, hy, hz]
  | add x z hx hz => simp only [map_add, inner_add_left, hx, hz]

private def algebraicPermutation (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    AlgebraicPower 𝕜 H n ≃ₗᵢ[𝕜] AlgebraicPower 𝕜 H n := by
  let e := (algebraicEquiv 𝕜 H n).trans
    ((PiTensorProduct.reindex 𝕜 (fun _ : Fin n => H) σ).trans
      (algebraicEquiv 𝕜 H n).symm)
  refine e.isometryOfInner ?_
  intro x y
  simpa only [e, algebraicEmbedding, LinearEquiv.trans_apply, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply,
    LinearIsometry.coe_toLinearMap, LinearIsometry.inner_map_map] using
    (inner_algebraicEmbedding_reindex 𝕜 H n σ
      (algebraicEquiv 𝕜 H n x) (algebraicEquiv 𝕜 H n y))

private def completionEquiv (n : ℕ) :
    Completion (AlgebraicPower 𝕜 H n) ≃ₗᵢ[𝕜] CompletedTensorPower 𝕜 H n :=
  LinearIsometryEquiv.ofSurjective (algebraicInclusion 𝕜 H n).fromCompletion
    ((algebraicInclusion 𝕜 H n).fromCompletion_surjective_of_denseRange
      (denseRange_algebraicInclusion 𝕜 H n))

/-- The unitary extending inverse-precomposition of the algebraic tensor factors to the
completed Hilbert tensor grade. -/
def permutation (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    CompletedTensorPower 𝕜 H n ≃ₗᵢ[𝕜] CompletedTensorPower 𝕜 H n :=
  (completionEquiv 𝕜 H n).symm.trans
    ((algebraicPermutation 𝕜 H n σ).completion.trans (completionEquiv 𝕜 H n))

private theorem algebraicPermutation_apply (n : ℕ) (σ : Equiv.Perm (Fin n))
    (x : AlgebraicPower 𝕜 H n) :
    algebraicPermutation 𝕜 H n σ x = (algebraicEquiv 𝕜 H n).symm
      (PiTensorProduct.reindex 𝕜 (fun _ : Fin n => H) σ (algebraicEquiv 𝕜 H n x)) := rfl

/-- The completed permutation agrees with the existing algebraic permutation representation
on the dense algebraic tensor power. -/
theorem permutation_algebraicEmbedding (n : ℕ) (σ : Equiv.Perm (Fin n))
    (x : ⨂[𝕜] _ : Fin n, H) :
    permutation 𝕜 H n σ (algebraicEmbedding 𝕜 H n x) =
      algebraicEmbedding 𝕜 H n (PiTensorProduct.reindexRepresentation 𝕜 H (Fin n) σ x) := by
  simp only [PiTensorProduct.reindexRepresentation_apply, LinearEquiv.coe_toLinearMap]
  have hx : algebraicEmbedding 𝕜 H n x = completionEquiv 𝕜 H n
      ((algebraicEquiv 𝕜 H n).symm x : Completion (AlgebraicPower 𝕜 H n)) := by
    simp only [completionEquiv, LinearIsometryEquiv.coe_ofSurjective,
      LinearIsometry.fromCompletion_apply_coe]
    rfl
  simp only [permutation, LinearIsometryEquiv.trans_apply]
  rw [hx, LinearIsometryEquiv.symm_apply_apply, LinearIsometryEquiv.completion_apply_coe]
  simp only [completionEquiv, LinearIsometryEquiv.coe_ofSurjective,
    LinearIsometry.fromCompletion_apply_coe]
  rw [algebraicPermutation_apply, LinearEquiv.apply_symm_apply]
  rfl

/-- A continuous linear map with the prescribed algebraic permutation action is the
completed permutation. -/
theorem permutation_unique (n : ℕ) (σ : Equiv.Perm (Fin n))
    (f : CompletedTensorPower 𝕜 H n →L[𝕜] CompletedTensorPower 𝕜 H n)
    (hf : ∀ x, f (algebraicEmbedding 𝕜 H n x) =
      algebraicEmbedding 𝕜 H n (PiTensorProduct.reindexRepresentation 𝕜 H (Fin n) σ x)) :
    f = (permutation 𝕜 H n σ).toContinuousLinearEquiv.toContinuousLinearMap := by
  apply DFunLike.coe_injective
  simpa only [ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv] using
    (denseRange_algebraicEmbedding 𝕜 H n).equalizer f.continuous
    (permutation 𝕜 H n σ).continuous (funext fun x =>
      (hf x).trans (permutation_algebraicEmbedding 𝕜 H n σ x).symm)

/-- The identity permutation acts as the identity on the completed tensor grade. -/
theorem permutation_one (n : ℕ) (x : CompletedTensorPower 𝕜 H n) :
    permutation 𝕜 H n 1 x = x := by
  have h := (denseRange_algebraicEmbedding 𝕜 H n).equalizer
    (permutation 𝕜 H n 1).continuous continuous_id
    (funext fun x => by simp [permutation_algebraicEmbedding, Equiv.Perm.one_def])
  exact congrFun h x

/-- Completed permutations obey the same left group law as the algebraic representation. -/
theorem permutation_mul (n : ℕ) (σ τ : Equiv.Perm (Fin n))
    (x : CompletedTensorPower 𝕜 H n) :
    permutation 𝕜 H n (σ * τ) x = permutation 𝕜 H n σ (permutation 𝕜 H n τ x) := by
  have h := (denseRange_algebraicEmbedding 𝕜 H n).equalizer
    (permutation 𝕜 H n (σ * τ)).continuous
    ((permutation 𝕜 H n σ).continuous.comp (permutation 𝕜 H n τ).continuous)
    (funext fun x => by
      simp only [Function.comp_apply, permutation_algebraicEmbedding]
      rw [map_mul]
      rfl)
  exact congrFun h x

/-- The inverse completed permutation is the extension of the inverse algebraic permutation. -/
theorem permutation_symm (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    (permutation 𝕜 H n σ).symm = permutation 𝕜 H n σ⁻¹ := by
  ext x
  apply (permutation 𝕜 H n σ).injective
  rw [LinearIsometryEquiv.apply_symm_apply, ← permutation_mul]
  simp [permutation_one]

/-- In scalar degree zero every permutation acts as the identity. -/
theorem permutation_zero (σ : Equiv.Perm (Fin 0)) (x : CompletedTensorPower 𝕜 H 0) :
    permutation 𝕜 H 0 σ x = x := by
  have hσ : σ = 1 := Subsingleton.elim _ _
  rw [hσ, permutation_one]

/-- The canonical right-associated successor identifies the existing left-recursive grade
with the completion of the previous grade tensored on the right by `H`. -/
def rightSuccEquiv : (n : ℕ) → CompletedTensorPower 𝕜 H (n + 1) ≃ₗᵢ[𝕜]
    Completion (CompletedTensorPower 𝕜 H n ⊗[𝕜] H)
  | 0 => (succEquiv 𝕜 H 0).trans
      (TensorProduct.commIsometry 𝕜 H (CompletedTensorPower 𝕜 H 0)).completion
  | n + 1 => (succEquiv 𝕜 H (n + 1)).trans
      (((TensorProduct.congrIsometry (LinearIsometryEquiv.refl 𝕜 H)
        (rightSuccEquiv n)).completion).trans
        ((TensorProduct.assocIsometryCompletion 𝕜 H (CompletedTensorPower 𝕜 H n) H).symm.trans
          (TensorProduct.congrIsometry (succEquiv 𝕜 H n).symm
            (LinearIsometryEquiv.refl 𝕜 H)).completion))

/-- The degree-zero embedding agrees with the canonical scalar algebraic tensor identification. -/
theorem zeroEquiv_algebraicEmbedding (x : ⨂[𝕜] _ : Fin 0, H) :
    zeroEquiv 𝕜 H (algebraicEmbedding 𝕜 H 0 x) = PiTensorProduct.isEmptyEquiv (Fin 0) x := by
  dsimp only [algebraicEmbedding, algebraicInclusion, algebraicEquiv]
  erw [LinearMap.comp_apply]
  change (zeroEquiv 𝕜 H)
    (((zeroEquiv 𝕜 H).toLinearEquiv.trans
      (PiTensorProduct.isEmptyEquiv (Fin 0)).symm).symm x) = _
  erw [LinearEquiv.symm_trans_apply]
  exact (zeroEquiv 𝕜 H).apply_symm_apply _

/-- Splitting off the first elementary factor commutes with the canonical completed embedding. -/
theorem succEquiv_algebraicEmbedding_tprod (n : ℕ) (f : Fin (n + 1) → H) :
    succEquiv 𝕜 H n (algebraicEmbedding 𝕜 H (n + 1) (⨂ₜ[𝕜] i, f i)) =
      ((f 0 ⊗ₜ[𝕜] algebraicEmbedding 𝕜 H n (⨂ₜ[𝕜] i, f i.succ) :
        H ⊗[𝕜] CompletedTensorPower 𝕜 H n) : Completion _) := by
  rw [algebraicEmbedding_tprod, algebraicEmbedding_tprod]
  change (succEquiv 𝕜 H n) ((succEquiv 𝕜 H n).symm
    ((TensorProduct.mapIsometry (LinearIsometry.id : H →ₗᵢ[𝕜] H)
      (algebraicInclusion 𝕜 H n))
      (f 0 ⊗ₜ[𝕜] algebraicTprod 𝕜 H n (fun i => f i.succ)) : Completion _)) = _
  rw [LinearIsometryEquiv.apply_symm_apply, TensorProduct.mapIsometry_apply,
    TensorProduct.map_tmul]
  rfl

/-- In degree one the right-successor identification is the completed flip. -/
theorem rightSuccEquiv_zero_tmul (x : H) (y : CompletedTensorPower 𝕜 H 0) :
    rightSuccEquiv 𝕜 H 0 ((succEquiv 𝕜 H 0).symm
      ((x ⊗ₜ[𝕜] y : H ⊗[𝕜] CompletedTensorPower 𝕜 H 0) : Completion _)) =
      ((y ⊗ₜ[𝕜] x : CompletedTensorPower 𝕜 H 0 ⊗[𝕜] H) : Completion _) := by
  simp [rightSuccEquiv]

/-- The recursive right-successor identification agrees with the completed associator
on elementary tensors of the first, middle and final factors. -/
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

/-- For complete `H`, the first completed tensor grade is canonically isometric to `H`. -/
def oneEquiv [CompleteSpace H] : CompletedTensorPower 𝕜 H 1 ≃ₗᵢ[𝕜] H :=
  (succEquiv 𝕜 H 0).trans
    ((TensorProduct.congrIsometry (LinearIsometryEquiv.refl 𝕜 H)
      (zeroEquiv 𝕜 H)).completion.trans (TensorProduct.ridIsometryCompletion 𝕜 H))

/-- The first tensor grade is canonically the completion of the one-particle space,
without assuming that the one-particle space is complete. -/
def oneCompletionEquiv : CompletedTensorPower 𝕜 H 1 ≃ₗᵢ[𝕜] Completion H :=
  (succEquiv 𝕜 H 0).trans
    ((TensorProduct.congrIsometry (LinearIsometryEquiv.refl 𝕜 H)
      (zeroEquiv 𝕜 H)).completion.trans (TensorProduct.ridIsometry 𝕜 H).completion)

/-- The first-grade completion identification sends a single elementary factor
into the canonical completion of the one-particle space. -/
theorem oneCompletionEquiv_algebraicEmbedding_tprod (f : Fin 1 → H) :
    oneCompletionEquiv 𝕜 H (algebraicEmbedding 𝕜 H 1 (⨂ₜ[𝕜] i, f i)) =
      (f 0 : Completion H) := by
  simp only [oneCompletionEquiv, LinearIsometryEquiv.trans_apply,
    succEquiv_algebraicEmbedding_tprod, LinearIsometryEquiv.completion_apply_coe,
    TensorProduct.congrIsometry_apply, TensorProduct.congr_tmul,
    ContinuousLinearEquiv.coe_toLinearEquiv, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    LinearIsometryEquiv.coe_refl, id_eq]
  simp [zeroEquiv_algebraicEmbedding]

/-- The second grade is canonically the completed binary Hilbert tensor product,
including when the one-particle space is not complete. -/
def twoEquiv : CompletedTensorPower 𝕜 H 2 ≃ₗᵢ[𝕜] Completion (H ⊗[𝕜] H) :=
  (succEquiv 𝕜 H 1).trans
    ((TensorProduct.congrIsometry (LinearIsometryEquiv.refl 𝕜 H)
      (oneCompletionEquiv 𝕜 H)).completion.trans
      (TensorProduct.completionRightIsometry 𝕜 H H).symm)

/-- The first-grade identification sends an embedded elementary tensor to its single factor. -/
theorem oneEquiv_algebraicEmbedding_tprod [CompleteSpace H] (f : Fin 1 → H) :
    oneEquiv 𝕜 H (algebraicEmbedding 𝕜 H 1 (⨂ₜ[𝕜] i, f i)) = f 0 := by
  simp only [oneEquiv, LinearIsometryEquiv.trans_apply, succEquiv_algebraicEmbedding_tprod,
    LinearIsometryEquiv.completion_apply_coe, TensorProduct.congrIsometry_apply,
    TensorProduct.congr_tmul, ContinuousLinearEquiv.coe_toLinearEquiv,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    LinearIsometryEquiv.coe_refl, id_eq]
  simp [zeroEquiv_algebraicEmbedding]

/-- The second-grade identification sends an embedded elementary tensor to its binary tensor. -/
theorem twoEquiv_algebraicEmbedding_tprod (f : Fin 2 → H) :
    twoEquiv 𝕜 H (algebraicEmbedding 𝕜 H 2 (⨂ₜ[𝕜] i, f i)) =
      ((f 0 ⊗ₜ[𝕜] f 1 : H ⊗[𝕜] H) : Completion _) := by
  simp only [twoEquiv, LinearIsometryEquiv.trans_apply, succEquiv_algebraicEmbedding_tprod,
    LinearIsometryEquiv.completion_apply_coe, TensorProduct.congrIsometry_apply,
    TensorProduct.congr_tmul, ContinuousLinearEquiv.coe_toLinearEquiv,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    LinearIsometryEquiv.coe_refl, id_eq, oneCompletionEquiv_algebraicEmbedding_tprod]
  exact TensorProduct.completionRightIsometry_symm_coe_tmul (f 0) (f 1)

/-- The two-factor transposition agrees with the completed Hilbert tensor flip under the
canonical second-grade identification. -/
theorem permutation_two_swap (x : CompletedTensorPower 𝕜 H 2) :
    twoEquiv 𝕜 H (permutation 𝕜 H 2 (Equiv.swap 0 1) x) =
      (TensorProduct.commIsometry 𝕜 H H).completion (twoEquiv 𝕜 H x) := by
  have h : ∀ z, twoEquiv 𝕜 H (permutation 𝕜 H 2 (Equiv.swap 0 1)
      (algebraicEmbedding 𝕜 H 2 z)) =
      (TensorProduct.commIsometry 𝕜 H H).completion
        (twoEquiv 𝕜 H (algebraicEmbedding 𝕜 H 2 z)) := by
    intro z
    induction z using PiTensorProduct.induction_on with
    | smul_tprod r f =>
      simp [permutation_algebraicEmbedding, PiTensorProduct.reindexRepresentation_apply,
        PiTensorProduct.reindex_tprod, twoEquiv_algebraicEmbedding_tprod,
        Equiv.swap_apply_def]
    | add z w hz hw => simp only [map_add, hz, hw]
  exact congrFun ((denseRange_algebraicEmbedding 𝕜 H 2).equalizer
    ((twoEquiv 𝕜 H).continuous.comp (permutation 𝕜 H 2 (Equiv.swap 0 1)).continuous)
    ((TensorProduct.commIsometry 𝕜 H H).completion.continuous.comp
      (twoEquiv 𝕜 H).continuous) (funext h)) x

/-- The adjoint of the completed permutation is the completed inverse permutation. -/
theorem permutation_adjoint (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    ContinuousLinearMap.adjoint (permutation 𝕜 H n σ :
      CompletedTensorPower 𝕜 H n →L[𝕜] CompletedTensorPower 𝕜 H n) =
      (permutation 𝕜 H n σ⁻¹ : CompletedTensorPower 𝕜 H n →L[𝕜]
        CompletedTensorPower 𝕜 H n) := by
  rw [LinearIsometryEquiv.adjoint_eq_symm, permutation_symm]

end TauCeti.CompletedTensorPower
