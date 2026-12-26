/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin Cheng Guu
-/
module

public import TauCeti.Analysis.InnerProductSpace.CompletedTensorPower.Algebraic
public import TauCeti.RepresentationTheory.Symmetric.TensorAction.Basic
public import Mathlib.Analysis.Normed.Operator.Extend

/-!
# Permutations of completed Hilbert tensor powers

Density uniquely determines the continuous extension of algebraic factor permutations.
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

variable (𝕜 : Type u) (H : Type v) [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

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

private theorem norm_algebraicEmbedding_reindex (n : ℕ)
    (σ : Equiv.Perm (Fin n)) (x : ⨂[𝕜] _ : Fin n, H) :
    ‖algebraicEmbedding 𝕜 H n (PiTensorProduct.reindex 𝕜 (fun _ => H) σ x)‖ =
      ‖algebraicEmbedding 𝕜 H n x‖ := by
  rw [norm_eq_sqrt_re_inner (𝕜 := 𝕜), norm_eq_sqrt_re_inner (𝕜 := 𝕜),
    inner_algebraicEmbedding_reindex]

/-- The unitary extending inverse-precomposition of the algebraic tensor factors to the
completed Hilbert tensor grade. -/
def permutation (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    CompletedTensorPower 𝕜 H n ≃ₗᵢ[𝕜] CompletedTensorPower 𝕜 H n :=
  (PiTensorProduct.reindex 𝕜 (fun _ : Fin n => H) σ).extendOfIsometry
    (algebraicEmbedding 𝕜 H n) (algebraicEmbedding 𝕜 H n)
    (denseRange_algebraicEmbedding 𝕜 H n) (denseRange_algebraicEmbedding 𝕜 H n)
    (norm_algebraicEmbedding_reindex 𝕜 H n σ)

/-- The completed permutation agrees with the existing algebraic permutation representation
on the dense algebraic tensor power. -/
@[simp]
theorem permutation_algebraicEmbedding (n : ℕ) (σ : Equiv.Perm (Fin n))
    (x : ⨂[𝕜] _ : Fin n, H) :
    permutation 𝕜 H n σ (algebraicEmbedding 𝕜 H n x) =
      algebraicEmbedding 𝕜 H n (PiTensorProduct.reindexRepresentation 𝕜 H (Fin n) σ x) := by
  simpa only [permutation, PiTensorProduct.reindexRepresentation_apply,
    LinearEquiv.coe_toLinearMap] using
    LinearEquiv.extendOfIsometry_eq
      (PiTensorProduct.reindex 𝕜 (fun _ : Fin n => H) σ)
      (algebraicEmbedding 𝕜 H n) (algebraicEmbedding 𝕜 H n)
      (denseRange_algebraicEmbedding 𝕜 H n) (denseRange_algebraicEmbedding 𝕜 H n)
      (norm_algebraicEmbedding_reindex 𝕜 H n σ) x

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
@[simp]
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
      simp only [mul_apply_eq_comp])
  exact congrFun h x

/-- The inverse completed permutation is the extension of the inverse algebraic permutation. -/
@[simp]
theorem permutation_symm (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    (permutation 𝕜 H n σ).symm = permutation 𝕜 H n σ⁻¹ := by
  ext x
  apply (permutation 𝕜 H n σ).injective
  rw [LinearIsometryEquiv.apply_symm_apply, ← permutation_mul]
  simp [permutation_one]

/-- The completed permutation action bundled into the linear isometry group. -/
def permutationHom (n : ℕ) : Equiv.Perm (Fin n) →*
    (CompletedTensorPower 𝕜 H n ≃ₗᵢ[𝕜] CompletedTensorPower 𝕜 H n) where
  toFun := permutation 𝕜 H n
  map_one' := by
    ext x
    exact permutation_one 𝕜 H n x
  map_mul' σ τ := by
    ext x
    exact permutation_mul 𝕜 H n σ τ x

/-- The bundled action has the same characterized completed permutation value. -/
@[simp]
theorem permutationHom_apply (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    permutationHom 𝕜 H n σ = permutation 𝕜 H n σ := by rfl

/-- In scalar degree zero every permutation acts as the identity. -/
@[simp]
theorem permutation_zero (σ : Equiv.Perm (Fin 0)) (x : CompletedTensorPower 𝕜 H 0) :
    permutation 𝕜 H 0 σ x = x := by
  have hσ : σ = 1 := Subsingleton.elim _ _
  rw [hσ, permutation_one]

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
@[simp]
theorem permutation_adjoint (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    ContinuousLinearMap.adjoint (permutation 𝕜 H n σ :
      CompletedTensorPower 𝕜 H n →L[𝕜] CompletedTensorPower 𝕜 H n) =
      (permutation 𝕜 H n σ⁻¹ : CompletedTensorPower 𝕜 H n →L[𝕜]
        CompletedTensorPower 𝕜 H n) := by
  rw [LinearIsometryEquiv.adjoint_eq_symm, permutation_symm]

end TauCeti.CompletedTensorPower
