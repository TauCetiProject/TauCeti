/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.WeightModel.Basic
public import Mathlib.Topology.Algebra.Module.Equiv.Prod

/-!
# Reindexing the weight model

The weight model `ℂ^ι = EuclideanSpace ℝ ι × EuclideanSpace ℝ ι` of a torus action at a fixed
point (`TauCeti.weightRotation`, `TauCeti.weightMomentMap`) depends on its index set only up to
relabelling. For an equivalence `e : ι ≃ κ`, the coordinate permutation
`TauCeti.weightReindex e : ℂ^ι ≃ ℂ^κ` sends the coordinate `z_i` to the coordinate `e i`. It
preserves the standard symplectic form and the squared radius `‖q‖² + ‖p‖²`, and it carries the
weight model with weights `α` to the weight model with the relabelled weights `α ∘ e.symm`: it
intertwines the rotations by the angles `θ` and `θ ∘ e.symm`, and the moment maps of `α` and of
`α ∘ e.symm`.

This is how two weight normal forms with the same weights, listed in different orders, are
compared.

## Main definitions

* `TauCeti.weightReindex e`: the coordinate permutation `ℂ^ι ≃ ℂ^κ` along `e : ι ≃ κ`.

## Main results

* `TauCeti.stdSymplecticForm_weightReindex`: it preserves the standard symplectic form.
* `TauCeti.norm_fst_sq_add_norm_snd_sq_weightReindex`: it preserves the squared radius.
* `TauCeti.weightReindex_weightRotation`, `TauCeti.weightReindex_torusRotation`: it intertwines
  the rotations by `θ` and `θ ∘ e.symm`.
* `TauCeti.trans_weightReindex_trans_apply`: conjugated by linear equivalences `S₁` and `S₂` out
  of the weight models, it intertwines the maps that `S₁` and `S₂` carry the matched rotations to.
* `TauCeti.weightMomentMap_weightReindex`: it intertwines the moment maps of `α` and
  `α ∘ e.symm`.
-/

public section

noncomputable section

namespace TauCeti

variable {ι κ : Type*} {𝔱 : Type*} [NormedAddCommGroup 𝔱] [NormedSpace ℝ 𝔱]

/-- **Reindexing the weight model.** The coordinate permutation `ℂ^ι ≃ ℂ^κ` along `e : ι ≃ κ`,
sending the coordinate `z_i = (q_i, p_i)` of a point to the coordinate `e i` of its image. -/
def weightReindex [Fintype ι] [Fintype κ] (e : ι ≃ κ) :
    (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) ≃L[ℝ] EuclideanSpace ℝ κ × EuclideanSpace ℝ κ :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e).toContinuousLinearEquiv.prodCongr
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e).toContinuousLinearEquiv

variable [Fintype ι] [Fintype κ] (e : ι ≃ κ)

/-- The reindexing along `e` relabels both components `q` and `p` of a point with
`LinearIsometryEquiv.piLpCongrLeft`. -/
theorem weightReindex_apply (x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    weightReindex e x = Prod.map (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e)
      (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e) x :=
  (rfl)

/-- The coordinate `k` of the first component of the reindexed point is the coordinate
`e.symm k` of the original point. -/
@[simp]
theorem weightReindex_apply_fst (x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) (k : κ) :
    (weightReindex e x).1 k = x.1 (e.symm k) := by
  simp [weightReindex, LinearIsometryEquiv.piLpCongrLeft_apply]

/-- The coordinate `k` of the second component of the reindexed point is the coordinate
`e.symm k` of the original point. -/
@[simp]
theorem weightReindex_apply_snd (x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) (k : κ) :
    (weightReindex e x).2 k = x.2 (e.symm k) := by
  simp [weightReindex, LinearIsometryEquiv.piLpCongrLeft_apply]

/-- The inverse of the reindexing along `e` is the reindexing along `e.symm`. -/
@[simp]
theorem weightReindex_symm : (weightReindex e).symm = weightReindex e.symm := by
  ext x k <;> simp [weightReindex, LinearIsometryEquiv.piLpCongrLeft_symm,
    LinearIsometryEquiv.piLpCongrLeft_apply]

/-- The reindexing along the identity is the identity. -/
@[simp]
theorem weightReindex_refl :
    weightReindex (Equiv.refl ι) = ContinuousLinearEquiv.refl ℝ _ := by
  ext x k <;> simp

/-- **Reindexing preserves the standard symplectic form.** -/
theorem stdSymplecticForm_weightReindex (x y : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    stdSymplecticForm (weightReindex e x) (weightReindex e y) = stdSymplecticForm x y := by
  simp only [stdSymplecticForm_apply, weightReindex, ContinuousLinearEquiv.prodCongr_apply,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, LinearIsometryEquiv.inner_map_map]

/-- **Reindexing preserves the squared radius** `‖q‖² + ‖p‖²`. -/
@[simp]
theorem norm_fst_sq_add_norm_snd_sq_weightReindex (x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    ‖(weightReindex e x).1‖ ^ 2 + ‖(weightReindex e x).2‖ ^ 2 = ‖x.1‖ ^ 2 + ‖x.2‖ ^ 2 := by
  simp only [weightReindex, ContinuousLinearEquiv.prodCongr_apply,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, LinearIsometryEquiv.norm_map]

/-- **Reindexing intertwines the rotations**: rotating the coordinate `z_i` by the angle `θ i`
and then reindexing along `e` is rotating the coordinate `e i` of the reindexed point by the same
angle. -/
theorem weightReindex_weightRotation (θ : ι → ℝ) (x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    weightReindex e (weightRotation θ x) = weightRotation (θ ∘ e.symm) (weightReindex e x) := by
  ext k <;> simp

/-- **Relabelling weight coordinates.** Let `S₁ : ℂ^ι ≃ V₁` and `S₂ : ℂ^κ ≃ V₂` carry the
rotations by angles `θ₁` and `θ₂` to maps `ρ₁` and `ρ₂`. If `e : ι ≃ κ` matches the angles,
then `S₂ ∘ e ∘ S₁⁻¹` intertwines `ρ₁` and `ρ₂`. -/
theorem trans_weightReindex_trans_apply {V₁ V₂ : Type*} [AddCommGroup V₁] [Module ℝ V₁]
    [AddCommGroup V₂] [Module ℝ V₂] (S₁ : (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) ≃ₗ[ℝ] V₁)
    (S₂ : (EuclideanSpace ℝ κ × EuclideanSpace ℝ κ) ≃ₗ[ℝ] V₂) {θ₁ : ι → ℝ} {θ₂ : κ → ℝ}
    (hθ : θ₁ ∘ e.symm = θ₂) {ρ₁ : V₁ → V₁} {ρ₂ : V₂ → V₂}
    (hρ₁ : ∀ z, S₁ (weightRotation θ₁ z) = ρ₁ (S₁ z))
    (hρ₂ : ∀ z, S₂ (weightRotation θ₂ z) = ρ₂ (S₂ z)) (v : V₁) :
    (S₁.symm ≪≫ₗ (weightReindex e).toLinearEquiv ≪≫ₗ S₂) (ρ₁ v) =
      ρ₂ ((S₁.symm ≪≫ₗ (weightReindex e).toLinearEquiv ≪≫ₗ S₂) v) := by
  obtain ⟨z, rfl⟩ := S₁.surjective v
  simp only [LinearEquiv.trans_apply, ← hρ₁, LinearEquiv.symm_apply_apply,
    ContinuousLinearEquiv.coe_toLinearEquiv, weightReindex_weightRotation, hθ, hρ₂]

/-- **Reindexing intertwines the torus rotations**: rotating `ℂ^ι` by `θ ∈ (ℝ / 2πℤ)^ι` and then
reindexing along `e` is rotating the reindexed point by the relabelled angles `θ ∘ e.symm`. -/
theorem weightReindex_torusRotation (θ : ι → AddCircle (2 * Real.pi))
    (x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    weightReindex e (torusRotation θ x) = torusRotation (θ ∘ e.symm) (weightReindex e x) := by
  ext k <;> simp [torusRotation_apply_fst, torusRotation_apply_snd]

/-- **Reindexing intertwines the moment maps**: the moment map of the relabelled weights
`α ∘ e.symm` at the reindexed point is the moment map of `α` at the original point. -/
theorem weightMomentMap_weightReindex (α : ι → StrongDual ℝ 𝔱)
    (x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    weightMomentMap (α ∘ e.symm) (weightReindex e x) = weightMomentMap α x := by
  rw [weightMomentMap_def, weightMomentMap_def]
  exact (Fintype.sum_equiv e.symm _ _ fun k ↦ by simp)

end TauCeti
