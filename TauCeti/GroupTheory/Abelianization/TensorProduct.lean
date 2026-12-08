/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Abelianization.Defs
public import Mathlib.LinearAlgebra.TensorProduct.Tower

/-!
# The abelianization tensored with a ring

For a group `G` and a commutative ring `k`, the abelianization map `a : G → k ⊗ G^{ab}`,
`γ ↦ 1 ⊗ [γ]`, is written multiplicatively as `TauCeti.abelianizationToTensor k G`. Every
automorphism `α` of `G` induces a linear automorphism `TauCeti.abelianizationTensorAut k G α` of
`k ⊗ G^{ab}`, and it matches `α`: `a ∘ α = β ∘ a`. Since the values `1 ⊗ [γ]` span `k ⊗ G^{ab}`,
the abelianization map is nonzero whenever `k ⊗ G^{ab} ≠ 0`.

## Main definitions

* `TauCeti.abelianizationToTensor`: the abelianization map `G → k ⊗ G^{ab}`.
* `TauCeti.abelianizationTensorAut`: the linear automorphism of `k ⊗ G^{ab}` induced by an
  automorphism of `G`.

## Main results

* `TauCeti.abelianizationTensorAut_toAdd_abelianizationToTensor`: the induced linear automorphism
  matches the automorphism of `G`.
* `TauCeti.abelianizationToTensor_ne_one`: the abelianization map is nonzero when
  `k ⊗ G^{ab} ≠ 0`.
-/

public section

namespace TauCeti

open TensorProduct

variable (k G : Type*) [CommRing k] [Group G]

/-- The abelianization map `G → k ⊗ G^{ab}`, `γ ↦ 1 ⊗ [γ]`. -/
def abelianizationToTensor :
    G →* Multiplicative (k ⊗[ℤ] Additive (Group.Abelianization G)) where
  toFun γ := Multiplicative.ofAdd ((1 : k) ⊗ₜ Additive.ofMul (Group.Abelianization.of γ))
  map_one' := by simp
  map_mul' x y := by simp [TensorProduct.tmul_add]

@[simp]
theorem toAdd_abelianizationToTensor (γ : G) :
    Multiplicative.toAdd (abelianizationToTensor k G γ) =
      (1 : k) ⊗ₜ Additive.ofMul (Group.Abelianization.of γ) :=
  (rfl)

/-- The linear automorphism of `k ⊗ G^{ab}` induced by an automorphism of `G`. -/
noncomputable def abelianizationTensorAut (α : MulAut G) :
    (k ⊗[ℤ] Additive (Group.Abelianization G)) ≃ₗ[k] (k ⊗[ℤ] Additive (Group.Abelianization G)) :=
  (MulEquiv.toAdditive α.abelianizationCongr).toIntLinearEquiv.baseChange ℤ k _ _

@[simp]
theorem abelianizationTensorAut_tmul (α : MulAut G) (r : k)
    (x : Additive (Group.Abelianization G)) :
    abelianizationTensorAut k G α (r ⊗ₜ x) =
      r ⊗ₜ Additive.ofMul (α.abelianizationCongr x.toMul) := by
  simp [abelianizationTensorAut]

/-- Every automorphism of `G` is matched on `k ⊗ G^{ab}` by the induced linear automorphism. -/
theorem abelianizationTensorAut_toAdd_abelianizationToTensor (α : MulAut G) (γ : G) :
    abelianizationTensorAut k G α (Multiplicative.toAdd (abelianizationToTensor k G γ)) =
      Multiplicative.toAdd (abelianizationToTensor k G (α γ)) := by
  simp

/-- For `k ⊗ G^{ab} ≠ 0` the abelianization map is nonzero, since its values `1 ⊗ [γ]` span. -/
theorem abelianizationToTensor_ne_one [Nontrivial (k ⊗[ℤ] Additive (Group.Abelianization G))] :
    abelianizationToTensor k G ≠ 1 := by
  intro h
  obtain ⟨z, hz⟩ := exists_ne (0 : k ⊗[ℤ] Additive (Group.Abelianization G))
  refine hz ?_
  clear hz
  induction z using TensorProduct.inductionOn with
  | tmul r x =>
    obtain ⟨γ, hγ⟩ := Group.Abelianization.surjective_of G x.toMul
    have h1 := congrArg Multiplicative.toAdd (DFunLike.congr_fun h γ)
    rw [toAdd_abelianizationToTensor, hγ, ofMul_toMul] at h1
    simpa [TensorProduct.smul_tmul'] using congrArg (r • ·) h1
  | add y z hy hz => rw [hy, hz, add_zero]

end TauCeti
