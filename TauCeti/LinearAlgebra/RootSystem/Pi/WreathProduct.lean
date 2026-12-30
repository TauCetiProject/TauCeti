/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Perm.WreathProduct.Basic
public import TauCeti.LinearAlgebra.RootSystem.DualAction
public import TauCeti.LinearAlgebra.RootSystem.Pi

/-!
# The wreath product acts on a power of a root pairing

Let `P` be a root pairing and let `κ` be a finite type. The orthogonal sum `P ^ κ` of copies of `P`,
which is `RootPairing.pi fun _ : κ ↦ P`, has the automorphisms of `P` in every factor and the
permutations of the factors. Together they give a homomorphism from the wreath product
`Aut P ≀ Sym(κ)` to the automorphisms of `P ^ κ`.

An element `(a, σ)` sends the weight `x` to `k ↦ a k • x (σ⁻¹ k)`, which is the product action of
the wreath product. The dual automorphism is given on coweights by the same formula with the dual
automorphisms of the `a k`. If every `a k` preserves a base `b` of `P`, then `(a, σ)` preserves the
base of `P ^ κ` that consists of the copies of `b`.

## Main definitions

* `RootPairing.Equiv.wreathPi`: the homomorphism from `Aut P ≀ Sym(κ)` to the automorphisms of
  `P ^ κ`.

## Main results

* `RootPairing.Equiv.wreathPi_smul`, `RootPairing.Equiv.indexEquiv_wreathPi` and
  `RootPairing.Equiv.autFlip_wreathPi_smul`: the action on weights, on roots and on coweights.
* `RootPairing.Equiv.wreathPi_injective`: the homomorphism is injective if the weight space is
  nontrivial.
* `RootPairing.Base.wreathPi_mem_basedAut_pi_iff`: the elements of the wreath product that preserve
  the base of copies of `b`.
-/

public section

open Function TauCeti

namespace RootPairing

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [NeZero (2 : R)]

namespace Equiv

variable (P : RootPairing ι R M N) {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The permutation of the roots of `P ^ κ` given by an element of the wreath product. -/
private noncomputable def wreathPiIndexEquiv (a : WreathProduct P.Aut κ) :
    (Σ _ : κ, ι) ≃ Σ _ : κ, ι :=
  _root_.Equiv.sigmaCongr a.right fun k ↦ (a.left (a.right k)).indexEquiv

omit [NeZero (2 : R)] [Fintype κ] [DecidableEq κ] in
private theorem wreathPiIndexEquiv_mk (a : WreathProduct P.Aut κ) (k : κ) (i : ι) :
    wreathPiIndexEquiv P a ⟨k, i⟩ = ⟨a.right k, (a.left (a.right k)).indexEquiv i⟩ :=
  rfl

/-- The automorphism of `P ^ κ` that permutes the factors by `a.right` and then acts on the factor
`k` by `a.left k`. -/
private noncomputable def wreathPiAut (a : WreathProduct P.Aut κ) :
    (RootPairing.pi fun _ : κ ↦ P).Aut :=
  ofWeightEquiv _ _
    ((LinearEquiv.funCongrLeft R M a.right⁻¹).trans
      (LinearEquiv.piCongrRight fun k ↦ (a.left k).weightEquiv))
    (wreathPiIndexEquiv P a)
    (fun ⟨k, i⟩ ↦ by
      refine funext fun l ↦ ?_
      rcases eq_or_ne l (a.right k) with rfl | hl
      · simpa [wreathPiIndexEquiv_mk] using
          (a.left (a.right k)).toHom.root_weightMap_apply _ _ i
      · have hl' : a.right.symm l ≠ k := fun h ↦ hl (by simp [← h])
        simp [wreathPiIndexEquiv_mk, hl, hl'])
    (fun ⟨k, i⟩ x ↦ by
      simpa [wreathPiIndexEquiv_mk, coroot'] using
        (a.left (a.right k)).toHom.coroot'_weightMap i (x k))

private theorem weightEquiv_wreathPiAut (a : WreathProduct P.Aut κ) (x : κ → M) :
    (wreathPiAut P a).weightEquiv x = a • x := by
  rw [wreathPiAut, weightEquiv_ofWeightEquiv]
  ext k
  rw [LinearEquiv.trans_apply, LinearEquiv.piCongrRight_apply, LinearEquiv.funCongrLeft_apply,
    LinearMap.funLeft_apply, WreathProduct.product_smul, ← weightHom_apply_eq_smul, weightHom_apply]

variable (κ) in
/-- **The action of the wreath product on a power of a root pairing.** The element `(a, σ)` of
`Aut P ≀ Sym(κ)` permutes the factors of `P ^ κ` by `σ` and then acts on the factor `k` by `a k`. -/
noncomputable def wreathPi :
    WreathProduct P.Aut κ →* (RootPairing.pi fun _ : κ ↦ P).Aut :=
  .mk' (wreathPiAut P) fun a b ↦ weightHom_injective _ <| LinearEquiv.ext fun x ↦ by
    rw [map_mul, mul_apply_eq_comp, weightHom_apply, weightHom_apply, weightHom_apply]
    simp only [weightEquiv_wreathPiAut, mul_smul]

private theorem wreathPi_apply (a : WreathProduct P.Aut κ) : wreathPi P κ a = wreathPiAut P a := by
  rw [wreathPi, MonoidHom.mk'_apply]

/-- `RootPairing.Equiv.wreathPi_smul` for the weight-space equivalence. -/
theorem weightEquiv_wreathPi (a : WreathProduct P.Aut κ) (x : κ → M) :
    (wreathPi P κ a).weightEquiv x = a • x := by
  rw [wreathPi_apply, weightEquiv_wreathPiAut]

/-- The wreath product acts on the weights of `P ^ κ` by its product action, that is,
`((a, σ) • x) k = a k • x (σ⁻¹ k)`. -/
@[simp]
theorem wreathPi_smul (a : WreathProduct P.Aut κ) (x : κ → M) :
    wreathPi P κ a • x = a • x := by
  rw [← weightHom_apply_eq_smul, weightHom_apply, weightEquiv_wreathPi]

/-- The element `(a, σ)` sends the root `i` of the factor `k` to the root `a (σ k) i` of the factor
`σ k`. -/
@[simp]
theorem indexEquiv_wreathPi (a : WreathProduct P.Aut κ) (i : Σ _ : κ, ι) :
    (wreathPi P κ a).indexEquiv i =
      ⟨a.right i.1, (a.left (a.right i.1)).indexEquiv i.2⟩ := by
  rw [wreathPi_apply, wreathPiAut, indexEquiv_ofWeightEquiv, wreathPiIndexEquiv_mk]

/-- **The dual of the action of the wreath product.** On the coweights of `P ^ κ`, the dual of the
automorphism `(a, σ)` is `y ↦ (k ↦ autFlip P (a k) • y (σ⁻¹ k))`. -/
@[simp↓]
theorem autFlip_wreathPi_smul (a : WreathProduct P.Aut κ) (y : κ → N) :
    autFlip _ (wreathPi P κ a) • y = WreathProduct.map (autFlip P).toMonoidHom a • y := by
  -- Both sides have the same pairing with every weight `a • x`.
  refine (RootPairing.pi fun _ : κ ↦ P).toLinearMap.flip.toPerfPair.injective
    (LinearMap.ext fun z ↦ ?_)
  obtain ⟨x, rfl⟩ := (wreathPi P κ a).weightEquiv.surjective z
  rw [weightEquiv_wreathPi, LinearMap.toPerfPair_apply, LinearMap.toPerfPair_apply,
    LinearMap.flip_apply, LinearMap.flip_apply]
  trans (RootPairing.pi fun _ : κ ↦ P).toLinearMap x y
  · rw [← toLinearMap_weightEquiv_autFlip (wreathPi P κ a) x y, weightEquiv_wreathPi,
      ← weightHom_apply, weightHom_apply_eq_smul]
  · rw [toLinearMap_pi_apply, toLinearMap_pi_apply, ← _root_.Equiv.sum_comp a.right⁻¹]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [WreathProduct.product_smul, WreathProduct.product_smul, WreathProduct.map_left,
      WreathProduct.map_right, ← toLinearMap_weightEquiv_autFlip (a.left k)]
    simp only [← weightHom_apply, weightHom_apply_eq_smul, MulEquiv.coe_toMonoidHom]

/-- The wreath product acts faithfully on `P ^ κ` if the weight space of `P` is nontrivial. -/
theorem wreathPi_injective [Nontrivial M] : Injective (wreathPi P κ) := by
  have : FaithfulSMul P.Aut M := ⟨fun h ↦ weightHom_injective P (LinearEquiv.ext h)⟩
  exact fun a b h ↦ eq_of_smul_eq_smul (α := κ → M) fun x ↦ by
    rw [← wreathPi_smul, h, wreathPi_smul]

end Equiv

/-- The element `(a, σ)` of the wreath product preserves the base of `P ^ κ` that consists of the
copies of `b` exactly when every `a k` preserves `b`. -/
theorem Base.wreathPi_mem_basedAut_pi_iff {P : RootPairing ι R M N} {b : P.Base}
    {κ : Type*} [Fintype κ] [DecidableEq κ] {a : WreathProduct P.Aut κ} :
    Equiv.wreathPi P κ a ∈ (Base.pi fun _ : κ ↦ b).basedAut ↔ ∀ k, a.left k ∈ b.basedAut := by
  simp only [mem_basedAut_iff_forall_mem_support, mem_support_pi_iff, Equiv.indexEquiv_wreathPi]
  exact ⟨fun h k i hi ↦ by simpa using h ⟨a.right⁻¹ k, i⟩ hi, fun h i hi ↦ h _ _ hi⟩

end RootPairing
