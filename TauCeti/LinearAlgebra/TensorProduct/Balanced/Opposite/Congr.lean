/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.TensorProduct.Balanced.Basic

/-!
# Reversing balanced tensors along equivalences of the factors

The balancing semiring after reversing factors can be identified with the opposite
of the original one by a specified equivalence. This covers corners of opposite rings,
where the identification need not hold by definition. Only compatibility of the
actions under this equivalence is needed.
-/

public section

open MulOpposite

namespace TauCeti.BalancedTensorProduct

variable {k S T : Type*} [CommRing k] [Semiring S] [Semiring T]
  {M N M' N' : Type*}
  [AddCommGroup M] [Module k M] [Module Sᵐᵒᵖ M] [AddCommGroup N] [Module k N] [Module S N]
  [AddCommGroup M'] [Module k M'] [Module Tᵐᵒᵖ M'] [AddCommGroup N'] [Module k N'] [Module T N']
  (τ : T ≃ Sᵐᵒᵖ) (f : M ≃ₗ[k] N') (g : M' ≃ₗ[k] N)
  (hf : ∀ (c : S) x, f (op c • x) = τ.symm (op c) • f x)
  (hg : ∀ (c : T) x, g (op c • x) = unop (τ c) • g x)

/-- Reverse the factors of a balanced tensor product, transporting the actions via `τ`.
The right `S`-action corresponds to the left `T`-action under `f`, and the right
`T`-action to the left `S`-action under `g`. -/
def reverseCongr :
    BalancedTensorProduct k S M N ≃ₗ[k] BalancedTensorProduct k T M' N' := by
  let u := (mk k T).flip.compl₁₂ f.toLinearMap g.symm.toLinearMap
  let v := (mk k S).flip.compl₁₂ g.toLinearMap f.symm.toLinearMap
  have hu (c : S) x y : u (op c • x) y = u x (c • y) := by
    have h : g.symm (c • y) = op (τ.symm (op c)) • g.symm y :=
      g.injective (by simp [hg])
    simp [u, h, hf, balance]
  have hv (c : T) x y : v (op c • x) y = v x (c • y) := by
    have h : f.symm (c • y) = op (unop (τ c)) • f.symm y :=
      f.injective (by rw [hf]; simp)
    simp only [v, LinearMap.compl₁₂_apply, LinearMap.flip_apply, LinearEquiv.coe_toLinearMap,
      mk_apply, h, hg]
    exact (balance k S (unop (τ c)) _ _).symm
  exact LinearEquiv.ofLinearMap (lift u hu)
    (lift v hv)
    (hom_ext fun _ _ ↦ by simp [u, v])
    (hom_ext fun _ _ ↦ by simp [u, v])

@[simp]
theorem reverseCongr_tmul (m : M) (n : N) :
    reverseCongr τ f g hf hg (tmul k S m n) = tmul k T (g.symm n) (f m) := by
  simp [reverseCongr]

@[simp]
theorem reverseCongr_symm_tmul (m : M') (n : N') :
    (reverseCongr τ f g hf hg).symm (tmul k T m n) = tmul k S (f.symm n) (g m) := by
  simp [reverseCongr]

end TauCeti.BalancedTensorProduct
