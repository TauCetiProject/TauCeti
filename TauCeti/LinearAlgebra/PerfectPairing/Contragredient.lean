/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dual.Defs

/-!
# Contragredients for bilinear pairings

Transport inverse duality across the identification of the second module with the dual of the
first. Only this identification is required, not perfectness in the other argument. The
contragredient acts on the second argument and preserves the pairing when the original
automorphism acts on the first argument.
-/

public section

namespace LinearMap

variable {R M N : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module R N] (p : M →ₗ[R] N →ₗ[R] R)
  (hp : Function.Bijective p.flip)

/-- The contragredient of `g` for `p` is the action of the inverse dual map on the second
module, using `p` to identify it with the dual of the first. -/
noncomputable def pairingContragredient (g : M ≃ₗ[R] M) : N ≃ₗ[R] N :=
  let e := LinearEquiv.ofBijective p.flip hp
  (e.trans g.symm.dualMap).trans e.symm

/-- An automorphism and its contragredient acting in the two arguments preserve the pairing. -/
@[simp]
theorem apply_pairingContragredient (g : M ≃ₗ[R] M) (x : M) (y : N) :
    p (g x) (p.pairingContragredient hp g y) = p x y := by
  simp [pairingContragredient, ← flip_apply p (g x), LinearEquiv.dualMap_apply]

/-- The pairing preservation equation characterizes the contragredient. -/
theorem eq_pairingContragredient_iff (g : M ≃ₗ[R] M) (h : N ≃ₗ[R] N) :
    h = p.pairingContragredient hp g ↔ ∀ x y, p (g x) (h y) = p x y := by
  refine ⟨fun he x y ↦ he ▸ p.apply_pairingContragredient hp g x y, fun he ↦ ?_⟩
  apply LinearEquiv.ext
  intro y
  apply hp.injective
  ext x
  simpa only [LinearEquiv.apply_symm_apply, flip_apply] using
    (he (g.symm x) y).trans (p.apply_pairingContragredient hp g (g.symm x) y).symm

end LinearMap
