/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.LocalizedModule.Basic
import Mathlib.Algebra.Module.LocalizedModule.Away

/-!
# Projection from a product of modules

Over a product of commutative semirings, localization at the idempotent supported at one
index retains just that coordinate. The projection realizes this localization on modules,
so computations after base change to a factor can be made on the corresponding module.
-/

public section

/-- Projection to the `i`-th module is localization away from the idempotent supported at `i`,
with each factor viewed as a module over the product by evaluation. -/
theorem Pi.isLocalizedModule_away_single {ι : Type*} [DecidableEq ι] {R : ι → Type*}
    [∀ j, CommSemiring (R j)] (M : ι → Type*) [∀ j, AddCommMonoid (M j)]
    [∀ j, Module (R j) (M j)] (i : ι) :
    let _ : ∀ j, Module (∀ k, R k) (M j) := fun j ↦ Module.compHom (M j) (Pi.evalRingHom R j)
    IsLocalizedModule.Away (Pi.single i 1 : ∀ j, R j) (LinearMap.proj (φ := M) i) := by
  intro _
  -- With scalars restricted along evaluation, a tuple acts by its j-th entry.
  have ha (j : ι) (a : ∀ k, R k) (m : M j) : a • m = a j • m := by
    rw [MulAction.compHom_smul_def, RingHom.coe_toMonoidHom, Pi.evalRingHom_apply]
  refine IsLocalizedModule.Away.mk ?_ (fun x ↦ ⟨0, Pi.single i x, by simp⟩) ?_
  · refine ⟨1, ?_⟩
    ext x
    simp [ha]
  · intro x y h
    refine ⟨1, ?_⟩
    rw [LinearMap.proj_apply, LinearMap.proj_apply] at h
    have hs (z : ∀ j, M j) := Pi.single_op (fun j (a : R j) ↦ a • z j)
      (fun j ↦ zero_smul (R j) (z j)) i 1
    simp only [pow_one, Pi.smul_def, ha, ← hs, h]
