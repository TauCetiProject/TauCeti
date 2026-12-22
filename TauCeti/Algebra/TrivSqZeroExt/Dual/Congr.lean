/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TrivSqZeroExt.Dual.Pairing

/-!
# Transport of dual trivial extensions

An algebra isomorphism transports the algebra summand covariantly and the dual summand
by precomposition with its inverse. The resulting algebra isomorphism preserves the
canonical trace and identifies the two product pairings.
-/

public section

open scoped TauCeti.DualBimodule
open Module

namespace TrivSqZeroExt

variable {k A B C : Type*} [CommSemiring k] [Semiring A] [Semiring B] [Semiring C]
  [Algebra k A] [Algebra k B] [Algebra k C]

/-- Transport the algebra coordinate by the isomorphism and pull the dual coordinate
back along its inverse. Both actions are needed when the algebras are noncommutative. -/
def dualCongr (e : A ≃ₐ[k] B) :
    TrivSqZeroExt A (Dual k A) ≃ₐ[k] TrivSqZeroExt B (Dual k B) where
  toFun x := inl (e x.fst) + inr (e.symm.toLinearEquiv.dualMap x.snd)
  invFun y := inl (e.symm y.fst) + inr (e.toLinearEquiv.dualMap y.snd)
  left_inv x := by
    apply TrivSqZeroExt.ext
    · simp
    · exact LinearMap.ext fun a => by simp
  right_inv y := by
    apply TrivSqZeroExt.ext
    · simp
    · exact LinearMap.ext fun b => by simp
  map_add' x y := by
    apply TrivSqZeroExt.ext <;> simp
  map_mul' x y := by
    apply TrivSqZeroExt.ext
    · simp
    · exact LinearMap.ext fun b => by simp
  map_smul' r x := by
    apply TrivSqZeroExt.ext <;> simp

@[simp]
theorem fst_dualCongr (e : A ≃ₐ[k] B) (x : TrivSqZeroExt A (Dual k A)) :
    (dualCongr e x).fst = e x.fst := by
  simp [dualCongr]

@[simp]
theorem snd_dualCongr (e : A ≃ₐ[k] B) (x : TrivSqZeroExt A (Dual k A)) :
    (dualCongr e x).snd = e.symm.toLinearEquiv.dualMap x.snd := by
  simp [dualCongr]

@[simp]
theorem dualCongr_inl (e : A ≃ₐ[k] B) (a : A) :
    dualCongr e (inl a) = inl (e a) := by
  apply TrivSqZeroExt.ext <;> simp

@[simp]
theorem dualCongr_inr (e : A ≃ₐ[k] B) (f : Dual k A) :
    dualCongr e (inr f) = inr (e.symm.toLinearEquiv.dualMap f) := by
  apply TrivSqZeroExt.ext <;> simp

@[simp]
theorem dualCongr_refl :
    dualCongr (AlgEquiv.refl : A ≃ₐ[k] A) = AlgEquiv.refl := by
  apply AlgEquiv.ext
  intro x
  apply TrivSqZeroExt.ext
  · simp
  · exact LinearMap.ext fun a => by simp

theorem dualCongr_trans (e : A ≃ₐ[k] B) (e' : B ≃ₐ[k] C) :
    dualCongr (e.trans e') = (dualCongr e).trans (dualCongr e') := by
  apply AlgEquiv.ext
  intro x
  apply TrivSqZeroExt.ext
  · simp
  · exact LinearMap.ext fun c => by simp

@[simp]
theorem dualCongr_symm (e : A ≃ₐ[k] B) : (dualCongr e).symm = dualCongr e.symm :=
  AlgEquiv.ext fun _ => rfl

/-- The canonical functional is invariant under transport. -/
@[simp]
theorem dualTrace_dualCongr (e : A ≃ₐ[k] B) (x : TrivSqZeroExt A (Dual k A)) :
    dualTrace k B (dualCongr e x) = dualTrace k A x := by
  simp [dualTrace_apply]

/-- Transport is an isometry of the canonical pairings. -/
@[simp]
theorem dualPairing_dualCongr (e : A ≃ₐ[k] B) (x y : TrivSqZeroExt A (Dual k A)) :
    dualPairing k B (dualCongr e x) (dualCongr e y) = dualPairing k A x y := by
  rw [dualPairing_apply, ← map_mul, dualTrace_dualCongr, dualPairing_apply]

end TrivSqZeroExt
