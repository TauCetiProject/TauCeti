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

open TrivSqZeroExt

namespace AlgEquiv

variable {k A B C : Type*} [CommSemiring k] [Semiring A] [Semiring B] [Semiring C]
  [Algebra k A] [Algebra k B] [Algebra k C]

private def dualCongrLinearEquiv (e : A ≃ₐ[k] B) :
    TrivSqZeroExt A (Dual k A) ≃ₗ[k] TrivSqZeroExt B (Dual k B) where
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
  map_add' x y := by apply TrivSqZeroExt.ext <;> simp
  map_smul' c x := by apply TrivSqZeroExt.ext <;> simp

private theorem fst_dualCongrLinearEquiv (e : A ≃ₐ[k] B) (x : TrivSqZeroExt A (Dual k A)) :
    (dualCongrLinearEquiv e x).fst = e x.fst := by
  simp [dualCongrLinearEquiv]

private theorem snd_dualCongrLinearEquiv (e : A ≃ₐ[k] B) (x : TrivSqZeroExt A (Dual k A)) :
    (dualCongrLinearEquiv e x).snd = e.symm.toLinearEquiv.dualMap x.snd := by
  simp [dualCongrLinearEquiv]

/-- Transport the algebra coordinate by the isomorphism and pull the dual coordinate
back along its inverse. Both actions are needed when the algebras are noncommutative. -/
def trivSqZeroExtDualCongr (e : A ≃ₐ[k] B) :
    TrivSqZeroExt A (Dual k A) ≃ₐ[k] TrivSqZeroExt B (Dual k B) :=
  AlgEquiv.ofLinearEquiv (dualCongrLinearEquiv e) fun x y => by
    apply TrivSqZeroExt.ext
    · simp only [fst_dualCongrLinearEquiv, fst_mul, map_mul]
    · refine LinearMap.ext fun b => ?_
      rw [snd_dualCongrLinearEquiv, snd_mul_linearMap_apply,
        fst_dualCongrLinearEquiv, fst_dualCongrLinearEquiv,
        snd_dualCongrLinearEquiv, snd_dualCongrLinearEquiv]
      simp

@[simp]
theorem fst_trivSqZeroExtDualCongr (e : A ≃ₐ[k] B) (x : TrivSqZeroExt A (Dual k A)) :
    (trivSqZeroExtDualCongr e x).fst = e x.fst :=
  fst_dualCongrLinearEquiv e x

@[simp]
theorem snd_trivSqZeroExtDualCongr (e : A ≃ₐ[k] B) (x : TrivSqZeroExt A (Dual k A)) :
    (trivSqZeroExtDualCongr e x).snd = e.symm.toLinearEquiv.dualMap x.snd :=
  snd_dualCongrLinearEquiv e x

@[simp]
theorem trivSqZeroExtDualCongr_inl (e : A ≃ₐ[k] B) (a : A) :
    trivSqZeroExtDualCongr e (inl a) = inl (e a) := by
  apply TrivSqZeroExt.ext <;> simp

@[simp]
theorem trivSqZeroExtDualCongr_inr (e : A ≃ₐ[k] B) (f : Dual k A) :
    trivSqZeroExtDualCongr e (inr f) = inr (e.symm.toLinearEquiv.dualMap f) := by
  apply TrivSqZeroExt.ext <;> simp

@[simp]
theorem trivSqZeroExtDualCongr_refl :
    trivSqZeroExtDualCongr (AlgEquiv.refl : A ≃ₐ[k] A) = AlgEquiv.refl := by
  apply AlgEquiv.ext
  intro x
  apply TrivSqZeroExt.ext
  · simp
  · exact LinearMap.ext fun a => by simp

theorem trivSqZeroExtDualCongr_trans (e : A ≃ₐ[k] B) (e' : B ≃ₐ[k] C) :
    trivSqZeroExtDualCongr (e.trans e') =
      (trivSqZeroExtDualCongr e).trans (trivSqZeroExtDualCongr e') := by
  apply AlgEquiv.ext
  intro x
  apply TrivSqZeroExt.ext
  · simp
  · exact LinearMap.ext fun c => by simp

@[simp]
theorem trivSqZeroExtDualCongr_symm (e : A ≃ₐ[k] B) :
    (trivSqZeroExtDualCongr e).symm = trivSqZeroExtDualCongr e.symm := by
  apply AlgEquiv.ext
  intro x
  rw [AlgEquiv.symm_apply_eq, ← AlgEquiv.trans_apply, ← trivSqZeroExtDualCongr_trans,
    AlgEquiv.symm_trans_self, trivSqZeroExtDualCongr_refl]
  simp

/-- The canonical functional is invariant under transport. -/
@[simp]
theorem dualTrace_trivSqZeroExtDualCongr (e : A ≃ₐ[k] B) (x : TrivSqZeroExt A (Dual k A)) :
    dualTrace k B (trivSqZeroExtDualCongr e x) = dualTrace k A x := by
  simp [dualTrace_apply]

/-- Transport is an isometry of the canonical pairings. -/
@[simp]
theorem dualPairing_trivSqZeroExtDualCongr (e : A ≃ₐ[k] B) (x y : TrivSqZeroExt A (Dual k A)) :
    dualPairing k B (trivSqZeroExtDualCongr e x) (trivSqZeroExtDualCongr e y) =
      dualPairing k A x y := by
  rw [dualPairing_apply, ← map_mul, dualTrace_trivSqZeroExtDualCongr, dualPairing_apply]

end AlgEquiv
