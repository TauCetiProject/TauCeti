/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TrivSqZeroExt.Dual.Basic
public import Mathlib.LinearAlgebra.PerfectPairing.Basic
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Perfectness of the trace pairing on a trivial extension

Under restriction to the two summands the adjoint of the product pairing sends
`(a, f)` to `(f, eval a)`. Thus the pairing is perfect exactly when the algebra
is reflexive over the base. This distinguishes perfectness from the nondegeneracy
already guaranteed by projectivity.

## References

* S. Schroll, *Brauer graph algebras*, [arXiv:1612.00061](https://arxiv.org/abs/1612.00061),
  §3, for the finite-dimensional case.
-/

public section

open scoped TauCeti.DualBimodule
open Module Function

namespace TrivSqZeroExt

variable (k A : Type*) [CommSemiring k] [Semiring A] [Algebra k A]

/-- In particular, the trivial extension of any algebra over a field admits a symmetric
Frobenius functional in the sense of nondegeneracy. -/
theorem isSymmetricFrobenius_of_projective [Projective k A] :
    TauCeti.IsSymmetricFrobenius k (TrivSqZeroExt A (Dual k A)) :=
  isSymmetricFrobenius_of_ker_eval_eq_bot (eval_ker k A)

/-- The associative pairing defined by the canonical trace. -/
def dualPairing : LinearMap.BilinForm k (TrivSqZeroExt A (Dual k A)) :=
  (LinearMap.mul k _).compr₂ (dualTrace k A)

variable {k A}

theorem dualPairing_apply (x y : TrivSqZeroExt A (Dual k A)) :
    dualPairing k A x y = dualTrace k A (x * y) := (rfl)

/-- Associativity of the product pairing. -/
theorem dualPairing_mul (x y z : TrivSqZeroExt A (Dual k A)) :
    dualPairing k A (x * y) z = dualPairing k A x (y * z) := by
  rw [dualPairing_apply, dualPairing_apply, mul_assoc]

@[simp]
theorem flip_dualPairing : LinearMap.flip (dualPairing k A) = dualPairing k A :=
  LinearMap.ext fun x => LinearMap.ext fun y => dualTrace_mul_comm y x

@[simp]
theorem dualPairing_inl (x : TrivSqZeroExt A (Dual k A)) (a : A) :
    dualPairing k A x (inl a) = x.snd a := by
  rw [dualPairing_apply, dualTrace_mul_inl]

@[simp]
theorem dualPairing_inr (x : TrivSqZeroExt A (Dual k A)) (f : Dual k A) :
    dualPairing k A x (inr f) = f x.fst := by
  rw [dualPairing_apply, dualTrace_mul_inr]

/-- Restricting a represented functional to the two summands recovers the dual
coordinate and the image of the algebra coordinate in the double dual. -/
theorem dualPairing_eq_iff (x : TrivSqZeroExt A (Dual k A))
    (φ : Dual k (TrivSqZeroExt A (Dual k A))) :
    dualPairing k A x = φ ↔ (∀ a, x.snd a = φ (inl a)) ∧ (∀ f, f x.fst = φ (inr f)) := by
  constructor
  · rintro rfl
    simp
  · rintro ⟨hl, hr⟩
    refine LinearMap.ext fun y => ?_
    have h := congrArg φ (inl_fst_add_inr_snd_eq y)
    rwa [map_add, ← hl, ← hr, ← dualTrace_mul, ← dualPairing_apply] at h

/-- Injectivity of the adjoint detects injectivity of evaluation. -/
theorem injective_dualPairing_iff :
    Injective (dualPairing k A) ↔ Injective (Dual.eval k A) := by
  constructor
  · intro h a b hab
    have e : dualPairing k A (inl a) = dualPairing k A (inl b) := by
      apply (dualPairing_eq_iff ..).mpr
      simp only [snd_inl, dualPairing_inl, fst_inl, dualPairing_inr, implies_true, true_and]
      exact fun f => LinearMap.congr_fun hab f
    simpa using congrArg fst (h e)
  · intro h x y he
    obtain ⟨hl, hr⟩ := (dualPairing_eq_iff ..).mp he
    exact TrivSqZeroExt.ext (h (LinearMap.ext fun f => (hr f).trans (dualPairing_inr y f)))
      (LinearMap.ext fun a => (hl a).trans (dualPairing_inl y a))

/-- The adjoint is onto precisely when every element of the double dual is evaluation. -/
theorem surjective_dualPairing_iff :
    Surjective (dualPairing k A) ↔ Surjective (Dual.eval k A) := by
  constructor
  · intro h ψ
    obtain ⟨x, hx⟩ := h (ψ.comp ((sndHom A (Dual k A)).restrictScalars k))
    refine ⟨x.fst, LinearMap.ext fun f => ?_⟩
    exact ((dualPairing_eq_iff ..).mp hx).2 f
  · intro h φ
    obtain ⟨a, ha⟩ := h (φ.comp ((inrHom A (Dual k A)).restrictScalars k))
    let f := φ.comp (inlAlgHom k A (Dual k A)).toLinearMap
    refine ⟨inl a + inr f, (dualPairing_eq_iff ..).mpr ⟨?_, ?_⟩⟩
    · intro b
      simp [f]
    · intro g
      rw [fst_add, fst_inl, fst_inr, add_zero]
      exact LinearMap.congr_fun ha g

/-- The canonical trace pairing is perfect precisely over a reflexive algebra. -/
theorem isPerfPair_dualPairing_iff :
    (dualPairing k A).IsPerfPair ↔ IsReflexive k A := by
  have hb : Bijective (dualPairing k A) ↔ Bijective (Dual.eval k A) :=
    and_congr injective_dualPairing_iff surjective_dualPairing_iff
  constructor
  · intro h
    exact ⟨hb.mp (LinearMap.IsPerfPair.bijective_left _)⟩
  · intro h
    have he := hb.mpr (bijective_dual_eval k A)
    exact ⟨he, by rwa [flip_dualPairing]⟩

instance [IsReflexive k A] : (dualPairing k A).IsPerfPair :=
  isPerfPair_dualPairing_iff.mpr inferInstance

variable [IsReflexive k A]

/-- Restricting to the algebra summand gives the dual coordinate of the inverse. -/
@[simp]
theorem snd_dualPairing_symm (φ : Dual k (TrivSqZeroExt A (Dual k A))) (a : A) :
    ((dualPairing k A).toPerfPair.symm φ).snd a = φ (inl a) :=
  ((dualPairing_eq_iff ..).mp ((dualPairing k A).apply_symm_toPerfPair_self φ)).1 a

/-- The algebra coordinate of the inverse represents the restriction to the dual summand. -/
@[simp]
theorem apply_fst_dualPairing_symm (φ : Dual k (TrivSqZeroExt A (Dual k A))) (f : Dual k A) :
    f ((dualPairing k A).toPerfPair.symm φ).fst = φ (inr f) :=
  ((dualPairing_eq_iff ..).mp ((dualPairing k A).apply_symm_toPerfPair_self φ)).2 f

/-- The two restrictions give an explicit inverse to the equivalence with the dual. -/
theorem dualPairing_symm_apply (φ : Dual k (TrivSqZeroExt A (Dual k A))) :
    (dualPairing k A).toPerfPair.symm φ =
      inl ((evalEquiv k A).symm (φ.comp ((inrHom A (Dual k A)).restrictScalars k))) +
      inr (φ.comp (inlAlgHom k A (Dual k A)).toLinearMap) := by
  apply TrivSqZeroExt.ext
  · rw [fst_add, fst_inl, fst_inr, add_zero, LinearEquiv.eq_symm_apply, evalEquiv_apply]
    exact LinearMap.ext fun f => apply_fst_dualPairing_symm φ f
  · simp only [snd_add, snd_inl, snd_inr, zero_add]
    exact LinearMap.ext fun a => snd_dualPairing_symm φ a

end TrivSqZeroExt
