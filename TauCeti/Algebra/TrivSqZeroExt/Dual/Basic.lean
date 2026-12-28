/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TrivSqZeroExt.Finite
public import TauCeti.LinearAlgebra.Dual.Bimodule.Basic
public import TauCeti.Algebra.Algebra.Frobenius.Symmetric

/-!
# The trivial extension by the dual bimodule

For a `k`-algebra `A`, use `TrivSqZeroExt A (Module.Dual k A)` with the scoped actions
of `TauCeti.DualBimodule`. Evaluation at one on the second summand is a trace. Its product
pairing exchanges the two summands, pairing each with the other by evaluation.

The trace is a symmetric Frobenius functional exactly when the functionals on `A` detect
zero. Over a ring this amounts to injectivity of the map to the double dual.

## References

* S. Schroll, *Brauer graph algebras*, [arXiv:1612.00061](https://arxiv.org/abs/1612.00061),
  §3, discussion preceding Theorem 3.3.
-/

public section

open scoped TauCeti.DualBimodule
open Module

namespace TauCeti.DualBimodule

variable {k A : Type*} [CommSemiring k] [Semiring A] [Algebra k A]

/-- Fix the pointwise base scalar on the dual summand before specializing to `A = k`.
Otherwise the scoped precomposition action can take precedence over the pointwise action. -/
scoped instance dualExtSMul : SMul k (TrivSqZeroExt A (Dual k A)) := inferInstance

/-- The multiplicative action of base scalars acts pointwise on the dual summand. -/
scoped instance dualExtMulAction : MulAction k (TrivSqZeroExt A (Dual k A)) := inferInstance

/-- The pointwise base scalar action on the trivial extension distributes over addition. -/
scoped instance dualExtDistribMulAction :
    DistribMulAction k (TrivSqZeroExt A (Dual k A)) := inferInstance

/-- The base module structure uses the pointwise action on the dual even when `A = k`. -/
scoped instance dualExtModule : Module k (TrivSqZeroExt A (Dual k A)) := inferInstance

/-- Use the base algebra structure with pointwise scalar action also when `A = k`. -/
scoped instance dualExtAlgebra : Algebra k (TrivSqZeroExt A (Dual k A)) := inferInstance

/-- Specialize product finiteness before `A = k` can select precomposition on the dual. -/
scoped instance dualExtFinite [Module.Finite k A] [Module.Finite k (Dual k A)] :
    Module.Finite k (TrivSqZeroExt A (Dual k A)) := inferInstance

end TauCeti.DualBimodule

namespace TrivSqZeroExt

variable {k A : Type*} [CommSemiring k] [Semiring A] [Algebra k A]

/-- For the dual bimodule with values in any base module, the second component of
the product evaluates by precomposing with left and right multiplication. -/
theorem snd_mul_linearMap_apply {N : Type*} [AddCommMonoid N] [Module k N]
    (x y : TrivSqZeroExt A (A →ₗ[k] N)) (a : A) :
    (x * y).snd a = y.snd (a * x.fst) + x.snd (y.fst * a) := by
  simp [snd_mul]

/-- The canonical functional on the trivial extension, sending `(a, f)` to `f 1`. -/
def dualTrace (k A : Type*) [CommSemiring k] [Semiring A] [Algebra k A] :
    Dual k (TrivSqZeroExt A (Dual k A)) where
  toFun x := x.snd 1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem dualTrace_apply (x : TrivSqZeroExt A (Dual k A)) :
    dualTrace k A x = x.snd 1 := (rfl)

@[simp]
theorem dualTrace_inl (a : A) :
    dualTrace k A (inl a) = 0 := by
  simp [dualTrace_apply]

@[simp]
theorem dualTrace_inr (f : Dual k A) : dualTrace k A (inr f) = f 1 := by
  simp [dualTrace_apply]

/-- The product pairing is the sum of the two cross evaluations. -/
theorem dualTrace_mul (x y : TrivSqZeroExt A (Dual k A)) :
    dualTrace k A (x * y) = x.snd y.fst + y.snd x.fst := by
  rw [dualTrace_apply, snd_mul_linearMap_apply, one_mul, mul_one, add_comm]

/-- The canonical functional is a trace for every algebra. -/
theorem dualTrace_mul_comm (x y : TrivSqZeroExt A (Dual k A)) :
    dualTrace k A (x * y) = dualTrace k A (y * x) := by
  rw [dualTrace_mul, dualTrace_mul, add_comm]

@[simp]
theorem dualTrace_mul_inl (x : TrivSqZeroExt A (Dual k A)) (a : A) :
    dualTrace k A (x * inl a) = x.snd a := by
  simp [dualTrace_mul]

@[simp]
theorem dualTrace_mul_inr (x : TrivSqZeroExt A (Dual k A)) (f : Dual k A) :
    dualTrace k A (x * inr f) = f x.fst := by
  simp [dualTrace_mul]

@[simp]
theorem dualTrace_inl_mul (a : A) (x : TrivSqZeroExt A (Dual k A)) :
    dualTrace k A (inl a * x) = x.snd a := by
  rw [dualTrace_mul_comm, dualTrace_mul_inl]

@[simp]
theorem dualTrace_inr_mul (f : Dual k A) (x : TrivSqZeroExt A (Dual k A)) :
    dualTrace k A (inr f * x) = f x.fst := by
  rw [dualTrace_mul_comm, dualTrace_mul_inr]

/-- Description of the radical of the product pairing. -/
theorem forall_dualTrace_mul_eq_zero_iff (x : TrivSqZeroExt A (Dual k A)) :
    (∀ y, dualTrace k A (x * y) = 0) ↔ x.snd = 0 ∧ Dual.eval k A x.fst = 0 := by
  constructor
  · intro h
    exact ⟨LinearMap.ext fun a => by simpa using h (inl a),
      LinearMap.ext fun f => by simpa using h (inr f)⟩
  · rintro ⟨hs, hf⟩ y
    rw [dualTrace_mul, hs, ← Dual.eval_apply k A x.fst, hf]
    simp

/-- Nondegeneracy amounts to detection of zero by the dual, also over semirings. -/
theorem isFrobeniusFunctional_dualTrace_iff :
    (dualTrace k A).IsFrobeniusFunctional ↔ LinearMap.ker (Dual.eval k A) = ⊥ := by
  rw [LinearMap.isFrobeniusFunctional_iff, LinearMap.ker_eq_bot']
  constructor
  · intro h a ha
    have e := h.1 (inl a) ((forall_dualTrace_mul_eq_zero_iff _).mpr (by simp [ha]))
    simpa using congrArg fst e
  · intro h
    have sep (x : TrivSqZeroExt A (Dual k A)) (hx : ∀ y, dualTrace k A (x * y) = 0) :
        x = 0 := by
      obtain ⟨hs, hf⟩ := (forall_dualTrace_mul_eq_zero_iff x).mp hx
      exact TrivSqZeroExt.ext (h _ hf) hs
    exact ⟨sep, fun y hy => sep y fun x => (dualTrace_mul_comm y x).trans (hy x)⟩

/-- The canonical trace is symmetric Frobenius precisely for a zero evaluation kernel. -/
theorem isSymmetricFrobeniusFunctional_dualTrace_iff :
    (dualTrace k A).IsSymmetricFrobeniusFunctional ↔ LinearMap.ker (Dual.eval k A) = ⊥ :=
  ⟨fun h => isFrobeniusFunctional_dualTrace_iff.mp h.isFrobeniusFunctional,
    fun h => ⟨isFrobeniusFunctional_dualTrace_iff.mpr h, dualTrace_mul_comm⟩⟩

/-- A dual detecting zero makes the trivial extension symmetric Frobenius. -/
theorem isSymmetricFrobenius_of_ker_eval_eq_bot (h : LinearMap.ker (Dual.eval k A) = ⊥) :
    TauCeti.IsSymmetricFrobenius k (TrivSqZeroExt A (Dual k A)) :=
  (TauCeti.isSymmetricFrobenius_iff ..).mpr
    ⟨dualTrace k A, isSymmetricFrobeniusFunctional_dualTrace_iff.mpr h⟩

variable (k A)

/-- If `A` is projective over the commutative semiring `k`, the trivial extension by
its dual is symmetric Frobenius. This applies to every algebra over a field. -/
theorem isSymmetricFrobenius_of_projective [Projective k A] :
    TauCeti.IsSymmetricFrobenius k (TrivSqZeroExt A (Dual k A)) :=
  isSymmetricFrobenius_of_ker_eval_eq_bot (eval_ker k A)

end TrivSqZeroExt
