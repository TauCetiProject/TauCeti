/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.NatInt
public import TauCeti.Algebra.Regular.SMul

/-!
# Reductions modulo a scalar: natural numbers and trivial modules

Basic facts about `TauCeti.IsSMulReductionMod`.

* `TauCeti.isSMulReductionMod_natCast_iff`: a reduction modulo the image of `n` in the scalar ring
  is a reduction modulo the natural number `n`.
* `TauCeti.isSMulReductionMod_of_subsingleton`: a map between trivial modules is a reduction modulo
  every scalar.
-/

public section

namespace TauCeti

/-- On an `R`-module, a map is a reduction modulo `(n : R)` if and only if it is a reduction modulo
the natural number `n`. -/
theorem isSMulReductionMod_natCast_iff {R M N : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    [Zero N] {n : ℕ} {f : M → N} : IsSMulReductionMod (n : R) f ↔ IsSMulReductionMod n f := by
  simp only [isSMulReductionMod_iff, Nat.cast_smul_eq_nsmul]

/-- A map between types with one element is a reduction modulo every scalar. -/
theorem isSMulReductionMod_of_subsingleton {R M N : Type*} [SMul R M] [Zero N]
    [Nonempty M] [Subsingleton M] [Subsingleton N] (r : R) (f : M → N) : IsSMulReductionMod r f :=
  (isSMulReductionMod_iff r f).2 ⟨Function.surjective_to_subsingleton f,
    fun x ↦ iff_of_true (Subsingleton.elim _ _) ⟨x, Subsingleton.elim _ _⟩⟩

end TauCeti
