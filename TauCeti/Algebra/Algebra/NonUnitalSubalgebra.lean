/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.NonUnitalSubalgebra

/-!
# Extensionality of non-unital algebra homomorphisms on generators

`NonUnitalAlgHom.ext_of_adjoin_eq_top`: two non-unital `R`-algebra homomorphisms that agree on a
set generating the source as a non-unital `R`-algebra are equal. This is the non-unital,
non-associative counterpart of Mathlib's `AlgHom.ext_of_adjoin_eq_top`, proved in the same way
through the equalizer `NonUnitalAlgHom.equalizer`.
-/

public section

namespace NonUnitalAlgHom

variable {F R A B : Type*} [CommSemiring R] [NonUnitalNonAssocSemiring A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A] [NonUnitalNonAssocSemiring B] [Module R B]
  [FunLike F A B] [NonUnitalAlgHomClass F R A B]

/-- **Non-unital algebra homomorphisms agreeing on generators are equal**: two homomorphisms
agreeing on a set `s` with `NonUnitalAlgebra.adjoin R s = ⊤` are equal. -/
theorem ext_of_adjoin_eq_top {s : Set A} (h : NonUnitalAlgebra.adjoin R s = ⊤) ⦃φ₁ φ₂ : F⦄
    (hs : s.EqOn φ₁ φ₂) : φ₁ = φ₂ :=
  DFunLike.ext _ _ fun _x =>
    NonUnitalAlgebra.adjoin_le (S := equalizer (φ₁ : A →ₙₐ[R] B) φ₂) hs <| h.symm ▸ trivial

end NonUnitalAlgHom
