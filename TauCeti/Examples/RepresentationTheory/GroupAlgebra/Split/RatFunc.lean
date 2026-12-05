/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.RatFunc.Basic
public import TauCeti.Examples.RepresentationTheory.GroupAlgebra.Block.Basic
public import TauCeti.RepresentationTheory.GroupAlgebra.Split.Center
import TauCeti.FieldTheory.FunctionField.ConstantField

/-!
# `𝔽₂(T)` does not split `C₃`

A field in which `3` is invertible and which splits `C₃` contains a primitive cube root of unity
(`TauCeti.exists_isPrimitiveRoot_exponent_of_scalarSchur`). The rational function field
`𝔽₂(T)` contains none: a root of `X² + X + 1` would be algebraic over `𝔽₂`, hence a constant
(`TauCeti.algebraicClosure_ratFunc`), and `X² + X + 1` has no root in `𝔽₂`. So the infinite field
`𝔽₂(T)` does not split `C₃`, although its extension `𝔽₄(T)` does: splitting passes up to
extensions, not down to subfields.
-/

public section

open CategoryTheory

namespace TauCeti.GroupAlgebraBlockExamples

/-- `X² + X + 1` has no root in `𝔽₂(T)`. -/
theorem not_exists_sq_add_self_add_one_eq_zero_ratFunc_zmod_two :
    ¬ ∃ α : RatFunc (ZMod 2), α ^ 2 + α + 1 = 0 := by
  rintro ⟨α, hα⟩
  have halg : IsAlgebraic (ZMod 2) α :=
    ⟨Polynomial.X ^ 2 + Polynomial.X + 1, Polynomial.Monic.ne_zero (by monicity!),
      by simpa using hα⟩
  have hmem : α ∈ algebraicClosure (ZMod 2) (RatFunc (ZMod 2)) :=
    mem_algebraicClosure_iff.mpr halg
  rw [algebraicClosure_ratFunc, IntermediateField.mem_bot] at hmem
  obtain ⟨a, rfl⟩ := hmem
  have ha : a ^ 2 + a + 1 = 0 := by
    apply (algebraMap (ZMod 2) (RatFunc (ZMod 2))).injective
    simp only [map_add, map_pow, map_one, map_zero]
    exact hα
  have key : ∀ b : ZMod 2, b ^ 2 + b + 1 ≠ 0 := by decide
  exact key a ha

/-- **`𝔽₂(T)` does not split `C₃`**: some simple finite-dimensional representation of `C₃` over
`𝔽₂(T)` has an endomorphism space of dimension other than `1`. -/
theorem not_scalarSchur_ratFunc_zmod_two_c₃ :
    ¬ ∀ V : FDRep (RatFunc (ZMod 2)) C₃, Simple V →
      Module.finrank (RatFunc (ZMod 2)) (V ⟶ V) = 1 := by
  intro hk
  have hG : IsUnit (Nat.card C₃ : RatFunc (ZMod 2)) := by
    have h3 : (3 : RatFunc (ZMod 2)) = 1 := by
      rw [← map_ofNat (algebraMap (ZMod 2) (RatFunc (ZMod 2))) 3,
        show (OfNat.ofNat 3 : ZMod 2) = 1 by decide, map_one]
    simp [Nat.card_eq_fintype_card, h3]
  obtain ⟨ζ, hζ⟩ := exists_isPrimitiveRoot_exponent_of_scalarSchur hG hk
  have hexp : Monoid.exponent C₃ = 3 := by
    rw [Monoid.exponent_multiplicative, ZMod.exponent]
  rw [hexp] at hζ
  refine not_exists_sq_add_self_add_one_eq_zero_ratFunc_zmod_two ⟨ζ, ?_⟩
  have h := hζ.geom_sum_eq_zero (by norm_num)
  simpa [Finset.sum_range_succ, add_comm, add_left_comm, add_assoc, sq] using h

end TauCeti.GroupAlgebraBlockExamples
