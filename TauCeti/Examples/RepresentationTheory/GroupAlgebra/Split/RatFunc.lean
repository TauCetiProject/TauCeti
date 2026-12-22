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
import TauCeti.RepresentationTheory.GroupAlgebra.Split.EnoughRootsOfUnity
import TauCeti.RingTheory.RootsOfUnity.Basic

/-!
# `𝔽₂(T)` does not split `C₃`

A field in which `3` is invertible and which splits `C₃` contains a primitive cube root of unity
(`TauCeti.exists_isPrimitiveRoot_exponent_of_scalarSchur`). The rational function field
`𝔽₂(T)` contains none: a root of `X² + X + 1` would be algebraic over `𝔽₂`, hence a constant
(`TauCeti.algebraicClosure_ratFunc`), and `X² + X + 1` has no root in `𝔽₂`. So the infinite field
`𝔽₂(T)` does not split `C₃`, although its extension `𝔽₄(T)` does: splitting passes up to
extensions, not down to subfields.

In the other direction, if `K` has characteristic `2` and a primitive cube root of unity, for
instance `K = 𝔽₄`, then the infinite field `K(T)` splits both `C₃` and the symmetric group `S₃`
(`scalarSchur_ratFunc_c₃`, `scalarSchur_ratFunc_perm_fin_three`). The order of `S₃` is not
invertible in `K(T)`, so there the group algebra is not semisimple.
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
      simpa only [map_ofNat, map_one] using
        congrArg (algebraMap (ZMod 2) (RatFunc (ZMod 2))) (by decide : (3 : ZMod 2) = 1)
    simp [Nat.card_eq_fintype_card, h3]
  obtain ⟨ζ, hζ⟩ := exists_isPrimitiveRoot_exponent_of_scalarSchur hG hk
  have hexp : Monoid.exponent C₃ = 3 := by
    rw [Monoid.exponent_multiplicative, ZMod.exponent]
  rw [hexp] at hζ
  refine not_exists_sq_add_self_add_one_eq_zero_ratFunc_zmod_two ⟨ζ, ?_⟩
  linear_combination hζ.one_add_add_sq

section EnoughRootsOfUnity

variable (K : Type*) [Field K] [CharP K 2] [HasEnoughRootsOfUnity K 3]

/-- A finite group of order dividing `6` is split by `K(T)`, for `K` a field of characteristic `2`
with a primitive cube root of unity. -/
private theorem scalarSchur_ratFunc_of_card_dvd_six {G : Type*} [Group G] [Finite G]
    (hG : Nat.card G ∣ 6) (V : FDRep (RatFunc K) G) (hV : Simple V) :
    Module.finrank (RatFunc K) (V ⟶ V) = 1 := by
  have hinj := (algebraMap K (RatFunc K)).injective
  have : CharP (RatFunc K) 2 := charP_of_injective_algebraMap hinj 2
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K 3
  have : HasEnoughRootsOfUnity (RatFunc K) 3 :=
    ⟨⟨_, hζ.map_of_injective hinj⟩, rootsOfUnity.isCyclic (RatFunc K) 3⟩
  refine scalarSchur_of_hasEnoughRootsOfUnity (m := 3) 2 (fun g hg ↦ ?_) V hV
  exact hg.symm.dvd_of_dvd_mul_left ((orderOf_dvd_natCard g).trans hG : orderOf g ∣ 2 * 3)

/-- **`𝔽₄(T)` splits `C₃`**, and so does `K(T)` for every field `K` of characteristic `2` with a
primitive cube root of unity. -/
theorem scalarSchur_ratFunc_c₃ (V : FDRep (RatFunc K) C₃) (hV : Simple V) :
    Module.finrank (RatFunc K) (V ⟶ V) = 1 :=
  scalarSchur_ratFunc_of_card_dvd_six K (by simp [Nat.card_eq_fintype_card]) V hV

/-- **`𝔽₄(T)` splits `S₃`**, whose order is not invertible in characteristic `2`. -/
theorem scalarSchur_ratFunc_perm_fin_three (V : FDRep (RatFunc K) (Equiv.Perm (Fin 3)))
    (hV : Simple V) : Module.finrank (RatFunc K) (V ⟶ V) = 1 :=
  scalarSchur_ratFunc_of_card_dvd_six K
    (by simp [Nat.card_eq_fintype_card, Fintype.card_perm, Nat.factorial]) V hV

end EnoughRootsOfUnity

end TauCeti.GroupAlgebraBlockExamples
