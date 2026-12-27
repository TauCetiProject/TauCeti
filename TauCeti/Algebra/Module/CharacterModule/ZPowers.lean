/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.CharacterModule.MatlisGenerator
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Characters of a cyclic subgroup

A primitive root gives coordinates on its powers and hence on their ℚ/ℤ-valued characters.
-/

public section

namespace IsPrimitiveRoot

variable {R : Type*} [CommRing R] {ζ : Rˣ} {n : ℕ} [NeZero n]

/-- Parametrize the characters of the powers of a primitive root by residues modulo its order. -/
noncomputable def zmodEquivZPowersChar (h : IsPrimitiveRoot ζ n) :
    ZMod n ≃+ (Additive (Subgroup.zpowers ζ) →+ AddCircle (1 : ℚ)) :=
  (CharacterModule.isMatlisGenerator_toRatAddCircle n).linearEquiv.toAddEquiv.trans
    h.zmodEquivZPowers.addMonoidHomCongrLeft

/-- The character indexed by `a` takes the power indexed by `b` to `ab / n` modulo ℤ. -/
@[simp]
theorem zmodEquivZPowersChar_apply (h : IsPrimitiveRoot ζ n) (a b : ZMod n) :
    h.zmodEquivZPowersChar a (h.zmodEquivZPowers b) = ZMod.toRatAddCircle n (a * b) := by
  change ((CharacterModule.isMatlisGenerator_toRatAddCircle n).linearEquiv a)
    (h.zmodEquivZPowers.symm (h.zmodEquivZPowers b)) = _
  rw [AddEquiv.symm_apply_apply]
  exact DFunLike.congr_fun
    ((CharacterModule.isMatlisGenerator_toRatAddCircle n).linearEquiv_apply a) b

end IsPrimitiveRoot
