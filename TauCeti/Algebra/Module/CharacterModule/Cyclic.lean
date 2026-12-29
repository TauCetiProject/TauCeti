/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.CharacterModule.MatlisGenerator
public import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Characters of a finite cyclic group

Choosing a generator identifies the group and its ℚ/ℤ-valued character group with
the same residue group.
-/

public section

namespace TauCeti.CharacterModule

variable {G : Type*} [AddGroup G] {g : G} (hg : ∀ x, x ∈ AddSubgroup.zmultiples g)
  {n : ℕ} [NeZero n] (hn : Nat.card G = n)

/-- Parametrize the characters of a finite cyclic group by their values on a generator. -/
noncomputable def zmodEquivOfGenerator : ZMod n ≃+ (G →+ AddCircle (1 : ℚ)) :=
  (_root_.CharacterModule.isMatlisGenerator_toRatAddCircle n).linearEquiv.toAddEquiv.trans
    (zmodAddEquivOfGenerator hg hn).addMonoidHomCongrLeft

/-- The character indexed by `a` takes the element indexed by `b` to `ab / n` modulo ℤ. -/
@[simp]
theorem zmodEquivOfGenerator_apply (a b : ZMod n) :
    zmodEquivOfGenerator hg hn a (zmodAddEquivOfGenerator hg hn b) =
      ZMod.toRatAddCircle n (a * b) := by
  -- Rewriting trans_apply cannot see through CharacterModule to the additive hom type.
  -- Expose precomposition by the inverse and evaluate the Matlis character at b.
  have hχ := _root_.CharacterModule.isMatlisGenerator_toRatAddCircle n
  change (hχ.linearEquiv a)
    ((zmodAddEquivOfGenerator hg hn).symm (zmodAddEquivOfGenerator hg hn b)) = _
  rw [AddEquiv.symm_apply_apply]
  exact DFunLike.congr_fun (hχ.linearEquiv_apply a) b

/-- The character indexed by `a` sends the generator to `a / n` modulo ℤ. -/
@[simp]
theorem zmodEquivOfGenerator_apply_generator (a : ZMod n) :
    zmodEquivOfGenerator hg hn a g = ZMod.toRatAddCircle n a := by
  simpa using zmodEquivOfGenerator_apply hg hn a 1

/-- Evaluation on an integer multiple of the generator. -/
@[simp]
theorem zmodEquivOfGenerator_apply_zsmul (a : ZMod n) (k : ℤ) :
    zmodEquivOfGenerator hg hn a (k • g) = ZMod.toRatAddCircle n (a * k) := by
  simpa only [zmodAddEquivOfGenerator_apply_intCast] using
    zmodEquivOfGenerator_apply hg hn a k

/-- Evaluation on a natural multiple of the generator. -/
@[simp]
theorem zmodEquivOfGenerator_apply_nsmul (a : ZMod n) (k : ℕ) :
    zmodEquivOfGenerator hg hn a (k • g) = ZMod.toRatAddCircle n (a * k) := by
  simpa only [Int.cast_natCast, natCast_zsmul] using
    zmodEquivOfGenerator_apply_zsmul hg hn a k

end TauCeti.CharacterModule
