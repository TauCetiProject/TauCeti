/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.InfinityType
import TauCeti.NumberTheory.NumberField.Global.Ideles.WeakApproximation

/-!
# The finite restriction of a Hecke character

A continuous idele-class character is determined by its values on the finite ideles, by weak
approximation at infinity. In particular a character with a nonzero complex angular frequency
has infinite order even after restriction to the finite ideles. This detects nontriviality of
powers of the character in finite Euler products.

The angular nontriviality application is that of `New.IsHeckeOfType.ne_one` and
`New.IsHeckeOfType.pow` in `Lib/ClassField/HeckeL/ContinuationAtOne.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) (revision `72fead1`); here it follows
from density and the infinity-type classification for idele-class characters.
-/

public section
noncomputable section

open IsDedekindDomain NumberField
open scoped NumberField

namespace TauCeti.GlobalNumberFields.HeckeCharacter

variable {K : Type*} [Field K] [NumberField K]

/-- Restrict a Hecke character to the finite ideles, adjoining infinite component `1` before
passing to the idele class. -/
def finitePart : HeckeCharacter K →* ((FiniteAdeleRing (𝓞 K) K)ˣ →ₜ* ℂˣ) where
  toFun χ := χ.comp (IdeleClassGroup.ofFiniteIdele (𝓞 K) K)
  map_one' := ContinuousMonoidHom.ext fun _ ↦ rfl
  map_mul' _ _ := ContinuousMonoidHom.ext fun _ ↦ rfl

/-- The finite restriction evaluates at the idele with trivial infinite component. -/
@[simp] theorem finitePart_apply (χ : HeckeCharacter K) (a : (FiniteAdeleRing (𝓞 K) K)ˣ) :
    χ.finitePart a = χ (QuotientGroup.mk (IdeleGroup.ofFiniteIdele (𝓞 K) K a)) := by
  simp [finitePart]

/-- A Hecke character is determined by its finite restriction. -/
theorem finitePart_injective : Function.Injective (finitePart (K := K)) := by
  intro χ ψ h
  apply ContinuousMonoidHom.ext
  have he := (IdeleClassGroup.denseRange_ofFiniteIdele K).equalizer χ.continuous ψ.continuous
    (funext fun a ↦ DFunLike.congr_fun h a)
  exact congrFun he

/-- Two Hecke characters agree on the finite ideles exactly when they are equal. -/
@[simp] theorem finitePart_inj {χ ψ : HeckeCharacter K} : χ.finitePart = ψ.finitePart ↔ χ = ψ :=
  finitePart_injective.eq_iff

/-- A Hecke character is trivial if and only if its finite restriction is trivial. -/
@[simp] theorem finitePart_eq_one_iff {χ : HeckeCharacter K} : χ.finitePart = 1 ↔ χ = 1 := by
  simpa only [map_one] using (finitePart_inj (χ := χ) (ψ := 1))

/-- A Hecke character with a nonzero complex angular frequency has infinite order even after
restriction to the finite ideles. -/
theorem not_isOfFinOrder_finitePart_of_complexAngularFrequency_ne_zero (χ : HeckeCharacter K)
    {w : {v : InfinitePlace K // v.IsComplex}} (hw : χ.infinityType.complexAngularFrequency w ≠ 0) :
    ¬ IsOfFinOrder χ.finitePart := by
  intro h
  have hχ : χ.IsFiniteOrder := (finitePart_injective.isOfFinOrder_iff).mp h
  exact hw (by
    rw [infinityType_eq_toContinuous_realParity hχ,
      FiniteOrderInfinityType.toContinuous_complexAngularFrequency])

/-- Every positive power of the finite restriction is nontrivial if the Hecke character has a
nonzero complex angular frequency. -/
theorem finitePart_pow_ne_one_of_complexAngularFrequency_ne_zero (χ : HeckeCharacter K)
    {w : {v : InfinitePlace K // v.IsComplex}} (hw : χ.infinityType.complexAngularFrequency w ≠ 0)
    {n : ℕ} (hn : n ≠ 0) : χ.finitePart ^ n ≠ 1 := fun h ↦
  χ.not_isOfFinOrder_finitePart_of_complexAngularFrequency_ne_zero hw
    (isOfFinOrder_iff_pow_eq_one.mpr ⟨n, Nat.pos_of_ne_zero hn, h⟩)

end TauCeti.GlobalNumberFields.HeckeCharacter
