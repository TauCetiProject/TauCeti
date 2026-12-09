/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Adeles.GaloisDescent

/-!
# Injectivity of the extension map of finite adeles

For an extension of number fields `L/K`, the extension map of finite adeles `𝔸_K^∞ → 𝔸_L^∞` is
injective (`finiteAdeleExtension_injective`). It is the finite part of the extension map of
adeles `𝔸_K → 𝔸_L`, which is injective by `adeleExtension_injective`.

## Main results

* `TauCeti.GlobalNumberFields.finiteAdeleExtension_injective`: the extension map of finite adeles
  is injective.

## References

* J. Neukirch, *Algebraic Number Theory*, Chapter VI, §2.
-/

public section

open IsDedekindDomain NumberField

namespace TauCeti.GlobalNumberFields

variable (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

/-- **The extension map of finite adeles is injective**: it is the finite part of the extension
map of adeles. -/
theorem finiteAdeleExtension_injective :
    Function.Injective (finiteAdeleExtension (𝓞 K) K (𝓞 L) L) := fun f g h ↦
  congrArg Prod.snd (adeleExtension_injective K L (Prod.ext (by simp) (by simpa) :
    adeleExtension (𝓞 K) K (𝓞 L) L (0, f) = adeleExtension (𝓞 K) K (𝓞 L) L (0, g)))

end TauCeti.GlobalNumberFields
