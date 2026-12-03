/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.CategoryTheory.Monad.Adjunction

/-!
# The comonad of extension and restriction of scalars

For a ring map `f : A →+* B`, the adjunction `extendScalars f ⊣ restrictScalars f` gives a comonad
on `ModuleCat B` whose value at a `B`-module `N` is `B ⊗_A N`. Its counit sends `b ⊗ n` to `b • n`
(`ModuleCat.extendRestrictScalarsAdj_counit_app_tmul`) and its comultiplication sends `b ⊗ n` to
`b ⊗ (1 ⊗ n)` (`ModuleCat.toComonad_δ_app_tmul`). A coalgebra for this comonad is therefore a
`B`-linear coaction `N → B ⊗_A N` satisfying the counit and coassociativity laws. When `f` is
faithfully flat these coalgebras are equivalent to `A`-modules (Mathlib's
`ModuleCat.comonadicExtendScalars`).
-/

public section

universe u

open CategoryTheory
open scoped ChangeOfRings

namespace ModuleCat

variable {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B) (N : ModuleCat.{u} B)

/-- The counit of `extendScalars f ⊣ restrictScalars f` sends `b ⊗ n` to `b • n`. -/
lemma extendRestrictScalarsAdj_counit_app_tmul (b : B) (n : (restrictScalars f).obj N) :
    (extendRestrictScalarsAdj f).counit.app N (b ⊗ₜ[A, f] n) = b • (show N from n) := by
  have : (show (extendScalars f).obj ((restrictScalars f).obj N) from b ⊗ₜ[A, f] n) =
      b • (show (extendScalars f).obj ((restrictScalars f).obj N) from (1 : B) ⊗ₜ[A, f] n) := by
    dsimp only
    erw [ExtendScalars.smul_tmul, mul_one]
    rfl
  calc (extendRestrictScalarsAdj f).counit.app N (b ⊗ₜ[A, f] n)
      = (extendRestrictScalarsAdj f).counit.app N
          (b • (show (extendScalars f).obj ((restrictScalars f).obj N) from
            (1 : B) ⊗ₜ[A, f] n)) := congrArg _ this
    _ = b • (extendRestrictScalarsAdj f).counit.app N
          (show (extendScalars f).obj ((restrictScalars f).obj N) from (1 : B) ⊗ₜ[A, f] n) :=
        map_smul _ _ _
    _ = b • (show N from n) := by
        -- `erw` crosses the definitional equality between `N` and its restriction of scalars.
        erw [extendRestrictScalarsAdj_counit_app_apply_one_tmul]

/-- The comultiplication of the comonad of `extendScalars f ⊣ restrictScalars f` sends `b ⊗ n`
to `b ⊗ (1 ⊗ n)`. -/
lemma toComonad_δ_app_tmul (b : B) (n : (restrictScalars f).obj N) :
    (extendRestrictScalarsAdj f).toComonad.δ.app N (b ⊗ₜ[A, f] n) =
      b ⊗ₜ[A, f] (show (restrictScalars f).obj ((extendScalars f).obj ((restrictScalars f).obj N))
        from (1 : B) ⊗ₜ[A, f] n) :=
  rfl

end ModuleCat
