/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.GlobalDimension
public import TauCeti.CategoryTheory.Preadditive.ModCat.Baer.Basic

import TauCeti.CategoryTheory.Preadditive.ModCat.Baer.Ext

/-!
# Global dimension detected by cyclic modules

A cyclic module over a preadditive category `C` is a quotient of a representable. The global
dimension of `ModCat.{v} C` is at most `n` exactly when every cyclic module has projective
dimension at most `n` (`TauCeti.ModCat.globalDimension_le_iff_cyclic`). For modules over a
ring this is Auslander's bound of the global dimension by the cyclic modules `R ⧸ I`, stated as
`ModuleCat.hasProjectiveDimensionLE_of_quotients`.

The criterion assumes that `ModCat.{v} C` has enough injectives. This holds when `C` is
essentially small in the universe `v`, where `ModCat.{v} C` is Grothendieck abelian.

## References

* M. Auslander, *On the dimension of modules and algebras III. Global dimension*,
  Nagoya Math. J. 9 (1955), 67–77, Theorem 1 (a)–(b), for the ring case.
-/

public section

open CategoryTheory Limits Abelian

namespace TauCeti.ModCat

universe u v

variable (C : Type u) [Category.{v} C] [Preadditive C]

/-- **Auslander's cyclic-module criterion.** If `ModCat.{v} C` has enough injectives (for
instance when `C` is essentially small in the universe `v`), its global dimension is at most `n`
exactly when every quotient of a representable has projective dimension at most `n`. -/
theorem globalDimension_le_iff_cyclic [EnoughInjectives (ModCat.{v} C)] (n : ℕ) :
    Abelian.globalDimension (ModCat.{v} C) ≤ n ↔
      ∀ (X : C) (I : Subobject ((yoneda C).obj X)),
        HasProjectiveDimensionLE (cokernel I.arrow) n := by
  let := HasExt.standard (ModCat.{v} C)
  refine ⟨fun h X I ↦ (Abelian.globalDimension_le_iff_hasProjectiveDimensionLE _ n).mp h _,
    fun h ↦ (Abelian.globalDimension_le_iff_hasInjectiveDimensionLE _ n).mpr fun M ↦ ?_⟩
  refine (hasInjectiveDimensionLE_iff_subsingleton_ext_cyclic M n).mpr fun X I ↦ ?_
  have := h X I
  exact HasProjectiveDimensionLT.subsingleton _ _ _ le_rfl M

end TauCeti.ModCat
