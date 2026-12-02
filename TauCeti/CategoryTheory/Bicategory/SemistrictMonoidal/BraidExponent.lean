/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.SemistrictMonoidal.SingleObj
public import TauCeti.CategoryTheory.Monoidal.Braided.BraidExponent

/-!
# A nontrivial one-object tensorator

The tensorator of a semistrict monoidal 2-category need not be an equality
2-morphism. For braids modulo exponent sum (`TauCeti.BraidExponent`) the tensorator of `f` and `g`
has exponent `g * f`, its inverse exponent `-(g * f)`, and
`TauCeti.BraidExponent.tensorator_hom_ne_eqToHom` shows that it is not an equality 2-morphism as
soon as both strand bundles are nonempty.

## References

* J. Baez, M. Neuchl, *Higher dimensional algebra I: braided monoidal 2-categories*,
  Adv. Math. 121 (1996), §2.1.
-/

public section

namespace TauCeti.BraidExponent

open CategoryTheory SemistrictMonoidal

variable {a b c d : MonoidalSingleObj BraidExponent}

/-- In the one-object semistrict monoidal 2-category of braids modulo exponent sum, the tensorator
of `f` and `g` is the positive braid of `g` past `f`, with one crossing for each pair of
strands. -/
@[simp↓]
theorem tensorator_hom_exponent (f : a ⟶ b) (g : c ⟶ d) :
    Hom.exponent (tensorator f g).hom = BraidExponent.strands g * BraidExponent.strands f :=
  rfl

/-- The inverse tensorator is the negative braid of `g` past `f`. -/
@[simp↓]
theorem tensorator_inv_exponent (f : a ⟶ b) (g : c ⟶ d) :
    Hom.exponent (tensorator f g).inv = -(BraidExponent.strands g * BraidExponent.strands f) :=
  rfl

/-- Semistrictness does not make the tensorator an identity: in the one-object semistrict monoidal
2-category of braids modulo exponent sum, the tensorator of two nonempty strand bundles is not an
equality 2-morphism. -/
theorem tensorator_hom_ne_eqToHom (f : a ⟶ b) (g : c ⟶ d) (hf : BraidExponent.strands f ≠ 0)
    (hg : BraidExponent.strands g ≠ 0) (h) : (tensorator f g).hom ≠ eqToHom h := by
  intro he
  have := congr_arg Hom.exponent he
  simp [hf, hg] at this

end TauCeti.BraidExponent
