/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Preadditive.ModCat.Basic
public import TauCeti.CategoryTheory.Preadditive.Projective.Cover
public import TauCeti.RingTheory.Jacobson.Semiperfect
import TauCeti.CategoryTheory.Functor.RingEquivEnd
import TauCeti.CategoryTheory.Preadditive.Projective.Semiperfect

/-!
# Covers of simple modules over preadditive categories

If a representable maps nontrivially to a simple module and has semiperfect endomorphism
ring, one of its projective summands covers that simple module. Since representables separate
morphisms, this gives a projective cover of every simple module over a preadditive category
whose endomorphism rings are semiperfect. The result uses the module-value universe of Yoneda.

## References

* H. Krause, *Krull-Schmidt categories and projective covers*, Expo. Math. 33 (2015),
  535–549, Lemma 3.6 and Proposition 4.1, (2) implies (3). The construction here uses
  a representable in place of the regular module.
* D. Simson, *On pure global dimension of locally finitely presented Grothendieck categories*,
  Fund. Math. 96 (1977), 91–116, Theorem 5.6, p. 110, gives the semiperfectness criterion for
  covariant modules over a small additive category. Here `ModCat C` uses contravariant modules.
-/

public section

universe u v

open CategoryTheory

namespace TauCeti.ModCat

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- Every simple module over a preadditive category with semiperfect endomorphism rings
has a projective cover. -/
theorem hasProjectiveCover_of_simple (S : ModCat.{v} C) [Simple S]
    (h : ∀ X : C, IsSemiperfectRing (End X)) : HasProjectiveCover S := by
  have hne : ∃ (X : C) (f : (yoneda C).obj X ⟶ S), f ≠ 0 := by
    by_contra! hzero
    apply id_ne_zero S
    apply isSeparating_yoneda
    rintro _ ⟨X⟩ f
    simp [hzero X f]
  obtain ⟨X, f, hf⟩ := hne
  have := h X
  have := ((Functor.FullyFaithful.ofFullyFaithful (yoneda C)).ringEquivEnd X).isSemiperfectRing
  obtain ⟨P, ⟨r⟩, p, hp⟩ := exists_retract_isEssentialEpi_of_ne_zero hf
  exact (hasProjectiveCover_iff S).2 ⟨P, p, r.projective, hp⟩

end TauCeti.ModCat
