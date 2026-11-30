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
import TauCeti.CategoryTheory.Preadditive.KrullSchmidt.Semiperfect

/-!
# Covers of simple modules over preadditive categories

If a representable maps nontrivially to a simple module and has semiperfect endomorphism
ring, one of its projective summands covers that simple module. Since representables separate
morphisms, this gives a projective cover of every simple module over a preadditive category
whose endomorphism rings are semiperfect. The result uses the module-value universe of Yoneda.

## References

* H. Krause, *Krull-Schmidt categories and projective covers*, Expo. Math. 33 (2015),
  535–549, Proposition 4.1, (2) implies (3).
* D. Simson, *On pure global dimension of locally finitely presented Grothendieck categories*,
  Fund. Math. 96 (1977), 91–116, Theorem 5.6.
-/

public section

universe u v

open CategoryTheory Limits

namespace TauCeti.ModCat

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- If the endomorphism ring of `X` is semiperfect, the representable at `X` is a finite
biproduct of projectives with local endomorphism rings. -/
theorem exists_iso_biproduct_yoneda_of_isSemiperfectRing_end (X : C) [IsSemiperfectRing (End X)] :
    ∃ (n : ℕ) (P : Fin n → ModCat.{v} C), (∀ i, Projective (P i)) ∧
      (∀ i, IsLocalRing (End (P i))) ∧ Nonempty ((yoneda C).obj X ≅ ⨁ P) := by
  have := ((Functor.FullyFaithful.ofFullyFaithful (yoneda C)).ringEquivEnd X).isSemiperfectRing
  obtain ⟨n, P, hP, ⟨e⟩⟩ := exists_iso_biproduct_of_isSemiperfectRing_end ((yoneda C).obj X)
  refine ⟨n, P, fun i ↦ ?_, hP, ⟨e⟩⟩
  exact (Retract.mk (biproduct.ι P i ≫ e.inv) (e.hom ≫ biproduct.π P i) (by simp)).projective

/-- A nonzero morphism from a representable with semiperfect endomorphism ring to a simple
module yields a projective cover whose source is a retract of the representable. -/
theorem exists_isEssentialEpi_of_ne_zero_from_yoneda {X : C} [IsSemiperfectRing (End X)]
    {S : ModCat.{v} C} [Simple S] {f : (yoneda C).obj X ⟶ S} (hf : f ≠ 0) :
    ∃ (P : ModCat.{v} C) (_ : Nonempty (Retract P ((yoneda C).obj X)))
      (p : P ⟶ S), IsEssentialEpi p := by
  obtain ⟨n, P, hproj, hloc, ⟨e⟩⟩ := exists_iso_biproduct_yoneda_of_isSemiperfectRing_end X
  have hne : ∃ i, biproduct.ι P i ≫ e.inv ≫ f ≠ 0 := by
    by_contra! h
    apply hf
    apply (cancel_epi e.inv).1
    exact biproduct.hom_ext' _ _ (by simpa using h)
  obtain ⟨i, hi⟩ := hne
  have := hproj i
  have := hloc i
  have := epi_of_ne_zero_to_simple hi
  exact ⟨P i, ⟨⟨biproduct.ι P i ≫ e.inv, e.hom ≫ biproduct.π P i, by simp⟩⟩,
    _, isEssentialEpi_of_isLocalRing_end hi⟩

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
  obtain ⟨P, ⟨r⟩, p, hp⟩ := exists_isEssentialEpi_of_ne_zero_from_yoneda hf
  exact (hasProjectiveCover_iff S).2 ⟨P, p, r.projective, hp⟩

end TauCeti.ModCat
