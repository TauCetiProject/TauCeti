/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Preadditive.ModCat.Flat.Lazard
public import TauCeti.CategoryTheory.Preadditive.ModCat.PureEpi

import TauCeti.CategoryTheory.Preadditive.ModCat.Flat.Colimits
import TauCeti.CategoryTheory.Preadditive.ModCat.Grothendieck
import TauCeti.CategoryTheory.Preadditive.ModCat.Projective

/-!
# Flat modules and pure epimorphisms

A module `F` over a preadditive category is flat exactly when every epimorphism onto `F` is
pure. If `F` is flat, a map from a finitely presented module to `F` factors through a finite free,
hence projective, module, and so lifts along any epimorphism. Conversely, a pure epimorphism from
a flat module has flat target, and over an essentially small category every module is the target
of an epimorphism from a projective module, whose maps from finitely generated modules factor
through finite free modules.

Together with finite-free factorization, filteredness of the category of maps from finite free
modules and the Lazard–Govorov presentation, this gives the five equivalent characterizations of
flatness of `TauCeti.ModCat.flat_lazard_tfae`.

## Main results

* `TauCeti.ModCat.Flat.isPureEpi`: every epimorphism onto a flat module is pure.
* `TauCeti.ModCat.Flat.of_isPureEpi`: the target of a pure epimorphism from a flat module is flat.
* `TauCeti.ModCat.flat_iff_forall_isPureEpi`: over an essentially small category, a module is
  flat iff every epimorphism onto it is pure.
* `TauCeti.ModCat.flat_lazard_tfae`: flatness, finite-free factorization, filteredness of
  `TauCeti.ModCat.FiniteFreeOver F`, being a small filtered colimit of finite free modules, and
  purity of all epimorphisms onto `F` are equivalent.

## References

* B. Stenström, *Purity in functor categories*, J. Algebra 8 (1968), 352–361, §2, definition of
  flat objects and Lemma 8, p. 354, and Theorem 3, (a) ⇔ (b), p. 357.
* U. Oberst and H. Röhrl, *Flat and coherent functors*, J. Algebra 14 (1970), 91–105,
  Theorem 3.2, (1) ⇔ (5) ⇔ (6), pp. 96–97.
* D. Lazard, *Autour de la platitude*, Bull. Soc. Math. France 97 (1969), 81–128, Chapter I,
  Theorem 1.2 and Corollary 1.3, pp. 84–85.
* W. Crawley-Boevey, *Locally finitely presented additive categories*, Comm. Algebra 22 (1994),
  1641–1674, §1.3, p. 1646.
-/

public section

universe v u

open CategoryTheory Limits

namespace TauCeti.ModCat

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- Every epimorphism onto a flat module is a pure epimorphism. -/
instance Flat.isPureEpi {L F : ModCat.{v} C} [F.Flat] (p : L ⟶ F) [Epi p] : IsPureEpi p where
  exists_lift hP φ := by
    obtain ⟨Q, hQ, a, b, rfl⟩ := Flat.exists_factorization_of_isFinitelyPresentedFunctor hP φ
    have := projective_of_isFiniteFree hQ
    exact ⟨a ≫ Projective.factorThru b p, by simp⟩

/-- The target of a pure epimorphism from a flat module is flat. -/
theorem Flat.of_isPureEpi {L F : ModCat.{v} C} [L.Flat] (p : L ⟶ F) [IsPureEpi p] : F.Flat :=
  flat_iff_forall_exists_factorization.mpr fun _ hP φ ↦ by
    obtain ⟨ψ, rfl⟩ := IsPureEpi.exists_lift (p := p) hP φ
    obtain ⟨Q, hQ, a, b, rfl⟩ := Flat.exists_factorization_of_isFinitelyPresentedFunctor hP ψ
    exact ⟨Q, hQ, a, b ≫ p, by simp⟩

/-- If some epimorphism from a projective module onto `F` is pure, then `F` is flat. -/
theorem flat_of_isPureEpi_of_projective [EssentiallySmall.{v} C] {P F : ModCat.{v} C}
    [Projective P] (p : P ⟶ F) [IsPureEpi p] : F.Flat :=
  flat_iff_forall_exists_factorization.mpr fun _ hP φ ↦ by
    obtain ⟨ψ, rfl⟩ := IsPureEpi.exists_lift (p := p) hP φ
    obtain ⟨V, hV, s, r, hr⟩ :=
      exists_finiteFree_factorization_fixing_map_of_projective hP.isFinitelyGeneratedFunctor ψ
    exact ⟨V, hV, ψ ≫ s, r ≫ p, by simp only [Category.assoc, reassoc_of% hr]⟩

/-- Over an essentially small preadditive category, a module is flat iff every epimorphism onto
it is a pure epimorphism. -/
theorem flat_iff_forall_isPureEpi [EssentiallySmall.{v} C] (F : ModCat.{v} C) :
    F.Flat ↔ ∀ ⦃L : ModCat.{v} C⦄ (p : L ⟶ F), Epi p → IsPureEpi p :=
  ⟨fun _ _ _ _ ↦ inferInstance, fun h ↦
    have := h (Projective.π F) inferInstance
    flat_of_isPureEpi_of_projective (Projective.π F)⟩

/-- **Lazard–Govorov theorem with purity.** Over an essentially small preadditive category, the
following are equivalent for a module `F`:
1. `F` is flat;
2. every morphism from a finitely presented module to `F` factors through a finite free module;
3. the category `FiniteFreeOver F` of maps from finite free modules to `F` is filtered;
4. `F` is a small filtered colimit of finite free modules;
5. every epimorphism onto `F` is a pure epimorphism. -/
theorem flat_lazard_tfae [EssentiallySmall.{v} C] (F : ModCat.{v} C) :
    List.TFAE
      [F.Flat,
        ∀ ⦃P : ModCat.{v} C⦄, IsFinitelyPresentedFunctor P.obj → ∀ φ : P ⟶ F,
          ∃ (Q : ModCat.{v} C) (_ : isFiniteFree C Q) (a : P ⟶ Q) (b : Q ⟶ F), a ≫ b = φ,
        IsFiltered (FiniteFreeOver F),
        (isFiniteFree C).ind.{v} F,
        ∀ ⦃L : ModCat.{v} C⦄ (p : L ⟶ F), Epi p → IsPureEpi p] := by
  tfae_have 1 ↔ 2 := flat_iff_forall_exists_factorization
  tfae_have 1 ↔ 3 := flat_iff_isFiltered_finiteFreeOver
  tfae_have 1 → 4 := fun _ ↦ Flat.ind_isFiniteFree
  tfae_have 4 → 1 := by
    rintro ⟨J, _, _, pres, h⟩
    have (j : J) : (pres.diag.obj j).Flat := flat_of_isFiniteFree (h j)
    exact Flat.of_isColimit pres.isColimit
  tfae_have 1 ↔ 5 := flat_iff_forall_isPureEpi F
  tfae_finish

end TauCeti.ModCat
