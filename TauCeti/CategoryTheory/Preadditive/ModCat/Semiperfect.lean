/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Preadditive.ModCat.Proj
public import TauCeti.CategoryTheory.Preadditive.Projective.Cover
public import TauCeti.CategoryTheory.Preadditive.Semiperfect
import TauCeti.CategoryTheory.FinitelyPresentedFunctor.Simple
import TauCeti.CategoryTheory.Functor.RingEquivEnd
import TauCeti.CategoryTheory.Preadditive.KrullSchmidt.FullSubcategory
import TauCeti.CategoryTheory.Preadditive.KrullSchmidt.Uniqueness
import TauCeti.CategoryTheory.Preadditive.ModCat.Projective.Cover
import TauCeti.CategoryTheory.Preadditive.Projective.Basic
import TauCeti.CategoryTheory.Preadditive.Projective.Semiperfect

/-!
# Modules over semiperfect preadditive categories

A preadditive category `C` is semiperfect (`TauCeti.IsSemiperfectCategory`) when every endomorphism
ring `End X` is semiperfect. Through Yoneda, `End X` is the endomorphism ring of the representable
module `Hom(-, X)`, so this is a statement about the finitely generated projective modules over
`C`, and it can be read off from them in three ways:

* every representable `Hom(-, X)` is a finite biproduct of projective modules with local
  endomorphism rings (`TauCeti.ModCat.isSemiperfectCategory_iff_forall_exists_iso_biproduct`);
* the category `proj C` of finitely generated projective modules is Krull-Schmidt
  (`TauCeti.ModCat.isSemiperfectCategory_iff_isKrullSchmidt_proj`);
* every simple module has a projective cover, and conversely this makes `C` semiperfect; equally,
  every finitely generated module has a projective cover
  (`TauCeti.ModCat.isSemiperfectCategory_tfae`).

For the second characterization, a finitely generated projective module is a retract of a finite
sum of representables, hence of a finite biproduct of modules with local endomorphism rings, and
such retracts are again finite biproducts of modules with local endomorphism rings
(`TauCeti.exists_iso_biproduct_of_retract`, as idempotents split in `Mod C`). When the
representables themselves have local endomorphism rings, each of these summands is isomorphic to a
representable (`TauCeti.exists_isIso_comp_π_of_retract`), so every finitely generated projective
module is a finite sum of representables. For the third, a
finitely generated module whose simple quotients have projective covers has a projective cover by
a finite biproduct of modules with local endomorphism rings
(`TauCeti.ModCat.exists_isEssentialEpi_biproduct_of_isCompactElement_top`). Applied to a
representable module, which is projective and so is its own projective cover, this decomposes it
as in the first characterization.

All modules take values in the morphism universe of `C`, the universe of Yoneda.

## Main results

* `TauCeti.ModCat.isSemiperfectCategory_iff_forall_exists_iso_biproduct`: `C` is semiperfect iff
  every representable is a finite biproduct of projectives with local endomorphism rings.
* `TauCeti.ModCat.isSemiperfectCategory_iff_isKrullSchmidt_proj`: `C` is semiperfect iff `proj C`
  is Krull-Schmidt.
* `TauCeti.ModCat.proj_eq_isFiniteFree`: when every endomorphism ring of `C` is local, the finitely
  generated projective modules are the finite sums of representables.
* `TauCeti.ModCat.hasProjectiveCover_of_simple`: over a semiperfect category every simple module
  has a projective cover.
* `TauCeti.ModCat.isSemiperfectCategory_tfae`: `C` is semiperfect iff every representable is a
  finite biproduct of projectives with local endomorphism rings, iff every finitely generated
  module has a projective cover, iff every simple module has a projective cover, iff `proj C` is
  Krull-Schmidt.

## References

* H. Krause, *Krull-Schmidt categories and projective covers*, Expo. Math. 33 (2015),
  535–549, Lemma 3.6, Proposition 4.1 and Corollary 4.4. The construction of covers of simple
  modules uses a representable in place of the regular module.
* D. Simson, *On pure global dimension of locally finitely presented Grothendieck categories*,
  Fund. Math. 96 (1977), 91–116, Theorem 5.6, p. 110, gives the semiperfectness criterion for
  covariant modules over a small additive category. Here `ModCat C` uses contravariant modules.
-/

public section

universe u v

open CategoryTheory Limits

namespace TauCeti.ModCat

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- **Representables over a semiperfect category**: `C` is semiperfect exactly when every
representable module `Hom(-, X)` is a finite biproduct of projective modules with local
endomorphism rings. -/
theorem isSemiperfectCategory_iff_forall_exists_iso_biproduct :
    IsSemiperfectCategory C ↔ ∀ X : C, ∃ (n : ℕ) (P : Fin n → ModCat.{v} C),
      (∀ i, Projective (P i)) ∧ (∀ i, IsLocalRing (End (P i))) ∧
        Nonempty ((yoneda C).obj X ≅ ⨁ P) := by
  refine ⟨fun _ X ↦ ?_, fun h ↦ ⟨fun X ↦ ?_⟩⟩
  · have := ((Functor.FullyFaithful.ofFullyFaithful (yoneda C)).ringEquivEnd X).isSemiperfectRing
    exact exists_iso_biproduct_of_projective_of_isSemiperfectRing_end _
  · obtain ⟨n, P, -, hP, ⟨φ⟩⟩ := h X
    have := isSemiperfectRing_end_of_iso_biproduct P hP φ
    exact ((Functor.FullyFaithful.ofFullyFaithful (yoneda C)).ringEquivEnd X).symm.isSemiperfectRing

/-- **Finitely generated projectives over a semiperfect category**: `C` is semiperfect exactly when
the category `proj C` of finitely generated projective modules is Krull-Schmidt. -/
theorem isSemiperfectCategory_iff_isKrullSchmidt_proj :
    IsSemiperfectCategory C ↔ IsKrullSchmidt (proj C).FullSubcategory := by
  refine ⟨fun h ↦ (proj C).isKrullSchmidt_fullSubcategory_of_exists_iso_biproduct
    fun F hF ↦ ?_, fun _ ↦ ⟨fun X ↦ ?_⟩⟩
  · -- `F` is a retract of `⨁ⱼ Hom(-, Yⱼ)`, and each `Hom(-, Yⱼ)` is a biproduct of local modules.
    obtain ⟨U, hU, ⟨r⟩⟩ := proj_iff_exists_retract_finiteFree.1 hF
    obtain ⟨m, Y, ⟨e⟩⟩ := isFiniteFree_iff_exists_iso_biproduct.1 hU
    choose n Q _ hQ φ using fun j ↦ isSemiperfectCategory_iff_forall_exists_iso_biproduct.1 h (Y j)
    exact exists_iso_biproduct_of_retract (fun p : Σ j, Fin (n j) ↦ Q p.1 p.2)
      (fun p ↦ hQ p.1 p.2) (r.trans (Retract.ofIso
        (e ≪≫ biproduct.mapIso (fun j ↦ (φ j).some) ≪≫ biproductBiproductIso _ _)))
  · have := IsKrullSchmidt.isSemiperfectRing_end ((projYoneda C).obj X)
    exact ((Functor.FullyFaithful.ofFullyFaithful (projYoneda C)).ringEquivEnd
      X).symm.isSemiperfectRing

/-- **Finitely generated projectives are free over a category with local endomorphism rings.**
When every endomorphism ring of `C` is local, the finitely generated projective modules are exactly
the finite sums of representables. -/
theorem proj_eq_isFiniteFree (hC : ∀ X : C, IsLocalRing (End X)) : proj C = isFiniteFree C := by
  ext F
  refine ⟨fun hF ↦ ?_, proj_of_isFiniteFree⟩
  obtain ⟨U, hU, ⟨r⟩⟩ := proj_iff_exists_retract_finiteFree.1 hF
  obtain ⟨m, Y, ⟨e⟩⟩ := isFiniteFree_iff_exists_iso_biproduct.1 hU
  have hY (j : Fin m) : IsLocalRing (End ((yoneda C).obj (Y j))) :=
    have := hC (Y j)
    ((Functor.FullyFaithful.ofFullyFaithful (yoneda C)).ringEquivEnd (Y j)).isLocalRing
  let r' := r.trans (Retract.ofIso e)
  obtain ⟨n, P, hP, ⟨φ⟩⟩ := exists_iso_biproduct_of_retract _ hY r'
  -- Each summand `P i` is a retract of `⨁ⱼ Hom(-, Yⱼ)` with local endomorphism ring, so it is
  -- isomorphic to one of the representables `Hom(-, Yⱼ)`.
  have (i : Fin n) : ∃ j, Nonempty (P i ≅ (yoneda C).obj (Y j)) := by
    have := hP i
    let s := ((biproduct.bicone P).retract i).trans ((Retract.ofIso φ.symm).trans r')
    obtain ⟨j, hj⟩ := exists_isIso_comp_π_of_retract _ hY s
    exact ⟨j, ⟨asIso (s.i ≫ biproduct.π _ j)⟩⟩
  choose σ hσ using this
  exact isFiniteFree_iff_exists_iso_biproduct.2
    ⟨n, Y ∘ σ, ⟨φ ≪≫ biproduct.mapIso fun i ↦ (hσ i).some⟩⟩

/-- Every simple module over a semiperfect preadditive category has a projective cover. -/
theorem hasProjectiveCover_of_simple [IsSemiperfectCategory C] (S : ModCat.{v} C) [Simple S] :
    HasProjectiveCover S := by
  have hne : ∃ (X : C) (f : (yoneda C).obj X ⟶ S), f ≠ 0 := by
    by_contra! hzero
    apply id_ne_zero S
    apply isSeparating_yoneda
    rintro _ ⟨X⟩ f
    simp [hzero X f]
  obtain ⟨X, f, hf⟩ := hne
  have := ((Functor.FullyFaithful.ofFullyFaithful (yoneda C)).ringEquivEnd X).isSemiperfectRing
  obtain ⟨P, ⟨r⟩, p, hp⟩ := exists_retract_isEssentialEpi_of_ne_zero hf
  exact (hasProjectiveCover_iff S).2 ⟨P, p, r.projective, hp⟩

/-- **Semiperfect categories by projective covers.** For a preadditive category `C`, the following
are equivalent:
1. `C` is semiperfect: every `End X` is a semiperfect ring;
2. every representable module `Hom(-, X)` is a finite biproduct of projective modules with local
   endomorphism rings;
3. every finitely generated module has a projective cover;
4. every simple module has a projective cover;
5. the category `proj C` of finitely generated projective modules is Krull-Schmidt. -/
theorem isSemiperfectCategory_tfae : List.TFAE [
    IsSemiperfectCategory C,
    ∀ X : C, ∃ (n : ℕ) (P : Fin n → ModCat.{v} C), (∀ i, Projective (P i)) ∧
      (∀ i, IsLocalRing (End (P i))) ∧ Nonempty ((yoneda C).obj X ≅ ⨁ P),
    ∀ M : ModCat.{v} C, IsFinitelyGeneratedFunctor M.obj → HasProjectiveCover M,
    ∀ S : ModCat.{v} C, Simple S → HasProjectiveCover S,
    IsKrullSchmidt (proj C).FullSubcategory] := by
  -- A finitely generated module whose simple quotients have covers has a cover by a finite
  -- biproduct of modules with local endomorphism rings.
  have hcover (h : ∀ S : ModCat.{v} C, Simple S → HasProjectiveCover S) {M : ModCat.{v} C}
      (hM : IsFinitelyGeneratedFunctor M.obj) :=
    exists_isEssentialEpi_biproduct_of_isCompactElement_top
      (Submodule.isCompactElement_top_of_isFinitelyGeneratedFunctor hM)
      fun _ hN ↦ h _ (Submodule.simple_cokernel_ι_of_isCoatom hN)
  tfae_have 1 ↔ 2 := isSemiperfectCategory_iff_forall_exists_iso_biproduct
  tfae_have 1 ↔ 5 := isSemiperfectCategory_iff_isKrullSchmidt_proj
  tfae_have 1 → 4 := fun _ S _ ↦ hasProjectiveCover_of_simple S
  tfae_have 4 → 3 := fun h M hM ↦ by
    obtain ⟨n, P, f, hP, -, hf⟩ := hcover h hM
    exact (hasProjectiveCover_iff M).2
      ⟨_, f, Projective.of_isColimit_cofan (biproduct.isColimit P), hf⟩
  tfae_have 3 → 4 := fun h S _ ↦
    have := (AdditiveFunctor.simple_obj_iff S).2 ‹_›
    h S (isFinitelyGeneratedFunctor_of_simple (F := S.obj))
  tfae_have 4 → 2 := fun h X ↦ by
    -- The cover of the projective module `Hom(-, X)` is an isomorphism.
    obtain ⟨n, P, f, hP, hloc, hf⟩ :=
      hcover h (M := (yoneda C).obj X) (isFinitelyGeneratedFunctor_preadditiveYoneda_obj X)
    have := hf.isIso_of_projective_target
    exact ⟨n, P, hP, hloc, ⟨(asIso f).symm⟩⟩
  tfae_finish

end TauCeti.ModCat
