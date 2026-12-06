/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Preadditive.Projective.Basic

/-!
# Essential epimorphisms and the uniqueness of a projective cover

A *projective cover* of an object `M` is an epimorphism `π : P ⟶ M` from a projective object which
is minimal, in the sense of being an **essential epimorphism**: a morphism `g` into `P` is an
epimorphism as soon as `g ≫ π` is one. That epimorphism condition is the definition used here —
`TauCeti.IsEssentialEpi` — and nothing beyond `[Category C]` is assumed for it. It is what makes
"the" projective cover well defined: two projective covers of the same object are isomorphic
over it.

The familiar reading of minimality, that no proper subobject of `P` already maps onto `M`, is
intuition rather than a restatement, and the two are not interchangeable. In a *balanced*
category, where a morphism that is both a monomorphism and an epimorphism is an isomorphism,
essentiality *implies* subobject-minimality: a subobject `m : P' ⟶ P` with `m ≫ π` an epimorphism
is an epimorphism by essentiality, hence an isomorphism. The converse needs more than
balancedness — an epimorphism–monomorphism factorization, to reduce an arbitrary `g : X ⟶ P` to
its image before applying minimality to that subobject — which module and representation
categories do have, so there the two conditions agree. In an arbitrary category they need not,
and it is the epimorphism condition, not the subobject one, that the results below use.

Mathlib has projective objects (`CategoryTheory.Projective`) and projective *presentations*
(`CategoryTheory.ProjectivePresentation`, an epimorphism from a projective with no minimality
demanded), but neither essential epimorphisms nor projective covers. The module-level notion is
`TauCeti.IsProjectiveCover` in `TauCeti.Algebra.Module.ProjectiveCover.Basic`, phrased through the
superfluousness of the kernel; `TauCeti.isProjectiveCover_iff_forall_surjective` shows that over an
additive group it is exactly the condition used here, so this file is the categorical reading of
the same notion, available in categories with no ambient kernel or subobject theory.

The uniqueness argument needs no additivity, exactness, or subobjects — only the lifting
property of projectives. A morphism `h : P ⟶ P'` between the sources of two covers of `M` that
commutes with them is again an essential epimorphism, now onto the projective object `P'`. Such an
epimorphism splits, and an essential epimorphism that splits is an isomorphism, since essentiality
makes its section an epimorphism as well (`CategoryTheory.IsIso.of_epi_section`).

## Main definitions

* `TauCeti.IsEssentialEpi`: `π` is an epimorphism, and every morphism into its source whose
  composite with `π` is an epimorphism is already one. An essential epimorphism from a projective
  object is a projective cover.
* `TauCeti.HasProjectiveCover`: an object admits a projective cover.

## Main results

* `TauCeti.isEssentialEpi_iff_right_minimal`: an epimorphism from a projective object is
  essential precisely when every endomorphism of its source fixing it is invertible.
* `TauCeti.IsEssentialEpi.isIso_of_isSplitEpi`: an essential epimorphism that splits is an
  isomorphism; hence `TauCeti.IsEssentialEpi.isIso_of_projective_target`, a projective object is
  its own projective cover.
* `TauCeti.IsEssentialEpi.isIso_of_comp_eq`: **rigidity** — any morphism between the sources of
  two projective covers of `M` that commutes with them is an isomorphism. Only the *target* of
  that morphism has to be projective.
* `TauCeti.IsEssentialEpi.exists_iso`: **uniqueness** — two projective covers of `M` are
  isomorphic by an isomorphism commuting with the covering morphisms.
* `TauCeti.IsEssentialEpi.exists_comp_eq_and_isSplitEpi`: **minimality** — every epimorphism onto
  `M` from a projective object factors through a projective cover by a *split* epimorphism, so the
  cover is a retract of every projective presentation of `M`.
* `TauCeti.IsEssentialEpi.comp` and `TauCeti.isEssentialEpi_of_isIso`: essential epimorphisms are
  closed under composition and contain the isomorphisms.
* `TauCeti.IsEssentialEpi.of_comp`: the first factor of an essential epimorphism is essential as
  soon as it is an epimorphism.
* `TauCeti.HasProjectiveCover.of_isEssentialEpi`: a projective cover of `N` lifts along an
  essential epimorphism `M ⟶ N` to a projective cover of `M`.
* `TauCeti.IsEssentialEpi.map`, `TauCeti.HasProjectiveCover.map` and
  `CategoryTheory.Equivalence.hasProjectiveCover_functor_obj_iff`: an equivalence of categories
  preserves essential epimorphisms and projective covers, and an object has a projective cover
  exactly when its image under an equivalence does.

## Implementation notes

Nothing here uses a preadditive structure — every declaration assumes only `[Category C]`, with
projectivity entering as a hypothesis on individual objects — so the file is placed under
`TauCeti.CategoryTheory.Projective` rather than beside its import
`Mathlib.CategoryTheory.Preadditive.Projective.Basic`.

`IsEssentialEpi` carries `Epi π` as a field rather than as an instance argument, so that the
predicate is a single self-contained hypothesis that can be produced and consumed as a term. Its
second field takes the epimorphism hypothesis on the composite as an explicit argument for the
same reason.

## References

* I. Assem, D. Simson, A. Skowroński, *Elements of the Representation Theory of Associative
  Algebras, Vol. 1*, LMS Student Texts 65, CUP (2006), I.5.
* F. W. Anderson, K. R. Fuller, *Rings and Categories of Modules*, 2nd ed., Springer GTM 13
  (1992), §17.
* H. Krause, *Krull-Schmidt categories and projective covers*, Expo. Math. 33 (2015),
  535–549, Lemmas 3.1 and 3.4.
-/

public section

universe v u

namespace TauCeti

open CategoryTheory

variable {C : Type u} [Category.{v} C]

/-- An **essential epimorphism** is an epimorphism `π : P ⟶ M` such that a morphism `g` into `P` is
an epimorphism as soon as `g ≫ π` is one. In a balanced category it implies that nothing smaller
than `P` already covers `M`; the converse implication needs in addition an epimorphism–monomorphism
factorization, as a module or representation category has. No subobject theory is assumed here.

An essential epimorphism from a projective object is a **projective cover**. Over a module
category this is exactly `TauCeti.IsProjectiveCover`, by
`TauCeti.isProjectiveCover_iff_forall_surjective`. -/
structure IsEssentialEpi {P M : C} (π : P ⟶ M) : Prop where
  /-- An essential epimorphism is in particular an epimorphism. -/
  epi : Epi π
  /-- A morphism into the source is an epimorphism as soon as its composite with `π` is one. -/
  epi_of_epi_comp {X : C} (g : X ⟶ P) : Epi (g ≫ π) → Epi g

/-- An object has a projective cover if it admits an essential epimorphism from a
projective object. -/
def HasProjectiveCover (M : C) : Prop :=
  ∃ (P : C) (π : P ⟶ M), Projective P ∧ IsEssentialEpi π

/-- A projective cover is an essential epimorphism with projective source. -/
theorem hasProjectiveCover_iff (M : C) :
    HasProjectiveCover M ↔ ∃ (P : C) (π : P ⟶ M), Projective P ∧ IsEssentialEpi π :=
  (Iff.rfl)

/-- An isomorphism is an essential epimorphism: composing with it changes nothing. -/
theorem isEssentialEpi_of_isIso {P M : C} (f : P ⟶ M) [IsIso f] : IsEssentialEpi f where
  epi := inferInstance
  epi_of_epi_comp g hg := (epi_comp_iff_of_isIso g f).1 hg

namespace IsEssentialEpi

/-- Essential epimorphisms are closed under composition: if `π` and `τ` are both essential then a
morphism whose composite with `π ≫ τ` is an epimorphism is caught first by `τ`, then by `π`. -/
theorem comp {P M N : C} {π : P ⟶ M} {τ : M ⟶ N} (hπ : IsEssentialEpi π)
    (hτ : IsEssentialEpi τ) : IsEssentialEpi (π ≫ τ) where
  epi := epi_comp' hπ.epi hτ.epi
  epi_of_epi_comp g hg :=
    hπ.epi_of_epi_comp g (hτ.epi_of_epi_comp (g ≫ π) (by rwa [Category.assoc]))

/-- If a composite `π ≫ τ` is an essential epimorphism, then so is its first factor `π`, as soon
as `π` is an epimorphism. -/
theorem of_comp {P M N : C} {π : P ⟶ M} {τ : M ⟶ N} [Epi π] (h : IsEssentialEpi (π ≫ τ)) :
    IsEssentialEpi π where
  epi := inferInstance
  epi_of_epi_comp g hg := by
    have := h.epi
    have : Epi τ := epi_of_epi π τ
    exact h.epi_of_epi_comp g (by rw [← Category.assoc]; infer_instance)

/-- **An essential epimorphism that splits is an isomorphism.** -/
theorem isIso_of_isSplitEpi {P M : C} {π : P ⟶ M} (hπ : IsEssentialEpi π) [IsSplitEpi π] :
    IsIso π := by
  have : Epi (section_ π) := hπ.epi_of_epi_comp _ (by rw [IsSplitEpi.id]; infer_instance)
  exact IsIso.of_epi_section π

/-- **A projective object is its own projective cover.** An essential epimorphism onto a
projective object splits, hence is an isomorphism. -/
theorem isIso_of_projective_target {P M : C} [Projective M] {π : P ⟶ M}
    (hπ : IsEssentialEpi π) : IsIso π := by
  have := hπ.epi
  have : IsSplitEpi π := .mk' ⟨Projective.factorThru (𝟙 M) π, Projective.factorThru_comp _ _⟩
  exact hπ.isIso_of_isSplitEpi

/-- **Rigidity of a projective cover.** If `π : P ⟶ M` and `π' : P' ⟶ M` are essential
epimorphisms with `P'` projective, then any `h : P ⟶ P'` over `M` is an isomorphism. Note that
only the *target* `P'` is required to be projective; taking `π' = π` this says that an endomorphism
of the source of a projective cover commuting with the cover is automatically an isomorphism. -/
theorem isIso_of_comp_eq {P P' M : C} [Projective P'] {π : P ⟶ M} {π' : P' ⟶ M}
    (hπ : IsEssentialEpi π) (hπ' : IsEssentialEpi π') {h : P ⟶ P'} (hh : h ≫ π' = π) :
    IsIso h :=
  -- `h` is itself an essential epimorphism, onto the projective object `P'`.
  isIso_of_projective_target
    { epi := hπ'.epi_of_epi_comp h (hh ▸ hπ.epi)
      epi_of_epi_comp g hg := hπ.epi_of_epi_comp g <| by
        rw [← hh, ← Category.assoc]
        exact epi_comp' hg hπ'.epi }

/-- **The projective cover is unique.** Two essential epimorphisms onto `M` from projective
objects are related by an isomorphism of their sources commuting with them, so "the" projective
cover of `M` is well defined up to isomorphism over `M`. -/
theorem exists_iso {P P' M : C} [Projective P] [Projective P'] {π : P ⟶ M} {π' : P' ⟶ M}
    (hπ : IsEssentialEpi π) (hπ' : IsEssentialEpi π') : ∃ e : P ≅ P', e.hom ≫ π' = π := by
  have := hπ'.epi
  have hcomp := Projective.factorThru_comp π π'
  have := hπ.isIso_of_comp_eq hπ' hcomp
  exact ⟨asIso (Projective.factorThru π π'), hcomp⟩

/-- **The projective cover is minimal.** Every epimorphism onto `M` from a projective object
factors through a projective cover of `M` by a *split* epimorphism, so the cover is a retract of
every projective presentation of `M`. (In an additive category a retract is a direct summand, but
nothing here needs additivity.) -/
theorem exists_comp_eq_and_isSplitEpi {P M : C} [Projective P] {π : P ⟶ M}
    (hπ : IsEssentialEpi π) {X : C} [Projective X] {f : X ⟶ M} (hf : Epi f) :
    ∃ g : X ⟶ P, g ≫ π = f ∧ IsSplitEpi g := by
  have := hπ.epi
  have hcomp := Projective.factorThru_comp f π
  have : Epi (Projective.factorThru f π) := hπ.epi_of_epi_comp _ (by rwa [hcomp])
  exact ⟨_, hcomp, .mk' ⟨Projective.factorThru (𝟙 P) _, Projective.factorThru_comp _ _⟩⟩

end IsEssentialEpi

/-- **Projective covers lift along essential epimorphisms.** If `π : M ⟶ N` is an essential
epimorphism and `N` has a projective cover, then `M` has a projective cover: a lift
`P ⟶ M` along `π` of a projective cover `p : P ⟶ N` is one. -/
theorem HasProjectiveCover.of_isEssentialEpi {M N : C} {π : M ⟶ N} (hπ : IsEssentialEpi π)
    (h : HasProjectiveCover N) : HasProjectiveCover M := by
  obtain ⟨P, p, hP, hp⟩ := h
  have := hπ.epi
  have hf := Projective.factorThru_comp p π
  refine ⟨P, Projective.factorThru p π, hP, hπ.epi_of_epi_comp _ (by rw [hf]; exact hp.epi),
    fun g hg ↦ ?_⟩
  exact hp.epi_of_epi_comp g (by rw [← hf, ← Category.assoc]; exact epi_comp' hg hπ.epi)

/-- **An equivalence preserves essential epimorphisms.** A morphism into the image of the source
is, up to isomorphism, the image of a morphism of `C`, to which essentiality of `π` applies. -/
theorem IsEssentialEpi.map {D : Type*} [Category D] {P M : C} {π : P ⟶ M}
    (hπ : IsEssentialEpi π) (F : C ⥤ D) [F.IsEquivalence] : IsEssentialEpi (F.map π) where
  epi := have := hπ.epi; inferInstance
  epi_of_epi_comp {X} g hg := by
    -- Replace `X` by an isomorphic object in the image of `F`, where `g` has a preimage.
    let i := F.objObjPreimageIso X
    have : Epi (F.map (F.preimage (i.hom ≫ g) ≫ π)) := by
      rw [F.map_comp, F.map_preimage, Category.assoc]
      infer_instance
    have : Epi (F.preimage (i.hom ≫ g)) :=
      hπ.epi_of_epi_comp _ (F.epi_of_epi_map this)
    have : Epi (i.hom ≫ g) := by simpa using F.map_epi (F.preimage (i.hom ≫ g))
    exact epi_of_epi i.hom g

/-- **An equivalence preserves projective covers.** -/
theorem HasProjectiveCover.map {D : Type*} [Category D] {M : C} (h : HasProjectiveCover M)
    (F : C ⥤ D) [F.IsEquivalence] : HasProjectiveCover (F.obj M) := by
  obtain ⟨P, π, hP, hπ⟩ := h
  exact ⟨F.obj P, F.map π, (F.asEquivalence.map_projective_iff P).mpr hP, hπ.map F⟩

/-- **Projective covers along an equivalence.** An object has a projective cover exactly when its
image under an equivalence of categories does. -/
theorem _root_.CategoryTheory.Equivalence.hasProjectiveCover_functor_obj_iff {D : Type*}
    [Category D] (e : C ≌ D) (M : C) :
    HasProjectiveCover (e.functor.obj M) ↔ HasProjectiveCover M :=
  ⟨fun h ↦ (h.map e.inverse).of_isEssentialEpi (isEssentialEpi_of_isIso (e.unitIso.app M).hom),
    fun h ↦ h.map e.functor⟩

/-- An epimorphism from a projective object is essential precisely when it is right minimal:
every endomorphism of its source that fixes it is invertible. -/
theorem isEssentialEpi_iff_right_minimal {P M : C} [Projective P] (π : P ⟶ M) [Epi π] :
    IsEssentialEpi π ↔ ∀ u : P ⟶ P, u ≫ π = π → IsIso u := by
  refine ⟨fun h _ hu ↦ h.isIso_of_comp_eq h hu, fun h ↦ ⟨inferInstance, ?_⟩⟩
  intro X g hg
  obtain ⟨s, hs⟩ := Projective.factors π (g ≫ π)
  have : IsIso (s ≫ g) := h _ (by simpa only [Category.assoc] using hs)
  exact epi_of_epi s g

end TauCeti
