/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Galois.Basic
public import TauCeti.AlgebraicGeometry.FiniteEtale.Limits
import TauCeti.AlgebraicGeometry.FiniteEtale.Galois.Connected
import TauCeti.CategoryTheory.Extensive
import TauCeti.CategoryTheory.Functor.ReflectsIso.Faithful

/-!
# Finite étale schemes with additional structure

Let `G : C ⥤ FiniteEtaleScheme S` be a functor which reflects isomorphisms, such as the functor
forgetting an additional structure on finite étale `S`-schemes, for instance endomorphisms over
given endomorphisms of `S`. Suppose that `C` has finite limits and finite coproducts, that `G`
preserves them, and that the open and closed subsets of the scheme underlying an object of `C` which
are compatible with the structure are subobjects (`CategoryTheory.Functor.LiftsClopens`). This file
shows that in `C`, as for finite étale `S`-schemes, monomorphisms are inclusions of direct summands
and epimorphisms are the surjective morphisms. An object of `C` is connected if it is nonempty and
its only compatible open and closed subsets are the trivial ones.

These are the statements about monomorphisms, epimorphisms and connected objects which are needed to
show that such a category `C` is a pre-Galois category with geometric fibres as fibre functors.

## Main definitions

* `CategoryTheory.Functor.LiftsClopens G p`: the open and closed subsets with the property `p` are
  subobjects in `C`.

## Main results

* `CategoryTheory.Functor.LiftsClopens.exists_isColimit_binaryCofanMk_of_mono`: monomorphisms of `C`
  are inclusions of direct summands.
* `CategoryTheory.Functor.LiftsClopens.epi_iff_surjective`: the epimorphisms of `C` are the
  surjective morphisms.
* `CategoryTheory.Functor.LiftsClopens.isConnected_iff`: the connected objects of `C`.

## References

* A. Grothendieck, *SGA 1*, Exposé V, §4.
-/

public section

open CategoryTheory Limits AlgebraicGeometry PreGaloisCategory TauCeti

universe u

namespace CategoryTheory.Functor

variable {S : Scheme.{u}} {C : Type*} [Category* C] (G : C ⥤ FiniteEtaleScheme S)

/-- If `C` has an initial object and `G : C ⥤ FiniteEtaleScheme S` reflects isomorphisms and
preserves initial objects, an object of `C` is initial if and only if its underlying scheme is
empty. -/
theorem nonempty_isInitial_iff_isEmpty_left [G.ReflectsIsomorphisms] [HasInitial C]
    [PreservesColimitsOfShape (Discrete PEmpty.{1}) G] (T : C) :
    Nonempty (IsInitial T) ↔ IsEmpty (G.obj T).obj.left := by
  rw [← FiniteEtaleScheme.isInitial_iff_isEmpty]
  have : ReflectsColimitsOfShape (Discrete PEmpty.{1}) G :=
    reflectsColimitsOfShape_of_reflectsIsomorphisms
  exact ⟨fun ⟨h⟩ ↦ ⟨h.isInitialObj G T⟩, fun ⟨h⟩ ↦ ⟨h.isInitialOfObj G T⟩⟩

variable {G} in
/-- The image of a morphism of `C` in the underlying scheme of its target is open and closed. -/
private theorem isClopen_range {T T' : C} (g : T ⟶ T') :
    IsClopen (Set.range (G.map g).hom.left) :=
  ⟨(G.map g).hom.left.isClosedMap.isClosed_range, (G.map g).hom.left.isOpenMap.isOpen_range⟩

/-- Let `p` be a property of subsets of the schemes underlying the objects of `C`. The functor
`G : C ⥤ FiniteEtaleScheme S` *lifts open and closed subsets with `p`* if images of morphisms and
complements of subsets with `p` have `p`, and if every open and closed subset `W` with `p` is the
image of a monomorphism of `C` through which all morphisms with image in `W` factor. -/
structure LiftsClopens (p : ∀ T : C, Set (G.obj T).obj.left → Prop) : Prop where
  /-- Images of morphisms have the property. -/
  range {T T' : C} (g : T ⟶ T') : p T' (Set.range (G.map g).hom.left)
  /-- Complements of subsets with the property have the property. -/
  compl {T : C} {W : Set (G.obj T).obj.left} : p T W → p T Wᶜ
  /-- An open and closed subset with the property is a subobject. -/
  exists_mono {T : C} {W : Set (G.obj T).obj.left} (hW : IsClopen W) (hp : p T W) :
    ∃ (Y : C) (i : Y ⟶ T), Mono i ∧ Set.range (G.map i).hom.left = W ∧
      ∀ {T' : C} (g : T' ⟶ T), Set.range (G.map g).hom.left ⊆ W → ∃ q, q ≫ i = g

namespace LiftsClopens

variable {G} {p : ∀ T : C, Set (G.obj T).obj.left → Prop} (h : G.LiftsClopens p)
  [G.ReflectsIsomorphisms]

include h

/-- If `G` lifts open and closed subsets with some property, every monomorphism of `C` is the
inclusion of a direct summand. -/
theorem exists_isColimit_binaryCofanMk_of_mono [HasBinaryCoproducts C]
    [PreservesColimitsOfShape (Discrete WalkingPair) G] [G.PreservesMonomorphisms] {Y T : C}
    (i : Y ⟶ T) [Mono i] :
    ∃ (Z : C) (u : Z ⟶ T), Nonempty (IsColimit (BinaryCofan.mk i u)) := by
  obtain ⟨Z, u, _, hu, -⟩ := h.exists_mono (isClopen_range i).compl (h.compl (h.range i))
  obtain ⟨hc⟩ := FiniteEtaleScheme.nonempty_isColimit_binaryCofanMk_of_isCompl_range (G.map i)
    (G.map u) (hu ▸ isCompl_compl)
  have : ReflectsColimitsOfShape (Discrete WalkingPair) G :=
    reflectsColimitsOfShape_of_reflectsIsomorphisms
  exact ⟨Z, u, ⟨isColimitOfReflects G ((isColimitMapCoconeBinaryCofanEquiv _ _ _).symm hc)⟩⟩

/-- If `C` has finite limits and finite coproducts, which `G` preserves, and `G` lifts open and
closed subsets with some property, the epimorphisms of `C` are the morphisms whose underlying
morphism of schemes is surjective. -/
theorem epi_iff_surjective [HasFiniteCoproducts C] [PreservesFiniteCoproducts G]
    [HasFiniteLimits C] [PreservesFiniteLimits G] {T T' : C} (g : T ⟶ T') :
    Epi g ↔ Surjective (G.map g).hom.left where
  mp _ := by
    -- The image of `g` is a direct summand through which `g` factors, so its inclusion `i` is an
    -- epimorphism, hence an isomorphism.
    obtain ⟨Y, i, _, hi, hq⟩ := h.exists_mono (isClopen_range g) (h.range g)
    obtain ⟨q, hq⟩ := hq g subset_rfl
    obtain ⟨Z, u, ⟨hc⟩⟩ := h.exists_isColimit_binaryCofanMk_of_mono i
    have : Epi (BinaryCofan.mk i u).inl := epi_of_epi_fac hq
    have : FinitaryExtensive C := finitaryExtensive_of_preserves_and_reflects_isomorphism G
    have : IsIso i := FinitaryExtensive.isIso_inl_of_epi hc
    exact ⟨Set.range_eq_univ.mp (hi.symm.trans (G.map i).hom.left.surjective.range_eq)⟩
  mpr _ :=
    have : G.Faithful :=
      G.faithful_of_hasEqualizer_of_map_eq fun _ _ _ _ _ ↦ ⟨inferInstance, inferInstance⟩
    G.epi_of_epi_map (FiniteEtaleScheme.epi_of_surjective (G.map g))

omit [G.ReflectsIsomorphisms] in
/-- If `G` lifts open and closed subsets with some property, it preserves initial objects: the empty
subset of an initial object is a subobject, to which the initial object maps. -/
theorem preservesColimitsOfShape_pempty [HasInitial C] :
    PreservesColimitsOfShape (Discrete PEmpty.{1}) G := by
  have hp : p (⊥_ C) ∅ := by simpa using h.compl (h.range (𝟙 (⊥_ C)))
  obtain ⟨Y, i, _, hi, -⟩ := h.exists_mono isClopen_empty hp
  have : IsEmpty (G.obj Y).obj.left := Set.range_eq_empty_iff.mp hi
  have : IsEmpty (G.obj (⊥_ C)).obj.left := Function.isEmpty (G.map (initial.to Y)).hom.left
  have hI := (FiniteEtaleScheme.isInitial_iff_isEmpty (G.obj (⊥_ C))).mpr this
  have := preservesInitial_of_iso G (hI.some.uniqueUpToIso initialIsInitial)
  exact preservesColimitsOfShape_pempty_of_preservesInitial G

/-- **Connected objects.** If `G` lifts open and closed subsets with the property `p`, an object of
`C` is connected if and only if it is nonempty and its only open and closed subsets with `p` are the
trivial ones. The underlying scheme need not be connected. -/
theorem isConnected_iff [HasInitial C] [G.PreservesMonomorphisms] (T : C) :
    PreGaloisCategory.IsConnected T ↔ Nonempty (G.obj T).obj.left ∧
      ∀ W, IsClopen W → p T W → W = ∅ ∨ W = Set.univ where
  mp hT := by
    have := h.preservesColimitsOfShape_pempty
    refine ⟨not_isEmpty_iff.mp fun he ↦
      hT.notInitial ((G.nonempty_isInitial_iff_isEmpty_left T).mpr he).some,
      fun W hW hWp ↦ or_iff_not_imp_left.mpr fun hne ↦ ?_⟩
    obtain ⟨Y, i, _, rfl, -⟩ := h.exists_mono hW hWp
    have : IsIso i := hT.noTrivialComponent _ i fun h₀ ↦ hne <|
      have := (G.nonempty_isInitial_iff_isEmpty_left Y).mp ⟨h₀⟩
      Set.range_eq_empty _
    exact (G.map i).hom.left.surjective.range_eq
  mpr := fun ⟨hne, hT⟩ ↦
    have := h.preservesColimitsOfShape_pempty
    { notInitial h₀ :=
        not_isEmpty_iff.mpr hne ((G.nonempty_isInitial_iff_isEmpty_left T).mp ⟨h₀⟩)
      noTrivialComponent Y i _ hY := by
        have : Nonempty (G.obj Y).obj.left :=
          not_isEmpty_iff.mp fun he ↦ hY ((G.nonempty_isInitial_iff_isEmpty_left Y).mpr he).some
        have hr := (hT _ (isClopen_range i) (h.range i)).resolve_left
          (Set.range_nonempty _).ne_empty
        have : Surjective (G.map i).hom.left := ⟨Set.range_eq_univ.mp hr⟩
        have : Epi (G.map i) := FiniteEtaleScheme.epi_of_surjective _
        have : IsIso (G.map i) := isIso_of_mono_of_epi _
        exact isIso_of_reflects_iso i G }

end LiftsClopens

end CategoryTheory.Functor
