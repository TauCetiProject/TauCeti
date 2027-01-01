/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Ideal.Annihilator
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Pushforward.ClosedEmbedding
public import TauCeti.AlgebraicGeometry.FormalScheme.IdealSheaf
public import TauCeti.AlgebraicGeometry.FormalScheme.Modules
public import TauCeti.AlgebraicGeometry.IdealSheaf.Stalk
public import TauCeti.Geometry.RingedSpace.LocallyRingedSpace.ClosedImmersion
import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.FinitePresentation
import TauCeti.AlgebraicGeometry.FormalScheme.Spf.Morphism.Stalk
import TauCeti.RingTheory.RingHom.Quotient

/-!
# Closed immersions of formal schemes

A morphism `f : X ⟶ Y` of formal schemes is a *closed immersion*
(`TauCeti.FormalScheme.IsClosedImmersion`) if it is a closed immersion of locally ringed spaces,
that is, a closed embedding of topological spaces with surjective maps of local rings
`𝒪_{Y, f x} → 𝒪_{X, x}`, and its ideal sheaf `ker f = ker (𝒪_Y → f_* 𝒪_X)` is of finite type. We
then regard `X` as the closed formal subscheme of `Y` cut out by `ker f`. This file does not
construct a closed formal subscheme `V(𝒥)` from a given ideal sheaf `𝒥`.

The last condition does not follow from the others, even if `Y` is a noetherian scheme. For example,
`Spf ℤ_p ⟶ Spec ℤ_p` is a closed embedding onto the closed point, with bijective map of local rings.
But its ideal sheaf has stalk `0` at the closed point and `ℚ_p` at the generic point, so it is not
of finite type. A closed immersion of schemes satisfies it if it is locally of finite presentation,
for instance if its target is locally noetherian.

Direct image of modules along a closed immersion `i : X ⟶ Y` is exact and fully faithful, and an
`𝒪_Y`-module is a direct image exactly when the ideal sheaf of `X` kills it.

Closed immersions compose. Because the ideal sheaf is of finite type, direct image along a closed
immersion preserves modules of finite presentation
(`TauCeti.FormalScheme.IsClosedImmersion.isFinitePresentation_pushforward`).

## Main definitions

* `TauCeti.FormalScheme.IsClosedImmersion`: closed immersions of formal schemes.

## Main results

* `TauCeti.FormalScheme.IsClosedImmersion.isFinitePresentation_pushforward`: direct images of
  modules of finite presentation are of finite presentation.
* `TauCeti.FormalScheme.IsClosedImmersion.comp`: composition of closed immersions.
* `TauCeti.FormalScheme.IsClosedImmersion.of_comp`: if `g` and `f ≫ g` are closed immersions, so is
  `f`. So a morphism over `Z` between closed formal subschemes of `Z`, given by closed immersions
  `X ⟶ Z` and `Y ⟶ Z`, is a closed immersion.
* `TauCeti.FormalScheme.IsClosedImmersion.of_comp_of_isEmbedding`: the same if `g` is only an
  embedding with surjective maps of local rings, for instance an open immersion.
* `TauCeti.FormalScheme.IsClosedImmersion.ofSpfMap_quotientMk`: `Spf (A ⧸ 𝔞) ⟶ Spf A` is a closed
  immersion if `A` is noetherian.
* `TauCeti.FormalScheme.IsClosedImmersion.ofScheme_map`: closed immersions of schemes that are
  locally of finite presentation are closed immersions of formal schemes.
* `TauCeti.FormalScheme.IdealSheafData.stalkIdeal_ker_ne_top_iff`: the image of a closed immersion
  consists of the points where the stalk of its ideal sheaf is a proper ideal.
* `TauCeti.FormalScheme.Flat.of_ker_le_extension`: if `f : X ⟶ Y` is flat, so is the morphism
  `f⁻¹ W ⟶ W` induced by `f` for a closed formal subscheme `W` of `Y`.
* `TauCeti.FormalScheme.Modules.essImage_pushforward_iff`: the modules on `Y` killed by the ideal
  sheaf of a closed immersion are the direct images.
* `TauCeti.FormalScheme.Modules.stalkPushforwardUnitEquiv`: the stalk of `i_* 𝒪_X` at a point `y` of
  `Y` is `𝒪_{Y,y} ⧸ 𝒥_y`, where `𝒥` is the ideal sheaf of `X`.

## References

* A. Grothendieck, J. Dieudonné, *Éléments de géométrie algébrique I*, 10.14.
-/

public section

universe u

open CategoryTheory Limits TopologicalSpace Opposite AlgebraicGeometry
open AlgebraicGeometry.LocallyRingedSpace.IsClosedImmersion (isClosedEmbedding stalkMap_surjective)

namespace TauCeti.FormalScheme

variable {X Y Z : FormalScheme.{u}}

/-- A morphism `f : X ⟶ Y` of formal schemes is a **closed immersion** if it is a closed immersion
of locally ringed spaces, that is, a closed embedding of topological spaces with surjective maps of
local rings, and its ideal sheaf `ker (𝒪_Y → f_* 𝒪_X)` is of finite type. The last condition
excludes `Spf ℤ_p ⟶ Spec ℤ_p`. -/
@[mk_iff]
class IsClosedImmersion (f : X ⟶ Y) : Prop extends LocallyRingedSpace.IsClosedImmersion f.hom where
  /-- The ideal sheaf of a closed immersion is of finite type. -/
  isFiniteType_ker (f) : (IdealSheafData.ker f).toSheafOfModules.IsFiniteType

/-- `mem_ker_sections_iff` for the morphism of sheaves of rings `toRingCatSheafHom f` along which
direct and inverse images of modules are defined. -/
theorem IdealSheafData.mem_ker_sections_iff_toRingCatSheafHom (f : X ⟶ Y) {U : Opens Y}
    {s : Y.presheaf.obj (op U)} :
    s ∈ (ker f).sections (op U) ↔ (toRingCatSheafHom f).hom.app (op U) s = 0 := by
  rw [toRingCatSheafHom_hom_app]
  exact mem_ker_sections_iff f

/-- The kernel of a closed immersion of schemes `f`, as an ideal sheaf on a formal scheme, has the
same stalks as the ideal sheaf `f.ker` of schemes. -/
theorem IdealSheafData.stalkIdeal_ker_ofScheme_map {S T : Scheme.{u}}
    (f : S ⟶ T) [AlgebraicGeometry.IsClosedImmersion f] (y : T) :
    (IdealSheafData.ker (ofScheme.map f)).stalkIdeal (R := T.sheaf) y = f.ker.stalkIdeal y := by
  -- `ofScheme.map f` has by definition the same underlying morphism of locally ringed spaces as `f`
  by_cases hy : y ∈ Set.range f
  · obtain ⟨z, rfl⟩ := hy
    exact (IdealSheafData.stalkIdeal_ker (f := ofScheme.map f) f.isClosedEmbedding.isInducing
      (show ofScheme.obj S from z)).trans (f.ker_stalkMap_of_isClosedImmersion z)
  · rw [f.stalkIdeal_ker_eq_top_of_notMem_range hy]
    exact IdealSheafData.stalkIdeal_ker_eq_top (ofScheme.map f)
      (f.isClosedEmbedding.isClosed_range.closure_eq.symm ▸ hy)

/-- The points of the closed formal subscheme defined by the ideal sheaf of a closed immersion `i`
are the points in the image of `i`. The ideal sheaf need not be of finite type. -/
theorem IdealSheafData.stalkIdeal_ker_ne_top_iff (i : X ⟶ Y)
    [LocallyRingedSpace.IsClosedImmersion i.hom] {y : Y} :
    (ker i).stalkIdeal (R := Y.sheaf) y ≠ ⊤ ↔ y ∈ Set.range i.hom.base := by
  have hi := isClosedEmbedding i.hom
  refine ⟨fun h ↦ by_contra fun hy ↦ h (stalkIdeal_ker_eq_top i
    (hi.isClosed_range.closure_eq.symm ▸ hy)), ?_⟩
  rintro ⟨x, rfl⟩
  rw [stalkIdeal_ker hi.isInducing]
  exact RingHom.ker_ne_top _

/-- **Base change of a flat morphism to a closed formal subscheme.** Let `f : X ⟶ Y` be flat, let
`i : W ⟶ Y` and `i' : W' ⟶ X` be closed immersions, and let `g : W' ⟶ W` be a morphism over `f`. If
the ideal sheaf of `W'` is contained in `ℐ · 𝒪_X`, where `ℐ` is that of `W`, so that `W'` is the
inverse image of `W`, then `g` is flat. The ideal sheaves need not be of finite type. -/
theorem Flat.of_ker_le_extension {W W' : FormalScheme.{u}} {i : W ⟶ Y} {i' : W' ⟶ X} {f : X ⟶ Y}
    {g : W' ⟶ W} [LocallyRingedSpace.IsClosedImmersion i.hom]
    [LocallyRingedSpace.IsClosedImmersion i'.hom] [Flat f] (hg : i' ≫ f = g ≫ i)
    (h : IdealSheafData.ker i' ≤ (IdealSheafData.ker i).extension f) : Flat g where
  flat_stalkMap w := by
    -- The local ring of `W'` at `w` is the quotient of that of `X` by the ideal generated by the
    -- kernel of `𝒪_{Y, i (g w)} → 𝒪_{W, g w}`. The points `f (i' w)` and `i (g w)` are equal only
    -- propositionally, so the latter map is replaced by a map `φ` out of `𝒪_{Y, f (i' w)}`.
    have hg' : i'.hom ≫ f.hom = g.hom ≫ i.hom := by
      rw [← InducedCategory.comp_hom, hg, InducedCategory.comp_hom]
    have hy : f.hom.base (i'.hom.base w) = i.hom.base (g.hom.base w) := by
      rw [← TopCat.comp_app, ← LocallyRingedSpace.comp_base, hg', LocallyRingedSpace.comp_base,
        TopCat.comp_app]
    have key {y : Y} {z : W} (e : y = i.hom.base z) :
        Function.Surjective (Y.presheaf.stalkSpecializes (specializes_of_eq e.symm) ≫
          i.hom.stalkMap z) ∧ (IdealSheafData.ker i).stalkIdeal (R := Y.sheaf) y ≤
            RingHom.ker (Y.presheaf.stalkSpecializes (specializes_of_eq e.symm) ≫
              i.hom.stalkMap z).hom := by
      subst e
      rw [TopCat.Presheaf.stalkSpecializes_refl, Category.id_comp]
      exact ⟨stalkMap_surjective i.hom z, IdealSheafData.stalkIdeal_ker_le i z⟩
    obtain ⟨hφ, hker⟩ := key hy
    have hcomp : (Y.presheaf.stalkSpecializes (specializes_of_eq hy.symm) ≫
        i.hom.stalkMap (g.hom.base w)) ≫ g.hom.stalkMap w =
          f.hom.stalkMap (i'.hom.base w) ≫ i'.hom.stalkMap w := by
      rw [Category.assoc, ← LocallyRingedSpace.stalkMap_comp, ← LocallyRingedSpace.stalkMap_comp]
      exact (LocallyRingedSpace.stalkMap_congr_hom _ _ hg' w).symm
    generalize Y.presheaf.stalkSpecializes (specializes_of_eq hy.symm) ≫
      i.hom.stalkMap (g.hom.base w) = φ at hφ hker hcomp
    have hi' := stalkMap_surjective i'.hom w
    have hK : RingHom.ker (i'.hom.stalkMap w).hom =
        (RingHom.ker φ.hom).map (f.hom.stalkMap (i'.hom.base w)).hom := by
      refine le_antisymm ?_ (Ideal.map_le_iff_le_comap.mpr fun a ha ↦ ?_)
      · rw [← IdealSheafData.stalkIdeal_ker (isClosedEmbedding i'.hom).isInducing]
        refine (SheafOfModules.Submodule.stalkIdeal_mono (R := X.sheaf) h _).trans ?_
        rw [IdealSheafData.stalkIdeal_extension]
        exact Ideal.map_mono hker
      · have ha' := congr($(hcomp).hom a)
        rw [CommRingCat.hom_comp, CommRingCat.hom_comp, RingHom.comp_apply, RingHom.comp_apply,
          RingHom.mem_ker.mp ha, map_zero] at ha'
        exact Ideal.mem_comap.mpr (RingHom.mem_ker.mpr ha'.symm)
    let e := RingHom.quotientKerEquivOfSurjective hi'
    have hθ : (e.symm.toRingHom.comp (g.hom.stalkMap w).hom).Flat :=
      RingHom.Flat.isStableUnderBaseChange.of_comp_eq (Flat.flat_stalkMap f (i'.hom.base w)) hφ hK
        (by rw [RingHom.comp_assoc, ← CommRingCat.hom_comp, hcomp, CommRingCat.hom_comp,
          ← RingHom.comp_assoc, RingHom.quotientKerEquivOfSurjective_symm_comp])
    have hflat := hθ.comp (.of_bijective (f := e.toRingHom) e.bijective)
    rwa [← RingHom.comp_assoc, RingEquiv.toRingHom_comp_symm_toRingHom, RingHom.id_comp] at hflat

namespace IsClosedImmersion

attribute [instance] isFiniteType_ker

/-- The stalk maps of the morphism of sheaves of rings `𝒪_Y → f_* 𝒪_X` of a closed immersion
`f : X ⟶ Y`, as used for sheaves of modules, are surjective. -/
theorem ringStalkMap_surjective (f : X ⟶ Y) [LocallyRingedSpace.IsClosedImmersion f.hom] (x : X) :
    Function.Surjective (TauCeti.SheafOfModules.ringStalkMap (toRingCatSheafHom f) x) := by
  rw [ringStalkMap_toRingCatSheafHom]
  exact stalkMap_surjective f.hom x

/-- Isomorphisms are closed immersions: their ideal sheaf is zero. -/
instance (priority := 900) of_isIso (f : X ⟶ Y) [IsIso f] : IsClosedImmersion f where
  toIsClosedImmersion :=
    have : IsIso f.hom := inferInstanceAs (IsIso (forgetToLocallyRingedSpace.map f))
    .of_isIso f.hom
  isFiniteType_ker := by
    rw [IdealSheafData.ker_eq_bot_of_isIso]
    exact SheafOfModules.Submodule.isFiniteType_bot (R := Y.sheaf)

/-- The identity is a closed immersion. -/
instance id (X : FormalScheme.{u}) : IsClosedImmersion (𝟙 X) := .of_isIso _

/-- Direct image along a closed immersion preserves modules of finite presentation. -/
instance isFinitePresentation_pushforward (f : X ⟶ Y) [IsClosedImmersion f] (M : X.Modules)
    [M.IsFinitePresentation] : ((Modules.pushforward f).obj M).IsFinitePresentation := by
  rw [Modules.pushforward_eq]
  exact TauCeti.SheafOfModules.isFinitePresentation_pushforward_of_isClosedEmbedding (𝒪X := Y.sheaf)
    (𝒪Y := X.sheaf) (φ := toRingCatSheafHom f) (isClosedEmbedding f.hom)
    (ringStalkMap_surjective f)
    (fun _ _ ↦ IdealSheafData.mem_ker_sections_iff_toRingCatSheafHom f) M

/-- Closed immersions compose. The ideal sheaf of `f ≫ g` is the preimage in `𝒪_Z` of that of `f`,
so it is of finite type. -/
instance comp (f : X ⟶ Y) (g : Y ⟶ Z) [IsClosedImmersion f] [IsClosedImmersion g] :
    IsClosedImmersion (f ≫ g) := by
  have hg := isClosedEmbedding g.hom
  -- `(f ≫ g).hom` is by definition the composite of the morphisms of locally ringed spaces
  refine { toIsClosedImmersion := .comp f.hom g.hom, isFiniteType_ker := ?_ }
  refine TauCeti.SheafOfModules.isFiniteType_of_stalkIdeal_eq_comap (𝒪X := Z.sheaf)
    (𝒪Y := Y.sheaf) (φ := toRingCatSheafHom g) hg (ringStalkMap_surjective g)
    (fun _ _ ↦ IdealSheafData.mem_ker_sections_iff_toRingCatSheafHom g) (K := IdealSheafData.ker f)
    (IdealSheafData.ker_le_ker_comp f g) fun y ↦ ?_
  rw [ringStalkMap_toRingCatSheafHom, ← IdealSheafData.contraction_ker]
  exact (IdealSheafData.ker f).stalkIdeal_contraction hg.isInducing y

/-- If `f ≫ g` is a closed immersion and `g` is an embedding with surjective maps of local rings,
for instance a closed or an open immersion, then `f` is a closed immersion. The ideal sheaf of `f`
is generated by the image of that of `f ≫ g`, so it is of finite type. -/
theorem of_comp_of_isEmbedding (f : X ⟶ Y) (g : Y ⟶ Z) (hg : Topology.IsEmbedding g.hom.base)
    (hg' : ∀ y, Function.Surjective (g.hom.stalkMap y)) [IsClosedImmersion (f ≫ g)] :
    IsClosedImmersion f := by
  -- `(f ≫ g).hom` is by definition the composite of the morphisms of locally ringed spaces
  have : LocallyRingedSpace.IsClosedImmersion (f.hom ≫ g.hom) :=
    inferInstanceAs (LocallyRingedSpace.IsClosedImmersion (f ≫ g).hom)
  refine { toIsClosedImmersion := .of_comp_of_isEmbedding f.hom g.hom hg, isFiniteType_ker := ?_ }
  refine (SheafOfModules.Submodule.isFiniteType_iff_exists_finite_stalkIdeal_eq_span
    (R := Y.sheaf)).mpr fun y ↦ ?_
  obtain ⟨U, hy, S, hS, h⟩ :=
    (SheafOfModules.Submodule.isFiniteType_iff_exists_finite_stalkIdeal_eq_span (R := Z.sheaf)).mp
      (isFiniteType_ker (f ≫ g)) (g.hom.base y)
  refine ⟨(Opens.map g.hom.base).obj U, hy, g.hom.c.app (op U) '' S, hS.image _, fun z hz ↦ ?_⟩
  rw [← Ideal.map_comap_of_surjective _ (hg' z)
      ((IdealSheafData.ker f).stalkIdeal (R := Y.sheaf) z),
    ← IdealSheafData.stalkIdeal_contraction _ hg.isInducing,
    IdealSheafData.contraction_ker, h _ hz, Ideal.map_span,
    Set.image_image, Set.image_image]
  exact congrArg _ (Set.image_congr fun s _ ↦
    LocallyRingedSpace.stalkMap_germ_apply g.hom U z hz s)

/-- If `g` and `f ≫ g` are closed immersions, so is `f`. -/
theorem of_comp (f : X ⟶ Y) (g : Y ⟶ Z) [IsClosedImmersion g] [IsClosedImmersion (f ≫ g)] :
    IsClosedImmersion f :=
  .of_comp_of_isEmbedding f g (isClosedEmbedding g.hom).isEmbedding (stalkMap_surjective g.hom)

section Spf

variable {A : Type u} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsAdicRing A]
  [IsNoetherianRing A]

/-- For a noetherian adic ring `A` and an ideal `𝔞`, the morphism `Spf (A ⧸ 𝔞) → Spf A` is a closed
immersion. Its ideal sheaf is generated by finitely many generators of `𝔞`. -/
instance ofSpfMap_quotientMk (𝔞 : Ideal A) : IsClosedImmersion (ofSpfMap (Ideal.Quotient.mk 𝔞)
    (QuotientRing.isOpenQuotientMap_mk 𝔞).continuous) where
  isClosedEmbedding := by
    have h := funext (ofSpfMap_base_apply (Ideal.Quotient.mk 𝔞)
      (QuotientRing.isOpenQuotientMap_mk 𝔞).continuous)
    exact h ▸ Spf.isClosedEmbedding_comap_quotientMk 𝔞
  stalkMap_surjective := by
    have h : (ofSpfMap (Ideal.Quotient.mk 𝔞) (QuotientRing.isOpenQuotientMap_mk 𝔞).continuous).hom =
        Spf.map (Ideal.Quotient.mk 𝔞) (QuotientRing.isOpenQuotientMap_mk 𝔞).continuous := by
      rw [← forgetToLocallyRingedSpace_map, forgetToLocallyRingedSpace_map_ofSpfMap]
    rw [h]
    exact Spf.stalkMap_map_quotientMk_surjective 𝔞
  isFiniteType_ker := by
    obtain ⟨t, ht⟩ := IsNoetherian.noetherian 𝔞
    refine (SheafOfModules.Submodule.isFiniteType_iff_exists_finite_stalkIdeal_eq_span
      (R := (ofSpf A).sheaf)).mpr fun _ ↦
        ⟨⊤, trivial, (Spf.topSectionsIso A).inv '' t, t.finite_toSet.image _, fun q _ ↦
          IdealSheafData.stalkIdeal_ker_ofSpfMap_quotientMk_eq_span ht q⟩

end Spf

/-- A closed immersion of schemes that is locally of finite presentation, for instance one with
locally noetherian target, is a closed immersion of formal schemes. Over an affine open its ideal
sheaf is generated by finitely many sections. -/
instance ofScheme_map {S T : Scheme.{u}} (f : S ⟶ T) [AlgebraicGeometry.IsClosedImmersion f]
    [LocallyOfFinitePresentation f] : IsClosedImmersion (ofScheme.map f) where
  -- `ofScheme.map f` has by definition the same underlying morphism of locally ringed spaces as `f`
  toIsClosedImmersion := f.isClosedImmersion_toLRSHom
  isFiniteType_ker := by
    refine (SheafOfModules.Submodule.isFiniteType_iff_exists_finite_stalkIdeal_eq_span
      (R := T.sheaf)).mpr fun x ↦ ?_
    obtain ⟨U, hU, hx, -⟩ := exists_isAffineOpen_mem_and_subset (X := T) (Opens.mem_top x)
    obtain ⟨s, hs⟩ := AlgebraicGeometry.IsClosedImmersion.fg_ideal_ker (f := f) ⟨U, hU⟩
    refine ⟨U, hx, (s : Set Γ(T, U)), s.finite_toSet, fun y hy ↦ ?_⟩
    rw [IdealSheafData.stalkIdeal_ker_ofScheme_map, f.ker.stalkIdeal_eq_map ⟨U, hU⟩ y hy, ← hs]
    exact Ideal.map_span _ _

/-- `TauCeti.FormalScheme.IsClosedImmersion.ofScheme_map` for a closed immersion of schemes regarded
as formal schemes, as an instance with source and target in the form `S.toFormalScheme`, to which
`simp` rewrites `ofScheme.obj S`; instance search does not see that the two are equal. -/
instance {S T : Scheme.{u}} (f : S ⟶ T) [AlgebraicGeometry.IsClosedImmersion f]
    [LocallyOfFinitePresentation f] :
    IsClosedImmersion (X := S.toFormalScheme) (Y := T.toFormalScheme) (ofScheme.map f) :=
  ofScheme_map f

end IsClosedImmersion

/-! ### Direct image of modules along a closed immersion

The ideal sheaf of the closed immersion need not be of finite type here. -/

namespace Modules

variable (i : X ⟶ Y) [LocallyRingedSpace.IsClosedImmersion i.hom]

/-- Direct image of modules along a closed immersion is exact. It preserves all limits, as a right
adjoint. -/
instance preservesFiniteColimits_pushforward : PreservesFiniteColimits (pushforward i) := by
  rw [pushforward_eq]
  exact TauCeti.SheafOfModules.preservesFiniteColimits_pushforward_of_isClosedEmbedding
    (𝒪X := Y.sheaf) (𝒪Y := X.sheaf) (toRingCatSheafHom i) (isClosedEmbedding i.hom)

/-- Direct image of modules along a closed immersion is fully faithful. -/
noncomputable def fullyFaithfulPushforward : (pushforward i).FullyFaithful :=
  (TauCeti.SheafOfModules.fullyFaithfulPushforward (𝒪X := Y.sheaf) (𝒪Y := X.sheaf)
    (toRingCatSheafHom i) (isClosedEmbedding i.hom).isInducing
    (IsClosedImmersion.ringStalkMap_surjective i)).ofIso (eqToIso (pushforward_eq i).symm)

instance full_pushforward : (pushforward i).Full := (fullyFaithfulPushforward i).full

instance faithful_pushforward : (pushforward i).Faithful := (fullyFaithfulPushforward i).faithful

/-- **Modules on a closed formal subscheme.** An `𝒪_Y`-module is a direct image along the closed
immersion `i : X ⟶ Y` exactly when the ideal sheaf of `X` kills it. -/
theorem essImage_pushforward_iff {F : Y.Modules} : (pushforward i).essImage F ↔
    IdealSheafData.ker i ≤ SheafOfModules.annihilator (R := Y.sheaf) F := by
  rw [pushforward_eq]
  exact TauCeti.SheafOfModules.essImage_pushforward_iff (𝒪X := Y.sheaf) (𝒪Y := X.sheaf)
    (φ := toRingCatSheafHom i) (fun _ _ ↦ IdealSheafData.mem_ker_sections_iff_toRingCatSheafHom i)
    (isClosedEmbedding i.hom) (IsClosedImmersion.ringStalkMap_surjective i)

/-- **The stalks of the structure sheaf of a closed formal subscheme.** For a closed immersion
`i : X ⟶ Y`, the stalk of `i_* 𝒪_X` at any point `y` of `Y` is the quotient of `𝒪_{Y,y}` by the
stalk of the ideal sheaf of `X`. At the points outside `X` both sides are zero. -/
noncomputable def stalkPushforwardUnitEquiv (y : Y) :
    (Y.presheaf.stalk y ⧸ (IdealSheafData.ker i).stalkIdeal (R := Y.sheaf) y) ≃ₗ[
      Y.presheaf.stalk y] (stalkFunctor Y y).obj
        ((pushforward i).obj (SheafOfModules.unit X.ringCatSheaf)) :=
  TauCeti.SheafOfModules.stalkPushforwardUnitEquiv (𝒪X := Y.sheaf) (𝒪Y := X.sheaf)
    (φ := toRingCatSheafHom i) (fun _ _ ↦ IdealSheafData.mem_ker_sections_iff_toRingCatSheafHom i)
    (isClosedEmbedding i.hom) (IsClosedImmersion.ringStalkMap_surjective i) y

/-- The isomorphism `𝒪_{Y,y} ⧸ 𝒥_y ≅ (i_* 𝒪_X)_y` is induced by the structure map
`𝒪_Y ⟶ i_* 𝒪_X`. -/
@[simp]
theorem stalkPushforwardUnitEquiv_mk (y : Y) (a : Y.presheaf.stalk y) :
    stalkPushforwardUnitEquiv i y (Ideal.Quotient.mk _ a) =
      TauCeti.SheafOfModules.toStalkPushforwardUnit (𝒪X := Y.sheaf) (𝒪Y := X.sheaf)
        (toRingCatSheafHom i) y a :=
  TauCeti.SheafOfModules.stalkPushforwardUnitEquiv_mk (𝒪X := Y.sheaf) (𝒪Y := X.sheaf)
    (φ := toRingCatSheafHom i) _ _ _ y a

/-- If `k : Z ⟶ Y` factors through the closed immersion `i : X ⟶ Y`, the inverse image along `k` of
the structure map `𝒪_Y ⟶ i_* 𝒪_X` is an isomorphism: both sides become `𝒪_Z`. -/
theorem isIso_pullback_map_unitToPushforwardObjUnit {p : Z ⟶ X} {k : Z ⟶ Y} (h : p ≫ i = k) :
    IsIso ((pullback k).map (unitToPushforwardObjUnit i)) := by
  subst h
  have hi : IsIso ((pullback i).map (unitToPushforwardObjUnit i)) := by
    have h : (pullback i).map (unitToPushforwardObjUnit i) ≫
        (pullbackPushforwardAdjunction i).counit.app (SheafOfModules.unit X.ringCatSheaf) =
          (pullbackObjUnitIso i).hom := by
      refine (Adjunction.homEquiv_counit _ _ _ _).symm.trans ?_
      rw [← homEquiv_pullbackObjUnitIso_hom]
      exact Equiv.symm_apply_apply _ _
    exact IsIso.of_isIso_fac_right h
  -- a composite of functors acts on morphisms by applying one after the other, by definition
  exact (NatIso.isIso_map_iff (pullbackComp p i) _).1
    (inferInstanceAs (IsIso ((pullback p).map ((pullback i).map _))))

/-- For a closed immersion `i : X ⟶ Y`, the unit `F ⟶ i_* i^* F` is an epimorphism. -/
instance epi_pullbackPushforwardAdjunction_unit_app (F : Y.Modules) :
    Epi ((pullbackPushforwardAdjunction i).unit.app F) := by
  rw [pullbackPushforwardAdjunction_eq]
  exact TauCeti.SheafOfModules.epi_pullbackPushforwardAdjunction_unit_app (𝒪X := Y.sheaf)
    (𝒪Y := X.sheaf) (φ := toRingCatSheafHom i) (isClosedEmbedding i.hom)
    (IsClosedImmersion.ringStalkMap_surjective i) F

/-- For a closed immersion `i : X ⟶ Y` with ideal sheaf `𝒥`, if `𝒦 * 𝒥` kills `F`, then `𝒦` kills
the kernel `𝒥 F` of the unit `F ⟶ i_* i^* F`. -/
theorem le_annihilator_kernel_unit_app {F : Y.Modules} {𝒦 : Y.IdealSheafData}
    (h : 𝒦 * IdealSheafData.ker i ≤ SheafOfModules.annihilator (R := Y.sheaf) F) :
    𝒦 ≤ SheafOfModules.annihilator (R := Y.sheaf)
      (kernel ((pullbackPushforwardAdjunction i).unit.app F)) := by
  rw [pullbackPushforwardAdjunction_eq]
  exact TauCeti.SheafOfModules.le_annihilator_kernel_unit_app (𝒪X := Y.sheaf) (𝒪Y := X.sheaf)
    (φ := toRingCatSheafHom i) (fun _ _ ↦ IdealSheafData.mem_ker_sections_iff_toRingCatSheafHom i)
    (isClosedEmbedding i.hom) (IsClosedImmersion.ringStalkMap_surjective i) h

end Modules

end TauCeti.FormalScheme
