/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Coherent.Basic
public import TauCeti.AlgebraicGeometry.FormalScheme.FormalSupport
public import TauCeti.AlgebraicGeometry.FormalScheme.Noetherian
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.Finite
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Pushforward.ClosedEmbedding
import TauCeti.AlgebraicGeometry.FormalScheme.Coherent.Basic
import TauCeti.AlgebraicGeometry.FormalScheme.Spf.Morphism.Stalk

/-!
# Closed immersions of formal schemes

A morphism `f : X ⟶ Y` of formal schemes is a *closed immersion*
(`TauCeti.FormalScheme.IsClosedImmersion`) if it is a closed embedding of topological spaces, the
maps of local rings `𝒪_{Y, f x} → 𝒪_{X, x}` are surjective, and its ideal sheaf
`ker f = ker (𝒪_Y → f_* 𝒪_X)` is of finite type. Closed immersions are the inclusions of the closed
formal subschemes `V(𝒥)` cut out by ideal sheaves `𝒥` of finite type.

The last condition does not follow from the others, even if `Y` is a noetherian scheme. For example,
`Spf ℤ_p ⟶ Spec ℤ_p` is a closed embedding onto the closed point, with bijective map of local rings.
But its ideal sheaf has stalk `0` at the closed point and `ℚ_p` at the generic point, so it is not
of finite type. A closed immersion of schemes with locally noetherian target does satisfy it.

Closed immersions compose. Because the ideal sheaf is of finite type, direct image along a closed
immersion preserves modules of finite presentation
(`TauCeti.FormalScheme.IsClosedImmersion.isFinitePresentation_pushforward`). Conversely, if `Y` is
locally noetherian and `f_* 𝒪_X` is of finite presentation, then the ideal sheaf of `f` is of finite
type.

## Main definitions

* `TauCeti.FormalScheme.IsClosedImmersion`: closed immersions of formal schemes.

## Main results

* `TauCeti.FormalScheme.IsClosedImmersion.isFinitePresentation_pushforward`: direct images of
  modules of finite presentation are of finite presentation.
* `TauCeti.FormalScheme.IsClosedImmersion.comp`: composition of closed immersions.
* `TauCeti.FormalScheme.IsClosedImmersion.ofSpfMap_quotientMk`: `Spf (A ⧸ 𝔞) ⟶ Spf A` is a closed
  immersion if `A` is noetherian.
* `TauCeti.FormalScheme.IsClosedImmersion.ofScheme_map`: closed immersions of schemes with locally
  noetherian target are closed immersions of formal schemes.

## References

* A. Grothendieck, J. Dieudonné, *Éléments de géométrie algébrique I*, 10.14.
-/

public section

universe u

open CategoryTheory Limits TopologicalSpace Opposite AlgebraicGeometry

namespace TauCeti.FormalScheme

variable {X Y Z : FormalScheme.{u}}

/-- A morphism `f : X ⟶ Y` of formal schemes is a **closed immersion** if it is a closed embedding
of topological spaces, its maps of local rings are surjective, and its ideal sheaf
`ker (𝒪_Y → f_* 𝒪_X)` is of finite type. The last condition excludes `Spf ℤ_p ⟶ Spec ℤ_p`. -/
@[mk_iff]
class IsClosedImmersion (f : X ⟶ Y) : Prop where
  /-- A closed immersion is a closed embedding of topological spaces. -/
  isClosedEmbedding (f) : Topology.IsClosedEmbedding f.hom.base
  /-- The maps of local rings of a closed immersion are surjective. -/
  stalkMap_surjective (f) (x : X) : Function.Surjective (f.hom.stalkMap x)
  /-- The ideal sheaf of a closed immersion is of finite type. -/
  isFiniteType_ker (f) : (IdealSheafData.ker f).toSheafOfModules.IsFiniteType

namespace IsClosedImmersion

attribute [instance] isFiniteType_ker

/-- The stalk maps of the morphism of sheaves of rings `𝒪_Y → f_* 𝒪_X` of a closed immersion
`f : X ⟶ Y`, as used for sheaves of modules, are surjective. -/
theorem ringStalkMap_surjective (f : X ⟶ Y) [IsClosedImmersion f] (x : X) :
    Function.Surjective (TauCeti.SheafOfModules.ringStalkMap (toRingCatSheafHom f) x) := by
  rw [ringStalkMap_toRingCatSheafHom]
  exact stalkMap_surjective f x

/-- Isomorphisms are closed immersions: their ideal sheaf is zero. -/
instance (priority := 900) of_isIso (f : X ⟶ Y) [IsIso f] : IsClosedImmersion f where
  isClosedEmbedding := (TopCat.homeoOfIso (asIso
    ((forgetToLocallyRingedSpace ⋙ LocallyRingedSpace.forgetToTop).map f))).isClosedEmbedding
  stalkMap_surjective x := (stalkMap_bijective_of_isOpenImmersion f x).2
  isFiniteType_ker := by
    rw [IdealSheafData.ker_eq_bot_of_isIso]
    exact (SheafOfModules.Submodule.isFiniteType_iff_exists_finite_stalkIdeal_eq_span
      (R := Y.sheaf)).mpr fun _ ↦ ⟨⊤, trivial, ∅, Set.finite_empty, fun y _ ↦ by simp⟩

/-- The identity is a closed immersion. -/
instance id (X : FormalScheme.{u}) : IsClosedImmersion (𝟙 X) := .of_isIso _

/-- Direct image along a closed immersion preserves modules of finite presentation. -/
theorem isFinitePresentation_pushforward (f : X ⟶ Y) [IsClosedImmersion f] (M : X.Modules)
    [M.IsFinitePresentation] : ((Modules.pushforward f).obj M).IsFinitePresentation :=
  TauCeti.SheafOfModules.isFinitePresentation_pushforward_of_isClosedEmbedding (𝒪X := Y.sheaf)
    (𝒪Y := X.sheaf) (φ := toRingCatSheafHom f) (isClosedEmbedding f) (ringStalkMap_surjective f)
    (fun _ _ ↦ IdealSheafData.mem_ker_sections_iff f) M

/-- If `𝒪_Y` is a coherent sheaf of rings, for instance if `Y` is locally noetherian, and `f_* 𝒪_X`
is of finite presentation, then the ideal sheaf of `f : X ⟶ Y` is of finite type. -/
theorem isFiniteType_ker_of_isFinitePresentation [Y.sheaf.IsCoherentRing] (f : X ⟶ Y)
    [h : ((Modules.pushforward f).obj (SheafOfModules.unit X.ringCatSheaf)).IsFinitePresentation] :
    (IdealSheafData.ker f).toSheafOfModules.IsFiniteType :=
  TauCeti.SheafOfModules.isFiniteType_of_isFinitePresentation_pushforward_unit (𝒪X := Y.sheaf)
    (𝒪Y := X.sheaf) (φ := toRingCatSheafHom f) (h := h)
    fun _ _ ↦ IdealSheafData.mem_ker_sections_iff f

/-- Closed immersions compose. The ideal sheaf of `f ≫ g` is the preimage in `𝒪_Z` of that of `f`,
so it is of finite type. -/
instance comp (f : X ⟶ Y) (g : Y ⟶ Z) [IsClosedImmersion f] [IsClosedImmersion g] :
    IsClosedImmersion (f ≫ g) := by
  have hbase : Topology.IsClosedEmbedding (f ≫ g).hom.base :=
    (isClosedEmbedding g).comp (isClosedEmbedding f)
  have hstalk (x : X) :
      (f ≫ g).hom.stalkMap x = g.hom.stalkMap (f.hom.base x) ≫ f.hom.stalkMap x :=
    LocallyRingedSpace.stalkMap_comp f.hom g.hom x
  refine ⟨hbase, fun x ↦ ?_, ?_⟩
  · rw [hstalk]
    exact (stalkMap_surjective f x).comp (stalkMap_surjective g _)
  refine TauCeti.SheafOfModules.isFiniteType_of_stalkIdeal_eq_comap (𝒪X := Z.sheaf)
    (𝒪Y := Y.sheaf) (φ := toRingCatSheafHom g) (isClosedEmbedding g) (ringStalkMap_surjective g)
    (fun _ _ ↦ IdealSheafData.mem_ker_sections_iff g) (K := IdealSheafData.ker f)
    (IdealSheafData.ker_le_ker_comp f g) fun y ↦ ?_
  rw [ringStalkMap_toRingCatSheafHom]
  by_cases hy : y ∈ Set.range f.hom.base
  · obtain ⟨x, rfl⟩ := hy
    rw [IdealSheafData.stalkIdeal_ker (isClosedEmbedding f).isInducing]
    refine (IdealSheafData.stalkIdeal_ker hbase.isInducing x).trans ?_
    rw [hstalk]
    exact (RingHom.comap_ker (f.hom.stalkMap x).hom (g.hom.stalkMap (f.hom.base x)).hom).symm
  · have hy' : g.hom.base y ∉ Set.range (f ≫ g).hom.base := fun ⟨x, hx⟩ ↦
      hy ⟨x, (isClosedEmbedding g).injective hx⟩
    rw [IdealSheafData.stalkIdeal_ker_eq_top f
        ((isClosedEmbedding f).isClosed_range.closure_eq.symm ▸ hy),
      IdealSheafData.stalkIdeal_ker_eq_top _ (hbase.isClosed_range.closure_eq.symm ▸ hy'),
      Ideal.comap_top]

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
        ⟨⊤, trivial, (Spf.topSectionsIso A).inv '' t, t.finite_toSet.image _, fun q _ ↦ ?_⟩
    refine (IdealSheafData.stalkIdeal_ker_ofSpfMap_quotientMk 𝔞 q).trans ?_
    rw [← ht]
    refine (Ideal.map_span _ _).trans (congrArg Ideal.span ?_)
    exact (Set.image_congr fun a _ ↦ (Spf.germ_topSectionsIso_inv q a).symm).trans
      (Set.image_image _ _ _).symm

end Spf

/-- A closed immersion of schemes with locally noetherian target is a closed immersion of formal
schemes. -/
instance ofScheme_map {S T : Scheme.{u}} [AlgebraicGeometry.IsLocallyNoetherian T] (f : S ⟶ T)
    [AlgebraicGeometry.IsClosedImmersion f] : IsClosedImmersion (ofScheme.map f) where
  isClosedEmbedding := f.isClosedEmbedding
  stalkMap_surjective x := f.stalkMap_surjective x
  isFiniteType_ker :=
    have : ((Modules.pushforward (ofScheme.map f)).obj
        (SheafOfModules.unit (ofScheme.obj S).ringCatSheaf)).IsFinitePresentation := by
      have : (SheafOfModules.unit S.ringCatSheaf : S.Modules).IsFinitePresentation :=
        (SheafOfModules.isFinitePresentation S.ringCatSheaf).prop_unit
      exact Scheme.Modules.isFinitePresentation_pushforward_of_isFinite f
        (SheafOfModules.unit S.ringCatSheaf)
    have : (ofScheme.obj T).IsLocallyNoetherian :=
      inferInstanceAs T.toFormalScheme.IsLocallyNoetherian
    isFiniteType_ker_of_isFinitePresentation _

end IsClosedImmersion

end TauCeti.FormalScheme
