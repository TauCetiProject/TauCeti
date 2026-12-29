/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.ComplexAnalyticSpace.SchemeAnalytification
import TauCeti.Geometry.RingedSpace.LocallyRingedSpace.Basic
import TauCeti.Geometry.RingedSpace.OpenImmersion
import TauCeti.AlgebraicGeometry.Pullback.OpenImmersion

/-!
# Analytification and open immersions

Let `j : X ⟶ Y` be an open immersion of schemes locally of finite type over `ℂ`, with image `U`.
Its analytification `j^an : X^an ⟶ Y^an` is an open immersion of complex analytic spaces whose image
is the preimage of `U` under the comparison `φ_Y : Y^an ⟶ Y`. So `X^an` is the open subspace of
`Y^an` over `U`: the isomorphism `TauCeti.complexSchemeAnalytification.isoRestrict` commutes with
the inclusions into `Y^an` and with the comparisons, and it is natural in `j`. In particular the
analytification of an open subscheme `U` of `Y` is the open subspace `φ_Y⁻¹(U)` of `Y^an`, as a
ringed space and not only on points.

The proof uses only the universal property. The space `X^an` with the composite `X^an ⟶ X ⟶ Y` is
an analytification of the open subset `U` of `Y`
(`TauCeti.ComplexAnalyticSpace.IsAnalytificationOn.comp_isOpenImmersion`), and so is the open
subspace of `Y^an` over `U` (`TauCeti.ComplexAnalyticSpace.IsAnalytificationOn.restrict`).

## Main definitions

* `TauCeti.LocallyOfFiniteTypeComplexScheme.restrict X U`: the open subscheme `U` of a complex
  scheme `X` locally of finite type, with its inclusion
  `TauCeti.LocallyOfFiniteTypeComplexScheme.ofRestrict X U`.
* `TauCeti.complexSchemeAnalytification.preimageOpens U`: the open subset of `Y^an` over an open
  subset `U` of `Y`.
* `TauCeti.complexSchemeAnalytification.isoRestrict j hU`: for an open immersion `j : X ⟶ Y` with
  image `U`, the isomorphism of `X^an` with the open subspace of `Y^an` over `U`.

## Main results

* `TauCeti.complexSchemeAnalytification.isOpenImmersion_map`: the analytification of an open
  immersion is an open immersion.
* `TauCeti.complexSchemeAnalytification.range_map_base`: its image is the preimage of the image
  of `j`.
* `TauCeti.complexSchemeAnalytification.isPullback_comparison`: `X^an` is the fibre product of
  `Y^an` and `X` over `Y`, in locally ringed spaces.
* `TauCeti.complexSchemeAnalytification.map_comp_isoRestrict_hom`: naturality of `isoRestrict`.
* `CategoryTheory.IsPullback.complexSchemeAnalytification`: analytification preserves pullback
  squares of schemes locally of finite type over `ℂ`.
* `TauCeti.complexSchemeAnalytification.exists_mem_range_map_base`: the analytifications of the
  members of an open cover form an open cover.

That the principal open subset of a section `s` pulls back to the principal open subset of the
pullback of `s` is Mathlib's `AlgebraicGeometry.LocallyRingedSpace.preimage_basicOpen`, applied to
the comparison.

## References

* A. Grothendieck, *Revêtements étales et groupe fondamental (SGA 1)*, Exposé XII,
  Théorème et définition 1.1 and 1.2.
-/

public noncomputable section

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace TauCeti

open ComplexAnalyticSpace

/-! ### Open subschemes -/

namespace LocallyOfFiniteTypeComplexScheme

variable (X : LocallyOfFiniteTypeComplexScheme.{u}) (U : X.obj.left.Opens)

/-- **Open subschemes.** The open subscheme `U` of a complex scheme `X` locally of finite type, as
a complex scheme locally of finite type through `X`.

The body is exposed so that the underlying scheme of `X.restrict U` is definitionally `U`
(`restrict_obj_left`), as the type of its inclusion `ofRestrict` requires. -/
@[expose] def restrict : LocallyOfFiniteTypeComplexScheme.{u} :=
  ⟨Over.mk (U.ι ≫ X.obj.hom), inferInstanceAs (LocallyOfFiniteType (U.ι ≫ X.obj.hom))⟩

/-- The underlying scheme of `X.restrict U` is `U`. -/
@[simp]
theorem restrict_obj_left : (X.restrict U).obj.left = U :=
  (rfl)

/-- The structure morphism of `X.restrict U` is the inclusion of `U` followed by the structure
morphism of `X`. -/
@[simp]
theorem restrict_obj_hom : (X.restrict U).obj.hom = U.ι ≫ X.obj.hom :=
  (rfl)

/-- The inclusion of an open subscheme, as a morphism of complex schemes locally of finite type. -/
def ofRestrict : X.restrict U ⟶ X :=
  ObjectProperty.homMk (Over.homMk U.ι rfl)

/-- The underlying morphism of schemes of the inclusion of `U` is `U.ι`. -/
@[simp]
theorem ofRestrict_hom_left : (X.ofRestrict U).hom.left = U.ι :=
  (rfl)

/-- The inclusion of an open subscheme is an open immersion. -/
instance isOpenImmersion_ofRestrict : IsOpenImmersion (X.ofRestrict U).hom.left :=
  inferInstanceAs (IsOpenImmersion U.ι)

/-- The image of the inclusion of `U` is `U`. -/
theorem opensRange_ofRestrict : (X.ofRestrict U).hom.left.opensRange = U :=
  U.opensRange_ι

/-- The forgetful functor to locally ringed spaces over `ℂ` preserves open immersions. -/
instance isOpenImmersion_forgetToLocallyRingedSpace_map
    {X Y : LocallyOfFiniteTypeComplexScheme.{u}} (j : X ⟶ Y) [h : IsOpenImmersion j.hom.left] :
    LocallyRingedSpace.IsOpenImmersion (forgetToLocallyRingedSpace.map j).left := by
  rw [forgetToLocallyRingedSpace_map_left]
  exact h

end LocallyOfFiniteTypeComplexScheme

namespace complexSchemeAnalytification

open LocallyOfFiniteTypeComplexScheme (forgetToLocallyRingedSpace)

variable {X Y X' Y' : LocallyOfFiniteTypeComplexScheme.{u}}

/-! ### The open subset of the analytification over an open subset of the scheme -/

/-- The open subset `φ_Y⁻¹(U)` of `Y^an` over an open subset `U` of `Y`. -/
abbrev preimageOpens (U : Y.obj.left.Opens) : Opens (complexSchemeAnalytification.obj Y).obj.left :=
  (Opens.map (comparison Y).left.base).obj U

/-- For `g : Y' ⟶ Y` and open subsets `U'` of `Y'` and `U` of `Y` with `U' ≤ g⁻¹(U)`, the open
subset `φ_{Y'}⁻¹(U')` lies in the preimage of `φ_Y⁻¹(U)` under `g^an`. -/
theorem preimageOpens_le_map_preimageOpens (g : Y' ⟶ Y) {U' : Y'.obj.left.Opens}
    {U : Y.obj.left.Opens} (h : U' ≤ g.hom.left ⁻¹ᵁ U) :
    preimageOpens U' ≤
      (Opens.map (complexSchemeAnalytification.map g).hom.left.base).obj (preimageOpens U) := by
  have hg : (complexSchemeAnalytification.map g).hom.left ≫ (comparison Y).left =
      (comparison Y').left ≫ (forgetToLocallyRingedSpace.map g).left :=
    congrArg (·.left) (map_comp_comparison g)
  intro x hx
  -- Both memberships are about points of `Y`: unfold the preimages, then use naturality of `φ`.
  refine Opens.mem_map.mpr (Opens.mem_map.mpr ?_)
  refine (LocallyRingedSpace.base_mem_iff_of_comp_eq hg (W := (U : Set Y.obj.left))).mpr ?_
  rw [LocallyRingedSpace.comp_base, ConcreteCategory.comp_apply,
    LocallyOfFiniteTypeComplexScheme.forgetToLocallyRingedSpace_map_left]
  exact (Scheme.Hom.mem_preimage _).mp (h (Opens.mem_map.mp hx))

/-! ### Analytification of an open immersion -/

variable (j : X ⟶ Y) [IsOpenImmersion j.hom.left]

/-- The composite `X^an ⟶ X ⟶ Y` exhibits `X^an` as the analytification of the image of the open
immersion `X ⟶ Y`. -/
theorem isAnalytificationOn_comparison_comp {U : Y.obj.left.Opens}
    (hU : j.hom.left.opensRange = U) :
    IsAnalytificationOn (comparison X ≫ forgetToLocallyRingedSpace.map j) U := by
  have hj : LocallyRingedSpace.IsOpenImmersion.opensRange (forgetToLocallyRingedSpace.map j).left =
      U := Opens.ext <| by
    rw [LocallyRingedSpace.IsOpenImmersion.coe_opensRange,
      LocallyOfFiniteTypeComplexScheme.forgetToLocallyRingedSpace_map_left, ← hU]
    exact (Scheme.Hom.coe_opensRange _).symm
  exact hj ▸ isAnalytificationOn_comparison.comp_isOpenImmersion (forgetToLocallyRingedSpace.map j)

/-- **The analytification of an open immersion is an open immersion.** -/
instance isOpenImmersion_map :
    LocallyRingedSpace.IsOpenImmersion (complexSchemeAnalytification.map j).hom.left :=
  isAnalytificationOn_comparison.isOpenImmersion_of_comp_eq
    (isAnalytificationOn_comparison_comp j rfl) _ (map_comp_comparison j)

/-- The image of the analytification of an open immersion `j` is the preimage of the image of `j`
under the comparison. -/
theorem range_map_base :
    Set.range (complexSchemeAnalytification.map j).hom.left.base =
      (comparison Y).left.base ⁻¹' Set.range j.hom.left :=
  (isAnalytificationOn_comparison.range_eq_preimage_of_comp_eq
    (isAnalytificationOn_comparison_comp j rfl) _ (map_comp_comparison j)).trans
      (congrArg ((comparison Y).left.base ⁻¹' ·) (Scheme.Hom.coe_opensRange j.hom.left))

/-- The image of the analytification of the inclusion of an open subscheme `U` of `Y` is the open
subset of `Y^an` over `U`. -/
theorem range_map_ofRestrict_base (U : Y.obj.left.Opens) :
    Set.range (complexSchemeAnalytification.map (Y.ofRestrict U)).hom.left.base =
      (preimageOpens U : Set (complexSchemeAnalytification.obj Y).obj.left) := by
  have hU : Set.range (Y.ofRestrict U).hom.left = (U : Set Y.obj.left) := by
    rw [LocallyOfFiniteTypeComplexScheme.ofRestrict_hom_left]
    exact U.range_ι
  exact (range_map_base _).trans <| (congrArg ((comparison Y).left.base ⁻¹' ·) hU).trans
    (Opens.map_coe _ _).symm

/-- **Analytification is compatible with open base change.** For an open immersion `j : X ⟶ Y`, the
space `X^an` is the fibre product of `X` and `Y^an` over `Y`, in locally ringed spaces. -/
theorem isPullback_comparison :
    IsPullback (comparison X).left (complexSchemeAnalytification.map j).hom.left
      (forgetToLocallyRingedSpace.map j).left (comparison Y).left :=
  LocallyRingedSpace.IsOpenImmersion.isPullback _ _ _ _
    (congrArg (fun k ↦ k.left) (map_comp_comparison j)) <| by
      rw [LocallyOfFiniteTypeComplexScheme.forgetToLocallyRingedSpace_map_left]
      exact (range_map_base j).ge

/-- **The analytification of an open subscheme is an open subspace.** For an open immersion
`j : X ⟶ Y` with image `U`, the space `X^an` is isomorphic to the open subspace of `Y^an` over `U`.
For an open subscheme `U` of `Y`, take `j` to be `Y.ofRestrict U` and `hU` to be
`Y.opensRange_ofRestrict U`. -/
def isoRestrict {U : Y.obj.left.Opens} (hU : j.hom.left.opensRange = U) :
    complexSchemeAnalytification.obj X ≅
      (complexSchemeAnalytification.obj Y).restrict (preimageOpens U) :=
  (isAnalytificationOn_comparison_comp j hU).uniqueUpToIso
    (isAnalytificationOn_comparison.restrict le_top)

variable {U : Y.obj.left.Opens} (hU : j.hom.left.opensRange = U)

/-- The identification of `X^an` with an open subspace of `Y^an`, followed by the inclusion, is the
analytification of `X ⟶ Y`. -/
@[reassoc (attr := simp)]
theorem isoRestrict_hom_comp_ofRestrict :
    (isoRestrict j hU).hom ≫ (complexSchemeAnalytification.obj Y).ofRestrict (preimageOpens U) =
      complexSchemeAnalytification.map j :=
  isAnalytificationOn_comparison.uniqueUpToIso_restrict_hom_comp_ofRestrict
    (isAnalytificationOn_comparison_comp j hU) le_top _ (map_comp_comparison j)

/-- The inverse of the identification of `X^an` with an open subspace of `Y^an`, followed by the
analytification of `X ⟶ Y`, is the inclusion. -/
@[reassoc (attr := simp)]
theorem isoRestrict_inv_comp_map :
    (isoRestrict j hU).inv ≫ complexSchemeAnalytification.map j =
      (complexSchemeAnalytification.obj Y).ofRestrict (preimageOpens U) := by
  rw [Iso.inv_comp_eq, isoRestrict_hom_comp_ofRestrict]

/-- The identification of `X^an` with an open subspace of `Y^an` commutes with the comparisons. -/
@[reassoc]
theorem isoRestrict_inv_comp_comparison :
    (isoRestrict j hU).inv.hom ≫ comparison X ≫ forgetToLocallyRingedSpace.map j =
      ((complexSchemeAnalytification.obj Y).ofRestrict (preimageOpens U)).hom ≫ comparison Y :=
  IsAnalytificationOn.uniqueUpToIso_inv_comp _ _

/-- **Naturality of the identification with an open subspace.** For a commutative square with open
immersions `j' : X' ⟶ Y'` and `j : X ⟶ Y` with images `U'` and `U`, the identifications of `X'^an`
and `X^an` with open subspaces are compatible with the morphisms induced by `f : X' ⟶ X` and
`g : Y' ⟶ Y`. -/
@[reassoc]
theorem map_comp_isoRestrict_hom (j' : X' ⟶ Y') [IsOpenImmersion j'.hom.left]
    {U' : Y'.obj.left.Opens} (hU' : j'.hom.left.opensRange = U') (f : X' ⟶ X) (g : Y' ⟶ Y)
    (w : f ≫ j = j' ≫ g) (h : U' ≤ g.hom.left ⁻¹ᵁ U) :
    complexSchemeAnalytification.map f ≫ (isoRestrict j hU).hom =
      (isoRestrict j' hU').hom ≫ restrictMap (complexSchemeAnalytification.map g)
        (preimageOpens_le_map_preimageOpens g h) := by
  rw [← cancel_mono ((complexSchemeAnalytification.obj Y).ofRestrict (preimageOpens U))]
  simp [← Functor.map_comp, w]

/-- **Open covers analytify to open covers.** If the images of the open immersions
`j i : V i ⟶ Y` cover `Y`, then the images of their analytifications cover `Y^an`. -/
theorem exists_mem_range_map_base {ι : Type*} {V : ι → LocallyOfFiniteTypeComplexScheme.{u}}
    (j : ∀ i, V i ⟶ Y) [∀ i, IsOpenImmersion (j i).hom.left]
    (hj : ∀ y : Y.obj.left, ∃ i, y ∈ Set.range (j i).hom.left)
    (x : (complexSchemeAnalytification.obj Y).obj.left) :
    ∃ i, x ∈ Set.range (complexSchemeAnalytification.map (j i)).hom.left.base := by
  obtain ⟨i, hi⟩ := hj ((comparison Y).left.base x)
  exact ⟨i, (range_map_base (j i)).ge hi⟩



end complexSchemeAnalytification

namespace complexSchemeAnalytification

/-! ### Pullbacks

The locally ringed-space pullback comparison is local on an open cover of one leg. Apply it
successively to affine covers of the two legs and of the base. The universal property of
analytification then transports the comparison to complex analytic spaces.
-/

open CategoryTheory.Limits Opposite TopologicalSpace

private theorem isPullback_map_of_isPullback_lrs
    {W X Y Z : LocallyOfFiniteTypeComplexScheme.{u}}
    {a : W ⟶ X} {b : W ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (h : IsPullback
      (LocallyOfFiniteTypeComplexScheme.forgetToLocallyRingedSpace.map a)
      (LocallyOfFiniteTypeComplexScheme.forgetToLocallyRingedSpace.map b)
      (LocallyOfFiniteTypeComplexScheme.forgetToLocallyRingedSpace.map f)
      (LocallyOfFiniteTypeComplexScheme.forgetToLocallyRingedSpace.map g)) :
    IsPullback (complexSchemeAnalytification.map a) (complexSchemeAnalytification.map b)
      (complexSchemeAnalytification.map f) (complexSchemeAnalytification.map g) := by
  apply IsPullback.of_map_of_faithful yoneda
  apply IsPullback.of_forall_isPullback_app
  intro A
  refine (h.map (coyoneda.obj (op A.unop.obj))).of_iso'
    (homEquiv W A.unop).toIso (homEquiv X A.unop).toIso
    (homEquiv Y A.unop).toIso (homEquiv Z A.unop).toIso ?_ ?_ ?_ ?_
  · ext l
    exact (homEquiv_comp_map l a).symm
  · ext l
    exact (homEquiv_comp_map l b).symm
  · ext l
    exact (homEquiv_comp_map l f).symm
  · ext l
    exact (homEquiv_comp_map l g).symm


/-- **Analytification preserves pullbacks.** The hypothesis is a pullback square of the underlying
schemes. No separatedness or global finite-type assumption is needed. -/
theorem _root_.CategoryTheory.IsPullback.complexSchemeAnalytification
    {W X Y Z : LocallyOfFiniteTypeComplexScheme.{u}}
    {a : W ⟶ X} {b : W ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (h : IsPullback a.hom.left b.hom.left f.hom.left g.hom.left) :
    IsPullback (complexSchemeAnalytification.map a) (complexSchemeAnalytification.map b)
      (complexSchemeAnalytification.map f) (complexSchemeAnalytification.map g) := by
  apply isPullback_map_of_isPullback_lrs
  apply IsPullback.of_map (Over.forget _)
  · apply Over.OverMorphism.ext
    exact (AlgebraicGeometry.Scheme.Pullback.isPullback_toLRSHom h).w
  · exact AlgebraicGeometry.Scheme.Pullback.isPullback_toLRSHom h


end complexSchemeAnalytification

end TauCeti
