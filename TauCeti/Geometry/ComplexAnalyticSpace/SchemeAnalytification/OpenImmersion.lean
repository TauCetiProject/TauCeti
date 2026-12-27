/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.ComplexAnalyticSpace.SchemeAnalytification
import TauCeti.Geometry.RingedSpace.LocallyRingedSpace.Basic
import TauCeti.Geometry.RingedSpace.OpenImmersion
import TauCeti.Geometry.RingedSpace.LocallyRingedSpace.GlueMorphisms
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.AlgebraicGeometry.Pullbacks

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
* `TauCeti.complexSchemeAnalytification.map_isPullback`: analytification preserves pullback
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
  let F := LocallyOfFiniteTypeComplexScheme.forgetToLocallyRingedSpace
  have hs : a ≫ f = b ≫ g := by
    apply ObjectProperty.hom_ext
    apply Over.OverMorphism.ext
    apply Scheme.Hom.ext'
    exact congrArg (fun k => k.left) h.w
  have hw : complexSchemeAnalytification.map a ≫ complexSchemeAnalytification.map f =
      complexSchemeAnalytification.map b ≫ complexSchemeAnalytification.map g := by
    rw [← Functor.map_comp, ← Functor.map_comp, hs]
  apply IsPullback.of_isLimit
    (c := PullbackCone.mk (complexSchemeAnalytification.map a)
      (complexSchemeAnalytification.map b) hw)
  refine PullbackCone.IsLimit.mk hw ?_ ?_ ?_ ?_
  · intro s
    have he : ((homEquiv X s.pt) s.fst) ≫ F.map f = ((homEquiv Y s.pt) s.snd) ≫ F.map g := by
      rw [← homEquiv_comp_map, ← homEquiv_comp_map, s.condition]
    exact (homEquiv W s.pt).symm (h.lift _ _ he)
  · intro s
    apply (homEquiv X s.pt).injective
    rw [homEquiv_comp_map]
    simp only [Equiv.apply_symm_apply]
    exact h.lift_fst _ _ _
  · intro s
    apply (homEquiv Y s.pt).injective
    rw [homEquiv_comp_map]
    simp only [Equiv.apply_symm_apply]
    exact h.lift_snd _ _ _
  · intro s m hm hn
    apply (homEquiv W s.pt).injective
    simp only [Equiv.apply_symm_apply]
    apply h.hom_ext
    · rw [← homEquiv_comp_map, hm]
      exact (h.lift_fst _ _ _).symm
    · rw [← homEquiv_comp_map, hn]
      exact (h.lift_snd _ _ _).symm

private theorem isPullback_over_of_left
    {S : LocallyRingedSpace.{u}} {W X Y Z : Over S}
    {a : W ⟶ X} {b : W ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (h : IsPullback a.left b.left f.left g.left) : IsPullback a b f g := by
  have hw : a ≫ f = b ≫ g := by
    apply Over.OverMorphism.ext
    exact h.w
  exact IsPullback.of_map (Over.forget S) hw h

section PullbackDescent
variable {W X Y Z : LocallyRingedSpace.{u}} {ι : Type v}
  (U : ι → Opens X) (hU : ⨆ i, U i = ⊤)
  (a : W ⟶ X) (b : W ⟶ Y) (f : X ⟶ Z) (g : Y ⟶ Z)
  (D : ι → LocallyRingedSpace.{u}) (j : ∀ i, D i ⟶ X)
  [∀ i, LocallyRingedSpace.IsOpenImmersion (j i)]
  (hj : ∀ i, Set.range (j i).base = (U i : Set X))
  (P : ι → LocallyRingedSpace.{u})
  (k : ∀ i, P i ⟶ W) (c : ∀ i, P i ⟶ D i)
  (d : ∀ i, P i ⟶ Y)
  (hc : ∀ i, IsPullback (k i) (c i) a (j i))
  (hd : ∀ i, IsPullback (c i) (d i) (j i ≫ f) g)
  (hk : ∀ i, k i ≫ b = d i)

include hU hj hc hd hk in
private theorem pullback_hom_ext_of_openCover {T : LocallyRingedSpace.{u}} (m n : T ⟶ W)
    (ha : m ≫ a = n ≫ a) (hb : m ≫ b = n ≫ b) : m = n := by
  let V (i : ι) := (Opens.map (m ≫ a).base).obj (U i)
  have hV : ⨆ i, V i = ⊤ := by
    apply top_unique
    intro x _
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (show (m ≫ a).base x ∈ ⨆ i, U i from hU ▸ Set.mem_univ _)
    exact Opens.mem_iSup.mpr ⟨i, Opens.mem_map.mpr hi⟩
  apply LocallyRingedSpace.hom_ext_of_ofRestrict V hV
  intro i
  let t := T.ofRestrict (V i).isOpenEmbedding
  have hr : Set.range ((t ≫ m ≫ a).base) ⊆
      Set.range (j i).base := by
    rintro _ ⟨x, rfl⟩
    rw [hj i]
    exact x.property
  let l := LocallyRingedSpace.IsOpenImmersion.lift _ _ hr
  have hl : l ≫ j i = t ≫ m ≫ a :=
    LocallyRingedSpace.IsOpenImmersion.lift_fac _ _ _
  have hm : (t ≫ m) ≫ a = l ≫ j i := by
    rw [hl, Category.assoc]
  have hn : (t ≫ n) ≫ a = l ≫ j i := by
    rw [Category.assoc, ← ha]
    exact (Category.assoc _ _ _).symm.trans hm
  let m' := (hc i).lift (t ≫ m) l hm
  let n' := (hc i).lift (t ≫ n) l hn
  have he : m' = n' := by
    apply (hd i).hom_ext
    · dsimp [m', n']
      rw [IsPullback.lift_snd, IsPullback.lift_snd]
    · dsimp [m', n']
      rw [← hk i, ← Category.assoc, ← Category.assoc,
        IsPullback.lift_fst, IsPullback.lift_fst, Category.assoc, Category.assoc, hb]
  have := congrArg (· ≫ k i) he
  simpa only [m', n', IsPullback.lift_fst] using this

include hU hj hc hd hk in
private theorem exists_lift_of_openCover (s : PullbackCone f g) :
    ∃ l : s.pt ⟶ W, l ≫ a = s.fst ∧ l ≫ b = s.snd := by
  let V (i : ι) := (Opens.map s.fst.base).obj (U i)
  have hV : ⨆ i, V i = ⊤ := by
    apply top_unique
    intro x _
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp
      (show s.fst.base x ∈ ⨆ i, U i from hU ▸ Set.mem_univ _)
    exact Opens.mem_iSup.mpr ⟨i, Opens.mem_map.mpr hi⟩
  let t (i : ι) := s.pt.ofRestrict (V i).isOpenEmbedding
  have hr (i : ι) : Set.range (t i ≫ s.fst).base ⊆
      Set.range (j i).base := by
    rintro _ ⟨x, rfl⟩
    rw [hj i]
    exact x.property
  let l (i : ι) := LocallyRingedSpace.IsOpenImmersion.lift _ _ (hr i)
  have hl (i : ι) : l i ≫ j i = t i ≫ s.fst :=
    LocallyRingedSpace.IsOpenImmersion.lift_fac _ _ _
  have hs (i : ι) : l i ≫ (j i ≫ f) =
      (t i ≫ s.snd) ≫ g := by
    rw [← Category.assoc, hl, Category.assoc, s.condition, ← Category.assoc]
  let r (i : ι) := (hd i).lift (l i) (t i ≫ s.snd) (hs i)
  let q (i : ι) := r i ≫ k i
  have hqa (i : ι) : q i ≫ a = t i ≫ s.fst := by
    calc
      q i ≫ a = (r i ≫ c i) ≫ j i := by
        dsimp only [q]
        rw [Category.assoc, (hc i).w, ← Category.assoc]
      _ = t i ≫ s.fst := by
        rw [show r i ≫ c i = l i from (hd i).lift_fst _ _ _, hl]
  have hqb (i : ι) : q i ≫ b = t i ≫ s.snd := by
    dsimp [q, r]
    rw [Category.assoc, hk, IsPullback.lift_snd]
  have hg (i i' : ι) :
      s.pt.restrictHomOfLE (inf_le_left : V i ⊓ V i' ≤ V i) ≫ q i =
        s.pt.restrictHomOfLE inf_le_right ≫ q i' := by
    apply pullback_hom_ext_of_openCover U hU a b f g D j hj P k c d hc hd hk
    · rw [Category.assoc, hqa, Category.assoc, hqa]
      simp only [t, LocallyRingedSpace.restrictHomOfLE_ofRestrict_assoc]
    · rw [Category.assoc, hqb, Category.assoc, hqb]
      simp only [t, LocallyRingedSpace.restrictHomOfLE_ofRestrict_assoc]
  let l := LocallyRingedSpace.glueMorphisms V hV q hg
  refine ⟨l, ?_, ?_⟩
  · apply LocallyRingedSpace.hom_ext_of_ofRestrict V hV
    intro i
    rw [← Category.assoc, LocallyRingedSpace.ofRestrict_glueMorphisms, hqa]
  · apply LocallyRingedSpace.hom_ext_of_ofRestrict V hV
    intro i
    rw [← Category.assoc, LocallyRingedSpace.ofRestrict_glueMorphisms, hqb]

include hU hj hc hd hk in
private theorem isPullback_lrs_of_openCover : IsPullback a b f g := by
  have hw : a ≫ f = b ≫ g := by
    let V (i : ι) := (Opens.map a.base).obj (U i)
    have hV : ⨆ i, V i = ⊤ := by
      apply top_unique
      intro x _
      obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (show a.base x ∈ ⨆ i, U i from hU ▸ Set.mem_univ _)
      exact Opens.mem_iSup.mpr ⟨i, Opens.mem_map.mpr hi⟩
    apply LocallyRingedSpace.hom_ext_of_ofRestrict V hV
    intro i
    let t := W.ofRestrict (V i).isOpenEmbedding
    have hr : Set.range (t ≫ a).base ⊆ Set.range (j i).base := by
      rintro _ ⟨x, rfl⟩
      rw [hj i]
      exact x.property
    let l := LocallyRingedSpace.IsOpenImmersion.lift _ _ hr
    have hl : l ≫ j i = t ≫ a :=
      LocallyRingedSpace.IsOpenImmersion.lift_fac _ _ _
    let r := (hc i).lift t l (by rw [hl])
    have hrt : r ≫ k i = t := (hc i).lift_fst _ _ _
    have hrl : r ≫ c i = l := (hc i).lift_snd _ _ _
    change t ≫ (a ≫ f) = t ≫ (b ≫ g)
    calc
      t ≫ (a ≫ f) = (r ≫ c i) ≫ (j i ≫ f) := by
        rw [hrl]
        exact (congrArg (· ≫ f) hl.symm).trans (Category.assoc _ _ _)
      _ = r ≫ (d i ≫ g) := by rw [Category.assoc, (hd i).w]
      _ = t ≫ (b ≫ g) := by rw [← hk i, ← Category.assoc, ← Category.assoc, hrt, Category.assoc]
  let lift_exists (s : PullbackCone f g) :=
    exists_lift_of_openCover U hU a b f g D j hj P k c d hc hd hk s
  apply IsPullback.of_isLimit (c := PullbackCone.mk a b hw)
  refine PullbackCone.IsLimit.mk hw (fun s ↦ (lift_exists s).choose) ?_ ?_ ?_
  · intro s
    exact (lift_exists s).choose_spec.1
  · intro s
    exact (lift_exists s).choose_spec.2
  · intro s m hm hn
    exact pullback_hom_ext_of_openCover U hU a b f g D j hj P k c d hc hd hk _ _
      (hm.trans (lift_exists s).choose_spec.1.symm) (hn.trans (lift_exists s).choose_spec.2.symm)

end PullbackDescent


private theorem isPullback_toLRSHom_of_isOpenImmersion
    {W X Y Z : Scheme.{u}} {a : W ⟶ X} {b : W ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    [IsOpenImmersion g] (h : IsPullback a b f g) :
    IsPullback a.toLRSHom b.toLRSHom f.toLRSHom g.toLRSHom := by
  have : IsOpenImmersion a := MorphismProperty.of_isPullback h.flip inferInstance
  have hw : b.toLRSHom ≫ g.toLRSHom = a.toLRSHom ≫ f.toLRSHom := by
    rw [← Scheme.Hom.comp_toLRSHom, ← Scheme.Hom.comp_toLRSHom, h.w]
  apply IsPullback.flip
  apply LocallyRingedSpace.IsOpenImmersion.isPullback b.toLRSHom a.toLRSHom
    g.toLRSHom f.toLRSHom hw.symm
  change f.base ⁻¹' Set.range g.base ⊆ Set.range a.base
  have he := Scheme.image_preimage_eq_of_isPullback h.flip (Set.univ : Set Y)
  simpa using he.symm.subset

private theorem isPullback_toLRSHom_of_openCover
    {W X Y Z : Scheme.{u}} {a : W ⟶ X} {b : W ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (𝒰 : X.OpenCover)
    (hloc : ∀ i, IsPullback (pullback.snd a (𝒰.f i)).toLRSHom
      (pullback.fst a (𝒰.f i) ≫ b).toLRSHom (𝒰.f i ≫ f).toLRSHom g.toLRSHom) :
    IsPullback a.toLRSHom b.toLRSHom f.toLRSHom g.toLRSHom := by
  let U (i : 𝒰.I₀) : Opens X.toLocallyRingedSpace := (𝒰.f i).opensRange
  have hU : ⨆ i, U i = ⊤ := by
    apply top_unique
    intro x _
    obtain ⟨i, y, hy⟩ := 𝒰.exists_eq x
    exact Opens.mem_iSup.mpr ⟨i, by
      change x ∈ ((𝒰.f i).opensRange : Set X)
      rw [Scheme.Hom.coe_opensRange]
      exact ⟨y, hy⟩⟩
  let D (i : 𝒰.I₀) := (𝒰.X i).toLocallyRingedSpace
  let j (i : 𝒰.I₀) := (𝒰.f i).toLRSHom
  have hj (i : 𝒰.I₀) : Set.range (j i).base = (U i : Set X.toLocallyRingedSpace) :=
    (Scheme.Hom.coe_opensRange (𝒰.f i)).symm
  let P (i : 𝒰.I₀) := (pullback a (𝒰.f i)).toLocallyRingedSpace
  let k (i : 𝒰.I₀) := (pullback.fst a (𝒰.f i)).toLRSHom
  let c (i : 𝒰.I₀) := (pullback.snd a (𝒰.f i)).toLRSHom
  let d (i : 𝒰.I₀) := (pullback.fst a (𝒰.f i) ≫ b).toLRSHom
  have hc (i : 𝒰.I₀) : IsPullback (k i) (c i) a.toLRSHom (j i) :=
    isPullback_toLRSHom_of_isOpenImmersion (IsPullback.of_hasPullback _ _)
  have hd (i : 𝒰.I₀) : IsPullback (c i) (d i) (j i ≫ f.toLRSHom) g.toLRSHom := by
    simpa only [c, d, j, ← Scheme.Hom.comp_toLRSHom] using hloc i
  have hk (i : 𝒰.I₀) : k i ≫ b.toLRSHom = d i := (Scheme.Hom.comp_toLRSHom _ _).symm
  exact isPullback_lrs_of_openCover U hU a.toLRSHom b.toLRSHom f.toLRSHom g.toLRSHom
    D j hj P k c d hc hd hk


open Opposite
private theorem isPullback_toLRSHom_of_isAffine
    {W X Y Z : Scheme.{u}} {a : W ⟶ X} {b : W ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    [IsAffine X] [IsAffine Y] [IsAffine Z] (h : IsPullback a b f g) :
    IsPullback a.toLRSHom b.toLRSHom f.toLRSHom g.toLRSHom := by
  have : IsAffine W := .of_isPullback h
  have : Spec.toLocallyRingedSpace.IsRightAdjoint :=
    ΓSpec.locallyRingedSpaceAdjunction.isRightAdjoint
  have hp := isPushout_appTop_of_isPullback h
  have hl := Spec.toLocallyRingedSpace.map_isPullback hp.op.flip
  let E := Scheme.forgetToLocallyRingedSpace
  refine hl.of_iso'
    (E.mapIso W.isoSpec) (E.mapIso X.isoSpec) (E.mapIso Y.isoSpec) (E.mapIso Z.isoSpec)
    ?_ ?_ ?_ ?_
  · exact congrArg Scheme.Hom.toLRSHom (Scheme.isoSpec_hom_naturality a)
  · exact congrArg Scheme.Hom.toLRSHom (Scheme.isoSpec_hom_naturality b)
  · exact congrArg Scheme.Hom.toLRSHom (Scheme.isoSpec_hom_naturality f)
  · exact congrArg Scheme.Hom.toLRSHom (Scheme.isoSpec_hom_naturality g)


private theorem isPullback_restrict
    {W X Y Z X' : Scheme.{u}} {a : W ⟶ X} {b : W ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (h : IsPullback a b f g) (j : X' ⟶ X) :
    IsPullback (pullback.snd a j) (pullback.fst a j ≫ b) (j ≫ f) g :=
  ((IsPullback.of_hasPullback a j).paste_horiz h.flip).flip

private theorem isPullback_toLRSHom_of_affine_left
    {W X Y Z : Scheme.{u}} {a : W ⟶ X} {b : W ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    [IsAffine X] [IsAffine Z] (h : IsPullback a b f g) :
    IsPullback a.toLRSHom b.toLRSHom f.toLRSHom g.toLRSHom := by
  apply IsPullback.flip
  apply isPullback_toLRSHom_of_openCover Y.affineCover
  intro i
  have : IsAffine (Y.affineCover.X i) := Y.isAffine_affineCover i
  exact isPullback_toLRSHom_of_isAffine (isPullback_restrict h.flip (Y.affineCover.f i))

private theorem isPullback_toLRSHom_of_affine_base
    {W X Y Z : Scheme.{u}} {a : W ⟶ X} {b : W ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    [IsAffine Z] (h : IsPullback a b f g) :
    IsPullback a.toLRSHom b.toLRSHom f.toLRSHom g.toLRSHom := by
  apply isPullback_toLRSHom_of_openCover X.affineCover
  intro i
  have : IsAffine (X.affineCover.X i) := X.isAffine_affineCover i
  exact isPullback_toLRSHom_of_affine_left (isPullback_restrict h (X.affineCover.f i))



private theorem isPullback_toLRSHom_of_affine_open
    {W X Y Z Z' : Scheme.{u}} {a : W ⟶ X} {b : W ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (h : IsPullback a b f g) (j : Z' ⟶ Z) [IsOpenImmersion j] [IsAffine Z'] :
    IsPullback (pullback.snd a (pullback.fst f j)).toLRSHom
      (pullback.fst a (pullback.fst f j) ≫ b).toLRSHom
      (pullback.fst f j ≫ f).toLRSHom g.toLRSHom := by
  let x := pullback.fst f j
  let xz := pullback.snd f j
  let c := pullback.snd a x
  let d := pullback.fst a x ≫ b
  have hl : IsPullback c d (x ≫ f) g := isPullback_restrict h x
  have hw : d ≫ g = (c ≫ xz) ≫ j := by
    rw [← hl.w, Category.assoc, ← pullback.condition]
  let t := pullback.lift d (c ≫ xz) hw
  have ht : t ≫ pullback.fst g j = d := pullback.lift_fst _ _ _
  have ht' : t ≫ pullback.snd g j = c ≫ xz := pullback.lift_snd _ _ _
  have ho : IsPullback (t ≫ pullback.fst g j) c g (xz ≫ j) := by
    rw [ht, ← pullback.condition]
    exact hl.flip
  have hi : IsPullback t c (pullback.snd g j) xz :=
    ho.of_right ht' (IsPullback.of_hasPullback g j)
  have ha := isPullback_toLRSHom_of_affine_base hi.flip
  have hb := isPullback_toLRSHom_of_isOpenImmersion (IsPullback.of_hasPullback g j)
  have hp := (ha.flip.paste_horiz hb).flip
  simpa only [← Scheme.Hom.comp_toLRSHom, ht, pullback.condition, x, xz, c, d] using hp

private theorem isPullback_toLRSHom
    {W X Y Z : Scheme.{u}} {a : W ⟶ X} {b : W ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (h : IsPullback a b f g) :
    IsPullback a.toLRSHom b.toLRSHom f.toLRSHom g.toLRSHom := by
  apply isPullback_toLRSHom_of_openCover (Z.affineCover.pullback₁ f)
  intro i
  have : IsAffine (Z.affineCover.X i) := Z.isAffine_affineCover i
  have : IsOpenImmersion (Z.affineCover.f i) := Z.affineCover.map_prop i
  exact isPullback_toLRSHom_of_affine_open h (Z.affineCover.f i)



/-- **Analytification preserves pullbacks.** The hypothesis is a pullback square of the underlying
schemes. No separatedness or global finite-type assumption is needed. -/
theorem map_isPullback
    {W X Y Z : LocallyOfFiniteTypeComplexScheme.{u}}
    {a : W ⟶ X} {b : W ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (h : IsPullback a.hom.left b.hom.left f.hom.left g.hom.left) :
    IsPullback (complexSchemeAnalytification.map a) (complexSchemeAnalytification.map b)
      (complexSchemeAnalytification.map f) (complexSchemeAnalytification.map g) := by
  apply isPullback_map_of_isPullback_lrs
  apply isPullback_over_of_left
  exact isPullback_toLRSHom h


end complexSchemeAnalytification

end TauCeti
