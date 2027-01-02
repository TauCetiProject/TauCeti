/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Scheme.SmoothLocal
public import TauCeti.AlgebraicGeometry.Stack.Algebraic.FiberProduct
public import TauCeti.AlgebraicGeometry.Stack.Representable.Property.Comp
public import TauCeti.AlgebraicGeometry.Stack.Substack
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Reduced
import TauCeti.AlgebraicGeometry.Scheme.Regular.Descent
import TauCeti.AlgebraicGeometry.Stack.Algebraic.Refinement
import TauCeti.AlgebraicGeometry.Stack.Immersion.Smooth
import TauCeti.AlgebraicGeometry.Stack.Representable.Property.Descent

/-!
# Smooth-local properties of algebraic stacks

Let `P` be a property of schemes local in the smooth topology (`IsSmoothLocal`). An algebraic stack
`X` *has `P`* if some smooth atlas `U ⟶ X` has a source `U` with `P` (Stacks, Definition 100.7.2).
This does not depend on the atlas: if `U ⟶ X` is a smooth atlas and `V ⟶ X` a smooth morphism from a
scheme, an étale atlas `W` of the algebraic space `V ×_X U` is smooth over `U`, and smooth and
surjective over `V` (`SmoothAtlas.exists_refinement`). Hence every scheme smooth over a stack with
`P` has `P`, and a stack with an atlas has `P` exactly when every scheme, or every algebraic space,
smooth over it has `P` (Stacks, Lemma 100.7.1).

For `P` being reduced, regular or locally Noetherian this defines reduced, regular and locally
Noetherian algebraic stacks (Stacks, Remark 100.7.3).

The definition makes sense for every pseudofunctor on schemes, and the results are stated for those.
A smooth atlas is by definition representable by algebraic spaces, so nothing is assumed about the
diagonal; that `X` has a smooth atlas is assumed exactly where the statement needs it. The smooth
morphisms of stacks considered here are those representable by algebraic spaces.

## Main declarations

* `TauCeti.AlgebraicGeometry.HasSmoothLocalProperty`: the property of stacks attached to a property
  of schemes.
* `TauCeti.AlgebraicGeometry.HasSmoothLocalProperty.prop_of_smoothSpace`: schemes smooth over a
  stack.
* `TauCeti.AlgebraicGeometry.SmoothAtlas.hasSmoothLocalProperty_iff`: independence of the atlas.
* `TauCeti.AlgebraicGeometry.hasSmoothLocalProperty_iff_forall_scheme`,
  `TauCeti.AlgebraicGeometry.hasSmoothLocalProperty_iff_forall_algebraicSpace`,
  `TauCeti.AlgebraicGeometry.hasSmoothLocalProperty_iff_exists_algebraicSpace`: the
  characterizations by all schemes, all algebraic spaces and one algebraic space smooth over `X`.
* `TauCeti.AlgebraicGeometry.HasSmoothLocalProperty.of_smoothSpace`,
  `TauCeti.AlgebraicGeometry.HasSmoothLocalProperty.of_smooth_surjective`: ascent along smooth
  morphisms and descent along smooth surjective morphisms.
* `TauCeti.AlgebraicGeometry.hasSmoothLocalProperty_ofScheme_iff`,
  `TauCeti.AlgebraicGeometry.Spaces.EtaleAtlas.hasSmoothLocalProperty_iff`: agreement for schemes
  and algebraic spaces.
* `TauCeti.AlgebraicGeometry.HasSmoothLocalProperty.of_isOpen`: open substacks.
* `TauCeti.AlgebraicGeometry.IsReducedStack`, `TauCeti.AlgebraicGeometry.IsRegularStack`,
  `TauCeti.AlgebraicGeometry.IsLocallyNoetherianStack`: reduced, regular and locally Noetherian
  stacks.
* `TauCeti.AlgebraicGeometry.IsReducedStack.of_flat_of_surjective`,
  `TauCeti.AlgebraicGeometry.IsRegularStack.of_flat_of_surjective_of_locallyOfFinitePresentation`:
  descent along flat surjective morphisms.

## References

* [Stacks Project, Lemma 100.7.1](https://stacks.math.columbia.edu/tag/04YF)
* [Stacks Project, Definition 100.7.2](https://stacks.math.columbia.edu/tag/04YG)
* [Stacks Project, Remark 100.7.3](https://stacks.math.columbia.edu/tag/04YH)
-/

public section

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry TauCeti.Stack

universe u

/-! ### Definition and independence of the atlas -/

/-- Let `P` be a property of schemes, meant to be local in the smooth topology (`IsSmoothLocal`). An
algebraic stack `X` *has `P`* if there is a smooth atlas `U ⟶ X` such that the scheme `U` has `P`
(Stacks, Definition 100.7.2 (04YG)). -/
@[stacks 04YG]
def HasSmoothLocalProperty (P : ObjectProperty Scheme.{u}) (X : SchPseudofunctor.{u}) : Prop :=
  ∃ (U : Scheme.{u}) (a : (StackInGroupoids.ofScheme U).toSchPseudofunctor ⟶ X),
    SmoothAtlas a ∧ P U

/-- Unfolds `HasSmoothLocalProperty`. -/
theorem hasSmoothLocalProperty_iff {P : ObjectProperty Scheme.{u}} {X : SchPseudofunctor.{u}} :
    HasSmoothLocalProperty P X ↔
      ∃ (U : Scheme.{u}) (a : (StackInGroupoids.ofScheme U).toSchPseudofunctor ⟶ X),
        SmoothAtlas a ∧ P U :=
  Iff.rfl

section

variable {P Q : ObjectProperty Scheme.{u}} {X Y : SchPseudofunctor.{u}} {U V : Scheme.{u}}

/-- A property of stacks is monotone in the property of schemes. -/
theorem HasSmoothLocalProperty.mono (hPQ : P ≤ Q) (hX : HasSmoothLocalProperty P X) :
    HasSmoothLocalProperty Q X := by
  obtain ⟨U, a, ha, hU⟩ := hX
  exact ⟨U, a, ha, hPQ U hU⟩

/-- **Schemes smooth over a stack.** If a stack has the smooth-local property `P`, so does every
scheme smooth over it. -/
theorem HasSmoothLocalProperty.prop_of_smoothSpace [IsSmoothLocal P]
    (hX : HasSmoothLocalProperty P X) {b : (StackInGroupoids.ofScheme V).toSchPseudofunctor ⟶ X}
    (hb : RepresentableProperty Spaces.SmoothSpace b) : P V := by
  obtain ⟨U, a, ha, hU⟩ := hX
  -- Up to isomorphism, `b` factors through `a` on a scheme `W` smooth and surjective over `V`.
  obtain ⟨W, s, t, ⟨_, _⟩, ht, -, -⟩ := ha.exists_refinement b
  have := ht hb
  exact IsSmoothLocal.of_smooth_of_surjective s (IsSmoothLocal.of_smooth t hU)

/-- **Independence of the atlas.** Let `P` be a smooth-local property. A stack has `P` exactly when
the source of a given smooth atlas has `P`. -/
theorem SmoothAtlas.hasSmoothLocalProperty_iff [IsSmoothLocal P]
    {a : (StackInGroupoids.ofScheme U).toSchPseudofunctor ⟶ X} (ha : SmoothAtlas a) :
    HasSmoothLocalProperty P X ↔ P U :=
  ⟨fun hX ↦ hX.prop_of_smoothSpace ha.smoothSpace, fun hU ↦ ⟨U, a, ha, hU⟩⟩

/-- A stack with a smooth atlas has the smooth-local property `P` exactly when every scheme smooth
over it has `P` (Stacks, Lemma 100.7.1 (04YF)). -/
@[stacks 04YF]
theorem hasSmoothLocalProperty_iff_forall_scheme [IsSmoothLocal P]
    (hX : ∃ (U : Scheme.{u}) (a : (StackInGroupoids.ofScheme U).toSchPseudofunctor ⟶ X),
      SmoothAtlas a) :
    HasSmoothLocalProperty P X ↔
      ∀ ⦃V : Scheme.{u}⦄ (b : (StackInGroupoids.ofScheme V).toSchPseudofunctor ⟶ X),
        RepresentableProperty Spaces.SmoothSpace b → P V := by
  refine ⟨fun h _ _ hb ↦ h.prop_of_smoothSpace hb, fun h ↦ ?_⟩
  obtain ⟨U, a, ha⟩ := hX
  exact ⟨U, a, ha, h a ha.smoothSpace⟩

/-- A stack has the conjunction of two properties exactly when it has both, if the second is
smooth-local. -/
theorem hasSmoothLocalProperty_inf_iff [IsSmoothLocal Q] :
    HasSmoothLocalProperty (P ⊓ Q) X ↔
      HasSmoothLocalProperty P X ∧ HasSmoothLocalProperty Q X := by
  refine ⟨fun h ↦ ⟨h.mono inf_le_left, h.mono inf_le_right⟩, fun ⟨⟨U, a, ha, hU⟩, hQ⟩ ↦ ?_⟩
  exact ⟨U, a, ha, ⟨hU, ha.hasSmoothLocalProperty_iff.1 hQ⟩⟩

/-! ### Smooth morphisms of stacks -/

/-- **Ascent along smooth morphisms.** Let `f : Y ⟶ X` be a morphism of stacks that is representable
by algebraic spaces and smooth. If `X` has the smooth-local property `P`, so does `Y`. -/
theorem HasSmoothLocalProperty.of_smoothSpace [IsSmoothLocal P]
    (hX : HasSmoothLocalProperty P X) {f : Y ⟶ X}
    (hf : RepresentableProperty Spaces.SmoothSpace f) : HasSmoothLocalProperty P Y := by
  obtain ⟨U, a, ha, -⟩ := id hX
  -- An étale atlas of the algebraic space `U ×_X Y` is a smooth atlas of `Y`, smooth over `X`.
  obtain ⟨W, c, hc⟩ :=
    exists_smoothAtlas_of_isRepresentableBySpaces hf.isRepresentableBySpaces ⟨U, a, ha⟩
  exact ⟨W, c, hc, hX.prop_of_smoothSpace (hc.smoothSpace.comp hf)⟩

/-- **Descent along smooth surjective morphisms.** Let `f : Y ⟶ X` be a morphism of stacks that is
representable by algebraic spaces, smooth and surjective. If `Y` has `P`, so does `X`. -/
theorem HasSmoothLocalProperty.of_smooth_surjective (hY : HasSmoothLocalProperty P Y) {f : Y ⟶ X}
    (hf : RepresentableProperty (Spaces.SmoothSpace ⊓ Spaces.SurjectiveOnPoints) f) :
    HasSmoothLocalProperty P X := by
  obtain ⟨U, a, ha, hU⟩ := hY
  exact ⟨U, a ≫ f, ha.comp hf, hU⟩

/-- For a morphism of stacks that is representable by algebraic spaces, smooth and surjective, the
source has the smooth-local property `P` exactly when the target does. -/
theorem hasSmoothLocalProperty_iff_of_smooth_surjective [IsSmoothLocal P] {f : Y ⟶ X}
    (hf : RepresentableProperty (Spaces.SmoothSpace ⊓ Spaces.SurjectiveOnPoints) f) :
    HasSmoothLocalProperty P Y ↔ HasSmoothLocalProperty P X :=
  ⟨fun hY ↦ hY.of_smooth_surjective hf,
    fun hX ↦ hX.of_smoothSpace (hf.of_le inf_le_left)⟩

/-- Having a property `P` on some smooth atlas is invariant under equivalence of stacks. -/
theorem hasSmoothLocalProperty_iff_of_isEquivalence (f : Y ⟶ X)
    [∀ S, (f.app S).toFunctor.IsEquivalence] :
    HasSmoothLocalProperty P Y ↔ HasSmoothLocalProperty P X := by
  have hE := f.equivalenceOfIsEquivalence.isEquivalence_inv_app
  exact ⟨fun ⟨U, a, ha, hU⟩ ↦ ⟨U, a ≫ f, ha.comp_of_isEquivalence f, hU⟩,
    fun ⟨U, a, ha, hU⟩ ↦ ⟨U, a ≫ f.equivalenceOfIsEquivalence.inv,
      ha.comp_of_isEquivalence f.equivalenceOfIsEquivalence.inv, hU⟩⟩

/-! ### Schemes and algebraic spaces -/

/-- **Agreement for schemes.** The stack of a scheme `U` has the smooth-local property `P` exactly
when `U` has `P`. -/
theorem hasSmoothLocalProperty_ofScheme_iff [IsSmoothLocal P] :
    HasSmoothLocalProperty P (StackInGroupoids.ofScheme U).toSchPseudofunctor ↔ P U :=
  (StackInGroupoids.smoothAtlas_id U).hasSmoothLocalProperty_iff

/-- Agreement for schemes, for the simp-normal form of the stack of `U`: simp rewrites
`(ofScheme U).toSchPseudofunctor` to the discrete pseudofunctor of the presheaf represented by `U`
(`StackInGroupoids.ofScheme_toSchPseudofunctor`). -/
@[simp]
theorem hasSmoothLocalProperty_ofPresheaf_yoneda_iff [IsSmoothLocal P] :
    HasSmoothLocalProperty P (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U)) ↔ P U := by
  rw [← StackInGroupoids.ofScheme_toSchPseudofunctor, hasSmoothLocalProperty_ofScheme_iff]

/-- **Agreement for algebraic spaces.** The stack of an algebraic space `F` has the smooth-local
property `P` exactly when the source of a given étale atlas of `F` has `P`. -/
theorem Spaces.EtaleAtlas.hasSmoothLocalProperty_iff [IsSmoothLocal P]
    {F : Sheaf Scheme.fppfTopology.{u} (Type u)} {a : Scheme.fppfTopology.yoneda.obj U ⟶ F}
    (ha : Spaces.EtaleAtlas (U := U) a.hom) :
    HasSmoothLocalProperty P (StackInGroupoids.ofSheaf F).toSchPseudofunctor ↔ P U :=
  ha.smoothAtlas.hasSmoothLocalProperty_iff

/-- A stack has the smooth-local property `P` exactly when some algebraic space with `P` has a
smooth surjective morphism to it (Stacks, Lemma 100.7.1). -/
theorem hasSmoothLocalProperty_iff_exists_algebraicSpace [IsSmoothLocal P] :
    HasSmoothLocalProperty P X ↔
      ∃ (F : Sheaf Scheme.fppfTopology.{u} (Type u))
        (f : (StackInGroupoids.ofSheaf F).toSchPseudofunctor ⟶ X),
        Spaces.IsAlgebraicSpace F.obj ∧
          RepresentableProperty (Spaces.SmoothSpace ⊓ Spaces.SurjectiveOnPoints) f ∧
            HasSmoothLocalProperty P (StackInGroupoids.ofSheaf F).toSchPseudofunctor := by
  refine ⟨fun ⟨U, a, ha, hU⟩ ↦ ?_, fun ⟨_, _, _, hf, hF⟩ ↦ hF.of_smooth_surjective hf⟩
  exact ⟨Scheme.fppfTopology.yoneda.obj U, a, .yoneda_obj U,
    smoothAtlas_iff_representableProperty.1 ha, hasSmoothLocalProperty_ofScheme_iff.2 hU⟩

/-- A stack with a smooth atlas has the smooth-local property `P` exactly when every algebraic space
smooth over it has `P` (Stacks, Lemma 100.7.1). -/
theorem hasSmoothLocalProperty_iff_forall_algebraicSpace [IsSmoothLocal P]
    (hX : ∃ (U : Scheme.{u}) (a : (StackInGroupoids.ofScheme U).toSchPseudofunctor ⟶ X),
      SmoothAtlas a) :
    HasSmoothLocalProperty P X ↔
      ∀ ⦃F : Sheaf Scheme.fppfTopology.{u} (Type u)⦄
        (f : (StackInGroupoids.ofSheaf F).toSchPseudofunctor ⟶ X), Spaces.IsAlgebraicSpace F.obj →
          RepresentableProperty Spaces.SmoothSpace f →
            HasSmoothLocalProperty P (StackInGroupoids.ofSheaf F).toSchPseudofunctor := by
  refine ⟨fun h _ _ _ hf ↦ h.of_smoothSpace hf, fun h ↦
    (hasSmoothLocalProperty_iff_forall_scheme hX).2 fun V b hb ↦ ?_⟩
  exact hasSmoothLocalProperty_ofScheme_iff.1
    (h (F := Scheme.fppfTopology.yoneda.obj V) b (.yoneda_obj V) hb)

end

/-! ### Open substacks -/

section Open

variable {P : ObjectProperty Scheme.{u}} [IsSmoothLocal P] {X Y : StackInGroupoids.{u}}

/-- The source of an open immersion into a stack with the smooth-local property `P` has `P`. -/
theorem HasSmoothLocalProperty.of_isOpenImmersion
    (hX : HasSmoothLocalProperty P X.toSchPseudofunctor) {f : StackInGroupoids.Hom Y X}
    (hf : f.IsOpenImmersion) : HasSmoothLocalProperty P Y.toSchPseudofunctor :=
  hX.of_smoothSpace hf.smoothSpace

/-- Open substacks of a stack with the smooth-local property `P` have `P`. -/
theorem HasSmoothLocalProperty.of_isOpen (hX : HasSmoothLocalProperty P X.toSchPseudofunctor)
    {Z : Substack X} (hZ : Z.IsOpen) : HasSmoothLocalProperty P Z.toStack.toSchPseudofunctor :=
  hX.of_isOpenImmersion (Z.isOpen_iff.1 hZ)

end Open

/-! ### Reduced, regular and locally Noetherian stacks -/

section Examples

variable {X Y : SchPseudofunctor.{u}} {U : Scheme.{u}}

/-- An algebraic stack is *reduced* if it has a smooth atlas by a reduced scheme (Stacks,
Remark 100.7.3 (04YH)). -/
@[stacks 04YH "reduced"]
abbrev IsReducedStack (X : SchPseudofunctor.{u}) : Prop :=
  HasSmoothLocalProperty _root_.AlgebraicGeometry.IsReduced X

/-- An algebraic stack is *regular* if it has a smooth atlas by a regular scheme (Stacks,
Remark 100.7.3 (04YH)). -/
@[stacks 04YH "regular"]
abbrev IsRegularStack (X : SchPseudofunctor.{u}) : Prop :=
  HasSmoothLocalProperty IsRegular X

/-- An algebraic stack is *locally Noetherian* if it has a smooth atlas by a locally Noetherian
scheme (Stacks, Remark 100.7.3 (04YH)). -/
@[stacks 04YH "locally Noetherian"]
abbrev IsLocallyNoetherianStack (X : SchPseudofunctor.{u}) : Prop :=
  HasSmoothLocalProperty IsLocallyNoetherian X

/-- The stack of a scheme is reduced exactly when the scheme is. -/
theorem isReducedStack_ofScheme_iff :
    IsReducedStack (StackInGroupoids.ofScheme U).toSchPseudofunctor ↔
      _root_.AlgebraicGeometry.IsReduced U :=
  hasSmoothLocalProperty_ofScheme_iff

/-- The stack of a scheme is regular exactly when the scheme is. -/
theorem isRegularStack_ofScheme_iff :
    IsRegularStack (StackInGroupoids.ofScheme U).toSchPseudofunctor ↔ IsRegular U :=
  hasSmoothLocalProperty_ofScheme_iff

/-- The stack of a scheme is locally Noetherian exactly when the scheme is. -/
theorem isLocallyNoetherianStack_ofScheme_iff :
    IsLocallyNoetherianStack (StackInGroupoids.ofScheme U).toSchPseudofunctor ↔
      IsLocallyNoetherian U :=
  hasSmoothLocalProperty_ofScheme_iff

/-- A regular stack is locally Noetherian. -/
theorem IsRegularStack.isLocallyNoetherianStack (hX : IsRegularStack X) :
    IsLocallyNoetherianStack X :=
  hX.mono fun _ h ↦ h.toIsLocallyNoetherian

/-- A regular stack is reduced. -/
theorem IsRegularStack.isReducedStack (hX : IsRegularStack X) : IsReducedStack X :=
  hX.mono fun U (_ : IsRegular U) ↦ (inferInstance : _root_.AlgebraicGeometry.IsReduced U)

/-- Let `p : Y ⟶ X` be a flat surjective morphism of stacks, and let `Y` have the smooth-local
property `P`. Then every smooth atlas `a : U ⟶ X` has a flat surjective morphism `W ⟶ U` from a
scheme `W` with `P`. It is locally of finite presentation if `p` is. -/
private theorem SmoothAtlas.exists_flat_surjective_prop {P : ObjectProperty Scheme.{u}}
    [IsSmoothLocal P] {a : (StackInGroupoids.ofScheme U).toSchPseudofunctor ⟶ X}
    (ha : SmoothAtlas a) (hY : HasSmoothLocalProperty P Y) {p : Y ⟶ X}
    (hp : RepresentableProperty (Spaces.FlatSpace ⊓ Spaces.SurjectiveOnPoints) p) :
    ∃ (W : Scheme.{u}) (h : W ⟶ U), P W ∧ Flat h ∧ Surjective h ∧
      (RepresentableProperty Spaces.LocallyOfFinitePresentationSpace p →
        LocallyOfFinitePresentation h) := by
  obtain ⟨V, b, hb, hV⟩ := hY
  -- `W` is an atlas of `U ×_X V`, for an atlas `b : V ⟶ Y`. It is smooth over `V`.
  obtain ⟨W, k, h, hk, hh, -⟩ := ha.smoothSpace.exists_ofSheafMap_comp_iso
    (fun _ _ _ hw ↦ hw.smoothSpace_inf_surjectiveOnPoints.1) (b ≫ p)
  have := Spaces.SmoothSpace.yoneda_map_iff.1 hk
  exact ⟨W, h, IsSmoothLocal.of_smooth k hV,
    Spaces.FlatSpace.yoneda_map_iff.1 (hh
      (fun _ _ _ hw ↦ hw.smoothSpace_inf_surjectiveOnPoints.1.flatSpace)
      ((hb.smoothSpace.of_le fun _ _ _ hw ↦ hw.flatSpace).comp (hp.of_le inf_le_left))),
    Spaces.SurjectiveOnPoints.yoneda_map_iff.1 (hh
      (fun _ _ _ hw ↦ hw.surjectiveOnPoints)
      (((smoothAtlas_iff_representableProperty.1 hb).of_le inf_le_right).comp
        (hp.of_le inf_le_right))),
    fun hp' ↦ Spaces.LocallyOfFinitePresentationSpace.yoneda_map_iff.1 (hh (fun _ _ _ hw ↦
      hw.smoothSpace_inf_surjectiveOnPoints.1.locallyOfFinitePresentationSpace)
      ((hb.smoothSpace.of_le fun _ _ _ hw ↦ hw.locallyOfFinitePresentationSpace).comp hp'))⟩

/-- **Descent of reducedness.** Let `Y` be a reduced stack, let `p : Y ⟶ X` be representable by
algebraic spaces, flat and surjective, and suppose that `X` has a smooth atlas. Then `X` is
reduced. -/
theorem IsReducedStack.of_flat_of_surjective (hY : IsReducedStack Y)
    (hX : ∃ (U : Scheme.{u}) (a : (StackInGroupoids.ofScheme U).toSchPseudofunctor ⟶ X),
      SmoothAtlas a)
    {p : Y ⟶ X} (hp : RepresentableProperty (Spaces.FlatSpace ⊓ Spaces.SurjectiveOnPoints) p) :
    IsReducedStack X := by
  obtain ⟨U, a, ha⟩ := hX
  obtain ⟨W, h, _, _, _, -⟩ := ha.exists_flat_surjective_prop hY hp
  exact ⟨U, a, ha, h.isReduced_of_flat_of_surjective⟩

/-- **Descent of regularity.** Let `Y` be a regular stack, let `p : Y ⟶ X` be representable by
algebraic spaces, flat, surjective and locally of finite presentation, and suppose that `X` has a
smooth atlas. Then `X` is regular. -/
theorem IsRegularStack.of_flat_of_surjective_of_locallyOfFinitePresentation (hY : IsRegularStack Y)
    (hX : ∃ (U : Scheme.{u}) (a : (StackInGroupoids.ofScheme U).toSchPseudofunctor ⟶ X),
      SmoothAtlas a)
    {p : Y ⟶ X} (hp : RepresentableProperty (Spaces.FlatSpace ⊓ Spaces.SurjectiveOnPoints) p)
    (hp' : RepresentableProperty Spaces.LocallyOfFinitePresentationSpace p) :
    IsRegularStack X := by
  obtain ⟨U, a, ha⟩ := hX
  obtain ⟨W, h, hW, _, _, hh⟩ := ha.exists_flat_surjective_prop hY hp
  -- `W ⟶ U` is flat, surjective and open.
  have := hh hp'
  exact ⟨U, a, ha, isRegular_of_forall_exists_flat fun y ↦
    ⟨W, h, inferInstance, h.isOpenMap, h.surjective y, hW⟩⟩

end Examples

end TauCeti.AlgebraicGeometry
