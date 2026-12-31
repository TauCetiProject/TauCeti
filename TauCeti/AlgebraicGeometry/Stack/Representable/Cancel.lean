/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Stack.Representable.Diagonal
public import TauCeti.AlgebraicGeometry.Stack.Representable.Property.Comp
public import TauCeti.AlgebraicGeometry.Stack.TwoFiberProduct
import TauCeti.CategoryTheory.Bicategory.Adjunction.Basic

/-!
# Cancellation for morphisms representable by algebraic spaces

A morphism between pseudofunctors representable by algebraic spaces is representable by algebraic
spaces. If `g : Y ⟶ Z` and the composite `f ≫ g : X ⟶ Z` are representable by algebraic spaces, so
is `f : X ⟶ Y`: for a scheme `T` over `Y`, the 2-fibre product `T ×_Y X` is the base change along
`T ⟶ T ×_Z Y` of the morphism `T ×_Z X ⟶ T ×_Z Y` of algebraic spaces.
This gives a criterion for morphisms to a 2-fibre product, and shows that representability of the
diagonal by algebraic spaces passes to 2-fibre products and to stacks in groupoids representable by
algebraic spaces over a given one.

Let `P` be a property of morphisms of algebraic spaces such that `f` has `P` whenever `f ≫ g` does,
for instance being unramified. Then the representable property `P` cancels in the same way: if `g`
is representable by algebraic spaces and `f ≫ g` has `P`, so does `f`.

There is a cancellation on the other side. Let `P` and `Q` be properties of morphisms of algebraic
spaces such that `g` has `P` whenever `f` has `Q` and `f ≫ g` has `P`; for instance `P` is being
flat and `Q` is being flat and surjective. Then the same holds for the representable properties, if
`g` is representable by algebraic spaces.

## Main results

* `TauCeti.AlgebraicGeometry.IsRepresentableBySpace.isRepresentableBySpaces`: morphisms between
  pseudofunctors representable by algebraic spaces.
* `TauCeti.AlgebraicGeometry.IsRepresentableBySpaces.of_postcomp`: cancellation.
* `TauCeti.AlgebraicGeometry.RepresentableProperty.of_postcomp`: cancellation for representable
  properties.
* `TauCeti.AlgebraicGeometry.RepresentableProperty.of_precomp`: cancellation of the first morphism
  of a composite, for representable properties.
* `TauCeti.AlgebraicGeometry.IsRepresentableBySpaces.of_comp_fst_of_comp_snd`: a morphism to a
  2-fibre product `X ×_Z Y` is representable by algebraic spaces if its composites to `X`, `Y` and
  `Z` are.
* `TauCeti.AlgebraicGeometry.StackInGroupoids.isRepresentableBySpaces_diagonal_twoFiberProduct`,
  `StackInGroupoids.isRepresentableBySpaces_diagonal_of_isRepresentableBySpaces`: stacks in
  groupoids whose diagonal is representable by algebraic spaces.

## References

* [Stacks Project, Definition 94.9.1](https://stacks.math.columbia.edu/tag/02ZW)
-/

public section

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry TauCeti.Stack

universe u

variable {X Y Z : SchPseudofunctor.{u}}

/-- A morphism between pseudofunctors representable by algebraic spaces is representable by
algebraic spaces. -/
theorem IsRepresentableBySpace.isRepresentableBySpaces (hX : IsRepresentableBySpace X)
    (hY : IsRepresentableBySpace Y) (f : X ⟶ Y) : IsRepresentableBySpaces f := by
  obtain ⟨F, φ, hF, hφ⟩ := (isRepresentableBySpace_iff _).1 hX
  obtain ⟨G, γ, hG, hγ⟩ := (isRepresentableBySpace_iff _).1 hY
  let E := γ.equivalenceOfIsEquivalence
  -- In the presentations `F` of `X` and `G` of `Y`, the morphism `f` is a morphism of sheaves `η`.
  obtain ⟨η, hη⟩ := StackInGroupoids.exists_ofSheafMap_eq (φ ≫ f ≫ E.inv)
  have h : IsRepresentableBySpaces (StackInGroupoids.ofSheafMap η ≫ γ) :=
    (IsRepresentableBySpaces.ofSheafMap hF hG η).comp (.of_isEquivalence γ)
  refine (isRepresentableBySpaces_iff_of_sourceEquiv φ ?_).1 h
  -- `rfl` identifies `E.hom` with `γ`.
  exact eqToIso (by rw [← hη]; rfl) ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso φ (α_ _ _ _ ≪≫ whiskerLeftIso f E.counit ≪≫ ρ_ f)

/-- **Cancellation.** If `g : Y ⟶ Z` and `f ≫ g : X ⟶ Z` are representable by algebraic spaces, so
is `f : X ⟶ Y`. -/
theorem IsRepresentableBySpaces.of_postcomp {f : X ⟶ Y} {g : Y ⟶ Z}
    (hg : IsRepresentableBySpaces g) (hfg : IsRepresentableBySpaces (f ≫ g)) :
    IsRepresentableBySpaces f := (isRepresentableBySpaces_iff f).2 fun T y ↦ by
  -- `Y_T = Y ×_Z T` and `X ×_Y Y_T = X ×_Z T` are representable by algebraic spaces.
  let p := twoFiberProduct.fst.{u + 1, u} g (y ≫ g)
  have hYT : IsRepresentableBySpace (twoFiberProduct.{u + 1, u} g (y ≫ g)) :=
    (isRepresentableBySpace_iff_of_isEquivalence
      (twoFiberProduct.swap.{u + 1, u} g (y ≫ g))).2 ((isRepresentableBySpaces_iff g).1 hg (y ≫ g))
  have hXT : IsRepresentableBySpace (twoFiberProduct.{u + 1, u} p f) := by
    rw [isRepresentableBySpace_iff_of_isEquivalence (twoFiberProduct.swap.{u + 1, u} p f),
      isRepresentableBySpace_iff_of_isEquivalence
        (twoFiberProduct.pullbackRightPullbackFst.{u + 1, u} g (y ≫ g) f),
      isRepresentableBySpace_iff_of_isEquivalence
        (twoFiberProduct.swap.{u + 1, u} (f ≫ g) (y ≫ g))]
    exact (isRepresentableBySpaces_iff _).1 hfg (y ≫ g)
  -- `y` factors as `T ⟶ Y_T ⟶ Y`, so `T ×_Y X` is the base change of `X ×_Y Y_T ⟶ Y_T`.
  let s : (StackInGroupoids.ofScheme T).toSchPseudofunctor ⟶
      twoFiberProduct.{u + 1, u} g (y ≫ g) :=
    twoFiberProduct.lift.{u + 1, u} g (y ≫ g) y (𝟙 _) (λ_ (y ≫ g)).symm
  exact (isRepresentableBySpace_twoFiberProduct_iff_of_iso
    (twoFiberProduct.liftCompFst.{u + 1, u} g (y ≫ g) _ _ _) f).1
      ((isRepresentableBySpace_iff_of_isEquivalence
        (twoFiberProduct.pullbackRightPullbackFst.{u + 1, u} p f s)).1
          ((isRepresentableBySpaces_iff _).1
            (hXT.isRepresentableBySpaces hYT (twoFiberProduct.fst.{u + 1, u} p f)) s))

section RepresentableProperty

variable {P : MorphismProperty SchemePresheaf.{u}} [P.RespectsIso] [Spaces.IsTestedOnSchemes P]
  [(P.inverseImage Spaces.AlgSpace.toPresheaf.{u}).HasOfPostcompProperty ⊤]

/-- Cancellation of a representable property for a morphism `f : X ⟶ G` to an algebraic space and a
morphism `g : G ⟶ H` of algebraic spaces. -/
private theorem RepresentableProperty.of_comp_ofSheafMap
    {G H : Sheaf Scheme.fppfTopology.{u} (Type u)} (hG : Spaces.IsAlgebraicSpace G.obj)
    (hH : Spaces.IsAlgebraicSpace H.obj) {f : X ⟶ (StackInGroupoids.ofSheaf G).toSchPseudofunctor}
    (g : G ⟶ H)
    (h : RepresentableProperty P (f ≫ StackInGroupoids.ofSheafMap g)) :
    RepresentableProperty P f := by
  have hH' : IsRepresentableBySpace (StackInGroupoids.ofSheaf H).toSchPseudofunctor := by
    rwa [StackInGroupoids.ofSheaf_toSchPseudofunctor, isRepresentableBySpace_ofPresheaf_iff]
  -- In a presentation `F` of `X`, the morphism `f` is a morphism `α` of sheaves.
  obtain ⟨F, φ, hF, hφ⟩ := (isRepresentableBySpace_iff _).1
    (h.isRepresentableBySpaces.isRepresentableBySpace hH')
  obtain ⟨α, hα⟩ := StackInGroupoids.exists_ofSheafMap_eq (φ ≫ f)
  -- `rfl` identifies `vcomp` with the composition `≫` of strong transformations.
  have h' : RepresentableProperty P (StackInGroupoids.ofSheafMap (α ≫ g)) :=
    (representableProperty_iff_of_sourceEquiv φ (StackInGroupoids.ofSheafMapComp α g ≪≫
      eqToIso (by rw [← hα]; rfl) ≪≫ α_ φ f (StackInGroupoids.ofSheafMap g))).2 h
  rw [StackInGroupoids.representableProperty_ofSheafMap_iff_of_isAlgebraicSpace hF hH] at h'
  refine (representableProperty_iff_of_sourceEquiv φ (eqToIso hα.symm)).1
    ((StackInGroupoids.representableProperty_ofSheafMap_iff_of_isAlgebraicSpace hF hG α).2 ?_)
  -- `P.inverseImage AlgSpace.toPresheaf` holds for a morphism of `AlgSpace` when `P` holds for the
  -- underlying morphism of presheaves, by definition. So `h'` is the hypothesis for the composite.
  let F' : Spaces.AlgSpace.{u} := ⟨F.obj, hF⟩
  let G' : Spaces.AlgSpace.{u} := ⟨G.obj, hG⟩
  let H' : Spaces.AlgSpace.{u} := ⟨H.obj, hH⟩
  exact MorphismProperty.of_postcomp (P.inverseImage Spaces.AlgSpace.toPresheaf) (W' := ⊤)
    (ObjectProperty.homMk α.hom : F' ⟶ G') (ObjectProperty.homMk g.hom : G' ⟶ H') trivial h'

/-- **Cancellation for representable properties.** Let `P` respect isomorphisms, be tested on
schemes over the target and have the property that, for morphisms of algebraic spaces, `f` has `P`
whenever `f ≫ g` does; for instance `P` is being unramified. If `g : Y ⟶ Z` is representable by
algebraic spaces and `f ≫ g : X ⟶ Z` has the representable property `P`, so does `f : X ⟶ Y`. -/
theorem RepresentableProperty.of_postcomp {f : X ⟶ Y} {g : Y ⟶ Z} (hg : IsRepresentableBySpaces g)
    (hfg : RepresentableProperty P (f ≫ g)) : RepresentableProperty P f := by
  refine representableProperty_iff_forall_fst.2 fun T y ↦ ?_
  -- `Y_T = Y ×_Z T` has a presentation `γ` by an algebraic space `G`, over `T` through `ζ`.
  let p := twoFiberProduct.fst.{u + 1, u} g (y ≫ g)
  let q := twoFiberProduct.snd.{u + 1, u} g (y ≫ g)
  obtain ⟨G, γ, hG, hγ⟩ := (isRepresentableBySpace_iff _).1
    ((hg.baseChange_snd (y ≫ g)).isRepresentableBySpace (isRepresentableBySpace_ofScheme T))
  obtain ⟨ζ, hζ⟩ := StackInGroupoids.exists_ofSheafMap_eq
    (G := Scheme.fppfTopology.yoneda.obj T) (γ ≫ q)
  let E := γ.equivalenceOfIsEquivalence
  have hE := E.isEquivalence_inv_app
  let c := twoFiberProduct.snd.{u + 1, u} f p
  -- By the pasting law, `X ×_Y Y_T ⟶ Y_T ⟶ T` is the base change of `f ≫ g`.
  have hcq : RepresentableProperty P (c ≫ q) :=
    (representableProperty_iff_of_sourceEquiv
      (twoFiberProduct.pullbackRightPullbackFst.{u + 1, u} g (y ≫ g) f)
      (twoFiberProduct.pullbackRightPullbackFstCompSnd.{u + 1, u} g (y ≫ g) f).symm).2
        (hfg.baseChange_snd (y ≫ g))
  -- So `X ×_Y Y_T ⟶ Y_T` has `P`, by cancellation over the algebraic space `G`.
  have hc : RepresentableProperty P c := by
    refine (representableProperty_comp_iff_of_isEquivalence E.inv).1
      (.of_comp_ofSheafMap hG (.yoneda_obj T) ζ
        ((representableProperty_iff_of_iso ?_).2 hcq))
    -- By definition, `E.hom` is `γ`.
    exact whiskerLeftIso _ (eqToIso hζ.symm) ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso c (E.invCompCompIso q)
  -- `y` factors as `T ⟶ Y_T ⟶ Y`, so `T ×_Y X ⟶ T` is a base change of `X ×_Y Y_T ⟶ Y_T`.
  have hp : RepresentableProperty P (twoFiberProduct.fst.{u + 1, u} p f) :=
    (representableProperty_iff_of_sourceEquiv (twoFiberProduct.swap.{u + 1, u} p f)
      (twoFiberProduct.swapCompSnd.{u + 1, u} p f).symm).2 hc
  exact hp.fst_of_iso_comp
    (twoFiberProduct.liftCompFst.{u + 1, u} g (y ≫ g) y (𝟙 _) (λ_ (y ≫ g)).symm).symm

end RepresentableProperty

section Precomp

variable {P Q : MorphismProperty SchemePresheaf.{u}} [P.RespectsIso] [Q.RespectsIso]
  [Spaces.IsTestedOnSchemes P] [Spaces.IsTestedOnSchemes Q]
  [(P.inverseImage Spaces.AlgSpace.toPresheaf.{u}).HasOfPrecompProperty
    (Q.inverseImage Spaces.AlgSpace.toPresheaf.{u})]

/-- Cancellation of the first morphism of a composite, when the target is a scheme: then all three
pseudofunctors are representable by algebraic spaces. -/
private theorem RepresentableProperty.of_precomp_of_ofScheme {T : Scheme.{u}} {a : X ⟶ Y}
    {b : Y ⟶ (StackInGroupoids.ofScheme T).toSchPseudofunctor} (ha : RepresentableProperty Q a)
    (hb : IsRepresentableBySpaces b) (hab : RepresentableProperty P (a ≫ b)) :
    RepresentableProperty P b := by
  have hY := hb.isRepresentableBySpace (isRepresentableBySpace_ofScheme T)
  have hX := ha.isRepresentableBySpaces.isRepresentableBySpace hY
  obtain ⟨G, γ, hG, hγ⟩ := (isRepresentableBySpace_iff _).1 hY
  obtain ⟨F, φ, hF, hφ⟩ := (isRepresentableBySpace_iff _).1 hX
  let E := γ.equivalenceOfIsEquivalence
  have hE := E.isEquivalence_inv_app
  -- Presentations `F` of `X` and `G` of `Y`, in which `a` and `b` are morphisms of sheaves.
  obtain ⟨η, hη⟩ := StackInGroupoids.exists_ofSheafMap_eq (φ ≫ a ≫ E.inv)
  obtain ⟨ζ, hζ⟩ := StackInGroupoids.exists_ofSheafMap_eq
    (G := Scheme.fppfTopology.yoneda.obj T) (γ ≫ b)
  have hQη : Q η.hom :=
    (StackInGroupoids.representableProperty_ofSheafMap_iff_of_isAlgebraicSpace hF hG η).1
      (hη ▸ (representableProperty_iff_of_sourceEquiv φ (Iso.refl _)).2
        (ha.comp_of_isEquivalence E.inv))
  have hPηζ : P (η ≫ ζ).hom := by
    refine (StackInGroupoids.representableProperty_ofSheafMap_iff_of_isAlgebraicSpace hF
      (.yoneda_obj T) (η ≫ ζ)).1 ((representableProperty_iff_of_sourceEquiv φ ?_).2 hab)
    -- `rfl` identifies `vcomp` with the composition `≫` of strong transformations, and `E.hom`
    -- with `γ`.
    exact StackInGroupoids.ofSheafMapComp η ζ ≪≫ eqToIso (by rw [← hη, ← hζ]; rfl) ≪≫
      α_ _ _ _ ≪≫ whiskerLeftIso φ (α_ _ _ _ ≪≫
        whiskerLeftIso a ((α_ _ _ _).symm ≪≫ whiskerRightIso E.counit b ≪≫ λ_ b))
  refine (representableProperty_iff_of_sourceEquiv γ (eqToIso hζ.symm)).1
    ((StackInGroupoids.representableProperty_ofSheafMap_iff_of_isAlgebraicSpace hG (.yoneda_obj T)
      ζ).2 ?_)
  -- `P.inverseImage AlgSpace.toPresheaf` holds for a morphism of `AlgSpace` when `P` holds for the
  -- underlying morphism of presheaves, by definition; similarly for `Q`.
  let F' : Spaces.AlgSpace.{u} := ⟨F.obj, hF⟩
  let G' : Spaces.AlgSpace.{u} := ⟨G.obj, hG⟩
  let T' : Spaces.AlgSpace.{u} := ⟨_, .yoneda_obj T⟩
  exact MorphismProperty.of_precomp (P.inverseImage Spaces.AlgSpace.toPresheaf)
    (W' := Q.inverseImage Spaces.AlgSpace.toPresheaf) (ObjectProperty.homMk η.hom : F' ⟶ G')
    (ObjectProperty.homMk ζ.hom : G' ⟶ T') hQη hPηζ

/-- **Cancellation of the first morphism of a composite.** Let `P` and `Q` respect isomorphisms, be
tested on schemes over the target and have the property that, for morphisms of algebraic spaces, `g`
has `P` whenever `f` has `Q` and `f ≫ g` has `P`; for instance `P` is being flat and `Q` is being
flat and surjective. If `g : Y ⟶ Z` is representable by algebraic spaces, `f : X ⟶ Y` has the
representable property `Q` and `f ≫ g` has `P`, then `g` has `P`. -/
theorem RepresentableProperty.of_precomp {f : X ⟶ Y} {g : Y ⟶ Z} (hf : RepresentableProperty Q f)
    (hg : IsRepresentableBySpaces g) (hfg : RepresentableProperty P (f ≫ g)) :
    RepresentableProperty P g := by
  refine representableProperty_iff_forall_fst.2 fun T z ↦ ?_
  -- The base change of `f ≫ g` along `z` is `X ×_Y (Y ×_Z T) ⟶ Y ×_Z T ⟶ T`.
  have h : RepresentableProperty P (twoFiberProduct.snd.{u + 1, u} g z) :=
    (hf.baseChange_snd (twoFiberProduct.fst.{u + 1, u} g z)).of_precomp_of_ofScheme
      (hg.baseChange_snd z) ((representableProperty_iff_of_sourceEquiv
        (twoFiberProduct.pullbackRightPullbackFst.{u + 1, u} g z f)
        (twoFiberProduct.pullbackRightPullbackFstCompSnd.{u + 1, u} g z f).symm).2
          (hfg.baseChange_snd z))
  exact (representableProperty_iff_of_sourceEquiv (twoFiberProduct.swap.{u + 1, u} z g)
    (twoFiberProduct.swapCompSnd.{u + 1, u} z g).symm).2 h

end Precomp

section TwoFiberProduct

variable (f : X ⟶ Z) (g : Y ⟶ Z)

/-- Let `x : S ⟶ X` be a morphism whose composite with `f : X ⟶ Z` is representable by algebraic
spaces. Then `S ×_X (X ×_Z Y) ⟶ Y` is representable by algebraic spaces. -/
theorem IsRepresentableBySpaces.snd_comp_snd {S : SchPseudofunctor.{u}} (x : S ⟶ X)
    (hx : IsRepresentableBySpaces (x ≫ f)) :
    IsRepresentableBySpaces (twoFiberProduct.snd.{u + 1, u} x (twoFiberProduct.fst.{u + 1, u} f g) ≫
      twoFiberProduct.snd.{u + 1, u} f g) :=
  -- By the pasting law, this is the base change of `x ≫ f` along `g`.
  (isRepresentableBySpaces_iff_of_sourceEquiv
    (twoFiberProduct.pullbackRightPullbackFst.{u + 1, u} f g x)
    (twoFiberProduct.pullbackRightPullbackFstCompSnd.{u + 1, u} f g x).symm).2 (hx.baseChange_snd g)

/-- **Morphisms to a 2-fibre product.** A morphism `p : S ⟶ X ×_Z Y` is representable by algebraic
spaces if its composites with the projections to `X` and `Y` and with the morphism to `Z` are. -/
theorem IsRepresentableBySpaces.of_comp_fst_of_comp_snd {S : SchPseudofunctor.{u}}
    {p : S ⟶ twoFiberProduct.{u + 1, u} f g}
    (hX : IsRepresentableBySpaces (p ≫ twoFiberProduct.fst.{u + 1, u} f g))
    (hY : IsRepresentableBySpaces (p ≫ twoFiberProduct.snd.{u + 1, u} f g))
    (hZ : IsRepresentableBySpaces ((p ≫ twoFiberProduct.fst.{u + 1, u} f g) ≫ f)) :
    IsRepresentableBySpaces p := by
  -- `p` is a section `s` of `S ×_X (X ×_Z Y) ⟶ S`, followed by the base change `c` of `S ⟶ X`.
  -- The composite of `s` with `S ×_X (X ×_Z Y) ⟶ Y` is `S ⟶ Y`, so cancellation applies to `s`.
  let x := p ≫ twoFiberProduct.fst.{u + 1, u} f g
  let c := twoFiberProduct.snd.{u + 1, u} x (twoFiberProduct.fst.{u + 1, u} f g)
  let s := twoFiberProduct.lift.{u + 1, u} x (twoFiberProduct.fst.{u + 1, u} f g) (𝟙 S) p (λ_ x)
  let e : s ≫ c ≅ p := twoFiberProduct.liftCompSnd.{u + 1, u} _ _ _ _ _
  have hs : IsRepresentableBySpaces s :=
    (IsRepresentableBySpaces.snd_comp_snd f g x hZ).of_postcomp <|
      (isRepresentableBySpaces_iff_of_iso
        ((α_ _ _ _).symm ≪≫ whiskerRightIso e (twoFiberProduct.snd.{u + 1, u} f g))).2 hY
  exact (isRepresentableBySpaces_iff_of_iso e).1 (hs.comp (hX.baseChange_snd _))

end TwoFiberProduct

section Diagonal

variable {X Y Z : StackInGroupoids.{u}}

/-- If the diagonals of `X`, `Y` and `Z` are representable by algebraic spaces, so is that of the
2-fibre product `X ×_Z Y`. -/
theorem StackInGroupoids.isRepresentableBySpaces_diagonal_twoFiberProduct
    (hX : IsRepresentableBySpaces (diagonal X)) (hY : IsRepresentableBySpaces (diagonal Y))
    (hZ : IsRepresentableBySpaces (diagonal Z)) (f : X.toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
    (g : Y.toSchPseudofunctor ⟶ Z.toSchPseudofunctor) :
    IsRepresentableBySpaces (diagonal (twoFiberProduct f g)) :=
  (isRepresentableBySpaces_diagonal_iff _).2 fun _ _ ↦
    .of_comp_fst_of_comp_snd f g (hX.of_diagonal _) (hY.of_diagonal _) (hZ.of_diagonal _)

/-- If `f : X ⟶ Y` is representable by algebraic spaces and the diagonal of `Y` is, so is the
diagonal of `X`. In particular this holds for a fibrewise equivalence `f`. -/
theorem StackInGroupoids.isRepresentableBySpaces_diagonal_of_isRepresentableBySpaces
    {f : X.toSchPseudofunctor ⟶ Y.toSchPseudofunctor} (hf : IsRepresentableBySpaces f)
    (hY : IsRepresentableBySpaces (diagonal Y)) : IsRepresentableBySpaces (diagonal X) :=
  (isRepresentableBySpaces_diagonal_iff _).2 fun _ x ↦ hf.of_postcomp (hY.of_diagonal (x ≫ f))

end Diagonal

end TauCeti.AlgebraicGeometry
