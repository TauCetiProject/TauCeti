/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.LocalIso
public import Mathlib.AlgebraicGeometry.Morphisms.Separated

/-!
# Local isomorphisms

A local isomorphism is flat and locally of finite presentation, since both properties are local on
the source and hold for open immersions (`AlgebraicGeometry.IsLocalIso.flat` and
`AlgebraicGeometry.IsLocalIso.locallyOfFinitePresentation`).

## Local isomorphisms out of irreducible separated schemes

A local isomorphism `f : X ⟶ Y` (Mathlib's `AlgebraicGeometry.IsLocalIso`: every point of `X` has
an open neighbourhood on which `f` is an open immersion) need not be injective, as the projection
of two disjoint copies of a scheme onto it shows. It is injective, hence an open immersion, when `X`
is irreducible and reduced and `f` is separated (`AlgebraicGeometry.IsOpenImmersion.of_isLocalIso`),
for instance when `X` is separated over a base `S` over which `f` is a morphism. This is how a
normal curve, which is locally an open subscheme of the projective model of its function field, is
seen to be globally one.

If `f x₁ = f x₂`, let `U₁ ∋ x₁` and `U₂ ∋ x₂` be opens on which `f` is an open immersion, and `W`
the intersection of their images. The inverses `W ⟶ U₁ ⟶ X` and `W ⟶ U₂ ⟶ X` of `f` agree on the
image of `U₁ ∩ U₂`, which is dense in `W` since `X` is irreducible. As `f` is separated and `W`
is reduced, they agree on `W`, so they send the common image of `x₁` and `x₂` to the same
point.
-/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

section FlatFinitePresentation

variable {X Y : Scheme.{u}}

/-- A local isomorphism is flat: flatness is local on the source and holds for open immersions. -/
instance (priority := 100) IsLocalIso.flat (f : X ⟶ Y) [IsLocalIso f] : Flat f := by
  -- Instance search does not find this instance of `HasRingHomProperty.instIsZariskiLocalAtSource`
  -- on its own.
  have : IsZariskiLocalAtSource @Flat.{u} :=
    HasRingHomProperty.instIsZariskiLocalAtSource (Q := @RingHom.Flat)
  have : MorphismProperty.ContainsIdentities @Flat.{u} :=
    (inferInstance : MorphismProperty.IsMultiplicative @Flat.{u}).toContainsIdentities
  exact IsLocalIso.le_of_isZariskiLocalAtSource @Flat _ _ f ‹_›

/-- A local isomorphism is locally of finite presentation: this property is local on the source and
holds for open immersions. -/
instance (priority := 100) IsLocalIso.locallyOfFinitePresentation (f : X ⟶ Y) [IsLocalIso f] :
    LocallyOfFinitePresentation f := by
  -- Instance search does not find this instance of `HasRingHomProperty.instIsZariskiLocalAtSource`
  -- on its own.
  have : IsZariskiLocalAtSource @LocallyOfFinitePresentation.{u} :=
    HasRingHomProperty.instIsZariskiLocalAtSource (Q := @RingHom.FinitePresentation)
  have : MorphismProperty.ContainsIdentities @LocallyOfFinitePresentation.{u} :=
    ⟨fun X ↦ inferInstanceAs (LocallyOfFinitePresentation (𝟙 X))⟩
  exact IsLocalIso.le_of_isZariskiLocalAtSource @LocallyOfFinitePresentation _ _ f ‹_›

end FlatFinitePresentation

variable {X Y : Scheme.{u}} [IrreducibleSpace X] [IsReduced X]

/-- If `f` restricts to open immersions on two opens `U₁` and `U₂` of `X` which meet, the inverses
of `f` on the intersection `W` of their images, followed by the inclusions of `U₁` and `U₂`, agree:
they agree on the image of `U₁ ∩ U₂`, which is dense in `W`. -/
private theorem lift_comp_ι_eq (f : X ⟶ Y) [IsSeparated f] (U₁ U₂ : X.Opens)
    [IsOpenImmersion (U₁.ι ≫ f)] [IsOpenImmersion (U₂.ι ≫ f)]
    (hV : ((U₁ ⊓ U₂ : X.Opens) : Set X).Nonempty) :
    IsOpenImmersion.lift (U₁.ι ≫ f) ((U₁.ι ≫ f).opensRange ⊓ (U₂.ι ≫ f).opensRange).ι
        (by simp) ≫ U₁.ι =
      IsOpenImmersion.lift (U₂.ι ≫ f) ((U₁.ι ≫ f).opensRange ⊓ (U₂.ι ≫ f).opensRange).ι
        (by simp) ≫ U₂.ι := by
  set W := (U₁.ι ≫ f).opensRange ⊓ (U₂.ι ≫ f).opensRange
  set a := IsOpenImmersion.lift (U₁.ι ≫ f) W.ι (by simp [W])
  set b := IsOpenImmersion.lift (U₂.ι ≫ f) W.ι (by simp [W])
  have ha : a ≫ U₁.ι ≫ f = W.ι := IsOpenImmersion.lift_fac _ _ _
  have hb : b ≫ U₂.ι ≫ f = W.ι := IsOpenImmersion.lift_fac _ _ _
  -- The intersection `V = U₁ ∩ U₂` maps into `W` by `g`.
  let V : X.Opens := U₁ ⊓ U₂
  have : Nonempty V := hV.to_subtype
  let g := IsOpenImmersion.lift W.ι (V.ι ≫ f) (by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨v, rfl⟩
    exact ⟨⟨⟨v.val, v.property.1⟩, rfl⟩, ⟨⟨v.val, v.property.2⟩, rfl⟩⟩)
  have hg : g ≫ W.ι = X.homOfLE inf_le_left ≫ U₁.ι ≫ f := by
    rw [IsOpenImmersion.lift_fac, X.homOfLE_ι_assoc]
  have hga : g ≫ a = X.homOfLE inf_le_left := by
    rw [← cancel_mono (U₁.ι ≫ f), Category.assoc g a, ha, hg]
  have hgb : g ≫ b = X.homOfLE inf_le_right := by
    rw [← cancel_mono (U₂.ι ≫ f), Category.assoc g b, hb, IsOpenImmersion.lift_fac,
      X.homOfLE_ι_assoc]
  -- `a` identifies `W` with an open of `U₁`, in which `V` is dense; so `g` is dominant and `W`
  -- is reduced.
  have : IsOpenImmersion (a ≫ U₁.ι ≫ f) := by
    rw [ha]
    infer_instance
  have : IsOpenImmersion a := .of_comp a (U₁.ι ≫ f)
  have : IsDominant g := by
    have : IsDominant (g ≫ a) := by
      rw [hga]
      exact Opens.isDominant_homOfLE (V.isOpen.dense hV) _
    exact IsDominant.of_comp_of_isOpenImmersion g a
  have : IsReduced W := isReduced_of_isOpenImmersion a
  refine ext_of_isDominant_of_isSeparated f ?_ g ?_
  · rw [Category.assoc, Category.assoc, ha, hb]
  · rw [reassoc_of% hga, reassoc_of% hgb, X.homOfLE_ι, X.homOfLE_ι]

/-- **A separated local isomorphism out of an irreducible reduced scheme is an open
immersion.** -/
theorem IsOpenImmersion.of_isLocalIso (f : X ⟶ Y) [IsSeparated f] [IsLocalIso f] :
    IsOpenImmersion f := by
  refine IsOpenImmersion.of_forall_source_exists f (fun x₁ x₂ h ↦ ?_) fun x ↦ ?_
  · obtain ⟨U₁, hx₁, _⟩ := IsLocalIso.exists_isOpenImmersion (f := f) x₁
    obtain ⟨U₂, hx₂, _⟩ := IsLocalIso.exists_isOpenImmersion (f := f) x₂
    let W := (U₁.ι ≫ f).opensRange ⊓ (U₂.ι ≫ f).opensRange
    have hab := lift_comp_ι_eq f U₁ U₂
      (nonempty_preirreducible_inter U₁.isOpen U₂.isOpen ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩)
    -- Both inverses send the point `f x₁ = f x₂` of `W` back to `x₁` and `x₂` respectively.
    obtain ⟨c, hc⟩ : f x₁ ∈ Set.range W.ι := by
      rw [Scheme.Opens.range_ι]
      exact ⟨⟨⟨x₁, hx₁⟩, rfl⟩, ⟨⟨x₂, hx₂⟩, h.symm⟩⟩
    have hpt (U : X.Opens) [IsOpenImmersion (U.ι ≫ f)] (r : W.toScheme ⟶ U.toScheme)
        (hr : r ≫ U.ι ≫ f = W.ι) (x : X) (hx : x ∈ U) (hfx : f x = f x₁) : U.ι (r c) = x := by
      obtain ⟨u, rfl⟩ : x ∈ Set.range U.ι := by rwa [Scheme.Opens.range_ι]
      refine congrArg U.ι ((U.ι ≫ f).isOpenEmbedding.injective ?_)
      rw [← Scheme.Hom.comp_apply, hr, hc, Scheme.Hom.comp_apply, hfx]
    calc x₁ = U₁.ι (IsOpenImmersion.lift (U₁.ι ≫ f) W.ι (by simp [W]) c) :=
          (hpt U₁ _ (IsOpenImmersion.lift_fac _ _ _) x₁ hx₁ rfl).symm
      _ = U₂.ι (IsOpenImmersion.lift (U₂.ι ≫ f) W.ι (by simp [W]) c) := by
          rw [← Scheme.Hom.comp_apply, hab, Scheme.Hom.comp_apply]
      _ = x₂ := hpt U₂ _ (IsOpenImmersion.lift_fac _ _ _) x₂ hx₂ h.symm
  · obtain ⟨U, hx, _⟩ := IsLocalIso.exists_isOpenImmersion (f := f) x
    exact ⟨U, U.ι, inferInstance, by simpa using hx, ‹_›⟩

end AlgebraicGeometry
