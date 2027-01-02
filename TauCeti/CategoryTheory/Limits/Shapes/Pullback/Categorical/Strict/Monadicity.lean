/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Categorical.Strict
public import TauCeti.CategoryTheory.Monad.StrictMonadicity

/-!
# Base change of strict monadicity

Strict creation of coequalizers of split pairs is stable under strict pullback: if `F : A ⥤ B`
strictly creates coequalizers of `F`-split pairs, then for every functor `G : C ⥤ B` the projection
`π₂ F G` of the strict pullback `StrictCategoricalPullback F G` to `C` strictly creates
coequalizers of `π₂ F G`-split pairs
(`TauCeti.StrictCategoricalPullback.strictlyCreatesSplitCoequalizers_π₂`). By the strict
monadicity theorem, the projection is then strictly monadic as soon as it has a left adjoint
(`TauCeti.StrictCategoricalPullback.isStrictlyMonadic_π₂`). Dually, strict creation of equalizers
of cosplit pairs and strict comonadicity are inherited by the projection
(`TauCeti.StrictCategoricalPullback.strictlyCreatesSplitEqualizers_π₂`,
`TauCeti.StrictCategoricalPullback.isStrictlyComonadic_π₂`).

The lift of a split coequalizer `q` of `f.snd` and `g.snd` in `C` is obtained by transporting the
split coequalizer `G.map q` along the identifications `F.obj X.fst = G.obj X.snd`, lifting it
along `F`, and pairing the lift with `q`. It is a coequalizer because both components are and
`F` sends the lifted map to an epimorphism.

This is how Bourke and Garner show that the double category of algebras of an algebraic weak
factorization system pulled back along a functor is again monadic over the arrow category as soon
as its vertical functor has a left adjoint.

## References

* J. Bourke and R. Garner, *Algebraic weak factorisation systems I: accessible AWFS*,
  J. Pure Appl. Algebra 220 (2016), §4.5.
-/

public section

namespace TauCeti.StrictCategoricalPullback

open CategoryTheory Limits

variable {A B C : Type*} [Category* A] [Category* B] [Category* C] {F : A ⥤ B} (G : C ⥤ B)

/-- A split coequalizer of the second components of a parallel pair in the strict pullback
transports along the identifications of the endpoints to a split coequalizer of the images under
`F` of the first components. -/
private def isSplitCoequalizerMapFst {X Y : StrictCategoricalPullback F G} {f g : X ⟶ Y}
    {Z : C} {q : Y.snd ⟶ Z} (s : IsSplitCoequalizer f.snd g.snd q) :
    IsSplitCoequalizer (F.map f.fst) (F.map g.fst) (eqToHom Y.eq ≫ G.map q) where
  rightSection := G.map s.rightSection ≫ eqToHom Y.eq.symm
  leftSection := eqToHom Y.eq ≫ G.map s.leftSection ≫ eqToHom X.eq.symm
  condition := by simp [← Functor.map_comp, s.condition]
  rightSection_π := by simp [← Functor.map_comp]
  leftSection_bottom := by
    simp only [map_fst_eq g, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
      Category.id_comp]
    rw [← G.map_comp_assoc, s.leftSection_bottom]
    simp
  leftSection_top := by
    simp only [map_fst_eq f, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
      Category.id_comp]
    rw [← G.map_comp_assoc, s.leftSection_top]
    simp

/-- A split equalizer of the second components of a parallel pair in the strict pullback
transports along the identifications of the endpoints to a split equalizer of the images under
`F` of the first components. -/
private def isSplitEqualizerMapFst {X Y : StrictCategoricalPullback F G} {f g : X ⟶ Y}
    {Z : C} {ι : Z ⟶ X.snd} (s : IsSplitEqualizer f.snd g.snd ι) :
    IsSplitEqualizer (F.map f.fst) (F.map g.fst) (G.map ι ≫ eqToHom X.eq.symm) where
  leftRetraction := eqToHom X.eq ≫ G.map s.leftRetraction
  rightRetraction := eqToHom Y.eq ≫ G.map s.rightRetraction ≫ eqToHom X.eq.symm
  condition := by
    simp only [map_fst_eq f, map_fst_eq g, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
      Category.id_comp]
    rw [← G.map_comp_assoc, s.condition, G.map_comp_assoc]
  ι_leftRetraction := by simp [← Functor.map_comp]
  bottom_rightRetraction := by
    simp only [map_fst_eq g, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
      Category.id_comp]
    rw [← G.map_comp_assoc, s.bottom_rightRetraction]
    simp
  top_rightRetraction := by
    simp only [map_fst_eq f, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
      Category.id_comp]
    rw [← G.map_comp_assoc, s.top_rightRetraction]
    simp

/-- **Base change of strict creation of split coequalizers.** If `F` strictly creates coequalizers
of `F`-split pairs, then the projection of the strict pullback of `F` and `G` to the source of `G`
strictly creates coequalizers of split pairs. -/
theorem strictlyCreatesSplitCoequalizers_π₂ (hF : F.StrictlyCreatesSplitCoequalizers) :
    (π₂ F G).StrictlyCreatesSplitCoequalizers := by
  rw [Functor.strictlyCreatesSplitCoequalizers_iff] at hF ⊢
  -- The ascriptions unfold `π₂` on objects and morphisms.
  intro X Y f g Z (q : Y.snd ⟶ Z) (s : IsSplitCoequalizer f.snd g.snd q)
  -- Lift the transported split coequalizer along `F`.
  obtain ⟨W, p, w, e, hp, ⟨hc⟩, hu⟩ :=
    hF f.fst g.fst (eqToHom Y.eq ≫ G.map q) (isSplitCoequalizerMapFst G s)
  -- `F.map p` is an epimorphism, since `G.map q` is a split epimorphism.
  have : Epi (F.map p) := by
    have : IsSplitEpi (G.map q) := ⟨⟨G.map s.rightSection, by simp [← Functor.map_comp]⟩⟩
    rw [(comp_eqToHom_iff _ _ _).mp hp]
    exact epi_comp _ _
  refine ⟨⟨W, Z, e⟩, ⟨p, q, hp⟩, hom_ext w s.condition, rfl, Category.comp_id _, ⟨?_⟩, ?_⟩
  · -- Both components are coequalizers, and the descended maps are compatible since `F.map p`
    -- is an epimorphism.
    have hs := s.isCoequalizer
    refine Cofork.IsColimit.mk' _ fun t ↦ ?_
    have ht₁ : f.fst ≫ t.π.fst = g.fst ≫ t.π.fst := congrArg Hom.fst t.condition
    have ht₂ : f.snd ≫ t.π.snd = g.snd ≫ t.π.snd := congrArg Hom.snd t.condition
    let d₁ : W ⟶ t.pt.fst := Cofork.IsColimit.desc hc _ ht₁
    let d₂ : Z ⟶ t.pt.snd := Cofork.IsColimit.desc hs _ ht₂
    have h₁ : p ≫ d₁ = t.π.fst := Cofork.IsColimit.π_desc' hc _ ht₁
    have h₂ : q ≫ d₂ = t.π.snd := Cofork.IsColimit.π_desc' hs _ ht₂
    refine ⟨⟨d₁, d₂, ?_⟩, hom_ext h₁ h₂, fun {m} hm ↦ hom_ext ?_ ?_⟩
    · rw [← cancel_epi (F.map p), ← F.map_comp_assoc, h₁, Hom.eq, reassoc_of% hp,
        ← G.map_comp, h₂]
    · exact Cofork.IsColimit.hom_ext hc (h₁.symm ▸ congrArg Hom.fst hm)
    · exact Cofork.IsColimit.hom_ext hs (h₂.symm ▸ congrArg Hom.snd hm)
  · -- A second coequalizing lift has second component `q`, and its first component is the
    -- unique lift along `F`.
    rintro ⟨V, Z', eV⟩ ⟨r, r', hr⟩ hw (rfl : Z' = Z) (hr' : r' ≫ 𝟙 _ = q)
    rw [Category.comp_id] at hr'
    subst hr'
    obtain ⟨rfl, hrp⟩ := hu V r (congrArg Hom.fst hw) eV hr
    exact ⟨rfl, hom_ext (by simpa using hrp) (by simp)⟩

/-- **Base change of strict creation of split equalizers.** If `F` strictly creates equalizers of
`F`-cosplit pairs, then the projection of the strict pullback of `F` and `G` to the source of `G`
strictly creates equalizers of cosplit pairs. -/
theorem strictlyCreatesSplitEqualizers_π₂ (hF : F.StrictlyCreatesSplitEqualizers) :
    (π₂ F G).StrictlyCreatesSplitEqualizers := by
  rw [Functor.strictlyCreatesSplitEqualizers_iff] at hF ⊢
  -- The ascriptions unfold `π₂` on objects and morphisms.
  intro Y X f g Z (ι : Z ⟶ X.snd) (s : IsSplitEqualizer f.snd g.snd ι)
  -- Lift the transported split equalizer along `F`.
  obtain ⟨W, p, w, e, hp, ⟨hc⟩, hu⟩ :=
    hF f.fst g.fst (G.map ι ≫ eqToHom X.eq.symm) (isSplitEqualizerMapFst G s)
  have hp' : F.map p = eqToHom e ≫ G.map ι ≫ eqToHom X.eq.symm :=
    (eqToHom_comp_iff _ _ _).mp hp
  -- `G.map ι` is a monomorphism, since it is a split monomorphism.
  have : IsSplitMono (G.map ι) := ⟨⟨G.map s.leftRetraction, by simp [← Functor.map_comp]⟩⟩
  refine ⟨⟨W, Z, e⟩, ⟨p, ι, by simp [hp']⟩, hom_ext w s.condition, rfl,
    Category.id_comp _, ⟨?_⟩, ?_⟩
  · -- Both components are equalizers, and the lifted maps are compatible since `G.map ι` is a
    -- monomorphism.
    have hs := s.isEqualizer
    refine Fork.IsLimit.mk' _ fun t ↦ ?_
    have ht₁ : t.ι.fst ≫ f.fst = t.ι.fst ≫ g.fst := congrArg Hom.fst t.condition
    have ht₂ : t.ι.snd ≫ f.snd = t.ι.snd ≫ g.snd := congrArg Hom.snd t.condition
    let l₁ : t.pt.fst ⟶ W := Fork.IsLimit.lift hc _ ht₁
    let l₂ : t.pt.snd ⟶ Z := Fork.IsLimit.lift hs _ ht₂
    have h₁ : l₁ ≫ p = t.ι.fst := Fork.IsLimit.lift_ι' hc _ ht₁
    have h₂ : l₂ ≫ ι = t.ι.snd := Fork.IsLimit.lift_ι' hs _ ht₂
    refine ⟨⟨l₁, l₂, ?_⟩, hom_ext h₁ h₂, fun {m} hm ↦ hom_ext ?_ ?_⟩
    · have hι : eqToHom e ≫ G.map ι = F.map p ≫ eqToHom X.eq := by
        rw [hp']
        simp
      refine (cancel_mono (G.map ι)).1 ?_
      calc (F.map l₁ ≫ eqToHom e) ≫ G.map ι = F.map (l₁ ≫ p) ≫ eqToHom X.eq := by
            rw [Category.assoc, hι, F.map_comp_assoc]
        _ = eqToHom t.pt.eq ≫ G.map (l₂ ≫ ι) := by rw [h₁, h₂, Hom.eq]
        _ = (eqToHom t.pt.eq ≫ G.map l₂) ≫ G.map ι := by simp
    · exact Fork.IsLimit.hom_ext hc (h₁.symm ▸ congrArg Hom.fst hm)
    · exact Fork.IsLimit.hom_ext hs (h₂.symm ▸ congrArg Hom.snd hm)
  · -- A second equalizing lift has second component `ι`, and its first component is the unique
    -- lift along `F`.
    rintro ⟨V, Z', eV⟩ ⟨r, r', hr⟩ hw (rfl : Z' = Z) (hr' : 𝟙 _ ≫ r' = ι)
    rw [Category.id_comp] at hr'
    subst hr'
    obtain ⟨rfl, hrp⟩ := hu V r (congrArg Hom.fst hw) eV (by simp [map_fst_eq ⟨r, r', hr⟩])
    exact ⟨rfl, hom_ext (by simpa using hrp) (by simp)⟩

/-- **Base change of strict monadicity.** If `F` strictly creates coequalizers of `F`-split pairs,
then the projection of the strict pullback of `F` and `G` to the source of `G` is strictly monadic
as soon as it has a left adjoint. This applies in particular when `F` is strictly monadic. -/
theorem isStrictlyMonadic_π₂ (hF : F.StrictlyCreatesSplitCoequalizers)
    [(π₂ F G).IsRightAdjoint] : (π₂ F G).IsStrictlyMonadic :=
  ((π₂ F G).isStrictlyMonadic_iff_strictlyCreatesSplitCoequalizers).mpr
    (strictlyCreatesSplitCoequalizers_π₂ G hF)

/-- **Base change of strict comonadicity.** If `F` strictly creates equalizers of `F`-cosplit
pairs, then the projection of the strict pullback of `F` and `G` to the source of `G` is strictly
comonadic as soon as it has a right adjoint. This applies in particular when `F` is strictly
comonadic. -/
theorem isStrictlyComonadic_π₂ (hF : F.StrictlyCreatesSplitEqualizers)
    [(π₂ F G).IsLeftAdjoint] : (π₂ F G).IsStrictlyComonadic :=
  ((π₂ F G).isStrictlyComonadic_iff_strictlyCreatesSplitEqualizers).mpr
    (strictlyCreatesSplitEqualizers_π₂ G hF)

end TauCeti.StrictCategoricalPullback
