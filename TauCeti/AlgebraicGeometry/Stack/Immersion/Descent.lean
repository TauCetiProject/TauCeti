/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Descent.Immersion
public import TauCeti.AlgebraicGeometry.Stack.Immersion
public import TauCeti.AlgebraicGeometry.Stack.Representable.EssImage
public import TauCeti.CategoryTheory.Sites.Descent.LocallyEssSurj
import TauCeti.AlgebraicGeometry.Sites.Fppf.Covering
import TauCeti.AlgebraicGeometry.Stack.Yoneda
import TauCeti.CategoryTheory.Sites.Descent.LocallyFullyFaithful

/-!
# Fppf descent of immersions of stacks

Let `g : Y' ⟶ Y` be a morphism of stacks in groupoids over schemes which is fppf-locally essentially
surjective: every object of `Y` lifts to `Y'` after pullback along the arrows of an fppf covering.
A morphism `f : X ⟶ Y` is an immersion, an open immersion or a closed immersion exactly when its
base change `Y' ×_Y X ⟶ Y'` is. In other words these properties are fppf-local on the target.

Being fully faithful on fibres descends because morphisms between objects of a prestack glue. For a
fully faithful `f`, a base change `T ×_Y X` to a scheme `T` is a subsheaf of `h_T`. Its restriction
to the members of a covering of `T` over which `T ⟶ Y` lifts to `Y'` is a base change of
`Y' ×_Y X ⟶ Y'`. The result follows from fppf descent of immersions of schemes and of the
representability of sheaves.

## Main results

In the namespace `TauCeti.AlgebraicGeometry.StackInGroupoids`:

* `twoFiberProduct.isFiberwiseFullyFaithful_of_fst`: descent of full faithfulness on fibres.
* `twoFiberProduct.representableProperty_presheaf_of_fst`: for a morphism whose base change is fully
  faithful on fibres, descent of a property of morphisms of schemes which satisfies fppf descent and
  implies being separated and locally quasi-finite.
* `twoFiberProduct.isImmersion_fst_iff`, `twoFiberProduct.isOpenImmersion_fst_iff`,
  `twoFiberProduct.isClosedImmersion_fst_iff`: fppf locality on the target of the three kinds of
  immersions.

## References

* [Stacks Project, Section 100.9](https://stacks.math.columbia.edu/tag/04YK)
-/

public section

open CategoryTheory Bicategory Limits Opposite
open scoped Pseudofunctor.StrongTrans

namespace TauCeti.AlgebraicGeometry.StackInGroupoids.twoFiberProduct

open _root_.AlgebraicGeometry

universe u

variable {X Y Y' : StackInGroupoids.{u}} (g : Hom Y' Y) (f : Hom X Y)

/-- An object `z` of `Y'` is isomorphic to a value of the projection `Y' ×_Y X ⟶ Y'` exactly when
`g z` is isomorphic to a value of `f`. -/
lemma essImage_fst_app_iff {T : Scheme.{u}} (z : Y'.toSchPseudofunctor.obj (.mk (op T))) :
    ((Stack.twoFiberProduct.fst.{u + 1, u} g f).app (.mk (op T))).toFunctor.essImage z ↔
      (f.app (.mk (op T))).toFunctor.essImage ((g.app (.mk (op T))).toFunctor.obj z) :=
  ⟨fun ⟨w, ⟨e⟩⟩ ↦ ⟨w.snd, ⟨w.iso.symm ≪≫ (g.app _).toFunctor.mapIso e⟩⟩,
    fun ⟨x, ⟨e⟩⟩ ↦ ⟨⟨z, x, e.symm⟩, ⟨Iso.refl _⟩⟩⟩

variable {f}

/-- **Descent of full faithfulness.** If `g : Y' ⟶ Y` is fppf-locally essentially surjective and the
projection `Y' ×_Y X ⟶ Y'` is fully faithful on fibres, then so is `f : X ⟶ Y`. -/
theorem isFiberwiseFullyFaithful_of_fst [g.IsLocallyEssSurj Scheme.fppfTopology]
    (h : Hom.IsFiberwiseFullyFaithful (X := twoFiberProduct g f)
      (Stack.twoFiberProduct.fst.{u + 1, u} g f)) : f.IsFiberwiseFullyFaithful := by
  -- Over a covering sieve, the pullbacks of `f M` lift to `Y'`.
  have key {U : Scheme.{u}} (M : X.toSchPseudofunctor.obj (.mk (op U))) :
      ∃ R ∈ Scheme.fppfTopology U, ∀ ⦃V : Scheme.{u}⦄ (k : V ⟶ U), R k →
        (g.app (.mk (op V))).toFunctor.essImage ((f.app (.mk (op V))).toFunctor.obj
          ((X.toSchPseudofunctor.map k.op.toLoc).toFunctor.obj M)) := by
    obtain ⟨R, hR, hlift⟩ := Pseudofunctor.StrongTrans.IsLocallyEssSurj.exists_covering_lift
      (η := g) (J := Scheme.fppfTopology) ((f.app _).toFunctor.obj M)
    refine ⟨R, hR, fun V k hk ↦ ?_⟩
    obtain ⟨y, ⟨e⟩⟩ := hlift k hk
    exact ⟨y, ⟨e ≪≫ (f.naturalityObjIso k.op.toLoc M).symm⟩⟩
  -- The component of the projection over `V` is the first projection of the categorical pullback of
  -- the components of `g` and `f`.
  replace h := (Hom.isFiberwiseFullyFaithful_iff _).1 h
  have hfull (V : Scheme.{u}) : (CategoricalPullback.π₁ (g.app (.mk (op V))).toFunctor
      (f.app (.mk (op V))).toFunctor).Full :=
    Stack.twoFiberProduct.fst_app_toFunctor.{u + 1, u} g f (.mk (op V)) ▸ (h V).1
  have hfaithful (V : Scheme.{u}) : (CategoricalPullback.π₁ (g.app (.mk (op V))).toFunctor
      (f.app (.mk (op V))).toFunctor).Faithful :=
    Stack.twoFiberProduct.fst_app_toFunctor.{u + 1, u} g f (.mk (op V)) ▸ (h V).2
  have : f.IsLocallyFull Scheme.fppfTopology :=
    ⟨fun {U M N} z ↦ by
      obtain ⟨R, hR, hM⟩ := key M
      refine ⟨R, hR, fun V k hk ↦ ?_⟩
      obtain ⟨w, hw⟩ := CategoricalPullback.map_surjective_of_full_π₁ (hM k hk)
        ((f.naturalityObjIso k.op.toLoc M).hom ≫
          (Y.toSchPseudofunctor.map k.op.toLoc).toFunctor.map z ≫
            (f.naturalityObjIso k.op.toLoc N).inv)
      refine ⟨w, ?_⟩
      rw [Pseudofunctor.StrongTrans.mapPullHom_def, hw]
      simp⟩
  have : f.IsLocallyFaithful Scheme.fppfTopology :=
    ⟨fun {U M N} z z' hz ↦ by
      obtain ⟨R, hR, hM⟩ := key M
      refine ⟨R, hR, fun V k hk ↦ CategoricalPullback.map_injective_of_faithful_π₁ (hM k hk) ?_⟩
      rw [← cancel_mono (f.naturalityObjIso k.op.toLoc N).hom, f.naturalityObjIso_hom_naturality,
        f.naturalityObjIso_hom_naturality, hz]⟩
  exact (Hom.isFiberwiseFullyFaithful_iff f).2 fun T ↦
    ⟨Pseudofunctor.StrongTrans.full_of_isLocallyFull f Scheme.fppfTopology T,
      Pseudofunctor.StrongTrans.faithful_of_isLocallyFaithful f Scheme.fppfTopology T⟩

/-- The identity of `T`, as an object of `h_T` over `T`. -/
private abbrev idObj (T : Scheme.{u}) : (ofScheme T).toSchPseudofunctor.obj (.mk (op T)) :=
  (Pseudofunctor.ofPresheaf.objEquiv.{u + 1} (P := yoneda.obj T) (op T)).symm (𝟙 T)

/-- The value of `y : h_T ⟶ Y` at `s : V ⟶ T` is the pullback along `s` of its value at the identity
of `T`. -/
private lemma nonempty_app_obj_iso_map {T V : Scheme.{u}} (y : Hom (ofScheme T) Y) (s : V ⟶ T) :
    Nonempty ((y.app (.mk (op V))).toFunctor.obj
        ((Pseudofunctor.ofPresheaf.objEquiv.{u + 1} (P := yoneda.obj T) (op V)).symm s) ≅
      (Y.toSchPseudofunctor.map s.op.toLoc).toFunctor.obj
        ((y.app (.mk (op T))).toFunctor.obj (idObj T))) := by
  have h : (Pseudofunctor.ofPresheaf.objEquiv.{u + 1} (P := yoneda.obj T) (op V)).symm s =
      ((ofScheme T).toSchPseudofunctor.map s.op.toLoc).toFunctor.obj (idObj T) := by
    refine (Equiv.symm_apply_eq _).2 ?_
    refine Eq.trans ?_ (Pseudofunctor.ofPresheaf.objEquiv_map_toFunctor_obj.{u + 1} s.op.toLoc
      (idObj T)).symm
    simp
  exact ⟨eqToIso (congrArg _ h) ≪≫ y.naturalityObjIso s.op.toLoc _⟩

/-- Let `y : h_T ⟶ Y` and `t : h_U ⟶ Y'` be such that the pullback of `y` along `v : U ⟶ T` is
isomorphic to `g t`. The base change of `f` along `y`, restricted to `U`, is then the base change
along `t` of the projection `Y' ×_Y X ⟶ Y'`, as a subsheaf of `h_U`. -/
private lemma preimage_essImage_fst {T U : Scheme.{u}} (y : Hom (ofScheme T) Y)
    (t : Hom (ofScheme U) Y') (v : U ⟶ T)
    (e : (g.app (.mk (op U))).toFunctor.obj
        ((t.app (.mk (op U))).toFunctor.obj (idObj U)) ≅
      (Y.toSchPseudofunctor.map v.op.toLoc).toFunctor.obj
        ((y.app (.mk (op T))).toFunctor.obj (idObj T))) :
    (Pseudofunctor.StrongTrans.essImage.{u + 1, u}
      (Stack.twoFiberProduct.fst.{u + 1, u} y f)).preimage (yoneda.map v) =
      Pseudofunctor.StrongTrans.essImage.{u + 1, u} (Stack.twoFiberProduct.fst.{u + 1, u} t
        (Stack.twoFiberProduct.fst.{u + 1, u} g f)) := by
  ext ⟨V⟩ s
  obtain ⟨a⟩ := nonempty_app_obj_iso_map y (s ≫ v)
  obtain ⟨b⟩ := nonempty_app_obj_iso_map t s
  refine (Pseudofunctor.StrongTrans.mem_essImage_twoFiberProduct_fst_iff.{u + 1, u}
    (E := yoneda.obj T) y f (s ≫ v)).trans (Iff.trans ?_
      ((Pseudofunctor.StrongTrans.mem_essImage_twoFiberProduct_fst_iff.{u + 1, u}
        (E := yoneda.obj U) t (Stack.twoFiberProduct.fst.{u + 1, u} g f) s).trans
          (essImage_fst_app_iff g f _)).symm)
  refine (f.app (.mk (op V))).toFunctor.essImage.prop_iff_of_iso ?_
  exact a ≪≫ (Cat.Hom.toNatIso (Y.toSchPseudofunctor.mapComp v.op.toLoc s.op.toLoc)).app _ ≪≫
    (Y.toSchPseudofunctor.map s.op.toLoc).toFunctor.mapIso e.symm ≪≫
      (g.naturalityObjIso s.op.toLoc _).symm ≪≫ (g.app _).toFunctor.mapIso b.symm

/-- **Descent of representable properties of fully faithful morphisms.** Let `Q` be a property of
morphisms of schemes which is stable under base change, local on the target, satisfies fppf descent,
and implies being locally of finite type, locally quasi-finite and separated. Let `g : Y' ⟶ Y`
be fppf-locally essentially surjective. If the projection `Y' ×_Y X ⟶ Y'` has the representable
property `Q.presheaf` and is fully faithful on fibres, then `f : X ⟶ Y` has `Q.presheaf`. -/
theorem representableProperty_presheaf_of_fst {Q : MorphismProperty Scheme.{u}}
    [Q.IsStableUnderBaseChange] [IsZariskiLocalAtTarget Q]
    [Q.DescendsAlong (@Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation)]
    (hQ : Q ≤ (@LocallyOfFiniteType ⊓ @LocallyQuasiFinite ⊓ @IsSeparated :
      MorphismProperty Scheme.{u}))
    [g.IsLocallyEssSurj Scheme.fppfTopology]
    (hff : Hom.IsFiberwiseFullyFaithful (X := twoFiberProduct g f)
      (Stack.twoFiberProduct.fst.{u + 1, u} g f))
    (h : RepresentableProperty Q.presheaf (Stack.twoFiberProduct.fst.{u + 1, u} g f)) :
    RepresentableProperty Q.presheaf f := by
  have hf := isFiberwiseFullyFaithful_of_fst g hff
  refine (Hom.representableProperty_presheaf_iff_forall_essImage hf).2 fun T y ↦ ?_
  -- Over the members of an fppf covering `𝒰` of `T`, the morphism `y` lifts to `Y'`.
  obtain ⟨R, hR, hlift⟩ := Pseudofunctor.StrongTrans.IsLocallyEssSurj.exists_covering_lift
    (η := g) (J := Scheme.fppfTopology)
    ((y.app (.mk (op T))).toFunctor.obj (idObj T))
  obtain ⟨R', hR', hle⟩ := Precoverage.mem_toGrothendieck_iff_of_isStableUnderComposition.1 hR
  rw [Precoverage.mem_iff_exists_zeroHypercover] at hR'
  obtain ⟨(𝒱 : Scheme.Cover Scheme.fppfPrecoverage T), rfl⟩ := hR'
  let 𝒰 : Scheme.Cover.{u} Scheme.fppfPrecoverage T := 𝒱.ulift
  refine presheaf_ι_of_isSheaf_of_fppfCover hQ _
    (isSheaf_essImage (isFiberwiseFullyFaithful_fst y f hf)) 𝒰 fun i ↦ ?_
  obtain ⟨z, ⟨e⟩⟩ := hlift (𝒰.f i) (hle _ _ ⟨_⟩)
  let t : Hom (ofScheme (𝒰.X i)) Y' := (yonedaEquiv (𝒰.X i) Y').inverse.obj z
  have ht := (Hom.representableProperty_presheaf_iff_forall_essImage hff).1 h t
  exact (preimage_essImage_fst (f := f) g y t (𝒰.f i) ((g.app _).toFunctor.mapIso
    ((yonedaEquiv (𝒰.X i) Y').counitIso.app z) ≪≫ e)).symm ▸ ht

section Immersion

variable (f) [g.IsLocallyEssSurj Scheme.fppfTopology]

/-- **Being an immersion is fppf-local on the target.** If `g : Y' ⟶ Y` is fppf-locally essentially
surjective, then `f : X ⟶ Y` is an immersion exactly when `Y' ×_Y X ⟶ Y'` is. -/
theorem isImmersion_fst_iff :
    Hom.IsImmersion (X := twoFiberProduct g f) (Stack.twoFiberProduct.fst.{u + 1, u} g f) ↔
      f.IsImmersion :=
  ⟨fun h ↦ (Hom.isImmersion_iff_representableProperty f).2 <|
    representableProperty_presheaf_of_fst g (Q := @IsImmersion)
      (fun _ _ _ (_ : IsImmersion _) ↦ ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩)
      h.isFiberwiseFullyFaithful ((Hom.isImmersion_iff_representableProperty _).1 h),
    isImmersion_fst g f⟩

/-- **Being an open immersion is fppf-local on the target.** If `g : Y' ⟶ Y` is fppf-locally
essentially surjective, then `f : X ⟶ Y` is an open immersion exactly when `Y' ×_Y X ⟶ Y'` is. -/
theorem isOpenImmersion_fst_iff :
    Hom.IsOpenImmersion (X := twoFiberProduct g f) (Stack.twoFiberProduct.fst.{u + 1, u} g f) ↔
      f.IsOpenImmersion :=
  ⟨fun h ↦ (Hom.isOpenImmersion_iff_representableProperty f).2 <|
    representableProperty_presheaf_of_fst g (Q := @IsOpenImmersion)
      (fun _ _ _ (_ : IsOpenImmersion _) ↦ ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩)
      h.isImmersion.isFiberwiseFullyFaithful
        ((Hom.isOpenImmersion_iff_representableProperty _).1 h),
    isOpenImmersion_fst g f⟩

/-- **Being a closed immersion is fppf-local on the target.** If `g : Y' ⟶ Y` is fppf-locally
essentially surjective, then `f : X ⟶ Y` is a closed immersion exactly when `Y' ×_Y X ⟶ Y'` is. -/
theorem isClosedImmersion_fst_iff :
    Hom.IsClosedImmersion (X := twoFiberProduct g f) (Stack.twoFiberProduct.fst.{u + 1, u} g f) ↔
      f.IsClosedImmersion :=
  ⟨fun h ↦ (Hom.isClosedImmersion_iff_representableProperty f).2 <|
    representableProperty_presheaf_of_fst g (Q := @IsClosedImmersion)
      (fun _ _ _ (_ : IsClosedImmersion _) ↦ ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩)
      h.isImmersion.isFiberwiseFullyFaithful
        ((Hom.isClosedImmersion_iff_representableProperty _).1 h),
    isClosedImmersion_fst g f⟩

end Immersion

end TauCeti.AlgebraicGeometry.StackInGroupoids.twoFiberProduct
