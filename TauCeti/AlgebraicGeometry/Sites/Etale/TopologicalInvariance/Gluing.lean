/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Sites.Etale.TopologicalInvariance
import TauCeti.AlgebraicGeometry.Gluing.UniversalHomeomorphism

/-!
# Descending étale schemes along a universal homeomorphism is a local problem

Let `f : X ⟶ Y` be a universal homeomorphism. An étale `X`-scheme `V` is in the essential image of
`f.smallEtaleBaseChange : Y.Etale ⥤ X.Etale` as soon as a basis of open subschemes of `V` is
(`AlgebraicGeometry.Scheme.Hom.mem_essImage_smallEtaleBaseChange_of_isBasis`). This is the gluing
step in the topological invariance of the small étale site (Stacks, Tag 04DZ), and holds for every
universal homeomorphism.

For each member `W` of the basis choose an étale `Y`-scheme `D W` with `D W ×_Y X ≅ W`. By full
faithfulness the inclusions `W ≤ W'` give morphisms `D W ⟶ D W'`, which are open immersions. The
universal homeomorphisms `W ≅ D W ×_Y X ⟶ D W` then glue to a universal homeomorphism `V ⟶ U` onto a
scheme étale over `Y`, and `V ≅ U ×_Y X` because a commutative square with étale vertical sides and
universal homeomorphisms as horizontal sides is cartesian
(`AlgebraicGeometry.Scheme.Hom.isPullback_of_etale_of_universallyInjective_of_surjective`).

Consequently base change along `f` is essentially surjective as soon as this holds for affine étale
schemes and the ring maps `Γ(Y, U) → Γ(X, f⁻¹ U)`, for the affine opens `U` of `Y`
(`AlgebraicGeometry.Scheme.Hom.essSurj_smallEtaleBaseChange_of_isAffineOpen`). The reduction to
affine schemes holds locally on `V` for every affine morphism `f`
(`AlgebraicGeometry.Scheme.Hom.isBasis_essImage_smallEtaleBaseChange_of_isAffineOpen`).

## References

* The Stacks Project, [Tag 04DZ](https://stacks.math.columbia.edu/tag/04DZ), topological
  invariance of the small étale site.
-/

public section

universe u

open CategoryTheory Limits MorphismProperty TopologicalSpace TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- Two maps `i : W ⟶ U ×_Y X` and `i' : W' ⟶ U' ×_Y X` compatible with the base change `m` of
`k : U ⟶ U'` have compatible projections to `U` and `U'`. -/
private theorem comp_fst_comp_eq_of_comp_eq {f : X ⟶ Y} {W W' U U' : Scheme.{u}} {u : U ⟶ Y}
    {u' : U' ⟶ Y} {i : W ⟶ pullback u f} {i' : W' ⟶ pullback u' f} {j : W ⟶ W'} {k : U ⟶ U'}
    {m : pullback u f ⟶ pullback u' f} (h₁ : j ≫ i' = i ≫ m)
    (h₂ : m ≫ pullback.fst u' f = pullback.fst u f ≫ k) :
    (i ≫ pullback.fst u f) ≫ k = j ≫ i' ≫ pullback.fst u' f := by
  rw [Category.assoc, ← h₂, reassoc_of% h₁]

/-- A map `i : W ⟶ U ×_Y X` over `X` lies over `Y` after projecting to `U`. -/
private theorem comp_fst_comp_eq_of_comp_snd_eq {f : X ⟶ Y} {W U : Scheme.{u}} {u : U ⟶ Y}
    {i : W ⟶ pullback u f} {w : W ⟶ X} (h : i ≫ pullback.snd u f = w) :
    (i ≫ pullback.fst u f) ≫ u = w ≫ f := by
  rw [Category.assoc, pullback.condition, reassoc_of% h]

/-- **Étale schemes lift locally if affine ones do.** Let `f : X ⟶ Y` be an affine morphism. If for
every affine open `U` of `Y` each affine étale scheme over `Spec Γ(X, f⁻¹ U)` is the base change of
an étale scheme over `Spec Γ(Y, U)`, then every étale `X`-scheme `V` has a basis of opens which are
base changes along `f` of étale `Y`-schemes. -/
theorem isBasis_essImage_smallEtaleBaseChange_of_isAffineOpen [IsAffineHom f]
    (H : ∀ U : Y.Opens, IsAffineOpen U → ∀ (V : Scheme.{u}) [IsAffine V]
      (v : V ⟶ Spec Γ(f ⁻¹ᵁ U, ⊤)) [AlgebraicGeometry.Etale v],
      ∃ (W : Scheme.{u}) (w : W ⟶ Spec Γ(U, ⊤)) (g : V ⟶ W),
        AlgebraicGeometry.Etale w ∧ IsPullback g v w (Spec.map (f ∣_ U).appTop)) (V : X.Etale) :
    Opens.IsBasis {W : V.left.Opens |
      f.smallEtaleBaseChange.essImage (Etale.mk (W.ι ≫ V.hom))} := by
  refine Opens.isBasis_iff_nbhd.mpr ?_
  intro O x hx
  let q : V.left ⟶ Y := V.hom ≫ f
  obtain ⟨(Y' : Y.Opens), (hY' : IsAffineOpen Y'), hxY', -⟩ :=
    Opens.isBasis_iff_nbhd.mp Y.isBasis_affineOpens (Opens.mem_top (q x))
  obtain ⟨(W : V.left.Opens), (hW : IsAffineOpen W), hxW, hle⟩ :=
    Opens.isBasis_iff_nbhd.mp V.left.isBasis_affineOpens
      (show x ∈ O ⊓ q ⁻¹ᵁ Y' from ⟨hx, hxY'⟩)
  refine ⟨W, (f.mem_essImage_smallEtaleBaseChange_iff _).mpr ?_, hxW, hle.trans inf_le_left⟩
  have : IsAffine Y' := hY'
  have : IsAffine (f ⁻¹ᵁ Y') := hY'.preimage f
  have : IsAffine W := hW
  have : AlgebraicGeometry.Etale (V.hom : V.left ⟶ X) := V.prop
  let v : W.toScheme ⟶ f ⁻¹ᵁ Y' := IsOpenImmersion.lift (f ⁻¹ᵁ Y').ι (W.ι ≫ V.hom) (by
    rintro _ ⟨w, rfl⟩
    have h : (W.ι ≫ V.hom) w ∈ f ⁻¹ᵁ Y' := (hle w.property).2
    exact (Scheme.Opens.range_ι (f ⁻¹ᵁ Y')).ge h)
  have hv : v ≫ (f ⁻¹ᵁ Y').ι = W.ι ≫ V.hom := IsOpenImmersion.lift_fac _ _ _
  have : AlgebraicGeometry.Etale v :=
    have : AlgebraicGeometry.Etale (v ≫ (f ⁻¹ᵁ Y').ι) := hv ▸ inferInstance
    .of_comp v (f ⁻¹ᵁ Y').ι
  obtain ⟨U, u, g, hu, h⟩ := H Y' hY' W (v ≫ (f ⁻¹ᵁ Y').toScheme.isoSpec.hom)
  have h' : IsPullback (Spec.map (f ∣_ Y').appTop) (f ⁻¹ᵁ Y').toScheme.isoSpec.inv
      Y'.toScheme.isoSpec.inv (f ∣_ Y') :=
    .of_vert_isIso ⟨Scheme.isoSpec_inv_naturality (f ∣_ Y')⟩
  have h'' := (h.paste_vert h').paste_vert (isPullback_morphismRestrict f Y')
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, hv] at h''
  exact ⟨U, u ≫ Y'.toScheme.isoSpec.inv ≫ Y'.ι, g, inferInstance, h''⟩

variable [IsUniversalHomeomorphism f]

/-- **Being a base change along a universal homeomorphism is local.** Let `f : X ⟶ Y` be a universal
homeomorphism and `V` an étale `X`-scheme. If the opens `W` of `V` which are base changes along `f`
of étale `Y`-schemes form a basis of the topology of `V`, then `V` is a base change along `f` of an
étale `Y`-scheme. -/
theorem mem_essImage_smallEtaleBaseChange_of_isBasis (V : X.Etale)
    (hV : Opens.IsBasis {W : V.left.Opens |
      f.smallEtaleBaseChange.essImage (Etale.mk (W.ι ≫ V.hom))}) :
    f.smallEtaleBaseChange.essImage V := by
  let P (W : V.left.Opens) : Prop := f.smallEtaleBaseChange.essImage (Etale.mk (W.ι ≫ V.hom))
  let G : Subtype P ⥤ X.Etale :=
    { obj W := Etale.mk (W.val.ι ≫ V.hom)
      map h := MorphismProperty.Over.homMk (V.left.homOfLE (leOfHom h))
        (V.left.homOfLE_ι_assoc (leOfHom h) V.hom)
      map_id W := MorphismProperty.Over.Hom.ext (V.left.homOfLE_rfl _)
      map_comp h k := MorphismProperty.Over.Hom.ext
        (V.left.homOfLE_homOfLE (leOfHom h) (leOfHom k)).symm }
  let L : Subtype P ⥤ Y.Etale :=
    Functor.essImage.liftFunctor G f.smallEtaleBaseChange fun W ↦ W.property
  let e : L ⋙ f.smallEtaleBaseChange ≅ G := Functor.essImage.liftFunctorCompIso _ _ _
  let D : Subtype P ⥤ Scheme.{u} := L ⋙ Etale.forget Y ⋙ CategoryTheory.Over.forget Y
  let i (W : Subtype P) : W.val.toScheme ≅ pullback (L.obj W).hom f :=
    (Etale.forget X ⋙ CategoryTheory.Over.forget X).mapIso (e.app W).symm
  let s (W : Subtype P) : W.val.toScheme ⟶ D.obj W := (i W).hom ≫ pullback.fst (L.obj W).hom f
  have hs' (W : Subtype P) : IsUniversalHomeomorphism (s W) :=
    MorphismProperty.comp_mem @IsUniversalHomeomorphism (i W).hom (pullback.fst (L.obj W).hom f)
      inferInstance inferInstance
  have hs {W W' : Subtype P} (h : W ⟶ W') :
      s W ≫ D.map h = V.left.homOfLE (leOfHom h) ≫ s W' := by
    have h₁ : V.left.homOfLE (leOfHom h) ≫ (i W').hom =
        (i W).hom ≫ (f.smallEtaleBaseChange.map (L.map h)).left :=
      congrArg (·.left) (e.inv.naturality h)
    have h₂ : (f.smallEtaleBaseChange.map (L.map h)).left ≫ pullback.fst (L.obj W').hom f =
        pullback.fst (L.obj W).hom f ≫ D.map h := f.smallEtaleBaseChange_map_left_fst (L.map h)
    exact comp_fst_comp_eq_of_comp_eq h₁ h₂
  let d : D ⟶ (Functor.const _).obj Y :=
    { app W := (L.obj W).hom
      naturality W W' h := (MorphismProperty.Over.w (L.map h)).trans (Category.comp_id _).symm }
  have hd' (W : Subtype P) : AlgebraicGeometry.Etale (d.app W) := (L.obj W).prop
  have hd (W : Subtype P) : s W ≫ d.app W = W.val.ι ≫ V.hom ≫ f := by
    have h₁ : (i W).hom ≫ pullback.snd (L.obj W).hom f = W.val.ι ≫ V.hom :=
      MorphismProperty.Over.w (e.inv.app W)
    exact (comp_fst_comp_eq_of_comp_snd_eq h₁).trans (Category.assoc _ _ _)
  have hDmap {W W' : Subtype P} (h : W ⟶ W') : IsOpenImmersion (D.map h) := by
    have : UniversallyInjective (s W ≫ D.map h) := by
      rw [hs h]
      exact MorphismProperty.comp_mem @UniversallyInjective _ (s W') inferInstance
        (hs' W').universallyInjective
    have : AlgebraicGeometry.Etale (D.map h ≫ d.app W') := by simpa using hd' W
    have : UniversallyInjective (D.map h) := .of_comp_surjective (s W) (D.map h)
    have : AlgebraicGeometry.Etale (D.map h) := .of_comp (D.map h) (d.app W')
    exact .of_etale_of_universallyInjective _
  obtain ⟨U, u, g, hu, hg, hgu⟩ :=
    exists_isUniversalHomeomorphism_of_isBasis D s (V.hom ≫ f) hV hs d hd
  have : AlgebraicGeometry.Etale (V.hom : V.left ⟶ X) := V.prop
  exact (f.mem_essImage_smallEtaleBaseChange_iff V).mpr
    ⟨U, u, g, hu, f.isPullback_of_etale_of_universallyInjective_of_surjective V.hom u g hgu⟩

/-- **Reduction of essential surjectivity to affine schemes.** Let `f : X ⟶ Y` be a universal
homeomorphism. If for every affine open `U` of `Y` each affine étale scheme over
`Spec Γ(X, f⁻¹ U)` is the base change of an étale scheme over `Spec Γ(Y, U)`, then every étale
`X`-scheme is the base change along `f` of an étale `Y`-scheme. -/
theorem essSurj_smallEtaleBaseChange_of_isAffineOpen
    (H : ∀ U : Y.Opens, IsAffineOpen U → ∀ (V : Scheme.{u}) [IsAffine V]
      (v : V ⟶ Spec Γ(f ⁻¹ᵁ U, ⊤)) [AlgebraicGeometry.Etale v],
      ∃ (W : Scheme.{u}) (w : W ⟶ Spec Γ(U, ⊤)) (g : V ⟶ W),
        AlgebraicGeometry.Etale w ∧ IsPullback g v w (Spec.map (f ∣_ U).appTop)) :
    f.smallEtaleBaseChange.EssSurj where
  mem_essImage V := f.mem_essImage_smallEtaleBaseChange_of_isBasis V
    (f.isBasis_essImage_smallEtaleBaseChange_of_isAffineOpen H V)

end AlgebraicGeometry.Scheme.Hom
