/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Differentials.Relative.Pullback
import TauCeti.AlgebraicGeometry.Modules.Differentials.Pullback

/-!
# Base change of the relative differentials of a morphism

For a cartesian square of schemes with sides `g' : X' ⟶ X`, `f' : X' ⟶ Y'`, `f : X ⟶ Y` and
`g : Y' ⟶ Y`, the canonical morphism `g'^* Ω_{X/Y} ⟶ Ω_{X'/Y'}` is an isomorphism: relative
differentials commute with arbitrary base change, with no condition on `f` or `g`.

This is reduced to affine bases: `X'` is covered by the preimages of affine opens of `Y'` which map
into affine opens of `Y`, and on each of them the canonical morphisms of the open immersions
identify the two comparisons.

## Main declarations

* `CategoryTheory.IsPullback.isIso_relativeDifferentialsPullbackHom`: the canonical morphism of a
  cartesian square is an isomorphism.
* `CategoryTheory.IsPullback.relativeDifferentialsBaseChangeIso`: the resulting isomorphism
  `g'^* Ω_{X/Y} ≅ Ω_{X'/Y'}`.
* `CategoryTheory.CommSq.relativeDifferentialsPullbackHom_baseChange`: naturality of the canonical
  morphism on relative differentials with respect to base change along the total spaces.

## References

* [The Stacks Project, Tag 01V0](https://stacks.math.columbia.edu/tag/01V0) (Morphisms,
  Lemma 29.33.10, base change).
-/

public section

open CategoryTheory Limits TopologicalSpace AlgebraicGeometry AlgebraicGeometry.Scheme

universe u

noncomputable section

variable {X Y X' Y' : Scheme.{u}} {f : X ⟶ Y} {f' : X' ⟶ Y'} {g' : X' ⟶ X} {g : Y' ⟶ Y}

namespace CategoryTheory.IsPullback

/-- The base change of differentials for a cartesian square over a morphism of affine schemes. -/
private lemma isIso_relativeDifferentialsPullbackHom_of_Spec {A B : CommRingCat.{u}} {φ : A ⟶ B}
    {f : X ⟶ Spec A} {f' : X' ⟶ Spec B} (H : IsPullback g' f' f (Spec.map φ)) :
    IsIso H.toCommSq.relativeDifferentialsPullbackHom := by
  let : Algebra A B := φ.hom.toAlgebra
  let : X.Over (Spec (.of A)) := ⟨f⟩
  let : X'.Over (Spec (.of B)) := ⟨f'⟩
  have hφ : CommRingCat.ofHom (algebraMap A B) = φ := by
    rw [RingHom.algebraMap_toAlgebra, CommRingCat.ofHom_hom]
  revert H
  rw [← hφ]
  intro H
  -- By definition of the two instances above, `f` and `f'` are the structure morphisms.
  have H' : IsPullback g' (X' ↘ Spec (.of B)) (X ↘ Spec (.of A))
    (Spec.map (CommRingCat.ofHom (algebraMap A B))) := H
  have := TauCeti.AlgebraicGeometry.isIso_relativeDifferentialsPullbackHom H'
  have h : IsIso H'.toCommSq.relativeDifferentialsPullbackHom := by
    rw [(Iso.eq_comp_inv _).mpr
      H'.toCommSq.relativeDifferentialsPullbackHom_comp_relativeDifferentialsOverSpecIso_hom]
    infer_instance
  exact h

/-- The canonical morphism of a cartesian square is an isomorphism after pullback to the preimage
of an affine open of `Y'` which maps into an affine open of `Y`. -/
private lemma isIso_pullback_map_relativeDifferentialsPullbackHom (H : IsPullback g' f' f g)
    {U : Y.Opens} (hU : IsAffineOpen U) {V : Y'.Opens} (hV : IsAffineOpen V) (e : V ≤ g ⁻¹ᵁ U) :
    IsIso ((Modules.pullback (pullback.fst f' hV.fromSpec)).map
      H.toCommSq.relativeDifferentialsPullbackHom) := by
  have P := IsPullback.of_hasPullback f hU.fromSpec
  have P' := IsPullback.of_hasPullback f' hV.fromSpec
  have outer := P'.paste_horiz H
  rw [← hU.SpecMap_appLE_fromSpec g hV e] at outer
  have K := outer.of_right' P
  -- Both ways around the cube, the canonical morphism to the differentials of the chart agree.
  have h := (K.toCommSq.horiz_comp P.toCommSq).relativeDifferentialsPullbackHom_congr
    (P'.toCommSq.horiz_comp H.toCommSq) (P.lift_fst _ _ _)
  have := K.isIso_relativeDifferentialsPullbackHom_of_Spec
  have := P.toCommSq.isIso_relativeDifferentialsPullbackHom_of_isOpenImmersion
    hU.fromSpec.isZero_relativeDifferentials_of_isOpenImmersion
  have := P'.toCommSq.isIso_relativeDifferentialsPullbackHom_of_isOpenImmersion
    hV.fromSpec.isZero_relativeDifferentials_of_isOpenImmersion
  rw [P'.toCommSq.relativeDifferentialsPullbackHom_comp H.toCommSq,
    K.toCommSq.relativeDifferentialsPullbackHom_comp P.toCommSq] at h
  rw [← IsIso.eq_inv_comp, ← IsIso.eq_inv_comp, ← IsIso.eq_comp_inv] at h
  rw [h]
  infer_instance

/-- **Relative differentials commute with base change.** For a cartesian square, the canonical
morphism `g'^* Ω_{X/Y} ⟶ Ω_{X'/Y'}` is an isomorphism. There is no condition on `f` or `g`. -/
theorem isIso_relativeDifferentialsPullbackHom (H : IsPullback g' f' f g) :
    IsIso H.toCommSq.relativeDifferentialsPullbackHom := by
  have hV (V : {V : Y'.affineOpens // ∃ U : Y.affineOpens, V.val ≤ g ⁻¹ᵁ U.val}) :
      IsAffineOpen V.val.val := V.val.property
  refine (Modules.isIso_iff_of_isOpenCover_opensRange
    (fun V ↦ pullback.fst f' (hV V).fromSpec) ?_ _).mpr fun ⟨V, U, e⟩ ↦
      H.isIso_pullback_map_relativeDifferentialsPullbackHom U.property V.property e
  simpa only [IsOpenCover, Scheme.Hom.opensRange_pullbackFst, IsAffineOpen.opensRange_fromSpec]
    using f'.iSup_preimage_eq_top g.iSup_affineOpens_le_preimage_eq_top

/-- The base-change isomorphism `g'^* Ω_{X/Y} ≅ Ω_{X'/Y'}` of relative differentials in a cartesian
square. -/
def relativeDifferentialsBaseChangeIso (H : IsPullback g' f' f g) :
    (Modules.pullback g').obj f.relativeDifferentials ≅ f'.relativeDifferentials :=
  @asIso _ _ _ _ H.toCommSq.relativeDifferentialsPullbackHom
    H.isIso_relativeDifferentialsPullbackHom

/-- The base-change isomorphism is the canonical morphism of the square. -/
@[simp]
lemma relativeDifferentialsBaseChangeIso_hom (H : IsPullback g' f' f g) :
    H.relativeDifferentialsBaseChangeIso.hom = H.toCommSq.relativeDifferentialsPullbackHom :=
  (rfl)

/-- Over an open `V ≤ g'⁻¹ U`, the inverse of the base-change isomorphism of a cartesian square
sends the differential of the pullback of `a` to `V` to the pullback of `d a` to `V`. -/
@[simp]
theorem relativeDifferentialsBaseChangeIso_inv_app_d_appLE (H : IsPullback g' f' f g)
    (U : X.Opens) (V : X'.Opens) (hV : V ≤ g' ⁻¹ᵁ U) (a : Γ(X, U)) :
    H.relativeDifferentialsBaseChangeIso.inv.app V
        (f'.universalDerivation.d (X := .op V) (g'.appLE U V hV a)) =
      g'.pullbackSectionsLE f.relativeDifferentials U V hV
        (f.universalDerivation.d (X := .op U) a) := by
  rw [← H.toCommSq.relativeDifferentialsPullbackHom_app_pullbackSectionsLE_d U V hV a,
    ← H.relativeDifferentialsBaseChangeIso_hom, Iso.modules_hom_inv_id_app_apply]

/-- Over `g'⁻¹ U`, the inverse of the base-change isomorphism of a cartesian square sends
`d (g'^♯ a)` to the pullback of `d a`. -/
@[simp]
theorem relativeDifferentialsBaseChangeIso_inv_app_d (H : IsPullback g' f' f g)
    (U : X.Opens) (a : Γ(X, U)) :
    H.relativeDifferentialsBaseChangeIso.inv.app (g' ⁻¹ᵁ U)
        (f'.universalDerivation.d (X := .op (g' ⁻¹ᵁ U)) (g'.app U a)) =
      g'.pullbackSections f.relativeDifferentials U (f.universalDerivation.d (X := .op U) a) := by
  -- `simp` cannot use `pullbackSectionsLE_self`, since `d a` is typed as a section of `.val`.
  simpa only [Scheme.Hom.appLE_eq_app] using
    (H.relativeDifferentialsBaseChangeIso_inv_app_d_appLE U (g' ⁻¹ᵁ U) le_rfl a).trans
      (g'.pullbackSectionsLE_self f.relativeDifferentials U _)

end CategoryTheory.IsPullback

namespace CategoryTheory.CommSq

/-- The canonical map on relative differentials is natural with respect to base change along a
morphism of the total spaces, for two commutative squares over arbitrary base squares. -/
theorem relativeDifferentialsPullbackHom_baseChange
    {S S' T T' X X' Y Y' : Scheme.{u}} {g : S' ⟶ S} {b : S ⟶ T} {b' : S' ⟶ T'}
    {h : T' ⟶ T}
    {qX : X ⟶ S} {qX' : X' ⟶ S'} {p : X' ⟶ X} (hp : CommSq p qX' qX g)
    {qY : Y ⟶ T} {qY' : Y' ⟶ T'} {q : Y' ⟶ Y} (hq : CommSq q qY' qY h)
    {f : X ⟶ Y} {f' : X' ⟶ Y'} (hf : p ≫ f = f' ≫ q)
    (hleft : CommSq f qX qY b) (hleft' : CommSq f' qX' qY' b') :
    (Scheme.Modules.pullback p).map hleft.relativeDifferentialsPullbackHom ≫
        hp.relativeDifferentialsPullbackHom =
      (Scheme.Modules.pullbackComp p f).hom.app qY.relativeDifferentials ≫
        ((Scheme.Modules.pullbackCongr hf).hom.app qY.relativeDifferentials ≫
          (Scheme.Modules.pullbackComp f' q).inv.app qY.relativeDifferentials ≫
          (Scheme.Modules.pullback f').map hq.relativeDifferentialsPullbackHom ≫
          hleft'.relativeDifferentialsPullbackHom) := by
  have hL := relativeDifferentialsPullbackHom_comp (sq₁ := hp) (sq₂ := hleft)
  have hR := relativeDifferentialsPullbackHom_comp (sq₁ := hleft') (sq₂ := hq)
  have hc := relativeDifferentialsPullbackHom_congr
    (sq₁ := hp.horiz_comp hleft) (sq₂ := hleft'.horiz_comp hq) hf
  calc (Scheme.Modules.pullback p).map hleft.relativeDifferentialsPullbackHom ≫
        hp.relativeDifferentialsPullbackHom
      = (Scheme.Modules.pullbackComp p f).hom.app qY.relativeDifferentials ≫
          ((Scheme.Modules.pullbackComp p f).inv.app qY.relativeDifferentials ≫
            (Scheme.Modules.pullback p).map hleft.relativeDifferentialsPullbackHom ≫
            hp.relativeDifferentialsPullbackHom) := by
          simp only [Iso.hom_inv_id_app_assoc]
    _ = (Scheme.Modules.pullbackComp p f).hom.app qY.relativeDifferentials ≫
          (hp.horiz_comp hleft).relativeDifferentialsPullbackHom := by rw [hL]
    _ = (Scheme.Modules.pullbackComp p f).hom.app qY.relativeDifferentials ≫
          ((Scheme.Modules.pullbackCongr hf).hom.app qY.relativeDifferentials ≫
            (hleft'.horiz_comp hq).relativeDifferentialsPullbackHom) := by rw [hc]
    _ = _ := by rw [hR]

end CategoryTheory.CommSq

end
