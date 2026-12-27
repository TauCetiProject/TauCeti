/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Translation
import TauCeti.AlgebraicGeometry.EllipticCurve.SpreadingOut
import TauCeti.AlgebraicGeometry.Limits.Affine.Localization
import TauCeti.AlgebraicGeometry.Limits.Finite.Presentation

/-!
# Spreading out Weierstrass models from the local rings of the base

Let `π : X ⟶ S` be a morphism of finite presentation with a section `s`. If the base change of `X`
to the local ring `𝒪_{S,p}` at a point `p` is the projective model of an elliptic Weierstrass
equation, then the same holds over an affine open neighbourhood of `p`, by an isomorphism that sends
`s` to the origin `[0 : 1 : 0]`. So if `X` has an elliptic Weierstrass model over every local ring
of `S`, then `X` with the origin `s` is an elliptic curve over `S`.

The models over the local rings are not required to respect `s`, and no compatibility between the
models at different points is assumed.

## Main results

* `TauCeti.AlgebraicGeometry.exists_pointedWeierstrassChart_of_isPullback_fromSpecStalk`: an
  elliptic Weierstrass model over `𝒪_{S,p}` extends to a pointed Weierstrass chart around `p`.
* `TauCeti.AlgebraicGeometry.nonempty_pointedWeierstrassAtlas_of_forall_isPullback_fromSpecStalk`:
  elliptic Weierstrass models over all the local rings of `S` give a pointed Weierstrass atlas.

## Implementation notes

`Spec 𝒪_{S,p}` is the limit of the principal open neighbourhoods of `p` in an affine open
(`AlgebraicGeometry.IsAffineOpen.specStalkConeIsLimit`). The equation descends to one of them by
`WeierstrassCurve.exists_map_localizationAwayRingCocone_eq`, and the isomorphism of `X` with the
projective model by `CategoryTheory.Limits.IsLimit.exists_iso_pullback_of_iso`. Over that
neighbourhood `WeierstrassCurve.exists_pointed_iso_projModel_of_iso` moves `s` to the origin by a
translation.

## References

* The Stacks Project, Lemma 32.10.1 ([Tag 01ZM](https://stacks.math.columbia.edu/tag/01ZM)) and
  Lemma 32.8.11 ([Tag 081E](https://stacks.math.columbia.edu/tag/081E)), for the descent of
  morphisms and isomorphisms along limits.
* The Stacks Project, Lemma 32.20.3 ([Tag 0BQ5](https://stacks.math.columbia.edu/tag/0BQ5)), for
  spreading out from a local scheme.
-/

public section

open CategoryTheory Limits AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry

variable {X S : Scheme.{u}} {π : X ⟶ S} [QuasiCompact π] [QuasiSeparated π]
  [LocallyOfFinitePresentation π] {s : S ⟶ X} (hs : s ≫ π = 𝟙 S)

include hs

/-- **Weierstrass models spread out from a local ring of the base.** Let `π : X ⟶ S` be a morphism
of finite presentation with a section `s`, and let `p` be a point of `S`. If the base change of `X`
to `Spec 𝒪_{S,p}` is the projective model of an elliptic Weierstrass equation, then `π` has a
pointed Weierstrass chart whose image contains `p`. The model over `𝒪_{S,p}` need not send `s` to
the origin. -/
theorem exists_pointedWeierstrassChart_of_isPullback_fromSpecStalk {p : S}
    {W : WeierstrassCurve (S.presheaf.stalk p)} [W.IsElliptic] {k : W.projModel ⟶ X}
    (hk : IsPullback k W.projModelOver π (S.fromSpecStalk p)) :
    ∃ C : PointedWeierstrassChart π s, p ∈ C.baseMap.opensRange := by
  obtain ⟨A, (hA : IsAffineOpen A), hpA, -⟩ :=
    TopologicalSpace.Opens.isBasis_iff_nbhd.mp S.isBasis_affineOpens (U := ⊤) (x := p) trivial
  -- `Spec 𝒪_{S,p}` is the limit of the principal open neighbourhoods `D j` of `p` in `A`.
  let M := (hA.primeIdealOf ⟨p, hpA⟩).asIdeal.primeCompl
  let := TopCat.Presheaf.algebra_section_stalk S.presheaf ⟨p, hpA⟩
  have : IsLocalization M (S.presheaf.stalk p) := hA.isLocalization_stalk ⟨p, hpA⟩
  let D := hA.specStalkDiagram hpA
  let c := hA.specStalkCone hpA
  let g := hA.specStalkDiagramι hpA
  -- The equation is defined over some `D i`, and the isomorphism descends to some `D j`.
  obtain ⟨i₀, W₀, _, rfl⟩ := W.exists_map_localizationAwayRingCocone_eq M
  let i : (Finset M)ᵒᵖ := .op i₀
  let π₀ := pullback.snd π (g i)
  rw [← hA.specStalkCone_π_app_specStalkDiagramι hpA i] at hk
  have hk₀ := hk.of_right' (.of_hasPullback π (g i))
  have hW₀ : IsPullback _ _ W₀.projModelOver (c.π.app i) := W₀.isPullback_projModelBaseChange _
  obtain ⟨j, a, β, hβ, -⟩ := (hA.specStalkConeIsLimit hpA).exists_iso_pullback_of_iso
    (hk₀.flip.isoPullback.symm ≪≫ hW₀.flip.isoPullback) (by
      rw [Iso.trans_hom, Category.assoc, hW₀.flip.isoPullback_hom_fst]
      exact hk₀.flip.isoPullback_inv_fst)
  -- Over the stage `D j` the family is the projective model of the equation `W₁`.
  let W₁ := W₀.map (M.localizationAwayDiagram.map a.unop).hom.toRingHom
  have hW₁ : IsPullback _ W₁.projModelOver W₀.projModelOver (D.map a) :=
    W₀.isPullback_projModelBaseChange _
  have hX : IsPullback (pullback.snd (D.map a) π₀ ≫ pullback.fst π (g i)) (pullback.fst _ _) π
      (g j) := by
    have h := (IsPullback.of_hasPullback (D.map a) π₀).flip.paste_horiz (.of_hasPullback π (g i))
    rw [hA.specStalkDiagram_map_specStalkDiagramι hpA a] at h
    exact h
  let e : pullback (D.map a) π₀ ≅ W₁.projModel := β ≪≫ hW₁.flip.isoPullback.symm
  have he : e.hom ≫ W₁.projModelOver = pullback.fst _ _ := by
    rw [Iso.trans_hom, Category.assoc, Iso.symm_hom, hW₁.flip.isoPullback_inv_fst, hβ]
  have hs' : hX.lift (g j ≫ s) (𝟙 _) (by simp [hs]) ≫ pullback.fst _ _ = 𝟙 _ := hX.lift_snd ..
  -- A translation moves the section `s` to the origin of the model.
  obtain ⟨t, ht, hst⟩ := W₁.exists_pointed_iso_projModel_of_iso _ _ hs' e he
  refine ⟨.ofIsPullback (g j) W₁ (t.inv ≫ pullback.snd _ _ ≫ pullback.fst _ _)
    (hX.of_iso t (.refl _) (.refl _) (.refl _) (by simp) (by simp [ht]) (by simp) (by simp)) ?_,
    hA.mem_opensRange_specStalkDiagramι hpA j⟩
  rw [← hst, Category.assoc, t.hom_inv_id_assoc, hX.lift_fst]

/-- A morphism `π : X ⟶ S` of finite presentation with a section `s` has a pointed Weierstrass atlas
if its base change to `Spec 𝒪_{S,p}` is the projective model of an elliptic Weierstrass equation for
every point `p` of `S`. -/
theorem nonempty_pointedWeierstrassAtlas_of_forall_isPullback_fromSpecStalk
    (h : ∀ p : S, ∃ (W : WeierstrassCurve (S.presheaf.stalk p)) (_ : W.IsElliptic)
      (k : W.projModel ⟶ X), IsPullback k W.projModelOver π (S.fromSpecStalk p)) :
    Nonempty (PointedWeierstrassAtlas π s) := by
  choose W _ k hk using h
  choose C hC using fun p ↦
    exists_pointedWeierstrassChart_of_isPullback_fromSpecStalk hs (hk p)
  exact ⟨{ index := S, chart := C, covers p := ⟨p, Scheme.Hom.mem_opensRange.mp (hC p)⟩ }⟩

end TauCeti.AlgebraicGeometry
