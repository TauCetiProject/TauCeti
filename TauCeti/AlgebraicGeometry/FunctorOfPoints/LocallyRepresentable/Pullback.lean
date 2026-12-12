/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FunctorOfPoints.LocallyRepresentable.Subfunctor
import TauCeti.CategoryTheory.MorphismProperty.Representable.Basic
import TauCeti.CategoryTheory.Subfunctor.Pullback

/-!
# Fibre products of FOP schemes

Let `R` be a commutative ring. This file shows that FOP schemes over `R`, the Zariski sheaves on the
algebraic affine site `(CommAlgCat R)ᵒᵖ` with an open cover by representable subfunctors, are
closed under fibre products: for morphisms `f : F ⟶ H` and `g : G ⟶ H` of FOP schemes, the
pullback `F ×_H G`, computed pointwise as presheaves, is again a FOP scheme.

The affine case is the computation `h_A ×_(h_C) h_B ≅ h_(A ⊗_C B)`: the algebraic affine site has
pullbacks, given by pushouts of algebras, and the Yoneda embedding preserves them. The general case
reduces to it by locality of FOP schemes for open covers. An open cover `U` of `F` pulls back to an
open cover of `F ×_H G` whose members are the fibre products `U i ×_H G`. Covering first `F` and
then `G` by affine charts settles the case of an affine base `H`. For a general base, the preimages
of an affine open `W ⊆ H` in `F` and `G` are FOP schemes over the affine `W`, and since `W ⟶ H` is
a monomorphism their fibre product over `W` is their fibre product over `H`.

## Main results

* `TauCeti.FunctorOfPoints.IsLocallyRepresentable.of_isPullback`: in a pullback square of
  presheaves on the affine site whose other three corners are FOP schemes, the fourth corner is a
  FOP scheme.
* `TauCeti.FunctorOfPoints.isLocallyRepresentable_pullback`: the chosen pullback `F ×_H G` of
  morphisms of FOP schemes is a FOP scheme.
* The category `TauCeti.FunctorOfPoints.LocallyRepresentable R` of FOP schemes has pullbacks, and
  they are computed as pullbacks of presheaves: FOP schemes are closed under pullbacks of Zariski
  sheaves.

## References

* M. Demazure, P. Gabriel, *Groupes algébriques I*, Chapitre I, §1 (schemes as functors).
* D. Eisenbud, J. Harris, *The Geometry of Schemes*, Chapter VI.1 (the functor of points).
-/

public section

open CategoryTheory Limits Opposite TauCeti.CommAlgCat Subfunctor

universe u

namespace TauCeti.FunctorOfPoints

variable {R : Type u} [CommRing R] {P F G H : (CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Type u}
  {fst : P ⟶ F} {snd : P ⟶ G} {f : F ⟶ H} {g : G ⟶ H}

/-- Locality on the first factor: if `U` is an open cover of `F` and each fibre product
`U i ×_H G` is a FOP scheme, then so is `F ×_H G`. -/
private theorem isLocallyRepresentable_of_isPullback_of_cover (h : IsPullback fst snd f g)
    (hF : Presheaf.IsSheaf (zariskiTopology R) F) (hG : Presheaf.IsSheaf (zariskiTopology R) G)
    (hH : Presheaf.IsSheaf (zariskiTopology R) H) {ι : Type u} {U : ι → Subfunctor F}
    (hU : ∀ i, IsOpenSubfunctor (U i)) (hcov : JointlySurjectiveZariski U)
    (hUG : ∀ i {P' : (CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Type u} (fst' : P' ⟶ (U i).toFunctor)
      (snd' : P' ⟶ G), IsPullback fst' snd' ((U i).ι ≫ f) g → IsLocallyRepresentable P') :
    IsLocallyRepresentable P := by
  refine .of_jointlySurjectiveZariski (U := fun i ↦ (U i).preimage fst)
    (ObjectProperty.prop_of_isLimit (Presheaf.IsSheaf (zariskiTopology R) (A := Type u))
      h.isLimit ?_) (fun i ↦ (hU i).preimage fst)
    (fun i ↦ hUG i _ _ (((U i).isPullback_fromPreimage fst).flip.paste_vert h))
    (hcov.preimage fst)
  rintro (_ | _ | _) <;> assumption

/-- A pullback of representable functors over a representable functor is a FOP scheme. -/
private theorem isLocallyRepresentable_of_isPullback_of_isRepresentable
    (h : IsPullback fst snd f g) [F.IsRepresentable] [G.IsRepresentable] [H.IsRepresentable] :
    IsLocallyRepresentable P :=
  have := Functor.relativelyRepresentable.isRepresentable_of_isPullback h
    (Functor.relativelyRepresentable.of_isRepresentable f)
  isLocallyRepresentable_of_isRepresentable P

/-- A pullback of a FOP scheme and a representable functor over a representable functor is a FOP
scheme: cover the FOP scheme by affine charts. -/
private theorem isLocallyRepresentable_of_isPullback_of_isRepresentable_right
    (h : IsPullback fst snd f g) (hF : IsLocallyRepresentable F) [G.IsRepresentable]
    [H.IsRepresentable] : IsLocallyRepresentable P := by
  obtain ⟨ι, U, hUo, hUr, hUc⟩ := hF.exists_cover
  refine isLocallyRepresentable_of_isPullback_of_cover h hF.isSheaf
    (isLocallyRepresentable_of_isRepresentable G).isSheaf
    (isLocallyRepresentable_of_isRepresentable H).isSheaf hUo hUc fun i _ _ _ h' ↦ ?_
  have := hUr i
  exact isLocallyRepresentable_of_isPullback_of_isRepresentable h'

/-- A pullback of two FOP schemes over a representable functor is a FOP scheme: cover the second
factor by affine charts. -/
private theorem isLocallyRepresentable_of_isPullback_of_isRepresentable_base
    (h : IsPullback fst snd f g) (hF : IsLocallyRepresentable F) (hG : IsLocallyRepresentable G)
    [H.IsRepresentable] : IsLocallyRepresentable P := by
  obtain ⟨ι, V, hVo, hVr, hVc⟩ := hG.exists_cover
  refine isLocallyRepresentable_of_isPullback_of_cover h.flip hG.isSheaf hF.isSheaf
    (isLocallyRepresentable_of_isRepresentable H).isSheaf hVo hVc fun i _ _ _ h' ↦ ?_
  have := hVr i
  exact isLocallyRepresentable_of_isPullback_of_isRepresentable_right h'.flip hF

/-- In a pullback square of presheaves on the affine site, if the two factors `F`, `G` and the
base `H` are FOP schemes then so is the fibre product `P = F ×_H G`. -/
theorem IsLocallyRepresentable.of_isPullback (h : IsPullback fst snd f g)
    (hF : IsLocallyRepresentable F) (hG : IsLocallyRepresentable G)
    (hH : IsLocallyRepresentable H) : IsLocallyRepresentable P := by
  obtain ⟨ι, W, hWo, hWr, hWc⟩ := hH.exists_cover
  -- Cover `F` by the preimages of the affine charts `W k` of `H`.
  refine isLocallyRepresentable_of_isPullback_of_cover h hF.isSheaf hG.isSheaf hH.isSheaf
    (fun k ↦ (hWo k).preimage f) (hWc.preimage f) fun k P' fst' snd' h' ↦ ?_
  have := hWr k
  -- The fibre product of `(W k).preimage f` and `G` over `H` is the fibre product of the
  -- preimages of `W k` in `F` and `G` over `W k`.
  have t := ((W k).isPullback_fromPreimage g).flip
  rw [← fromPreimage_ι] at h'
  let a : P' ⟶ ((W k).preimage g).toFunctor :=
    t.lift (fst' ≫ (W k).fromPreimage f) snd' (by simpa using h'.w)
  refine isLocallyRepresentable_of_isPullback_of_isRepresentable_base
    (IsPullback.of_bot (h₁₁ := fst') (v₁₁ := a) (by simpa [a] using h') (t.lift_fst ..).symm t)
    ((hWo k).preimage f |>.isLocallyRepresentable hF)
    ((hWo k).preimage g |>.isLocallyRepresentable hG)

/-- The fibre product `F ×_H G` of morphisms of FOP schemes is a FOP scheme. -/
theorem isLocallyRepresentable_pullback (f : F ⟶ H) (g : G ⟶ H) (hF : IsLocallyRepresentable F)
    (hG : IsLocallyRepresentable G) (hH : IsLocallyRepresentable H) :
    IsLocallyRepresentable (pullback f g) :=
  .of_isPullback (IsPullback.of_hasPullback f g) hF hG hH

/-- FOP schemes are closed under pullbacks in the category of Zariski sheaves. Hence the category
`LocallyRepresentable R` of FOP schemes has pullbacks, and the forgetful functor
`LocallyRepresentable.toPresheaf R` preserves them. -/
instance : ObjectProperty.IsClosedUnderLimitsOfShape
    (fun F : Sheaf (zariskiTopology R) (Type u) ↦ IsLocallyRepresentable F.obj) WalkingCospan where
  limitsOfShape_le := by
    rintro X ⟨p⟩
    have h := IsPullback.of_isLimit (((IsLimit.postcomposeHomEquiv (diagramIsoCospan _) _).symm
      p.isLimit).ofIsoLimit (PullbackCone.isoMk _))
    exact .of_isPullback (h.map (sheafToPresheaf _ _)) (p.prop_diag_obj _) (p.prop_diag_obj _)
      (p.prop_diag_obj _)

end TauCeti.FunctorOfPoints
