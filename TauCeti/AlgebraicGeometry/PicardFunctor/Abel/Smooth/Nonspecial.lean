/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.PicardFunctor.Abel.Represented
import TauCeti.AlgebraicGeometry.Cohomology.Fiber.BaseChange
import TauCeti.AlgebraicGeometry.Descent.Fppf
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Pullback
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.NoetherianLifting
import TauCeti.AlgebraicGeometry.Morphisms.Thickening
import TauCeti.AlgebraicGeometry.PicardFunctor.Abel.Smooth.DivisorLift
import TauCeti.AlgebraicGeometry.PicardFunctor.FinitePresentation
import TauCeti.AlgebraicGeometry.PicardFunctor.FppfLocal
import TauCeti.AlgebraicGeometry.PicardFunctor.FpqcLocalKernel

/-!
# The Abel map is smooth where the first cohomology vanishes

Let `f : X ⟶ S` be a smooth proper family of geometrically connected curves over a locally
Noetherian base, preserving global functions after every base change, and let `D` and `P` represent
the functors `Divᵈ` and `Picᵈ` of `f`. The Abel map `D ⟶ P` sends an effective divisor `E` to the
class of `𝒪(E)`. We prove that it is smooth on every open subscheme `W` of `D` whose points
classify divisors `E` with `H¹(𝒪(E)) = 0` on every residue fibre.

The proof is by infinitesimal lifting. After an fppf base change the universal class on `P` is
given by a line bundle `L`, and a divisor in the class of `L` over a square-zero thickening is a
section of `L`, which lifts because `H⁰` commutes with base change where `H¹` vanishes. Smoothness
descends along the fppf cover. No section of `f` is assumed.

## Main definitions

* `TauCeti.AlgebraicGeometry.IsAbelNonspecial`: the divisors classified by `W` have vanishing
  first cohomology on all residue fibres.

## Main results

* `TauCeti.AlgebraicGeometry.abelMap_app_eq_of_comp_abelMorphismOfDegree_eq`: two divisors with the
  same image in `P` have the same class in `Pic(X_T) / Pic(T)`.
* `TauCeti.AlgebraicGeometry.IsAbelNonspecial.smooth_comp_abelMorphismOfDegree_left`: the Abel map
  is smooth on the nonspecial open.

## References

* [Stacks Project, Lemma 44.6.7](https://stacks.math.columbia.edu/tag/0BA0).
* S. Kleiman, *The Picard scheme*, in *Fundamental Algebraic Geometry: Grothendieck's FGA
  Explained*, Definition 9.4.6 (the Abel map).
-/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TopologicalSpace
open TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace TauCeti.AlgebraicGeometry

variable {S X : Scheme.{u}} (f : X ⟶ S)

/-- The class of `𝒪(D)` on `X_T`. -/
private noncomputable def divisorBundleClass {T : Over S}
    (D : (relativeEffectiveCartierSubfunctor f).toFunctor.obj (op T)) :
    LineBundleClass (pullback T.hom f) :=
  (LineBundleClass.mk ((mem_relativeEffectiveCartierSubfunctor_obj_iff f).mp
    D.property).isEffectiveCartier.toInvertibleSheaf)⁻¹

private theorem abelMap_app_eq_mk_divisorBundleClass {T : Over S}
    (D : (relativeEffectiveCartierSubfunctor f).toFunctor.obj (op T)) :
    (abelMap f).app (op T) (ULift.up D) =
      (QuotientGroup.mk (divisorBundleClass f D) : (relativePicardPresheaf f).obj (op T)) :=
  abelMap_app_apply f D

private theorem pullback_divisorBundleClass {T T' : Over S} (i : T' ⟶ T)
    (D : (relativeEffectiveCartierSubfunctor f).toFunctor.obj (op T)) :
    LineBundleClass.pullback ((Over.pullback f).map i).left (divisorBundleClass f D) =
      divisorBundleClass f ((relativeEffectiveCartierSubfunctor f).toFunctor.map i.op D) := by
  have hD := ((mem_relativeEffectiveCartierSubfunctor_obj_iff f).mp D.property).isEffectiveCartier
  have hD' := ((mem_relativeEffectiveCartierSubfunctor_obj_iff f).mp
    ((relativeEffectiveCartierSubfunctor f).toFunctor.map i.op D).property).isEffectiveCartier
  rw [divisorBundleClass, divisorBundleClass, LineBundleClass.pullback_inv]
  exact congrArg (·⁻¹)
    (Scheme.IdealSheafData.IsEffectiveCartier.pullback_mk_toInvertibleSheaf hD hD')

private theorem pullback_overPullback_map_comp {T T' T'' : Over S} (i : T'' ⟶ T') (i' : T' ⟶ T)
    (c : LineBundleClass (pullback T.hom f)) :
    LineBundleClass.pullback ((Over.pullback f).map (i ≫ i')).left c =
      LineBundleClass.pullback ((Over.pullback f).map i).left
        (LineBundleClass.pullback ((Over.pullback f).map i').left c) := by
  rw [Functor.map_comp, Over.comp_left, LineBundleClass.pullback_comp]

variable [IsProper f] [SmoothOfRelativeDimension 1 f] [GeometricallyConnected f] {d : ℕ}
  {D P W : Over S} (rD : (relativeEffectiveCartierDegreeSubfunctor f d).toFunctor.RepresentableBy D)
  (rP : (relativePicardDegreeFppfSubfunctor f d).toFunctor.RepresentableBy P) (j : W ⟶ D)

/-- The represented Abel morphism sends the point classifying a divisor `E` to the image of the
class of `𝒪(E)` in the Picard sheaf. -/
private theorem homEquiv_comp_abelMorphismOfDegree_val {T : Over S} (q : T ⟶ D) :
    (rP.homEquiv (q ≫ abelMorphismOfDegree f rD rP)).val =
      (relativePicardToFppfSheaf f).app (op T) (relativePicardAddPresheafMk f (op T)
        (divisorBundleClass f (rD.homEquiv q).val)) := by
  rw [homEquiv_comp_abelMorphismOfDegree, ← relativePicardToFppfSheafOfMul_app_mk]
  exact (abelMapOfDegreeToPicardDegreeFppf_app_val f (rD.homEquiv q)).trans
    (congrArg _ (abelMap_app_eq_mk_divisorBundleClass f _))

include rP in
/-- If `f` preserves global functions after every base change, then two divisors with the same image
under the represented Abel morphism have the same class in `Pic(X_T) / Pic(T)`, and not only in the
fppf Picard sheaf. No section of `f` is assumed. -/
theorem abelMap_app_eq_of_comp_abelMorphismOfDegree_eq
    (hΓ : ∀ T : Over S, Function.Bijective (pullback.fst T.hom f).appTop) {T : Over S}
    {a b : T ⟶ D} (h : a ≫ abelMorphismOfDegree f rD rP = b ≫ abelMorphismOfDegree f rD rP) :
    (abelMap f).app (op T) (ULift.up (rD.homEquiv a).val) =
      (abelMap f).app (op T) (ULift.up (rD.homEquiv b).val) := by
  rw [abelMap_app_eq_mk_divisorBundleClass, abelMap_app_eq_mk_divisorBundleClass]
  refine (relativePicardAddPresheafMk_eq_iff f (op T) _ _).mp ?_
  apply relativePicardToFppfSheaf_app_injective_of_bijective_appTop f (T := T)
    (fun r ↦ hΓ (Over.mk (r ≫ T.hom)))
  rw [← homEquiv_comp_abelMorphismOfDegree_val f rD rP,
    ← homEquiv_comp_abelMorphismOfDegree_val f rD rP, h]

/-- Every line bundle in the Abel class of a divisor classified by a point of `W` has vanishing
first cohomology on all residue fibres. -/
def IsAbelNonspecial : Prop :=
  ∀ {T : Over S} (a : T ⟶ W) (L : InvertibleSheaf (pullback T.hom f)),
    (abelMap f).app (op T) (ULift.up (rD.homEquiv (a ≫ j)).val) =
        (QuotientGroup.mk (LineBundleClass.mk L) : (relativePicardPresheaf f).obj (op T)) →
      ∀ t : T.left, Subsingleton (Cohomology
        ((Scheme.Modules.pullback ((pullback.fst T.hom f).fiberι t)).obj L.obj) 1)

omit [GeometricallyConnected f] in
/-- The defining property of `IsAbelNonspecial`. -/
theorem isAbelNonspecial_iff : IsAbelNonspecial f rD j ↔
    ∀ {T : Over S} (a : T ⟶ W) (L : InvertibleSheaf (pullback T.hom f)),
      (abelMap f).app (op T) (ULift.up (rD.homEquiv (a ≫ j)).val) =
          (QuotientGroup.mk (LineBundleClass.mk L) : (relativePicardPresheaf f).obj (op T)) →
        ∀ t : T.left, Subsingleton (Cohomology
          ((Scheme.Modules.pullback ((pullback.fst T.hom f).fiberι t)).obj L.obj) 1) :=
  Iff.rfl

variable {f rD j} in
/-- The lifting property of the Abel map over the nonspecial open `W`, for a line bundle given on
the family over `Spec B`. -/
private theorem IsAbelNonspecial.exists_lift [IsOpenImmersion j.left]
    (hj : IsAbelNonspecial f rD j) {B B₀ : CommRingCat.{u}} [IsNoetherianRing B] (φ : B ⟶ B₀)
    (hφ : Function.Surjective φ.hom) (hφ' : Function.Surjective (Spec.map φ))
    (h : Spec B ⟶ S) (L : InvertibleSheaf (pullback h f)) (b : Over.mk (Spec.map φ ≫ h) ⟶ W)
    (hb : divisorBundleClass f (rD.homEquiv (b ≫ j)).val = LineBundleClass.pullback
      ((Over.pullback f).map
        (Over.homMk (Spec.map φ) : Over.mk (Spec.map φ ≫ h) ⟶ Over.mk h)).left
          (LineBundleClass.mk L)) :
    ∃ l : Over.mk h ⟶ W, (Over.homMk (Spec.map φ) : Over.mk (Spec.map φ ≫ h) ⟶ Over.mk h) ≫ l = b ∧
      (QuotientGroup.mk (divisorBundleClass f (rD.homEquiv (l ≫ j)).val) :
        (relativePicardPresheaf f).obj (op (Over.mk h))) =
          QuotientGroup.mk (LineBundleClass.mk L) := by
  let i : Over.mk (Spec.map φ ≫ h) ⟶ Over.mk h := Over.homMk (Spec.map φ)
  let g := ((Over.pullback f).map i).left
  have H : IsPullback g (pullback.fst (Spec.map φ ≫ h) f) (pullback.fst h f) (Spec.map φ) :=
    Over.isPullback_pullback_map_left f i
  have hL (p : Spec B) : Subsingleton (Cohomology
      ((Scheme.Modules.pullback ((pullback.fst h f).fiberι p)).obj L.obj) 1) := by
    obtain ⟨q, rfl⟩ := hφ' p
    rw [← H.subsingleton_cohomology_fiber_baseChange_iff L.obj 1 q]
    have := hj b ((InvertibleSheaf.pullback g).obj L) (by
      rw [abelMap_app_eq_mk_divisorBundleClass, hb, LineBundleClass.pullback_mk]) q
    rwa [InvertibleSheaf.pullback_obj_obj] at this
  obtain ⟨E, hE, hEL⟩ := exists_map_eq_and_abelMap_app_eq_of_surjective f φ hφ hφ' h L hL
    (rD.homEquiv (b ≫ j)) hb
  -- The lift of the divisor is a point of `D`, which lands in the open `W` since `b` does.
  let e : Over.mk h ⟶ D := rD.homEquiv.symm E
  have he : i ≫ e = b ≫ j := rD.homEquiv.injective (by
    rw [rD.homEquiv_comp, Equiv.apply_symm_apply]
    exact hE)
  have hrange : Set.range e.left ⊆ Set.range j.left := by
    rintro _ ⟨y, rfl⟩
    obtain ⟨z, rfl⟩ := hφ' y
    refine ⟨b.left z, ?_⟩
    have := congrArg (fun m ↦ m.left z) he
    simpa [i] using this.symm
  let l : Over.mk h ⟶ W := Over.homMk (IsOpenImmersion.lift j.left e.left hrange) (by
    rw [← Over.w j, IsOpenImmersion.lift_fac_assoc, Over.w e])
  have hl : l ≫ j = e := by
    ext1
    simp [l, IsOpenImmersion.lift_fac]
  refine ⟨l, ?_, ?_⟩
  · have : i ≫ l = b := by
      ext1
      rw [← cancel_mono j.left, ← Over.comp_left, ← Over.comp_left, Category.assoc, hl, he]
    exact this
  · rw [hl, Equiv.apply_symm_apply, ← abelMap_app_eq_mk_divisorBundleClass]
    exact hEL

omit [IsProper f] [SmoothOfRelativeDimension 1 f] [GeometricallyConnected f] in
/-- If the Picard section classified by `u : U ⟶ P` is the class of a line bundle `c`, then the one
classified by `t ≫ u` is the class of the pullback of `c`. -/
private theorem homEquiv_comp_val_of_eq {U T : Over S} (u : U ⟶ P)
    {c : LineBundleClass (pullback U.hom f)}
    (hc : (relativePicardToFppfSheaf f).app (op U) (relativePicardAddPresheafMk f (op U) c) =
      (rP.homEquiv u).val) (t : T ⟶ U) :
    (rP.homEquiv (t ≫ u)).val =
      (relativePicardToFppfSheaf f).app (op T) (relativePicardAddPresheafMk f (op T)
        (LineBundleClass.pullback ((Over.pullback f).map t).left c)) := by
  rw [rP.homEquiv_comp]
  exact (congrArg ((relativePicardFppfSheaf f).obj.map t.op) hc.symm).trans
    (relativePicardFppfSheaf_map_toFppfSheaf_mk f t _)

variable {f rD j} in
/-- The base change of the Abel map on the nonspecial open `W` to a locally Noetherian test scheme
over which the universal Picard class is represented by a line bundle is smooth. -/
private theorem IsAbelNonspecial.smooth_pullback_snd [IsOpenImmersion j.left]
    [LocallyOfFinitePresentation (j ≫ abelMorphismOfDegree f rD rP).left]
    (hΓ : ∀ T : Over S, Function.Bijective (pullback.fst T.hom f).appTop)
    (hj : IsAbelNonspecial f rD j) {U : Over S} [IsLocallyNoetherian U.left] (u : U ⟶ P)
    (L : InvertibleSheaf (pullback U.hom f))
    (hL : (relativePicardToFppfSheaf f).app (op U)
      (relativePicardAddPresheafMk f (op U) (LineBundleClass.mk L)) = (rP.homEquiv u).val) :
    Smooth (pullback.snd (j ≫ abelMorphismOfDegree f rD rP).left u.left) := by
  let q := j ≫ abelMorphismOfDegree f rD rP
  let Y : Over S := Over.mk (pullback.snd q.left u.left ≫ U.hom)
  let p₂ : Y ⟶ U := Over.homMk (pullback.snd q.left u.left)
  let p₁ : Y ⟶ W := Over.homMk (pullback.fst q.left u.left) (by
    rw [← Over.w q, pullback.condition_assoc, Over.w u]
    rfl)
  have hp : p₁ ≫ q = p₂ ≫ u := by
    ext1
    exact pullback.condition
  have hE : (QuotientGroup.mk (divisorBundleClass f (rD.homEquiv (p₁ ≫ j)).val) :
      (relativePicardPresheaf f).obj (op Y)) = QuotientGroup.mk
        (LineBundleClass.pullback ((Over.pullback f).map p₂).left (LineBundleClass.mk L)) := by
    rw [← relativePicardAddPresheafMk_eq_iff]
    apply relativePicardToFppfSheaf_app_injective_of_bijective_appTop f (T := Y)
      (fun r ↦ hΓ (Over.mk (r ≫ Y.hom)))
    rw [← homEquiv_comp_abelMorphismOfDegree_val f rD rP, Category.assoc, hp,
      homEquiv_comp_val_of_eq f rP u hL]
  refine smooth_of_exists_lift_of_isLocallyNoetherian _ fun x ↦ ?_
  -- Near `x` the two line-bundle classes agree on the nose.
  obtain ⟨V, hxV, hV⟩ := exists_opens_pullback_eq_of_relativePicardPresheaf_map_mk_eq f
    (T := Y) (t := x) (U := ⊤) (Opens.mem_top _)
    (congrArg ((relativePicardPresheaf f).map (Over.homMk _).op) hE)
  refine ⟨V, hxV, fun B B₀ _ φ hφ hφ2 a h hah ↦ ?_⟩
  have hφ' : Function.Surjective (Spec.map φ) :=
    (IsFirstOrderThickening.SpecMap_of_ker_sq_eq_bot hφ hφ2).isThickening.surj
  let hB : Spec B ⟶ S := h ≫ U.hom
  let i : Over.mk (Spec.map φ ≫ hB) ⟶ Over.mk hB := Over.homMk (Spec.map φ)
  let t : Over.mk hB ⟶ U := Over.homMk h
  let v : Over.mk (V.ι ≫ Y.hom) ⟶ Y := Over.homMk V.ι
  let a' : Over.mk (Spec.map φ ≫ hB) ⟶ Over.mk (V.ι ≫ Y.hom) := Over.homMk a (by
    simpa [hB, Y, q] using (congrArg (· ≫ U.hom) hah).symm)
  have hat : (a' ≫ v) ≫ p₂ = i ≫ t := by
    ext1
    simpa [a', v, p₂, i, t, q] using hah.symm
  obtain ⟨l, hl, hlL⟩ := hj.exists_lift φ hφ hφ' hB
    ((InvertibleSheaf.pullback ((Over.pullback f).map t).left).obj L) ((a' ≫ v) ≫ p₁) (by
      rw [Category.assoc, rD.homEquiv_comp, ← LineBundleClass.pullback_mk,
        ← pullback_overPullback_map_comp, ← hat, pullback_overPullback_map_comp,
        pullback_overPullback_map_comp, ← hV, ← pullback_overPullback_map_comp]
      exact (pullback_divisorBundleClass f (a' ≫ v) _).symm)
  have hlt : l ≫ q = t ≫ u := rP.homEquiv.injective <| Subtype.ext <| by
    rw [homEquiv_comp_val_of_eq f rP u hL, ← Category.assoc,
      homEquiv_comp_abelMorphismOfDegree_val, LineBundleClass.pullback_mk]
    exact congrArg _ ((relativePicardAddPresheafMk_eq_iff f _ _ _).mpr hlL)
  refine ⟨pullback.lift l.left h (congrArg (·.left) hlt), pullback.hom_ext ?_ ?_,
    pullback.lift_snd _ _ _⟩
  · rw [Category.assoc, pullback.lift_fst]
    simpa [a', v, p₁, i, q] using congrArg (·.left) hl
  · rw [Category.assoc, pullback.lift_snd, hah, Category.assoc]

variable {f rD j} in
/-- **The Abel map is smooth where the first cohomology vanishes.** Let `j : W ⟶ D` be an open
subscheme of the scheme of effective divisors of degree `d` such that `𝒪(E)` has vanishing first
cohomology on all residue fibres for the divisors `E` classified by `W`. Then the restriction of
the Abel map to `W` is smooth. -/
theorem IsAbelNonspecial.smooth_comp_abelMorphismOfDegree_left [IsLocallyNoetherian S]
    [IsOpenImmersion j.left] [LocallyOfFiniteType W.hom]
    (hΓ : ∀ T : Over S, Function.Bijective (pullback.fst T.hom f).appTop)
    (hj : IsAbelNonspecial f rD j) : Smooth (j ≫ abelMorphismOfDegree f rD rP).left := by
  let q := j ≫ abelMorphismOfDegree f rD rP
  have := SmoothOfRelativeDimension.smooth 1 f
  have := locallyOfFinitePresentation_of_relativePicardDegreeFppfSubfunctor_representableBy f
    (fun T ↦ (hΓ T).surjective) d rP
  have : IsLocallyNoetherian P.left := LocallyOfFiniteType.isLocallyNoetherian P.hom
  have : LocallyOfFinitePresentation q.left := by
    have : LocallyOfFiniteType (q.left ≫ P.hom) := by
      rw [Over.w]
      infer_instance
    exact LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr
      (locallyOfFiniteType_of_comp q.left P.hom)
  have : IsZariskiLocalAtTarget @Smooth.{u} :=
    HasRingHomProperty.instIsZariskiLocalAtTarget @Smooth
  have := MorphismProperty.descendsAlong_surjective_inf_flat_inf_locallyOfFinitePresentation
    @Smooth.{u}
  obtain ⟨𝒰, h𝒰⟩ := exists_fppfCover_relativePicardToFppfSheaf_app_eq_map f
    (rP.homEquiv (𝟙 P)).val
  refine MorphismProperty.of_pullback_snd_of_fppfCover (P := @Smooth) q.left 𝒰 fun i ↦ ?_
  let U : Over S := Over.mk (𝒰.f i ≫ P.hom)
  let u : U ⟶ P := Over.homMk (𝒰.f i)
  have hfp : LocallyOfFinitePresentation (𝒰.f i) := (𝒰.map_prop i).2
  have : IsLocallyNoetherian U.left := LocallyOfFiniteType.isLocallyNoetherian (𝒰.f i)
  obtain ⟨c, hc⟩ := h𝒰 i
  obtain ⟨L, rfl⟩ := LineBundleClass.mk_surjective c
  refine hj.smooth_pullback_snd rP hΓ u L (hc.trans ?_)
  rw [← Category.comp_id u, rP.homEquiv_comp]
  rfl

end TauCeti.AlgebraicGeometry
