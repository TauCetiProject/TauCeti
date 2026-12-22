/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Limits.Affine.Morphism
public import TauCeti.AlgebraicGeometry.Scheme.Opens
public import TauCeti.AlgebraicGeometry.Limits.Affine.Coordinates
public import TauCeti.AlgebraicGeometry.Morphisms.Finite.Local
public import TauCeti.RingTheory.FiniteType.FilteredColimits
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.CategoryTheory.Comma.Over.Pullback

import Mathlib.CategoryTheory.Presentable.Directed
import TauCeti.AlgebraicGeometry.Limits.BaseChange
import TauCeti.AlgebraicGeometry.Morphisms.Finite.TargetLocal
import TauCeti.CategoryTheory.MorphismProperty.Limits

/-!
# Finite morphisms at a finite stage

Let `f₀` be a quasi-compact quasi-separated morphism locally of finite type with quasi-compact
target. If it becomes finite over a cofiltered limit of schemes with affine transitions
into its starting stage, it becomes finite at a later stage (Stacks Project, Tag 01ZO).

`IsLimit.exists_isFinite_pullback_snd` treats a morphism to a member of the diagram.
On a finite affine cover of that member the source is quasi-compact and quasi-separated.
Cofinal restriction to a directed system allows us to descend affineness and then finitely
many integral generators. For a morphism between two schemes over a member,
`IsLimit.exists_isFinite_baseChange` applies this result to the diagram over the target.
-/


public section

noncomputable section
universe u

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry

namespace CategoryTheory.Functor

private theorem exists_isFinite_morphismRestrict_baseChange_affine_base_piece
    {I : Type u} [Preorder I] [IsDirected I (· ≤ ·)]
    (D : Iᵒᵖ ⥤ Scheme.{u})
    [∀ {i j : Iᵒᵖ} (g : i ⟶ j), IsAffineHom (D.map g)]
    (c : Cone D) (hc : IsLimit c) (i₀ k : I) (hk : i₀ ≤ k)
    (X₀ Y₀ : Over (D.obj (op i₀))) (f₀ : X₀ ⟶ Y₀)
    [LocallyOfFiniteType f₀.left]
    (haffine : IsAffineHom (((Over.pullback (D.map (homOfLE hk).op)).map f₀).left))
    (V : Y₀.left.Opens) (hV : IsAffineOpen V)
    (W : (D.obj (op i₀)).Opens) (hW : IsAffineOpen W)
    (hVW : V ≤ Y₀.hom ⁻¹ᵁ W)
    (hfinite : IsFinite
      ((((Over.pullback (c.π.app (op i₀))).map f₀).left) ∣_
        ((pullback.fst Y₀.hom (c.π.app (op i₀))) ⁻¹ᵁ V))) :
    ∃ (j : I) (hkj : k ≤ j), ∀ (l : I) (hjl : j ≤ l),
      IsFinite
        ((((Over.pullback (D.map (homOfLE (hk.trans (hkj.trans hjl))).op)).map f₀).left)
          ∣_ ((pullback.fst Y₀.hom
            (D.map (homOfLE (hk.trans (hkj.trans hjl))).op)) ⁻¹ᵁ V)) := by
  have : MorphismProperty.RespectsIso (@IsFinite : MorphismProperty Scheme.{u}) :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  classical
  have : IsDirected {i : I // k ≤ i} (· ≤ ·) := inferInstanceAs (IsDirectedOrder (Set.Ici k))
  let d := D.map (homOfLE hk).op
  let fT := ((Over.pullback d).map f₀).left
  let VT := (pullback.fst Y₀.hom d) ⁻¹ᵁ V
  have : IsAffineHom fT := haffine
  have : IsAffineHom (pullback.fst Y₀.hom d) :=
    MorphismProperty.of_isPullback (P := @IsAffineHom)
      (IsPullback.of_hasPullback Y₀.hom d).flip inferInstance
  have hVT : IsAffineOpen VT := hV.preimage (pullback.fst Y₀.hom d)
  have hUT : IsAffineOpen (fT ⁻¹ᵁ VT) := hVT.preimage fT
  have : LocallyOfFiniteType fT := MorphismProperty.overPullbackMap
    (P := @LocallyOfFiniteType) d f₀ (show LocallyOfFiniteType f₀.left from inferInstance)
  obtain ⟨F, B, C, aB, aC, H⟩ :=
    exists_affine_base_piece_tensor_presentation D c hc i₀ k hk X₀ Y₀ f₀
      V hVT hUT (show LocallyOfFiniteType (fT ∣_ VT) from inferInstance) W hW hVW
  let : Algebra (F.obj ⟨k, le_rfl⟩) B := aB.toAlgebra
  let : Algebra (F.obj ⟨k, le_rfl⟩) C := aC.toAlgebra
  obtain ⟨φ, hft, ⟨elim⟩, estage⟩ := H
  let : Algebra (F.obj ⟨k, le_rfl⟩) (colimit F : CommRingCat.{u}) :=
    (CommRingCat.Hom.hom (colimit.ι F ⟨k, le_rfl⟩)).toAlgebra
  have hlim : (Algebra.TensorProduct.map
      (AlgHom.id (F.obj ⟨k, le_rfl⟩) (colimit F : CommRingCat.{u})) φ).Finite := by
    exact (IsFinite.SpecMap_iff (CommRingCat.ofHom
      (Algebra.TensorProduct.map
        (AlgHom.id (F.obj ⟨k, le_rfl⟩) (colimit F : CommRingCat.{u})) φ).toRingHom)).mp
      ((MorphismProperty.arrow_mk_iso_iff (P := @IsFinite) elim).mp hfinite)
  obtain ⟨j, hj, hjfin⟩ :=
    F.exists_finite_tensorProductMap_of_colimit ⟨k, le_rfl⟩ B C φ hft hlim
  refine ⟨j.val, j.property, ?_⟩
  intro l hjl
  let l' : {i : I // k ≤ i} := ⟨l, j.property.trans hjl⟩
  let : Algebra (F.obj ⟨k, le_rfl⟩) (F.obj l') :=
    (CommRingCat.Hom.hom (F.map (homOfLE (hj.trans hjl)))).toAlgebra
  obtain ⟨e⟩ := estage l'
  apply (MorphismProperty.arrow_mk_iso_iff (P := @IsFinite) e).mpr
  exact (IsFinite.SpecMap_iff (CommRingCat.ofHom
    (Algebra.TensorProduct.map (AlgHom.id (F.obj ⟨k, le_rfl⟩) (F.obj l')) φ).toRingHom)).mpr
    (hjfin l' hjl)


private theorem exists_isFinite_morphismRestrict_baseChange_affine_open
    {I : Type u} [Preorder I] [IsDirected I (· ≤ ·)]
    (D : Iᵒᵖ ⥤ Scheme.{u})
    [∀ {i j : Iᵒᵖ} (g : i ⟶ j), IsAffineHom (D.map g)]
    (c : Cone D) (hc : IsLimit c) (i₀ k : I) (hk : i₀ ≤ k)
    (X₀ Y₀ : Over (D.obj (op i₀))) (f₀ : X₀ ⟶ Y₀)
    [LocallyOfFiniteType f₀.left]
    (haffine : IsAffineHom (((Over.pullback (D.map (homOfLE hk).op)).map f₀).left))
    (V : Y₀.left.Opens) (hV : IsAffineOpen V)
    (hfinite : IsFinite
      ((((Over.pullback (c.π.app (op i₀))).map f₀).left) ∣_
        ((pullback.fst Y₀.hom (c.π.app (op i₀))) ⁻¹ᵁ V))) :
    ∃ (j : I) (hkj : k ≤ j), ∀ (i : I) (hji : j ≤ i),
      IsFinite
        ((((Over.pullback (D.map (homOfLE (hk.trans (hkj.trans hji))).op)).map f₀).left)
          ∣_ ((pullback.fst Y₀.hom
            (D.map (homOfLE (hk.trans (hkj.trans hji))).op)) ⁻¹ᵁ V)) := by
  have : MorphismProperty.RespectsIso (@IsFinite : MorphismProperty Scheme.{u}) :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  classical
  obtain ⟨U, hU, hUV, W, hW, hUW, t, ht⟩ :=
    AlgebraicGeometry.Scheme.Hom.exists_finite_affine_refinement Y₀.hom V hV.isCompact
  have hlocal (b : t) :=
    exists_isFinite_morphismRestrict_baseChange_affine_base_piece D c hc i₀ k hk
      X₀ Y₀ f₀ haffine (U b.val) (hU b.val) (W b.val) (hW b.val) (hUW b.val)
      (by
        let p := pullback.fst Y₀.hom (c.π.app (op i₀))
        have H := @IsFinite.instMorphismRestrict _ _ _
          ((p ⁻¹ᵁ V).ι ⁻¹ᵁ (p ⁻¹ᵁ U b.val)) hfinite
        have he : (p ⁻¹ᵁ V).ι ''ᵁ ((p ⁻¹ᵁ V).ι ⁻¹ᵁ (p ⁻¹ᵁ U b.val)) =
            p ⁻¹ᵁ U b.val := by
          rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
          exact inf_eq_right.mpr (p.preimage_mono (hUV b.val))
        have H' := (MorphismProperty.arrow_mk_iso_iff (P := @IsFinite)
          (morphismRestrictRestrict _ _ _)).mp H
        rw [he] at H'
        exact H')
  choose j hj hfin using hlocal
  have : Nonempty I := ⟨k⟩
  obtain ⟨l, hl⟩ := (Set.finite_range j).bddAbove
  obtain ⟨l', hkl', hll'⟩ := exists_ge_ge k l
  refine ⟨l', hkl', ?_⟩
  intro i hli
  apply Scheme.Hom.isFinite_morphismRestrict_of_cover _ _
    (fun b : t ↦ (pullback.fst Y₀.hom
      (D.map (homOfLE (hk.trans (hkl'.trans hli))).op)) ⁻¹ᵁ U b.val)
  · intro x hx
    obtain ⟨b, hxb⟩ := Set.mem_iUnion.mp (ht hx)
    obtain ⟨hb, hxb⟩ := Set.mem_iUnion.mp hxb
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨b, hb⟩, hxb⟩
  · intro b
    have hji := ((hl (Set.mem_range_self b)).trans hll').trans hli
    exact hfin b i hji


/-- A finite type stage morphism finite over the limit becomes finite at a later stage. -/
private theorem exists_isFinite_baseChange_of_isLimit_directed
    {I : Type u} [Preorder I] [IsDirected I (· ≤ ·)]
    (D : Iᵒᵖ ⥤ Scheme.{u})
    [∀ {i j : Iᵒᵖ} (g : i ⟶ j), IsAffineHom (D.map g)]
    (c : Cone D) (hc : IsLimit c) (i₀ : I)
    (X₀ Y₀ : Over (D.obj (op i₀))) (f₀ : X₀ ⟶ Y₀)
    [CompactSpace X₀.left] [QuasiSeparatedSpace X₀.left]
    [CompactSpace Y₀.left] [QuasiSeparatedSpace Y₀.left]
    [LocallyOfFiniteType f₀.left]
    (hfinite : IsFinite (((Over.pullback (c.π.app (op i₀))).map f₀).left)) :
    ∃ (i : I) (hi : i₀ ≤ i),
      IsFinite (((Over.pullback (D.map (homOfLE hi).op)).map f₀).left) := by
  classical
  have hf : IsAffineHom (((Over.pullback (c.π.app (op i₀))).map f₀).left) :=
    hfinite.toIsAffineHom
  obtain ⟨k, hk, haffine⟩ :=
    exists_isAffineHom_baseChange_of_isLimit D c hc i₀ X₀ Y₀ f₀ hf
  have hak := haffine
  let 𝒰 := Y₀.left.affineCover.finiteSubcover
  have hlocal (b : 𝒰.I₀) :=
    exists_isFinite_morphismRestrict_baseChange_affine_open D c hc i₀ k hk X₀ Y₀ f₀
      hak (𝒰.f b).opensRange (isAffineOpen_opensRange (𝒰.f b))
      (@IsFinite.instMorphismRestrict _ _ _ _ hfinite)
  choose j hj hfin using hlocal
  have : Nonempty I := ⟨k⟩
  obtain ⟨i, hi⟩ := (Set.finite_range j).bddAbove
  obtain ⟨i', hki', hii'⟩ := exists_ge_ge k i
  refine ⟨i', hk.trans hki', ?_⟩
  let X := pullback X₀.hom (D.map (homOfLE (hk.trans hki')).op)
  let Y := pullback Y₀.hom (D.map (homOfLE (hk.trans hki')).op)
  let f := ((Over.pullback (D.map (homOfLE (hk.trans hki')).op)).map f₀).left
  have hrestrict : IsFinite (f ∣_ (⊤ : Y.Opens)) :=
    Scheme.Hom.isFinite_morphismRestrict_of_cover f ⊤
    (fun b : 𝒰.I₀ ↦ (pullback.fst Y₀.hom
      (D.map (homOfLE (hk.trans hki')).op)) ⁻¹ᵁ (𝒰.f b).opensRange)
    (by simp only [← Scheme.Hom.preimage_iSup, 𝒰.iSup_opensRange,
      Scheme.Hom.preimage_top, le_refl])
    (fun b ↦ hfin b i' ((hi (Set.mem_range_self b)).trans hii'))
  have htop : IsFinite Y.topIso.hom := IsFinite.instOfIsIsoScheme _
  have H : IsFinite ((f ∣_ (⊤ : Y.Opens)) ≫ (⊤ : Y.Opens).ι) :=
    @IsFinite.instCompScheme _ _ _ _ _ hrestrict htop
  rw [morphismRestrict_ι] at H
  have : IsIso (f ⁻¹ᵁ (⊤ : Y.Opens)).ι := by
    simp only [Scheme.Hom.preimage_top]
    exact inferInstanceAs (IsIso X.topIso.hom)
  have : MorphismProperty.RespectsIso (@IsFinite : MorphismProperty Scheme.{u}) :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  exact (MorphismProperty.cancel_left_of_respectsIso (P := @IsFinite) _ _).mp H

end CategoryTheory.Functor

namespace CategoryTheory.Limits.IsLimit

/-- A locally finite type stage morphism between quasi-compact quasi-separated schemes that
becomes finite over a cofiltered limit with affine transition maps is finite at a later stage. -/
private theorem exists_isFinite_baseChange_of_quasiSeparatedSpace
    {I : Type u} [SmallCategory I] [IsCofiltered I]
    {D : I ⥤ Scheme.{u}} [∀ {i j : I} (a : i ⟶ j), IsAffineHom (D.map a)]
    {c : Cone D} (hc : IsLimit c) {i₀ : I}
    {X₀ Y₀ : Over (D.obj i₀)} (f₀ : X₀ ⟶ Y₀)
    [CompactSpace X₀.left] [QuasiSeparatedSpace X₀.left]
    [CompactSpace Y₀.left] [QuasiSeparatedSpace Y₀.left] [LocallyOfFiniteType f₀.left]
    (hf : IsFinite ((Over.pullback (c.π.app i₀)).map f₀).left) :
    ∃ (i : I) (a : i ⟶ i₀), IsFinite ((Over.pullback (D.map a)).map f₀).left := by
  obtain ⟨J, hJ, hdir, _, G, hG⟩ := IsFiltered.exists_directed Iᵒᵖ
  let := hJ
  let := hdir
  let := hG
  let F := G.leftOp
  let k := Functor.Initial.lift F i₀
  let a := Functor.Initial.homToLift F i₀
  let B := Over.pullback (D.map a)
  have : CompactSpace (B.obj X₀).left := QuasiCompact.compactSpace_of_compactSpace
    (pullback.fst X₀.hom (D.map a))
  have : QuasiSeparatedSpace (B.obj X₀).left := quasiSeparatedSpace_of_quasiSeparated
    (pullback.fst X₀.hom (D.map a))
  have : CompactSpace (B.obj Y₀).left := QuasiCompact.compactSpace_of_compactSpace
    (pullback.fst Y₀.hom (D.map a))
  have : QuasiSeparatedSpace (B.obj Y₀).left := quasiSeparatedSpace_of_quasiSeparated
    (pullback.fst Y₀.hom (D.map a))
  have : LocallyOfFiniteType (B.map f₀).left :=
    MorphismProperty.overPullbackMap (P := @LocallyOfFiniteType) _ f₀ inferInstance
  have : MorphismProperty.RespectsIso (C := Scheme.{u}) @IsFinite :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  have hfin : IsFinite ((Over.pullback ((c.whisker F).π.app k)).map (B.map f₀)).left :=
    (MorphismProperty.overPullbackMap_comp_eq_iff @IsFinite f₀ (c.w a)).mpr hf
  have {i j : Jᵒᵖ} (g : i ⟶ j) : IsAffineHom ((F ⋙ D).map g) := by
    rw [Functor.comp_map]
    infer_instance
  obtain ⟨j, hj, hstage⟩ := Functor.exists_isFinite_baseChange_of_isLimit_directed _ _
    ((Functor.Initial.isLimitWhiskerEquiv F c).symm hc) k.unop _ _ (B.map f₀) hfin
  let b := F.map (homOfLE hj).op
  refine ⟨F.obj (Opposite.op j), b ≫ a, ?_⟩
  rw [D.map_comp]
  exact (MorphismProperty.overPullbackMap_comp_iff @IsFinite (D.map b) (D.map a) f₀).mp hstage

variable {I : Type u} [SmallCategory I] [IsCofilteredOrEmpty I]
  {D : I ⥤ Scheme.{u}} {c : Cone D} (hc : IsLimit c) {i₀ : I}
  [∀ {j : I} (a : j ⟶ i₀), IsAffineHom (D.map a)]

include hc in
/-- Let `p` be a quasi-compact quasi-separated morphism locally of finite type to a
quasi-compact member of a cofiltered diagram with affine transitions into that member.
If its pullback to the limit is finite, its pullback to a later stage is finite. -/
theorem exists_isFinite_pullback_snd [CompactSpace (D.obj i₀)] {X : Scheme.{u}}
    (p : X ⟶ D.obj i₀) [QuasiCompact p] [QuasiSeparated p] [LocallyOfFiniteType p]
    (hp : IsFinite (pullback.snd p (c.π.app i₀))) :
    ∃ (j : I) (a : j ⟶ i₀), IsFinite (pullback.snd p (D.map a)) := by
  let R : MorphismProperty Scheme.{u} := @QuasiCompact ⊓ @QuasiSeparated ⊓ @LocallyOfFiniteType
  have : (@QuasiCompact ⊓ @QuasiSeparated : MorphismProperty Scheme.{u}).IsStableUnderBaseChange :=
    MorphismProperty.IsStableUnderBaseChange.inf
  have : R.IsStableUnderBaseChange := MorphismProperty.IsStableUnderBaseChange.inf
  -- Over i₀ every transition is affine, the leg at the identity is the original leg
  -- and a transition a acts by D.map a.left.
  have hc' := (Functor.Initial.isLimitWhiskerEquiv (Over.forget i₀) c).symm hc
  have : CompactSpace ((Over.forget i₀ ⋙ D).obj (Over.mk (𝟙 i₀))) :=
    inferInstanceAs (CompactSpace (D.obj i₀))
  refine (hc'.exists_pullback_snd_of_forall_isAffine @IsFinite R
    (fun E _ _ _ hd l _ q hq h ↦ ?_) (i₀ := Over.mk (𝟙 i₀)) p
    ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩ hp).elim fun j ⟨a, ha⟩ ↦ ⟨j.left, a.left, ha⟩
  have : QuasiCompact q := hq.1.1
  have : QuasiSeparated q := hq.1.2
  have : LocallyOfFiniteType q := hq.2
  -- On an affine chart, view q as a map to the identity model.
  let v : Over.mk q ⟶ Over.mk (𝟙 (E.obj l)) := Over.homMk q
  have : CompactSpace (Over.mk q).left := QuasiCompact.compactSpace_of_compactSpace q
  have : QuasiSeparatedSpace (Over.mk q).left := quasiSeparatedSpace_of_quasiSeparated q
  have : IsAffine (Over.mk (𝟙 (E.obj l))).left := inferInstanceAs (IsAffine (E.obj l))
  have : LocallyOfFiniteType v.left := inferInstanceAs (LocallyOfFiniteType q)
  have : MorphismProperty.RespectsIso (C := Scheme.{u}) @IsFinite :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  -- The projection from the pullback of the identity is an isomorphism.
  have hfin {T : Scheme.{u}} (u : T ⟶ E.obj l) :
      IsFinite ((Over.pullback u).map v).left ↔ IsFinite (pullback.snd q u) := by
    rw [← MorphismProperty.cancel_right_of_respectsIso (P := @IsFinite) _
      (pullback.snd (𝟙 _) u)]
    simp only [Over.pullback_map_left, Over.mk_hom, pullback.lift_snd]
  obtain ⟨m, r, hr⟩ := hd.exists_isFinite_baseChange_of_quasiSeparatedSpace v ((hfin _).mpr h)
  exact ⟨m, r, (hfin _).mp hr⟩

include hc in
/-- A quasi-compact quasi-separated morphism locally of finite type with quasi-compact target
that becomes finite over a cofiltered limit becomes finite at a later stage, provided the
transitions into its starting stage are affine. -/
theorem exists_isFinite_baseChange {X₀ Y₀ : Over (D.obj i₀)} (f₀ : X₀ ⟶ Y₀)
    [CompactSpace Y₀.left] [QuasiCompact f₀.left] [QuasiSeparated f₀.left]
    [LocallyOfFiniteType f₀.left]
    (hf : IsFinite ((Over.pullback (c.π.app i₀)).map f₀).left) :
    ∃ (i : I) (a : i ⟶ i₀), IsFinite ((Over.pullback (D.map a)).map f₀).left := by
  let P : MorphismProperty Scheme.{u} := @IsFinite
  have h := (P.pullbackMap_iff_overPullbackMap (c.π.app i₀) f₀).mpr hf
  obtain ⟨j, a, ha⟩ := P.exists_pullbackMap_of_pullbackOver c f₀.left (Over.w f₀)
    (fun b hb ↦ (hc.pullbackOver Y₀.hom).exists_isFinite_pullback_snd (f₀.left ≫ b.inv) hb) h
  exact ⟨j, a, (P.pullbackMap_iff_overPullbackMap (D.map a) f₀).mp ha⟩

end CategoryTheory.Limits.IsLimit
end
