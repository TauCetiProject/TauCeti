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
public import TauCeti.CategoryTheory.Comma.Over.Pullback

import Mathlib.CategoryTheory.Presentable.Directed
import TauCeti.AlgebraicGeometry.Limits.Finite.Presentation
import TauCeti.AlgebraicGeometry.Limits.BaseChange
import TauCeti.AlgebraicGeometry.Morphisms.Finite.TargetLocal
import TauCeti.CategoryTheory.MorphismProperty.Limits

/-!
# Finite morphisms at a finite stage

A finite type morphism of quasi-compact quasi-separated stage schemes that
becomes finite over an affine-transition inverse limit becomes finite at
a finite stage. The proof descends affineness, then finitely many integral
generators on an affine cover of the target. This formalizes the finite-morphism
inheritance clause of the Stacks Project, Tag 01ZO. Cofinal restriction gives the
corresponding theorem for arbitrary small cofiltered diagrams
(`CategoryTheory.Limits.IsLimit.exists_isFinite_baseChange`). For a single quasi-compact,
quasi-separated, locally finite type morphism `q : Y ⟶ Dᵢ` to a quasi-compact member, the same
says that if the base change `Y ×_{Dᵢ} S ⟶ S` is finite, then so is `Y ×_{Dᵢ} Dⱼ ⟶ Dⱼ` for some
`j ⟶ i` (`CategoryTheory.Limits.IsLimit.exists_isFinite_pullback_snd`). Combined with the descent
of morphisms, a finite morphism `A ×_{Dᵢ} S ⟶ B ×_{Dᵢ} S`, with `A` and `B` quasi-compact and
quasi-separated over `Dᵢ`, `A` locally of finite type and `B` locally of finite presentation,
descends to a finite morphism over a later member
(`CategoryTheory.Limits.IsLimit.exists_isFinite_overPullback_map_comp_eq`).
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
theorem exists_isFinite_baseChange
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

/-- A quasi-compact, quasi-separated, locally finite type morphism `q : Y ⟶ Dᵢ` to a
quasi-compact member, whose base change `Y ×_{Dᵢ} S ⟶ S` to a cofiltered limit with affine
transition maps is finite, has finite base change `Y ×_{Dᵢ} Dⱼ ⟶ Dⱼ` for some `j ⟶ i`. -/
theorem exists_isFinite_pullback_snd
    {I : Type u} [SmallCategory I] [IsCofiltered I]
    {D : I ⥤ Scheme.{u}} [∀ {i j : I} (a : i ⟶ j), IsAffineHom (D.map a)]
    {c : Cone D} (hc : IsLimit c) {i : I} [CompactSpace (D.obj i)] {Y : Scheme.{u}}
    (q : Y ⟶ D.obj i) [QuasiCompact q] [QuasiSeparated q] [LocallyOfFiniteType q]
    (hq : IsFinite (pullback.snd q (c.π.app i))) :
    ∃ (j : I) (a : j ⟶ i), IsFinite (pullback.snd q (D.map a)) :=
  hc.exists_pullback_snd_of_overPullbackMap @IsFinite
    (fun _ _ _ hd _ _ _ v _ _ _ _ _ hv ↦ hd.exists_isFinite_baseChange v hv) q hq

/-- Let `D` be a cofiltered diagram of quasi-compact quasi-separated schemes with affine
transition maps. Let `A` and `B` be quasi-compact and quasi-separated over `Dᵢ`, with `A` locally
of finite type and `B` locally of finite presentation over `Dᵢ`. A finite morphism between their
base changes to the limit descends to a finite morphism over some `Dⱼ`. Its base change recovers
the given morphism under the comparison isomorphisms. -/
theorem exists_isFinite_overPullback_map_comp_eq
    {I : Type u} [SmallCategory I] [IsCofiltered I]
    {D : I ⥤ Scheme.{u}} [∀ {i j : I} (a : i ⟶ j), IsAffineHom (D.map a)]
    [∀ i, CompactSpace (D.obj i)] [∀ i, QuasiSeparatedSpace (D.obj i)]
    {c : Cone D} (hc : IsLimit c) {i : I} {A B : Over (D.obj i)}
    [QuasiCompact A.hom] [QuasiSeparated A.hom] [LocallyOfFiniteType A.hom]
    [QuasiCompact B.hom] [QuasiSeparated B.hom] [LocallyOfFinitePresentation B.hom]
    (u : (Over.pullback (c.π.app i)).obj A ⟶ (Over.pullback (c.π.app i)).obj B)
    (hu : IsFinite u.left) :
    ∃ (j : I) (f : j ⟶ i)
      (v : (Over.pullback (D.map f)).obj A ⟶ (Over.pullback (D.map f)).obj B),
        IsFinite v.left ∧
          (Over.pullback (c.π.app j)).map v ≫ (Over.pullbackCompIsoOfEq (c.w f)).hom.app B =
            (Over.pullbackCompIsoOfEq (c.w f)).hom.app A ≫ u := by
  have : MorphismProperty.RespectsIso (@IsFinite : MorphismProperty Scheme.{u}) :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  refine hc.exists_overPullback_map_comp_eq_with_property (@IsFinite) ?_ u hu
  intro j f v hbase
  -- A stage morphism into a scheme of finite type is itself of finite type.
  have : LocallyOfFiniteType (v.left ≫ ((Over.pullback (D.map f)).obj B).hom) := by
    rw [Over.w]
    infer_instance
  have := locallyOfFiniteType_of_comp v.left ((Over.pullback (D.map f)).obj B).hom
  exact hc.exists_isFinite_baseChange v hbase

end CategoryTheory.Limits.IsLimit
end
