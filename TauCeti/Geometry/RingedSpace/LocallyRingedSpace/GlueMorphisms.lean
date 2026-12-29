/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.RingedSpace.LocallyRingedSpace.Restrict
public import TauCeti.Geometry.RingedSpace.PresheafedSpace.GlueMorphisms

import TauCeti.Geometry.RingedSpace.LocallyRingedSpace.Basic
import TauCeti.Geometry.RingedSpace.OpenImmersion

/-!
# Gluing morphisms of locally ringed spaces along open covers

For locally ringed spaces `X`, `Y` and an open cover `U : ι → Opens X` (`⨆ i, U i = ⊤`), a family
`f i : X|_{U i} ⟶ Y` agreeing on intersections `U i ⊓ U j` glues via
`AlgebraicGeometry.PresheafedSpace.glueMorphisms` to a unique morphism `glueMorphisms : X ⟶ Y`
restricting to `f i` on each `U i` (`ofRestrict_glueMorphisms`, `hom_ext_of_ofRestrict`,
`existsUnique_glueMorphisms`; EGA I, Ch. I, 2.2.4 and 10.4.6), with stalk locality checked on the
cover.
-/

public section
open CategoryTheory Limits TopologicalSpace
namespace AlgebraicGeometry.LocallyRingedSpace
universe u w
variable {X Y : LocallyRingedSpace.{u}} {ι : Type w} (U : ι → Opens X) (hU : ⨆ i, U i = ⊤)
  (f : ∀ i, X.restrict (U i).isOpenEmbedding ⟶ Y)
  (hf : ∀ i j, X.restrictHomOfLE (inf_le_left : U i ⊓ U j ≤ U i) ≫ f i =
    X.restrictHomOfLE inf_le_right ≫ f j)

include hf in
/-- Transporting overlap compatibility of restricted locally ringed-space morphisms on `U i ⊓ U j`
to the presheafed-space pullback of `ofRestrict (U i)` and `ofRestrict (U j)`. -/
theorem pullback_toHom_of_restrictHomOfLE (i j : ι) :
    pullback.fst (X.toPresheafedSpace.ofRestrict (U i).isOpenEmbedding)
        (X.toPresheafedSpace.ofRestrict (U j).isOpenEmbedding) ≫ (f i).toHom =
      pullback.snd (X.toPresheafedSpace.ofRestrict (U i).isOpenEmbedding)
        (X.toPresheafedSpace.ofRestrict (U j).isOpenEmbedding) ≫ (f j).toHom :=
  (X.toPresheafedSpace.pullback_comp_iff_restrictHomOfLE (f i).toHom (f j).toHom).mpr <| by
    have h := congrArg Hom.toHom (hf i j)
    rw [comp_toHom, comp_toHom, restrictHomOfLE_toHom, restrictHomOfLE_toHom] at h
    exact h

private noncomputable def gluePsh : X.toPresheafedSpace ⟶ Y.toPresheafedSpace :=
  PresheafedSpace.glueMorphisms X.IsSheaf U hU (fun i ↦ (f i).toHom)
    (pullback_toHom_of_restrictHomOfLE U f hf)

private theorem isLocalHom_stalkMap_gluePsh (x : X) :
    IsLocalHom ((gluePsh U hU f hf).stalkMap x).hom := by
  obtain ⟨i, hx⟩ := Opens.mem_iSup.mp (hU.symm ▸ trivial : x ∈ ⨆ i, U i)
  exact isLocalHom_stalkMap_of_comp_eq (X.ofRestrict (U i).isOpenEmbedding) (gluePsh U hU f hf)
    (f i) (PresheafedSpace.ofRestrict_glueMorphisms X.IsSheaf U hU _ _ i)
    (rfl : (X.ofRestrict (U i).isOpenEmbedding).base ⟨x, hx⟩ = x)

/-- **Gluing morphisms of locally ringed spaces along an open cover.** Given an open cover
`U : ι → Opens X` with `⨆ i, U i = ⊤` and morphisms `f i : X|_{U i} ⟶ Y` agreeing on every
intersection `U i ⊓ U j`, `glueMorphisms` is the unique morphism `X ⟶ Y` restricting to `f i` on
each `U i`. -/
noncomputable def glueMorphisms : X ⟶ Y :=
  ⟨gluePsh U hU f hf, isLocalHom_stalkMap_gluePsh U hU f hf⟩

/-- The underlying morphism of presheafed spaces of `glueMorphisms` is
`PresheafedSpace.glueMorphisms`. -/
@[simp] theorem glueMorphisms_toHom :
    (glueMorphisms U hU f hf).toHom =
      PresheafedSpace.glueMorphisms X.IsSheaf U hU (fun i ↦ (f i).toHom)
        (pullback_toHom_of_restrictHomOfLE U f hf) := (rfl)

/-- The glued morphism restricts to `f i` on each member `U i` of the open cover. -/
@[reassoc (attr := simp)] theorem ofRestrict_glueMorphisms (i : ι) :
    X.ofRestrict (U i).isOpenEmbedding ≫ glueMorphisms U hU f hf = f i :=
  Hom.ext' (PresheafedSpace.ofRestrict_glueMorphisms X.IsSheaf U hU _ _ i)

include hU in
/-- Two morphisms of locally ringed spaces agreeing on every member of an open cover of the source
are equal. -/
theorem hom_ext_of_ofRestrict {g g' : X ⟶ Y}
    (h : ∀ i, X.ofRestrict (U i).isOpenEmbedding ≫ g = X.ofRestrict (U i).isOpenEmbedding ≫ g') :
    g = g' :=
  Hom.ext' <| PresheafedSpace.hom_ext_of_ofRestrict X.IsSheaf U hU fun i ↦ congrArg Hom.toHom (h i)

include hU hf in
/-- **Universal property of open-cover morphism gluing** for locally ringed spaces: there is a
unique morphism `X ⟶ Y` restricting to `f i` on each `U i`. -/
theorem existsUnique_glueMorphisms :
    ∃! g : X ⟶ Y, ∀ i, X.ofRestrict (U i).isOpenEmbedding ≫ g = f i :=
  ⟨glueMorphisms U hU f hf, ofRestrict_glueMorphisms U hU f hf, fun _ hg ↦
    hom_ext_of_ofRestrict U hU fun i ↦ (hg i).trans (ofRestrict_glueMorphisms U hU f hf i).symm⟩
end AlgebraicGeometry.LocallyRingedSpace

namespace AlgebraicGeometry.LocallyRingedSpace

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

universe u v

private noncomputable def openCoverLift {X T : LocallyRingedSpace.{u}} {ι : Type v}
    (U : ι → Opens X) {D : ι → LocallyRingedSpace.{u}} (j : ∀ i, D i ⟶ X)
    [∀ i, LocallyRingedSpace.IsOpenImmersion (j i)]
    (hj : ∀ i, Set.range (j i).base = (U i : Set X)) (m : T ⟶ X) (i : ι) :
    T.restrict ((Opens.map m.base).obj (U i)).isOpenEmbedding ⟶ D i :=
  LocallyRingedSpace.IsOpenImmersion.lift (j i) (T.ofRestrict _ ≫ m) (by
    rintro _ ⟨x, rfl⟩
    rw [hj i]
    exact x.property)

private theorem openCoverLift_fac {X T : LocallyRingedSpace.{u}} {ι : Type v}
    (U : ι → Opens X) {D : ι → LocallyRingedSpace.{u}} (j : ∀ i, D i ⟶ X)
    [∀ i, LocallyRingedSpace.IsOpenImmersion (j i)]
    (hj : ∀ i, Set.range (j i).base = (U i : Set X)) (m : T ⟶ X) (i : ι) :
    openCoverLift U j hj m i ≫ j i = T.ofRestrict _ ≫ m := by
  unfold openCoverLift
  exact LocallyRingedSpace.IsOpenImmersion.lift_fac _ _ _

section PullbackDescent
variable {W X Y Z : LocallyRingedSpace.{u}} {ι : Type v}
  (U : ι → Opens X) (hU : ⨆ i, U i = ⊤)
  (a : W ⟶ X) (b : W ⟶ Y) (f : X ⟶ Z) (g : Y ⟶ Z)
  (D : ι → LocallyRingedSpace.{u}) (j : ∀ i, D i ⟶ X)
  [∀ i, LocallyRingedSpace.IsOpenImmersion (j i)]
  (hj : ∀ i, Set.range (j i).base = (U i : Set X))
  (P : ι → LocallyRingedSpace.{u})
  (k : ∀ i, P i ⟶ W) (c : ∀ i, P i ⟶ D i)
  (d : ∀ i, P i ⟶ Y)
  (hc : ∀ i, IsPullback (k i) (c i) a (j i))
  (hd : ∀ i, IsPullback (c i) (d i) (j i ≫ f) g)
  (hk : ∀ i, k i ≫ b = d i)

include hU hj hc hd hk in
private theorem pullback_hom_ext_of_openCover {T : LocallyRingedSpace.{u}} (m n : T ⟶ W)
    (ha : m ≫ a = n ≫ a) (hb : m ≫ b = n ≫ b) : m = n := by
  let V (i : ι) := (Opens.map (m ≫ a).base).obj (U i)
  have hV : ⨆ i, V i = ⊤ := by
    exact (Opens.map_iSup (m ≫ a).base U).symm.trans (by rw [hU, Opens.map_top])
  apply LocallyRingedSpace.hom_ext_of_ofRestrict V hV
  intro i
  let t := T.ofRestrict (V i).isOpenEmbedding
  let l := openCoverLift U j hj (m ≫ a) i
  have hl : l ≫ j i = t ≫ m ≫ a := openCoverLift_fac U j hj (m ≫ a) i
  have hm : (t ≫ m) ≫ a = l ≫ j i := by
    rw [hl, Category.assoc]
  have hn : (t ≫ n) ≫ a = l ≫ j i := by
    rw [Category.assoc, ← ha]
    exact (Category.assoc _ _ _).symm.trans hm
  let m' := (hc i).lift (t ≫ m) l hm
  let n' := (hc i).lift (t ≫ n) l hn
  have he : m' = n' := by
    apply (hd i).hom_ext
    · dsimp [m', n']
      rw [IsPullback.lift_snd, IsPullback.lift_snd]
    · dsimp [m', n']
      rw [← hk i, ← Category.assoc, ← Category.assoc,
        IsPullback.lift_fst, IsPullback.lift_fst, Category.assoc, Category.assoc, hb]
  have := congrArg (· ≫ k i) he
  simpa only [m', n', IsPullback.lift_fst] using this

include hU hj hc hd hk in
private theorem exists_lift_of_openCover (s : PullbackCone f g) :
    ∃ l : s.pt ⟶ W, l ≫ a = s.fst ∧ l ≫ b = s.snd := by
  let V (i : ι) := (Opens.map s.fst.base).obj (U i)
  have hV : ⨆ i, V i = ⊤ := by
    exact (Opens.map_iSup s.fst.base U).symm.trans (by rw [hU, Opens.map_top])
  let t (i : ι) := s.pt.ofRestrict (V i).isOpenEmbedding
  let l (i : ι) := openCoverLift U j hj s.fst i
  have hl (i : ι) : l i ≫ j i = t i ≫ s.fst := openCoverLift_fac U j hj s.fst i
  have hs (i : ι) : l i ≫ (j i ≫ f) =
      (t i ≫ s.snd) ≫ g := by
    rw [← Category.assoc, hl, Category.assoc, s.condition, ← Category.assoc]
  let r (i : ι) := (hd i).lift (l i) (t i ≫ s.snd) (hs i)
  let q (i : ι) := r i ≫ k i
  have hqa (i : ι) : q i ≫ a = t i ≫ s.fst := by
    calc
      q i ≫ a = (r i ≫ c i) ≫ j i := by
        dsimp only [q]
        rw [Category.assoc, (hc i).w, ← Category.assoc]
      _ = t i ≫ s.fst := by
        rw [show r i ≫ c i = l i from (hd i).lift_fst _ _ _, hl]
  have hqb (i : ι) : q i ≫ b = t i ≫ s.snd := by
    dsimp [q, r]
    rw [Category.assoc, hk, IsPullback.lift_snd]
  have hg (i i' : ι) :
      s.pt.restrictHomOfLE (inf_le_left : V i ⊓ V i' ≤ V i) ≫ q i =
        s.pt.restrictHomOfLE inf_le_right ≫ q i' := by
    apply pullback_hom_ext_of_openCover U hU a b f g D j hj P k c d hc hd hk
    · rw [Category.assoc, hqa, Category.assoc, hqa]
      simp only [t, LocallyRingedSpace.restrictHomOfLE_ofRestrict_assoc]
    · rw [Category.assoc, hqb, Category.assoc, hqb]
      simp only [t, LocallyRingedSpace.restrictHomOfLE_ofRestrict_assoc]
  let l := LocallyRingedSpace.glueMorphisms V hV q hg
  refine ⟨l, ?_, ?_⟩
  · apply LocallyRingedSpace.hom_ext_of_ofRestrict V hV
    intro i
    rw [← Category.assoc, LocallyRingedSpace.ofRestrict_glueMorphisms, hqa]
  · apply LocallyRingedSpace.hom_ext_of_ofRestrict V hV
    intro i
    rw [← Category.assoc, LocallyRingedSpace.ofRestrict_glueMorphisms, hqb]

include hU hj hc hd hk in
/-- A commutative square of locally ringed spaces is a pullback if its restrictions to an
open cover of the first leg are pullbacks. -/
theorem isPullback_of_openCover (hw : a ≫ f = b ≫ g) :
    IsPullback a b f g := by
  refine IsPullback.mk' hw ?_ ?_
  · intro T m n hm hn
    exact pullback_hom_ext_of_openCover U hU a b f g D j hj P k c d hc hd hk _ _ hm hn
  · intro T m n h
    exact exists_lift_of_openCover U hU a b f g D j hj P k c d hc hd hk
      (PullbackCone.mk m n h)

end PullbackDescent

end AlgebraicGeometry.LocallyRingedSpace
