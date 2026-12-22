/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import TauCeti.AlgebraicGeometry.Sites.Etale.BigComparison
public import TauCeti.AlgebraicGeometry.Sites.Etale.EqLocus

import TauCeti.AlgebraicGeometry.Sites.Fpqc

/-!
# The agreement locus of sections of `π_X⁻¹ F`

Let `X` be a scheme, `F` a sheaf on the small étale site of `X` with values in a concrete category
`A`, and `π_X⁻¹ F` its inverse image to the big étale site of `X`
(`AlgebraicGeometry.Scheme.piXPullback`). This file transports Stacks, Lemma 59.39.1, the stability
of the agreement locus of étale sections under base change
(`TauCeti/AlgebraicGeometry/Sites/Etale/EqLocus.lean`), from `F` to the big étale sheaf
`π_X⁻¹ F`, whose sections over an `X`-scheme `f : Y ⟶ X` are `Γ(Y_ét, f⁻¹ F)`.

For a sheaf `P` on the big étale site of `X` and sections `a, b` of `P` over an `X`-scheme `Y`, the
*agreement locus* `CategoryTheory.Sheaf.bigEtaleEqLocus P a b` is the union of the images of the
étale morphisms `g : V ⟶ Y` of `X`-schemes along which `a` and `b` restrict to the same section; it
is open in `Y`. For `P = π_X⁻¹ F`, it governs restriction along *every* morphism of `X`-schemes,
not only the étale ones: the restrictions of `a` and `b` along `h : Z ⟶ Y` agree if and only if
`h` lands in the agreement locus
(`CategoryTheory.Sheaf.piXPullback_map_eq_map_iff_range_subset_bigEtaleEqLocus`). Consequently the
agreement locus is stable under base change
(`CategoryTheory.Sheaf.bigEtaleEqLocus_piXPullback_map`), and restriction of sections of `π_X⁻¹ F`
along a jointly surjective family of morphisms of `X`-schemes is jointly injective
(`CategoryTheory.Sheaf.eq_of_piXPullback_map_eq_of_iUnion_range_eq_univ`). In particular `π_X⁻¹ F`
is a separated presheaf for the fpqc topology
(`CategoryTheory.Sheaf.isSeparated_piXPullback_fpqcTopology`): this is the separation half of the
fpqc sheaf property of Stacks, Lemma 59.39.2, which identifies the inverse image `a_X⁻¹ F` to the
big fppf site with `π_X⁻¹ F` (Stacks, Lemma 59.100.1).

For the sections of `π_X⁻¹ F` defined by sections of `F` over étale `X`-schemes, through the unit
of the adjunction `π_X⁻¹ ⊣ π_{X,*}`, this is
`CategoryTheory.Sheaf.map_piXAdjunction_unit_app_eq_iff_range_subset_smallEtaleEqLocus`. It
follows from the description of the sections of `π_X⁻¹ F` over geometric points as stalks of `F`
(`AlgebraicGeometry.Scheme.piXPullbackCompEvaluationIso`) and the description of the agreement
locus of `F` by germs (`CategoryTheory.Sheaf.mem_smallEtaleEqLocus_iff_toPresheafFiber`). A
general section of `π_X⁻¹ F` over an `X`-scheme `f : Y ⟶ X` is such a section after base change
to `Y`, since `π_X⁻¹ F` restricted to `Y`-schemes is `π_Y⁻¹ (f⁻¹ F)`
(`AlgebraicGeometry.Scheme.piXPullbackBaseChangeIso`).

The coefficients are those of `TauCeti/AlgebraicGeometry/Sites/Etale/EqLocus.lean`; they include
`AddCommGrpCat.{u + 1}`, the coefficients for which `π_X⁻¹` exists on every scheme.

## Main declarations

* `CategoryTheory.Sheaf.bigEtaleEqLocus`: the open locus where two sections of a big étale sheaf
  agree.
* `CategoryTheory.Sheaf.piXPullback_map_eq_map_iff_range_subset_bigEtaleEqLocus`: for `π_X⁻¹ F`,
  two sections restrict to the same section along `h` if and only if `h` lands in their
  agreement locus.
* `CategoryTheory.Sheaf.bigEtaleEqLocus_piXPullback_map`: stability under base change.
* `CategoryTheory.Sheaf.piXPullback_map_injective_of_surjective`,
  `CategoryTheory.Sheaf.eq_of_piXPullback_map_eq_of_iUnion_range_eq_univ`: restriction along
  surjective morphisms and jointly surjective families is injective.
* `CategoryTheory.Sheaf.isSeparated_piXPullback_fpqcTopology`: `π_X⁻¹ F` is separated for the
  fpqc topology.

## References

* [Stacks Project, Lemma 59.39.1](https://stacks.math.columbia.edu/tag/09XM).
* [Stacks Project, Lemma 59.39.2](https://stacks.math.columbia.edu/tag/09XN).
* [Stacks Project, Section 59.100](https://stacks.math.columbia.edu/tag/0DDK), *Comparing
  fppf and étale topologies*.
-/

public section

universe u

open AlgebraicGeometry Scheme CategoryTheory Limits Opposite TopologicalSpace

namespace CategoryTheory.Sheaf

variable {X : Scheme.{u}} {A : Type*} [Category* A] {FA : A → A → Type*} {CA : A → Type*}
  [∀ M N, FunLike (FA M N) (CA M) (CA N)] [ConcreteCategory A FA]

/-! ### The agreement locus on the big étale site -/

section Locus

variable (P : Sheaf (etaleTopology.over X) A) {Y : Over X}

/-- **The agreement locus of two sections of a big étale sheaf.** For sections `a, b` of a sheaf
`P` on the big étale site of `X` over an `X`-scheme `Y`, the open subset of `Y` that is the union
of the images of the étale morphisms `g : V ⟶ Y` of `X`-schemes with `a|_V = b|_V`. -/
def bigEtaleEqLocus (a b : ToType (P.obj.obj (op Y))) : Y.left.Opens where
  carrier := ⋃ (p : Σ V : Over X, V ⟶ Y) (_ : Etale p.snd.left)
    (_ : P.obj.map p.snd.op a = P.obj.map p.snd.op b), Set.range p.snd.left
  is_open' := isOpen_iUnion fun p ↦ isOpen_iUnion fun _ ↦ isOpen_iUnion fun _ ↦
    p.snd.left.isOpenMap.isOpen_range

variable {P} in
/-- A point lies in the agreement locus exactly when it lies in the image of an étale morphism of
`X`-schemes along which the two sections agree. -/
theorem mem_bigEtaleEqLocus_iff {a b : ToType (P.obj.obj (op Y))} {x : Y.left} :
    x ∈ P.bigEtaleEqLocus a b ↔ ∃ (V : Over X) (g : V ⟶ Y),
      P.obj.map g.op a = P.obj.map g.op b ∧ Etale g.left ∧ x ∈ Set.range g.left := by
  simp [bigEtaleEqLocus]

theorem bigEtaleEqLocus_comm (a b : ToType (P.obj.obj (op Y))) :
    P.bigEtaleEqLocus a b = P.bigEtaleEqLocus b a :=
  SetLike.ext fun _ ↦ by simp only [mem_bigEtaleEqLocus_iff, eq_comm]

@[simp]
theorem bigEtaleEqLocus_self (a : ToType (P.obj.obj (op Y))) : P.bigEtaleEqLocus a a = ⊤ :=
  top_unique fun x _ ↦ mem_bigEtaleEqLocus_iff.2
    ⟨Y, 𝟙 Y, rfl, inferInstanceAs (Etale (𝟙 Y.left)), x, rfl⟩

/-- If an open `E` of `Y` is such that `a` and `b` restrict to the same section along a morphism of
`X`-schemes exactly when it lands in `E`, then `E` is the agreement locus of `a` and `b`. -/
private theorem bigEtaleEqLocus_eq_of_forall {a b : ToType (P.obj.obj (op Y))} (E : Y.left.Opens)
    (hE : ∀ ⦃Z : Over X⦄ (h : Z ⟶ Y),
      P.obj.map h.op a = P.obj.map h.op b ↔ Set.range h.left ⊆ (E : Set Y.left)) :
    P.bigEtaleEqLocus a b = E := by
  refine SetLike.ext fun x ↦ ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · obtain ⟨V, g, hg, -, hx⟩ := mem_bigEtaleEqLocus_iff.1 hx
    exact (hE g).1 hg hx
  · -- The inclusion of the open subscheme `E` is an étale morphism along which `a` and `b` agree.
    let g : Over.mk (E.ι ≫ Y.hom) ⟶ Y := Over.homMk E.ι
    refine mem_bigEtaleEqLocus_iff.2 ⟨_, g, (hE g).2 ?_, inferInstanceAs (Etale E.ι), ⟨x, hx⟩, rfl⟩
    exact (Scheme.Opens.range_ι E).subset

end Locus

/-! ### Sections pulled back from the small étale site -/

section Unit

variable [(piXPushforward X A).IsRightAdjoint] (F : Sheaf (smallEtaleTopology X) A)
  [(smallEtaleTopology X).HasSheafCompose (CategoryTheory.forget A)]

/-- If a morphism `y : Z ⟶ U` of `X`-schemes lands in the agreement locus of `s, t ∈ F(U)`, the
restrictions along `y` of the sections of `π_X⁻¹ F` defined by `s` and `t` agree: `y` factors
through the open subscheme of `U` on which `s` and `t` agree. -/
private theorem map_piXAdjunction_unit_app_eq_of_range_subset {U : X.Etale}
    {s t : ToType (F.obj.obj (op U))} {Z : Over X} {y : Z ⟶ (Etale.forget X).obj U}
    (hy : Set.range y.left ⊆ (F.smallEtaleEqLocus s t : Set U.left)) :
    ((piXPullback X A).obj F).obj.map y.op (((piXAdjunction X A).unit.app F).hom.app (op U) s) =
      ((piXPullback X A).obj F).obj.map y.op
        (((piXAdjunction X A).unit.app F).hom.app (op U) t) := by
  let E := F.smallEtaleEqLocus s t
  let V : X.Etale := Etale.mk (E.ι ≫ U.hom)
  let g : V ⟶ U := MorphismProperty.Over.homMk E.ι rfl trivial
  have hg : F.obj.map g.op s = F.obj.map g.op t :=
    (F.map_eq_map_iff_range_subset_smallEtaleEqLocus g).2 (by
      rw [show g.left = E.ι from rfl, Scheme.Opens.range_ι])
  have hl : Set.range y.left ⊆ Set.range E.ι := fun x hx ↦ by
    have hx' : x ∈ (E : Set U.left) := hy hx
    rwa [← Scheme.Opens.range_ι] at hx'
  let l := IsOpenImmersion.lift E.ι y.left hl
  have hfac : l ≫ E.ι = y.left := IsOpenImmersion.lift_fac E.ι y.left hl
  let y'' : Z ⟶ (Etale.forget X).obj V := Over.homMk l <| by
    rw [Etale.forget_obj_hom]
    calc l ≫ E.ι ≫ U.hom = (l ≫ E.ι) ≫ U.hom := (Category.assoc _ _ _).symm
      _ = Z.hom := by rw [hfac]; exact Over.w y
  have hyy : y = y'' ≫ (Etale.forget X).map g := Over.OverMorphism.ext hfac.symm
  have hs := NatTrans.naturality_apply ((piXAdjunction X A).unit.app F).hom g.op s
  have ht := NatTrans.naturality_apply ((piXAdjunction X A).unit.app F).hom g.op t
  rw [hyy, op_comp, Functor.map_comp]
  -- `erw` crosses the direct image `π_{X,*}`, whose sections over `V` are those of `π_X⁻¹ F` over
  -- the `X`-scheme `V` only after unfolding; `rfl` then removes `𝟭 _` applied to `F`.
  erw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, ← hs, ← ht, hg]
  rfl

/-- **Sections of `π_X⁻¹ F` coming from `F`.** For sections `s, t` of an étale sheaf `F` over an
étale `X`-scheme `U` and a morphism `y : Z ⟶ U` of `X`-schemes, the restrictions along `y` of the
sections of `π_X⁻¹ F` defined by `s` and `t` agree if and only if `y` lands in the agreement locus
of `s` and `t`. -/
theorem map_piXAdjunction_unit_app_eq_iff_range_subset_smallEtaleEqLocus
    [PreservesFilteredColimitsOfSize.{u, u} (CategoryTheory.forget A)]
    [HasColimitsOfSize.{u, u} A] [HasProducts.{u} A] {U : X.Etale}
    (s t : ToType (F.obj.obj (op U))) {Z : Over X} (y : Z ⟶ (Etale.forget X).obj U) :
    ((piXPullback X A).obj F).obj.map y.op (((piXAdjunction X A).unit.app F).hom.app (op U) s) =
        ((piXPullback X A).obj F).obj.map y.op
          (((piXAdjunction X A).unit.app F).hom.app (op U) t) ↔
      Set.range y.left ⊆ (F.smallEtaleEqLocus s t : Set U.left) := by
  constructor
  · -- At a geometric point over each `z ∈ Z`, the restrictions are the germs of `s` and `t`.
    rintro h _ ⟨z, rfl⟩
    let p := TauCeti.AlgebraicGeometry.Scheme.GeometricPoint.ofPoint z
    let y' : Over.mk (p.hom ≫ Z.hom) ⟶ (Etale.forget X).obj U :=
      Over.homMk (U := Over.mk (p.hom ≫ Z.hom)) p.hom rfl ≫ y
    have key (a : ToType (F.obj.obj (op U))) :
        (piXPullbackCompEvaluationIso A (p.hom ≫ Z.hom)).hom.app F
          (((piXPullback X A).obj F).obj.map y'.op
            (((piXAdjunction X A).unit.app F).hom.app (op U) a)) =
          (pointSmallEtale (p.hom ≫ Z.hom)).toPresheafFiber U y' F.obj a := by
      have := ConcreteCategory.congr_hom
        (unit_map_piXPullbackCompEvaluationIso_hom A (p.hom ≫ Z.hom) F U y') a
      rw [ConcreteCategory.comp_apply] at this
      -- The middle object is the sections of `π_X⁻¹ F` over `U` on one side and of its direct image
      -- on the other, equal only after unfolding the direct image, so `rw` cannot split it.
      erw [ConcreteCategory.comp_apply] at this
      exact this
    have h' : ((piXPullback X A).obj F).obj.map y'.op
          (((piXAdjunction X A).unit.app F).hom.app (op U) s) =
        ((piXPullback X A).obj F).obj.map y'.op
          (((piXAdjunction X A).unit.app F).hom.app (op U) t) := by
      rw [show y' = _ from rfl, op_comp, Functor.map_comp]
      -- As above, `erw` crosses the direct image in the type of the unit.
      erw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, h]
    have hmem := (F.mem_smallEtaleEqLocus_iff_toPresheafFiber _ y' s t).2
      ((key s).symm.trans ((congrArg _ h').trans (key t)))
    have hz : y'.left (default : Spec (.of p.Ω)) = y.left z := by
      rw [show y' = _ from rfl, Over.comp_left, Scheme.Hom.comp_apply]
      exact congrArg y.left
        (TauCeti.AlgebraicGeometry.Scheme.GeometricPoint.ofPoint_hom_apply z _)
    exact hz ▸ hmem
  · exact map_piXAdjunction_unit_app_eq_of_range_subset F

end Unit

/-! ### Base change -/

section BaseChange

variable [(piXPushforward X A).IsRightAdjoint] (F : Sheaf (smallEtaleTopology X) A)
  [PreservesFilteredColimitsOfSize.{u, u} (CategoryTheory.forget A)]
  [HasColimitsOfSize.{u, u} A] [HasProducts.{u} A]
  {Y : Over X} [(piXPushforward Y.left A).IsRightAdjoint]
  [(Y.hom.smallEtalePushforward A).IsRightAdjoint]
  [∀ G : Y.left.Etaleᵒᵖ ⥤ A, (Etale.forget Y.left).op.HasPointwiseRightKanExtension G]
  [(smallEtaleTopology Y.left).HasSheafCompose (CategoryTheory.forget A)]

/-- The restrictions of two sections of `π_X⁻¹ F` over `Y` along `h : Z ⟶ Y` agree exactly when
`h` lands in a certain open of `Y`. Over the big étale site of `Y`, `π_X⁻¹ F` is `π_Y⁻¹ (f⁻¹ F)`
for the structure morphism `f` of `Y` (`piXPullbackBaseChangeIso`), whose sections over `Y` come
from `Γ(Y_ét, f⁻¹ F)`, so the open is an agreement locus of `f⁻¹ F`. -/
private theorem exists_opens_forall_piXPullback_map_eq_map_iff
    (a b : ToType (((piXPullback X A).obj F).obj.obj (op Y))) :
    ∃ E : Y.left.Opens, ∀ ⦃Z : Over X⦄ (h : Z ⟶ Y),
      ((piXPullback X A).obj F).obj.map h.op a = ((piXPullback X A).obj F).obj.map h.op b ↔
        Set.range h.left ⊆ (E : Set Y.left) := by
  let P := (piXPullback X A).obj F
  let G := (Y.hom.smallEtalePullback A).obj F
  let e := (piXPullbackBaseChangeIso A Y.hom).app F
  let j : (Over.map Y.hom).obj (Over.mk (𝟙 Y.left)) ⟶ Y := Over.homMk (𝟙 Y.left)
  have hunit := ConcreteCategory.bijective_of_isIso
    (((piXAdjunction Y.left A).unit.app G).hom.app (op (Etale.mk (𝟙 Y.left))))
  obtain ⟨s, hs⟩ := hunit.2 (e.inv.hom.app (op (Over.mk (𝟙 Y.left))) (P.obj.map j.op a))
  obtain ⟨t, ht⟩ := hunit.2 (e.inv.hom.app (op (Over.mk (𝟙 Y.left))) (P.obj.map j.op b))
  refine ⟨G.smallEtaleEqLocus s t, fun Z h ↦ ?_⟩
  let y : Over.mk h.left ⟶ (Etale.forget Y.left).obj (Etale.mk (𝟙 Y.left)) :=
    Over.homMk h.left (by simp)
  let ι : Z ≅ (Over.map Y.hom).obj (Over.mk h.left) :=
    Over.isoMk (Iso.refl Z.left) (by simp)
  -- `h` factors through `(Over.map Y.hom).map y`, up to the identification `ι` of `Z` with the
  -- `X`-scheme `Z ⟶ Y ⟶ X`. The underlying morphisms agree only after unfolding `Over.homMk`.
  have hh : h = ι.hom ≫ (Over.map Y.hom).map y ≫ j := by ext; simp [ι, y, j]; rfl
  refine Iff.trans ?_ (G.map_piXAdjunction_unit_app_eq_iff_range_subset_smallEtaleEqLocus s t y)
  have hcomp (x : ToType (P.obj.obj (op Y))) : P.obj.map h.op x =
      P.obj.map ι.hom.op (P.obj.map ((Over.map Y.hom).map y).op (P.obj.map j.op x)) := by
    rw [congrArg (fun k ↦ P.obj.map k.op x) hh, op_comp, Functor.map_comp,
      ConcreteCategory.comp_apply]
    exact congrArg _ ((ConcreteCategory.congr_hom
      (P.obj.map_comp j.op ((Over.map Y.hom).map y).op) x).trans
        (ConcreteCategory.comp_apply _ _ _))
  have hnat (x : ToType (P.obj.obj (op ((Over.map Y.hom).obj (Over.mk (𝟙 Y.left)))))) :
      ((piXPullback Y.left A).obj G).obj.map y.op (e.inv.hom.app (op (Over.mk (𝟙 Y.left))) x) =
        e.inv.hom.app (op (Over.mk h.left)) (P.obj.map ((Over.map Y.hom).map y).op x) :=
    (NatTrans.naturality_apply e.inv.hom y.op x).symm
  rw [hs, ht, hnat, hnat, hcomp, hcomp]
  exact (ConcreteCategory.bijective_of_isIso (P.obj.map ι.hom.op)).1.eq_iff.trans
    (ConcreteCategory.bijective_of_isIso (e.inv.hom.app (op (Over.mk h.left)))).1.eq_iff.symm

/-- **The agreement locus of sections of `π_X⁻¹ F` governs restriction** (Stacks, Lemma 59.39.1,
for the big étale site). For sections `a, b` of `π_X⁻¹ F` over an `X`-scheme `Y` and any morphism
`h : Z ⟶ Y` of `X`-schemes, the restrictions of `a` and `b` along `h` agree if and only if `h`
lands in the agreement locus of `a` and `b`. -/
theorem piXPullback_map_eq_map_iff_range_subset_bigEtaleEqLocus
    (a b : ToType (((piXPullback X A).obj F).obj.obj (op Y))) {Z : Over X} (h : Z ⟶ Y) :
    ((piXPullback X A).obj F).obj.map h.op a = ((piXPullback X A).obj F).obj.map h.op b ↔
      Set.range h.left ⊆ (((piXPullback X A).obj F).bigEtaleEqLocus a b : Set Y.left) := by
  obtain ⟨E, hE⟩ := exists_opens_forall_piXPullback_map_eq_map_iff F a b
  rw [bigEtaleEqLocus_eq_of_forall _ E hE]
  exact hE h

/-- **The agreement locus of sections of `π_X⁻¹ F` is stable under base change.** For a morphism
`h : Z ⟶ Y` of `X`-schemes, the agreement locus of the restrictions of `a` and `b` to `Z` is the
preimage of the agreement locus of `a` and `b`. -/
theorem bigEtaleEqLocus_piXPullback_map (a b : ToType (((piXPullback X A).obj F).obj.obj (op Y)))
    {Z : Over X} (h : Z ⟶ Y) :
    ((piXPullback X A).obj F).bigEtaleEqLocus (((piXPullback X A).obj F).obj.map h.op a)
        (((piXPullback X A).obj F).obj.map h.op b) =
      h.left ⁻¹ᵁ ((piXPullback X A).obj F).bigEtaleEqLocus a b := by
  let P := (piXPullback X A).obj F
  have hcomp {V : Over X} (g : V ⟶ Z) (c : ToType (P.obj.obj (op Y))) :
      P.obj.map g.op (P.obj.map h.op c) = P.obj.map (g ≫ h).op c := by
    rw [op_comp, Functor.map_comp, ConcreteCategory.comp_apply]
  refine SetLike.ext fun z ↦ ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
  · obtain ⟨V, g, hg, -, v, rfl⟩ := mem_bigEtaleEqLocus_iff.1 hz
    rw [hcomp, hcomp, piXPullback_map_eq_map_iff_range_subset_bigEtaleEqLocus] at hg
    exact hg ⟨v, rfl⟩
  · -- The inclusion of the preimage `W` of the agreement locus is étale, and `a` and `b` agree
    -- along its composite with `h`.
    let W := h.left ⁻¹ᵁ P.bigEtaleEqLocus a b
    let g : Over.mk (W.ι ≫ Z.hom) ⟶ Z := Over.homMk W.ι
    refine mem_bigEtaleEqLocus_iff.2 ⟨_, g, ?_, inferInstanceAs (Etale W.ι), ⟨z, hz⟩, rfl⟩
    rw [hcomp, hcomp, piXPullback_map_eq_map_iff_range_subset_bigEtaleEqLocus]
    rintro _ ⟨w, rfl⟩
    exact w.property

/-- Two sections of `π_X⁻¹ F` are equal if and only if their agreement locus is everything. -/
@[simp]
theorem bigEtaleEqLocus_piXPullback_eq_top_iff
    {a b : ToType (((piXPullback X A).obj F).obj.obj (op Y))} :
    ((piXPullback X A).obj F).bigEtaleEqLocus a b = ⊤ ↔ a = b := by
  have h := piXPullback_map_eq_map_iff_range_subset_bigEtaleEqLocus F a b (𝟙 Y)
  rw [op_id, Functor.map_id, ConcreteCategory.id_apply, ConcreteCategory.id_apply] at h
  rw [h]
  refine ⟨fun hE _ _ ↦ ?_, fun hE ↦ top_unique fun y _ ↦ hE ⟨y, by simp⟩⟩
  rw [hE]
  trivial

/-- **Restriction of sections of `π_X⁻¹ F` along a jointly surjective family is jointly
injective.** Two sections of `π_X⁻¹ F` over `Y` that agree after restriction along each member of
a family of morphisms of `X`-schemes `g i : Z i ⟶ Y` whose images cover `Y` are equal. -/
theorem eq_of_piXPullback_map_eq_of_iUnion_range_eq_univ {ι : Type*} {Z : ι → Over X}
    (g : ∀ i, Z i ⟶ Y) (hg : ⋃ i, Set.range (g i).left = .univ)
    {a b : ToType (((piXPullback X A).obj F).obj.obj (op Y))}
    (h : ∀ i, ((piXPullback X A).obj F).obj.map (g i).op a =
      ((piXPullback X A).obj F).obj.map (g i).op b) :
    a = b := by
  refine (bigEtaleEqLocus_piXPullback_eq_top_iff F).1 (top_unique fun y _ ↦ ?_)
  obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hg ▸ Set.mem_univ y)
  exact (piXPullback_map_eq_map_iff_range_subset_bigEtaleEqLocus F a b (g i)).1 (h i) hi

/-- **Restriction of sections of `π_X⁻¹ F` along a surjective morphism is injective.** -/
theorem piXPullback_map_injective_of_surjective {Z : Over X} (h : Z ⟶ Y) [Surjective h.left] :
    Function.Injective (((piXPullback X A).obj F).obj.map h.op) := fun a b hab ↦
  eq_of_piXPullback_map_eq_of_iUnion_range_eq_univ F (fun _ : Unit ↦ h)
    (by rw [Set.iUnion_const]; exact h.left.surjective.range_eq) fun _ ↦ hab

end BaseChange

/-! ### Separation for the fpqc topology -/

section Fpqc

variable [PreservesFilteredColimitsOfSize.{u, u} (CategoryTheory.forget A)]
  [HasColimitsOfSize.{u, u} A] [HasProducts.{u} A]
  [∀ T : Scheme.{u}, (piXPushforward T A).IsRightAdjoint]
  [∀ {T : Scheme.{u}} (f : T ⟶ X), (f.smallEtalePushforward A).IsRightAdjoint]
  [∀ (T : Scheme.{u}) (G : T.Etaleᵒᵖ ⥤ A), (Etale.forget T).op.HasPointwiseRightKanExtension G]
  [∀ T : Scheme.{u}, (smallEtaleTopology T).HasSheafCompose (CategoryTheory.forget A)]
  (F : Sheaf (smallEtaleTopology X) A)

/-- **`π_X⁻¹ F` is separated for the fpqc topology.** Two sections of `π_X⁻¹ F` over an `X`-scheme
that agree on the members of an fpqc covering sieve are equal. This is the separation half of the
fpqc sheaf property of `π_X⁻¹ F` (Stacks, Lemma 59.39.2). -/
theorem isSeparated_piXPullback_fpqcTopology :
    Presieve.IsSeparated (fpqcTopology.over X)
      (((piXPullback X A).obj F).obj ⋙ CategoryTheory.forget A) := by
  intro Y S hS x t₁ t₂ h₁ h₂
  refine eq_of_piXPullback_map_eq_of_iUnion_range_eq_univ F
    (fun p : {p : Σ Z : Over X, Z ⟶ Y // S p.snd} ↦ p.val.snd) ?_
    fun p ↦ (h₁ p.val.snd p.property).trans (h₂ p.val.snd p.property).symm
  refine Set.eq_univ_of_forall fun y ↦ ?_
  obtain ⟨W, g, hg, w, rfl⟩ := TauCeti.AlgebraicGeometry.Scheme.exists_mem_range_of_mem_fpqcTopology
    ((GrothendieckTopology.mem_over_iff _ S).1 hS) y
  exact Set.mem_iUnion.2
    ⟨⟨⟨_, (Over.homMk g : Over.mk (g ≫ Y.hom) ⟶ Y)⟩, (Sieve.overEquiv_iff S g).1 hg⟩, w, rfl⟩

end Fpqc

/- The results apply to abelian sheaves with coefficients in `AddCommGrpCat.{u + 1}`, for which the
inverse image `π_X⁻¹` exists on every scheme. The forgetful functor preserves filtered colimits of
size `u + 1`, hence of size `u`. -/
example (F : Sheaf (smallEtaleTopology X) AddCommGrpCat.{u + 1}) :
    Presieve.IsSeparated (fpqcTopology.over X)
      (((piXPullback X AddCommGrpCat.{u + 1}).obj F).obj ⋙ CategoryTheory.forget _) :=
  letI : PreservesFilteredColimitsOfSize.{u, u} (CategoryTheory.forget AddCommGrpCat.{u + 1}) :=
    preservesFilteredColimitsOfSize_shrink.{u, u + 1, u, u + 1} _
  F.isSeparated_piXPullback_fpqcTopology

end CategoryTheory.Sheaf
