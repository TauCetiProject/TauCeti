/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Sites.Etale.BaseChange
public import TauCeti.AlgebraicGeometry.Sites.Etale.GeometricPoint
public import TauCeti.AlgebraicGeometry.Sites.Etale.Pullback

/-!
# The open locus where two sections of an étale sheaf agree

Let `F` be a sheaf on the small étale site of a scheme `X`, with values in a concrete category
`A`, and let `s, t` be two sections of `F` over an étale `X`-scheme `U`. Their *agreement locus*
`CategoryTheory.Sheaf.smallEtaleEqLocus F s t` is the union of the images of the étale
morphisms `g : V ⟶ U` of étale `X`-schemes along which `s` and `t` restrict to the same section. It
is an open subset of `U`, since étale morphisms are open maps.

The locus is compatible with restriction along morphisms of étale `X`-schemes
(`CategoryTheory.Sheaf.smallEtaleEqLocus_map`), and it is the whole of `U` exactly when
`s = t` (`CategoryTheory.Sheaf.smallEtaleEqLocus_eq_top_iff`). It is computed by stalks: a
point `u` of `U` lies in it if and only if the germs of `s` and `t` agree at a geometric point of
`U` over `u`, and then they agree at every such geometric point
(`CategoryTheory.Sheaf.mem_smallEtaleEqLocus_iff_toPresheafFiber`).

The main result is Stacks, Lemma 59.39.1: the agreement locus is stable under arbitrary base
change. For a morphism of schemes `f : T ⟶ X`, the pullbacks of `s` and `t` to sections of the
inverse image `f⁻¹ F` over `U ×_X T` agree if and only if the projection `U ×_X T ⟶ U` lands in the
agreement locus
(`CategoryTheory.Sheaf.smallEtaleAdjunction_unit_app_eq_iff_range_subset_smallEtaleEqLocus`). One
direction compares stalks, since the stalk of `f⁻¹ F` at a geometric point `y` of `T` is the stalk
of `F` at `f ∘ y`; the other restricts to the base changes of the étale morphisms covering the
agreement locus. In particular, pulling back sections along a surjective morphism is injective
(`CategoryTheory.Sheaf.smallEtaleAdjunction_unit_app_injective`).

Stacks, Lemma 59.39.2 deduces from this that the inverse image of `F` on the big site of `X`,
`T ↦ Γ(T, f⁻¹ F)`, satisfies the sheaf condition for fpqc coverings, the input of Stacks,
Lemma 59.100.1 on the comparison `a_X` between big fppf sheaves and small étale sheaves
(`TauCeti/AlgebraicGeometry/Sites/Fppf/EtaleComparison.lean`).

## Main declarations

* `CategoryTheory.Sheaf.smallEtaleEqLocus`: the open locus where two sections agree.
* `CategoryTheory.Sheaf.smallEtaleEqLocus_map`: compatibility with restriction.
* `CategoryTheory.Sheaf.mem_smallEtaleEqLocus_iff_toPresheafFiber`: its points are those where
  the germs agree.
* `CategoryTheory.Sheaf.map_eq_map_iff_range_subset_smallEtaleEqLocus`: the locus is the
  largest open on which the two sections agree.
* `CategoryTheory.Sheaf.eq_of_smallEtale_iUnion_range_eq_univ`: two sections agreeing on the
  members of a jointly surjective étale family are equal.
* `CategoryTheory.Sheaf.smallEtaleAdjunction_unit_app_eq_iff_range_subset_smallEtaleEqLocus`:
  stability under base change.
* `CategoryTheory.Sheaf.smallEtaleAdjunction_unit_app_injective`: injectivity of pullback of
  sections along surjective morphisms.

## References

* [Stacks Project, Lemma 59.39.1](https://stacks.math.columbia.edu/tag/09XM).
* [Stacks Project, Lemma 59.39.2](https://stacks.math.columbia.edu/tag/09XN).
-/

public section

universe u

open AlgebraicGeometry Scheme CategoryTheory Limits Opposite TopologicalSpace

namespace CategoryTheory.Sheaf

variable {X : Scheme.{u}} {A : Type*} [Category* A] {FA : A → A → Type*} {CA : A → Type u}
  [∀ M N, FunLike (FA M N) (CA M) (CA N)] [ConcreteCategory.{u} A FA]
  (F : Sheaf (smallEtaleTopology X) A) {U : X.Etale}

/-- **The agreement locus of two sections of an étale sheaf.** For sections `s, t` of a sheaf `F`
on the small étale site of `X` over an étale `X`-scheme `U`, the open subset of `U` that is the
union of the images of the étale morphisms `g : V ⟶ U` with `s|_V = t|_V`. -/
def smallEtaleEqLocus (s t : ToType (F.obj.obj (op U))) : U.left.Opens where
  carrier := ⋃ (p : Σ V : X.Etale, V ⟶ U) (_ : F.obj.map p.2.op s = F.obj.map p.2.op t),
    Set.range p.2.left
  is_open' := isOpen_iUnion fun p ↦ isOpen_iUnion fun _ ↦ p.2.left.isOpenMap.isOpen_range

variable {F} in
theorem mem_smallEtaleEqLocus_iff {s t : ToType (F.obj.obj (op U))} {x : U.left} :
    x ∈ smallEtaleEqLocus F s t ↔ ∃ (V : X.Etale) (g : V ⟶ U),
      F.obj.map g.op s = F.obj.map g.op t ∧ x ∈ Set.range g.left := by
  simp [smallEtaleEqLocus]

theorem smallEtaleEqLocus_comm (s t : ToType (F.obj.obj (op U))) :
    smallEtaleEqLocus F s t = smallEtaleEqLocus F t s :=
  SetLike.ext fun _ ↦ by simp only [mem_smallEtaleEqLocus_iff, eq_comm]

@[simp]
theorem smallEtaleEqLocus_self (s : ToType (F.obj.obj (op U))) : smallEtaleEqLocus F s s = ⊤ :=
  top_unique fun x _ ↦ mem_smallEtaleEqLocus_iff.2 ⟨U, 𝟙 U, rfl, x, rfl⟩

/-- **The agreement locus commutes with restriction.** For a morphism `g : V ⟶ U` of étale
`X`-schemes, the agreement locus of the restrictions of `s` and `t` to `V` is the preimage of the
agreement locus of `s` and `t`. -/
theorem smallEtaleEqLocus_map {V : X.Etale} (g : V ⟶ U) (s t : ToType (F.obj.obj (op U))) :
    smallEtaleEqLocus F (F.obj.map g.op s) (F.obj.map g.op t) =
      g.left ⁻¹ᵁ smallEtaleEqLocus F s t := by
  refine SetLike.ext fun v ↦ ⟨fun hv ↦ ?_, fun hv ↦ ?_⟩
  · obtain ⟨W, k, h, w, rfl⟩ := mem_smallEtaleEqLocus_iff.1 hv
    refine mem_smallEtaleEqLocus_iff.2 ⟨W, k ≫ g, ?_, w, rfl⟩
    simpa only [op_comp, Functor.map_comp, ConcreteCategory.comp_apply] using h
  · -- The fibre product `V ×_U W` of `g` with an étale `k : W ⟶ U` on which `s` and `t` agree
    -- contains a point over `v`, and both sections agree on it.
    obtain ⟨W, k, h, w, hw⟩ := mem_smallEtaleEqLocus_iff.1 hv
    obtain ⟨z, hz, -⟩ := Scheme.Pullback.exists_preimage_pullback v w hw.symm
    let P : X.Etale := Etale.mk (pullback.fst g.left k.left ≫ V.hom)
    let a : P ⟶ V := MorphismProperty.Over.homMk (pullback.fst g.left k.left) rfl trivial
    let b : P ⟶ W := MorphismProperty.Over.homMk (pullback.snd g.left k.left) (by
      have hk : k.left ≫ U.hom = W.hom := Over.w ((Etale.forget X).map k)
      have hg : g.left ≫ U.hom = V.hom := Over.w ((Etale.forget X).map g)
      -- The structure morphism of the étale `X`-scheme `P` is the composite `fst ≫ V.hom`.
      change pullback.snd g.left k.left ≫ W.hom = pullback.fst g.left k.left ≫ V.hom
      rw [← hk, ← hg, pullback.condition_assoc]) trivial
    have hab : a ≫ g = b ≫ k := MorphismProperty.Over.Hom.ext pullback.condition
    refine mem_smallEtaleEqLocus_iff.2 ⟨P, a, ?_, z, hz⟩
    simp only [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, hab]
    simp only [op_comp, Functor.map_comp, ConcreteCategory.comp_apply, h]

section Germ

variable [PreservesFilteredColimitsOfSize.{u, u} (CategoryTheory.forget A)]
  [HasColimitsOfSize.{u, u} A]

/-- **The agreement locus is computed by stalks.** For a geometric point `x : Spec Ω ⟶ X` and a lift
`y` of `x` to `U`, the image of `y` lies in the agreement locus of `s` and `t` if and only if the
germs of `s` and `t` at `y` agree. -/
theorem mem_smallEtaleEqLocus_iff_toPresheafFiber {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (x : Spec (.of Ω) ⟶ X) (y : (pointSmallEtale x).fiber.obj U)
    (s t : ToType (F.obj.obj (op U))) :
    y.left (default : Spec (.of Ω)) ∈ smallEtaleEqLocus F s t ↔
      (pointSmallEtale x).toPresheafFiber U y F.obj s =
        (pointSmallEtale x).toPresheafFiber U y F.obj t := by
  refine mem_smallEtaleEqLocus_iff.trans ⟨?_, ?_⟩
  · rintro ⟨V, g, h, v, hv⟩
    -- Lift `y` through the étale morphism `g` at the point `v` over the image of `y`.
    obtain ⟨l, hl, -⟩ := exists_fac_of_etale_of_isSepClosed g.left y.left v hv
    let y' : (pointSmallEtale x).fiber.obj V := Over.homMk l (by
      have hy : y.left ≫ U.hom = x := Over.w y
      have hg : g.left ≫ U.hom = V.hom := Over.w ((Etale.forget X).map g)
      -- The structure morphisms of `Over.mk x` and `(Etale.forget X).obj V` are `x` and `V.hom`
      -- by definition, but `rw` does not see through `Etale.forget`.
      change l ≫ V.hom = x
      rw [← hg, reassoc_of% hl]
      exact hy)
    have hy : (pointSmallEtale x).fiber.map g y' = y := Over.OverMorphism.ext hl
    rw [← hy, ← GrothendieckTopology.Point.toPresheafFiber_w_apply,
      ← GrothendieckTopology.Point.toPresheafFiber_w_apply, h]
  · intro h
    obtain ⟨V, g, y', hy', h⟩ := ((pointSmallEtale x).toPresheafFiber_eq_iff' U y s t).1 h
    refine ⟨V, g, h, y'.left (default : Spec (.of Ω)), ?_⟩
    rw [← hy']
    -- The fibre functor sends `y'` to `y' ≫ g`, whose underlying morphism is `y'.left ≫ g.left`.
    rfl

end Germ

section Separation

variable {Y : Scheme.{u}} (G : Sheaf (smallEtaleTopology Y) A)
  [(smallEtaleTopology Y).HasSheafCompose (CategoryTheory.forget A)]

/-- Two sections of an étale sheaf over `W` are equal if they agree on each member of a family of
étale morphisms `Z i ⟶ W` whose images cover `W`. -/
theorem eq_of_smallEtale_iUnion_range_eq_univ {W : Y.Etale} {ι : Type*} {Z : ι → Y.Etale}
    (g : ∀ i, Z i ⟶ W) (hg : ⋃ i, Set.range (g i).left = .univ)
    {a b : ToType (G.obj.obj (op W))} (h : ∀ i, G.obj.map (g i).op a = G.obj.map (g i).op b) :
    a = b := by
  have hG : Presieve.IsSheaf (smallEtaleTopology Y) (G.obj ⋙ CategoryTheory.forget A) :=
    (isSheaf_iff_isSheaf_of_type _ _).1
      ((sheafCompose _ (CategoryTheory.forget A)).obj G).property
  refine (hG _ ((ofArrows_mem_smallEtaleTopology_iff g).2 hg)).isSeparatedFor.ext ?_
  rintro V _ ⟨_, k, _, ⟨i⟩, rfl⟩
  simp [h i]

/-- Two sections of an étale sheaf are equal if and only if their agreement locus is everything. -/
@[simp]
theorem smallEtaleEqLocus_eq_top_iff {W : Y.Etale} {a b : ToType (G.obj.obj (op W))} :
    smallEtaleEqLocus G a b = ⊤ ↔ a = b := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ smallEtaleEqLocus_self G a⟩
  refine eq_of_smallEtale_iUnion_range_eq_univ G
    (fun p : {p : Σ V : Y.Etale, V ⟶ W // G.obj.map p.2.op a = G.obj.map p.2.op b} ↦ p.val.snd)
    (Set.eq_univ_of_forall fun x ↦ ?_) fun p ↦ p.property
  obtain ⟨V, g, hab, hx⟩ :=
    mem_smallEtaleEqLocus_iff.1 (h ▸ Set.mem_univ x : x ∈ smallEtaleEqLocus G a b)
  exact Set.mem_iUnion.2 ⟨⟨⟨V, g⟩, hab⟩, hx⟩

/-- **The universal property of the agreement locus.** Two sections of an étale sheaf over `W`
restrict to the same section along an étale morphism `g : V ⟶ W` if and only if the image of `g`
lies in their agreement locus; so the locus is the largest open on which they agree. -/
theorem map_eq_map_iff_range_subset_smallEtaleEqLocus {V W : Y.Etale} (g : V ⟶ W)
    {a b : ToType (G.obj.obj (op W))} :
    G.obj.map g.op a = G.obj.map g.op b ↔
      Set.range g.left ⊆ (smallEtaleEqLocus G a b : Set W.left) := by
  rw [← smallEtaleEqLocus_eq_top_iff G, smallEtaleEqLocus_map, ← SetLike.coe_set_eq,
    Opens.map_coe, Opens.coe_top, Set.preimage_eq_univ_iff]

end Separation

section BaseChange

variable [PreservesFilteredColimitsOfSize.{u, u} (CategoryTheory.forget A)]
  [HasColimitsOfSize.{u, u} A] [HasProducts.{u} A]
  {T : Scheme.{u}} (f : T ⟶ X) [(f.smallEtalePushforward A).IsRightAdjoint]

/-- **The agreement locus is stable under base change** (Stacks, Lemma 59.39.1). For a morphism
`f : T ⟶ X`, the pullbacks of `s` and `t` to sections of `f⁻¹ F` over `U ×_X T` agree if and only
if the projection `U ×_X T ⟶ U` lands in the agreement locus of `s` and `t`. -/
@[stacks 09XM]
theorem smallEtaleAdjunction_unit_app_eq_iff_range_subset_smallEtaleEqLocus
    [(smallEtaleTopology T).HasSheafCompose (CategoryTheory.forget A)]
    (s t : ToType (F.obj.obj (op U))) :
    ((f.smallEtaleAdjunction A).unit.app F).hom.app (op U) s =
        ((f.smallEtaleAdjunction A).unit.app F).hom.app (op U) t ↔
      Set.range (pullback.fst U.hom f) ⊆ (smallEtaleEqLocus F s t : Set U.left) := by
  constructor
  · rintro h _ ⟨z, rfl⟩
    -- The germs of the pullbacks at a geometric point `p` of `U ×_X T` over `z` agree, and they
    -- are the germs of `s` and `t` at the image of `p` in `U`.
    let p := TauCeti.AlgebraicGeometry.Scheme.GeometricPoint.ofPoint z
    let y : (pointSmallEtale (p.hom ≫ pullback.snd U.hom f)).fiber.obj
        (f.smallEtaleBaseChange.obj U) := Over.homMk p.hom rfl
    have key (a : ToType (F.obj.obj (op U))) :
        ((pointSmallEtale (p.hom ≫ pullback.snd U.hom f)).sheafPullbackCompSheafFiberIso
            f.smallEtaleBaseChange (f.pointSmallEtaleFiberCompIso _) A).hom.app F
          ((pointSmallEtale (p.hom ≫ pullback.snd U.hom f)).toPresheafFiber _ y
            ((f.smallEtalePullback A).obj F).obj
              (((f.smallEtaleAdjunction A).unit.app F).hom.app (op U) a)) =
        (pointSmallEtale ((p.hom ≫ pullback.snd U.hom f) ≫ f)).toPresheafFiber U
          ((f.pointSmallEtaleFiberCompIso _).hom.app U y) F.obj a := by
      have := ConcreteCategory.congr_hom
        (GrothendieckTopology.Point.unit_toPresheafFiber_sheafPullbackCompSheafFiberIso_hom_app
          _ _ (f.pointSmallEtaleFiberCompIso _) A F U y) a
      rw [ConcreteCategory.comp_apply] at this
      -- The middle object is the stalk `sheafFiber` on one side and `presheafFiber` on the other,
      -- equal only after unfolding `Point.sheafFiber`, so `rw` cannot split the composite.
      erw [ConcreteCategory.comp_apply] at this
      exact this
    have hmem := (mem_smallEtaleEqLocus_iff_toPresheafFiber F _ _ s t).2
      ((key s).symm.trans ((congrArg _ (congrArg _ h)).trans (key t)))
    have hleft : ((f.pointSmallEtaleFiberCompIso _).hom.app U y).left =
        p.hom ≫ pullback.fst U.hom f :=
      f.pointSmallEtaleFiberCompIso_hom_app_left _ U y
    have hz : (p.hom ≫ pullback.fst U.hom f) (default : Spec (.of p.Ω)) =
        pullback.fst U.hom f z := by
      rw [Scheme.Hom.comp_apply,
        TauCeti.AlgebraicGeometry.Scheme.GeometricPoint.ofPoint_hom_apply]
    rw [hleft] at hmem
    exact hz ▸ hmem
  · intro hW
    -- The base changes of the étale morphisms on which `s` and `t` agree cover `U ×_X T`.
    refine eq_of_smallEtale_iUnion_range_eq_univ ((f.smallEtalePullback A).obj F)
      (fun p : {p : Σ V : X.Etale, V ⟶ U // F.obj.map p.2.op s = F.obj.map p.2.op t} ↦
        f.smallEtaleBaseChange.map p.val.snd) ?_ fun p ↦ ?_
    · refine Set.eq_univ_of_forall fun z ↦ ?_
      obtain ⟨V, g, h, v, hv⟩ := mem_smallEtaleEqLocus_iff.1 (hW ⟨z, rfl⟩)
      refine Set.mem_iUnion.2 ⟨⟨⟨V, g⟩, h⟩, ?_⟩
      rw [f.range_smallEtaleBaseChange_map_left g]
      exact ⟨v, hv⟩
    · have hs := NatTrans.naturality_apply ((f.smallEtaleAdjunction A).unit.app F).hom
        p.val.snd.op s
      have ht := NatTrans.naturality_apply ((f.smallEtaleAdjunction A).unit.app F).hom
        p.val.snd.op t
      exact hs.symm.trans ((congrArg _ p.property).trans ht)

/-- **Pullback of sections along a surjective morphism is injective.** For a surjective morphism
`f : T ⟶ X`, two sections of `F` over `U` with the same pullback to `f⁻¹ F` are equal. -/
theorem smallEtaleAdjunction_unit_app_injective [Surjective f]
    [(smallEtaleTopology T).HasSheafCompose (CategoryTheory.forget A)]
    [(smallEtaleTopology X).HasSheafCompose (CategoryTheory.forget A)] :
    Function.Injective (((f.smallEtaleAdjunction A).unit.app F).hom.app (op U)) := by
  intro s t h
  rw [smallEtaleAdjunction_unit_app_eq_iff_range_subset_smallEtaleEqLocus] at h
  refine (smallEtaleEqLocus_eq_top_iff F).1 (top_unique fun x _ ↦ ?_)
  obtain ⟨z, rfl⟩ := (pullback.fst U.hom f).surjective x
  exact h ⟨z, rfl⟩

end BaseChange

end CategoryTheory.Sheaf
