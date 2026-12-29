/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.Descent.GroupoidObject.Quotient.LocalEquivalence
public import TauCeti.CategoryTheory.Sites.GroupoidObject.Constructions

/-!
# Restricting a quotient stack along a functor

Let `P : D ⥤ C` be a functor, `G = (X, R)` a groupoid object in presheaves of sets on `C` and
`G.precomp P = (X ∘ P, R ∘ P)` its restriction to `D`. This file compares the quotient stack of the
restriction with the restriction of the quotient stack: if `P` is cocontinuous for topologies `K` on
`D` and `J` on `C`, then the restriction along `P` of `[X/R]` is the quotient stack
`[X ∘ P / R ∘ P]` (`TauCeti.Stack.quotient.precompEquivalence`).

The groupoid of sections of `G.precomp P` over `U` is the groupoid of sections of `G` over `P U`
(`TauCeti.CategoryTheory.GroupoidObject.precompFiberFunctor`), compatibly with restriction
(`TauCeti.CategoryTheory.GroupoidObject.toPseudofunctorPrecomp`). Composed with the restriction of
the projection to `[X/R]`, this gives a strong transformation from the prestack of `G.precomp P` to
the restriction of `[X/R]`, which is fully faithful, and locally essentially surjective because a
covering sieve of `P U` pulls back to a covering sieve of `U`. Its extension
`TauCeti.Stack.quotient.precompMap` to the quotient stack of `G.precomp P` is therefore an
equivalence on fibres as soon as both sides are stacks.

For the slices of a site this is the base change of quotient stacks: for `g : Y ⟶ X`, the functor
`Over.map g : Over Y ⥤ Over X` is cocontinuous and the restriction of a stack along it is a stack
(`CategoryTheory.Pseudofunctor.isStack_overMap`).

## Main declarations

* `TauCeti.CategoryTheory.GroupoidObject.toPseudofunctorPrecomp G P`: the identification of the
  prestack of `G.precomp P` with the restriction of the prestack of `G`.
* `TauCeti.CategoryTheory.GroupoidObject.isPrestack_toPseudofunctor_precomp`: the restriction
  along a continuous functor of a groupoid object whose presheaf of arrows is a sheaf is a prestack.
* `TauCeti.Stack.quotient.precompMap J K G P`: the strong transformation
  `[X ∘ P / R ∘ P] ⟶ P^* [X/R]`, with `TauCeti.Stack.quotient.unitCompPrecompMapIso`.
* `TauCeti.Stack.quotient.isEquivalence_precompMap_app`,
  `TauCeti.Stack.quotient.precompEquivalence`: it is an equivalence.
* `CategoryTheory.Pseudofunctor.StrongTrans.isLocallyEssSurj_whiskerLeft`: restriction along a
  cocontinuous functor preserves local essential surjectivity.

## References

* [Stacks Project, Section 78.20](https://stacks.math.columbia.edu/tag/044O)
-/

public noncomputable section

universe w' w v' v u' u

open CategoryTheory Limits Opposite Bicategory Pseudofunctor
open scoped Pseudofunctor.StrongTrans

namespace CategoryTheory.Pseudofunctor.StrongTrans

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
  {F G : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, w'}} (P : D ⥤ C)
  (K : GrothendieckTopology D) (J : GrothendieckTopology C)

/-- **Restriction preserves local essential surjectivity.** If `η : F ⟶ G` is locally essentially
surjective for `J` and `P : D ⥤ C` is cocontinuous for `K` and `J`, then the restriction of `η`
along `P` is locally essentially surjective for `K`: a covering sieve of `P U` on which an object
lifts pulls back to a covering sieve of `U`. -/
theorem isLocallyEssSurj_whiskerLeft (η : F ⟶ G) [η.IsLocallyEssSurj J] [P.IsCocontinuous K J] :
    (P.op.toPseudofunctor.whiskerLeft η).IsLocallyEssSurj K where
  exists_covering_lift {U} y := by
    obtain ⟨R, hR, h⟩ := IsLocallyEssSurj.exists_covering_lift (η := η) (J := J) y
    exact ⟨R.functorPullback P, P.cover_lift K J hR, fun V f hf ↦ h (P.map f) hf⟩

end CategoryTheory.Pseudofunctor.StrongTrans

namespace TauCeti.CategoryTheory.GroupoidObject

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
  (G : GroupoidObject.{w} C) (P : D ⥤ C)

/-- The groupoid of sections of the restriction of `G` along `P` over `U` is the groupoid of
sections of `G` over `P U`: this functor keeps the underlying sections of objects and arrows. -/
@[expose, simps]
def precompFiberFunctor (U : Dᵒᵖ) : Fiber.{w'} (G.precomp P) U ⥤ Fiber.{w'} G (P.op.obj U) where
  obj x := ⟨x.as⟩
  map φ := ⟨φ.arr, φ.s_arr, φ.t_arr⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The functor `precompFiberFunctor` is fully faithful: arrows of `G.precomp P` over `U` are arrows
of `G` over `P U`. -/
def fullyFaithfulPrecompFiberFunctor (U : Dᵒᵖ) :
    (precompFiberFunctor.{w'} G P U).FullyFaithful where
  preimage φ := ⟨φ.arr, φ.s_arr, φ.t_arr⟩

/-- The functor `precompFiberFunctor` is essentially surjective, in fact surjective on objects. -/
instance essSurj_precompFiberFunctor (U : Dᵒᵖ) : (precompFiberFunctor.{w'} G P U).EssSurj :=
  ⟨fun x ↦ ⟨⟨x.as⟩, ⟨Iso.refl _⟩⟩⟩

variable {G} in
/-- The flexible unit comparisons of the pseudofunctor of `G` are identity arrows. -/
lemma toPseudofunctor_mapId'_hom_app_arr {a : LocallyDiscrete Cᵒᵖ} (u : a ⟶ a) (hu : u = 𝟙 a)
    (x : (toPseudofunctor.{w'} G).obj a) :
    (((toPseudofunctor.{w'} G).mapId' u hu).hom.toNatTrans.app x).arr =
      G.e.app a.as (((toPseudofunctor.{w'} G).map u).toFunctor.obj x).as := by
  subst hu
  rw [mapId'_eq_mapId]
  exact toPseudofunctor_mapId_hom_app_arr x

variable {G} in
/-- The flexible composition comparisons of the pseudofunctor of `G` are identity arrows. -/
lemma toPseudofunctor_mapComp'_hom_app_arr {a b c : LocallyDiscrete Cᵒᵖ} (f : a ⟶ b) (g : b ⟶ c)
    (fg : a ⟶ c) (h : f ≫ g = fg) (x : (toPseudofunctor.{w'} G).obj a) :
    (((toPseudofunctor.{w'} G).mapComp' f g fg h).hom.toNatTrans.app x).arr =
      G.e.app c.as (((toPseudofunctor.{w'} G).map fg).toFunctor.obj x).as := by
  subst h
  rw [mapComp'_eq_mapComp]
  exact toPseudofunctor_mapComp_hom_app_arr f g x

variable {G} in
/-- Two parallel morphisms of the groupoid of sections of `G` whose underlying arrows are identity
arrows are equal. -/
lemma Fiber.hom_ext_of_arr_eq_e {U : Cᵒᵖ} {x y : Fiber.{w'} G U} {φ ψ : x ⟶ y} {z z' : G.X.obj U}
    (hφ : φ.arr = G.e.app U z) (hψ : ψ.arr = G.e.app U z') : φ = ψ := by
  have h₁ : z = x.as := by rw [← G.s_e z, ← hφ, φ.s_arr]
  have h₂ : z' = x.as := by rw [← G.s_e z', ← hψ, ψ.s_arr]
  exact Fiber.hom_ext (by rw [hφ, hψ, h₁, h₂])

variable {G} in
/-- A composite of identity arrows of the groupoid of sections of `G` is an identity arrow. -/
lemma Fiber.comp_arr_of_arr_eq_e {U : Cᵒᵖ} {x y z : Fiber.{w'} G U} {φ : x ⟶ y} {ψ : y ⟶ z}
    {a b : G.X.obj U} (hφ : φ.arr = G.e.app U a) (hψ : ψ.arr = G.e.app U b) :
    (φ ≫ ψ).arr = G.e.app U b := by
  rw [Fiber.comp_arr]
  exact (G.c_congr hφ hψ _).trans (G.e_c' _ _ _)

/-- The unit comparisons of the restriction of the pseudofunctor of `G` along `P` are identity
arrows. -/
lemma comp_toPseudofunctor_mapId_hom_app_arr (a : LocallyDiscrete Dᵒᵖ)
    (x : (P.op.toPseudofunctor.comp (toPseudofunctor.{w'} G)).obj a) :
    (((P.op.toPseudofunctor.comp (toPseudofunctor.{w'} G)).mapId a).hom.toNatTrans.app x).arr =
      G.e.app (P.op.obj a.as)
        (((P.op.toPseudofunctor.comp (toPseudofunctor.{w'} G)).map (𝟙 a)).toFunctor.obj x).as := by
  rw [comp_mapId_eq_mapId']
  exact toPseudofunctor_mapId'_hom_app_arr _ _ x

/-- The composition comparisons of the restriction of the pseudofunctor of `G` along `P` are
identity arrows. -/
lemma comp_toPseudofunctor_mapComp_hom_app_arr {a b c : LocallyDiscrete Dᵒᵖ} (f : a ⟶ b)
    (g : b ⟶ c) (x : (P.op.toPseudofunctor.comp (toPseudofunctor.{w'} G)).obj a) :
    (((P.op.toPseudofunctor.comp (toPseudofunctor.{w'} G)).mapComp f g).hom.toNatTrans.app
      x).arr =
      G.e.app (P.op.obj c.as)
        (((P.op.toPseudofunctor.comp (toPseudofunctor.{w'} G)).map (f ≫ g)).toFunctor.obj
          x).as := by
  rw [comp_mapComp_eq_mapComp']
  exact toPseudofunctor_mapComp'_hom_app_arr _ _ _ _ x

private lemma precompFiberFunctor_obj_eq {a b : LocallyDiscrete Dᵒᵖ} (f : a ⟶ b)
    (x : (toPseudofunctor.{w'} (G.precomp P)).obj a) :
    (precompFiberFunctor G P b.as).obj
        (((toPseudofunctor.{w'} (G.precomp P)).map f).toFunctor.obj x) =
      ((P.op.toPseudofunctor.comp (toPseudofunctor.{w'} G)).map f).toFunctor.obj
        ((precompFiberFunctor G P a.as).obj x) :=
  Fiber.ext ((toPseudofunctor_map_obj_as f x).trans
    (toPseudofunctor_map_obj_as (G := G) (P.op.toPseudofunctor.map f) ⟨x.as⟩).symm)

/-- The naturality isomorphisms of `toPseudofunctorPrecomp`: both composites keep the underlying
sections, so these are identities between equal objects. -/
def toPseudofunctorPrecompNatIso {a b : LocallyDiscrete Dᵒᵖ} (f : a ⟶ b) :
    ((toPseudofunctor.{w'} (G.precomp P)).map f).toFunctor ⋙ precompFiberFunctor G P b.as ≅
      precompFiberFunctor G P a.as ⋙
        ((P.op.toPseudofunctor.comp (toPseudofunctor.{w'} G)).map f).toFunctor :=
  NatIso.ofComponents (fun x ↦ eqToIso (precompFiberFunctor_obj_eq G P f x)) (fun {x y} φ ↦
    Fiber.hom_ext <| (toPseudofunctor_comp_arr_of_right _ (toPseudofunctor_eqToHom_arr
      (precompFiberFunctor_obj_eq G P f y))).trans <|
        (toPseudofunctor_map_map_arr f φ).trans <|
          (toPseudofunctor_map_map_arr (G := G) (P.op.toPseudofunctor.map f)
            ((precompFiberFunctor G P a.as).map φ)).symm.trans
            (toPseudofunctor_comp_arr_of_left _ (toPseudofunctor_eqToHom_arr
              (precompFiberFunctor_obj_eq G P f x))).symm)

/-- The naturality isomorphisms of `toPseudofunctorPrecomp` are identity arrows. -/
lemma toPseudofunctorPrecompNatIso_hom_app_arr {a b : LocallyDiscrete Dᵒᵖ} (f : a ⟶ b)
    (x : (toPseudofunctor.{w'} (G.precomp P)).obj a) :
    ((toPseudofunctorPrecompNatIso G P f).hom.app x).arr =
      G.e.app (P.op.obj b.as) ((precompFiberFunctor G P b.as).obj
        (((toPseudofunctor.{w'} (G.precomp P)).map f).toFunctor.obj x)).as :=
  toPseudofunctor_eqToHom_arr (precompFiberFunctor_obj_eq G P f x)

/-- **The prestack of the restriction of `G` along `P` is the restriction of the prestack of `G`.**
The components are the functors `precompFiberFunctor`, which keep the underlying sections, and the
naturality isomorphisms are identities. -/
-- The body is exposed so that the component formula below typechecks.
@[expose] def toPseudofunctorPrecomp :
    toPseudofunctor.{w'} (G.precomp P) ⟶ P.op.toPseudofunctor.comp (toPseudofunctor.{w'} G) where
  app a := (precompFiberFunctor G P a.as).toCatHom
  naturality f := Cat.Hom.isoMk (toPseudofunctorPrecompNatIso G P f)
  naturality_naturality η := naturality_naturality_of_locallyDiscrete
    (toPseudofunctor.{w'} (G.precomp P)) (P.op.toPseudofunctor.comp (toPseudofunctor.{w'} G))
    (fun a ↦ (precompFiberFunctor G P a.as).toCatHom)
    (fun f ↦ Cat.Hom.isoMk (toPseudofunctorPrecompNatIso G P f)) η
  -- In both coherence conditions, both sides are identity arrows of `G`: the comparison
  -- isomorphisms of the two pseudofunctors and the naturality isomorphisms are identity arrows.
  naturality_id a :=
    Cat.comp_whiskerLeft_eq_whiskerRight_comp_leftUnitor_hom_comp_rightUnitor_inv _ _ _
      fun M ↦ Fiber.hom_ext_of_arr_eq_e
        (Fiber.comp_arr_of_arr_eq_e (toPseudofunctorPrecompNatIso_hom_app_arr G P _ M)
          (comp_toPseudofunctor_mapId_hom_app_arr G P a _))
        (toPseudofunctor_mapId_hom_app_arr (G := G.precomp P) M)
  naturality_comp f g :=
    Cat.comp_whiskerLeft_eq_whiskerRight_comp_associators _ _ _ _ _
      fun M ↦ Fiber.hom_ext_of_arr_eq_e
        (Fiber.comp_arr_of_arr_eq_e (toPseudofunctorPrecompNatIso_hom_app_arr G P _ M)
          (comp_toPseudofunctor_mapComp_hom_app_arr G P f g _))
        (Fiber.comp_arr_of_arr_eq_e (toPseudofunctor_mapComp_hom_app_arr (G := G.precomp P) f g M)
          (Fiber.comp_arr_of_arr_eq_e (toPseudofunctorPrecompNatIso_hom_app_arr G P g _)
            (toPseudofunctor_map_map_arr_of_eq (G := G) (P.op.toPseudofunctor.map g)
              (toPseudofunctorPrecompNatIso_hom_app_arr G P f M))))

/-- The components of `toPseudofunctorPrecomp` are the functors `precompFiberFunctor`. -/
@[simp]
lemma toPseudofunctorPrecomp_app_toFunctor (a : LocallyDiscrete Dᵒᵖ) :
    ((toPseudofunctorPrecomp.{w'} G P).app a).toFunctor = precompFiberFunctor G P a.as :=
  (rfl)

variable {G P} in
/-- The restriction of `G` along a continuous functor is a prestack if the presheaf of arrows of `G`
is a sheaf, since its presheaf of arrows is then a sheaf. -/
theorem isPrestack_toPseudofunctor_precomp (K : GrothendieckTopology D)
    (J : GrothendieckTopology C) [P.IsContinuous K J] (hR : Presieve.IsSheaf J G.R) :
    (toPseudofunctor.{w'} (G.precomp P)).IsPrestack K :=
  isPrestack_toPseudofunctor (P.op_comp_isSheaf_of_isSheaf_type (J := K) (K := J) hR)

end TauCeti.CategoryTheory.GroupoidObject

namespace TauCeti.Stack.quotient

open TauCeti.CategoryTheory TauCeti.CategoryTheory.GroupoidObject

variable {C : Type u} [Category.{v} C] {D : Type u} [Category.{v} D]
  (J : GrothendieckTopology C) (K : GrothendieckTopology D) [HasPullbacks C] [HasPullbacks D]
  (G : GroupoidObject.{w} C) [(toPseudofunctor.{max (w + 1) u v} G).IsPrestack J] (P : D ⥤ C)
  [(toPseudofunctor.{max (w + 1) u v} (G.precomp P)).IsPrestack K]
  [(P.op.toPseudofunctor.comp (quotient J G)).IsStack K]

/-- The strong transformation from the quotient stack `[X ∘ P / R ∘ P]` of the restriction of `G`
along `P` to the restriction along `P` of the quotient stack `[X/R]`: the extension of the
restriction of the projection `G ⟶ [X/R]`. -/
def precompMap : quotient K (G.precomp P) ⟶ P.op.toPseudofunctor.comp (quotient J G) :=
  desc K (toPseudofunctorPrecomp G P ≫ P.op.toPseudofunctor.whiskerLeft (unit J G))

/-- The strong transformation `precompMap` extends the restriction of the projection `G ⟶ [X/R]`. -/
def unitCompPrecompMapIso :
    unit K (G.precomp P) ≫ precompMap J K G P ≅
      toPseudofunctorPrecomp G P ≫ P.op.toPseudofunctor.whiskerLeft (unit J G) :=
  unitCompDescIso K _

/-- **The quotient stack of a restriction is the restriction of the quotient stack.** If `P` is
cocontinuous and both the quotient stack of `G.precomp P` and the restriction of `[X/R]` are stacks,
then `precompMap` is an equivalence on every fibre. -/
theorem isEquivalence_precompMap_app [P.IsCocontinuous K J]
    [(quotient K (G.precomp P)).IsStack K] (U : D) :
    ((precompMap J K G P).app (.mk (op U))).toFunctor.IsEquivalence :=
  have : (toPseudofunctorPrecomp G P).IsLocallyEssSurj K :=
    StrongTrans.isLocallyEssSurj_of_essSurj _ fun V ↦ essSurj_precompFiberFunctor G P (op V)
  have := StrongTrans.isLocallyEssSurj_whiskerLeft P K J (unit J G)
  isEquivalence_desc_app K _ (fun V ↦ (fullyFaithfulPrecompFiberFunctor G P (op V)).comp
    (Stackification.Obj.fullyFaithfulToObjFunctor.{w} J _ (P.obj V))) U

/-- The equivalence between the quotient stack of the restriction of `G` along a cocontinuous
functor `P` and the restriction of the quotient stack of `G`. -/
def precompEquivalence [P.IsCocontinuous K J] [(quotient K (G.precomp P)).IsStack K] :
    Bicategory.Equivalence (quotient K (G.precomp P)) (P.op.toPseudofunctor.comp (quotient J G)) :=
  have (a : LocallyDiscrete Dᵒᵖ) : ((precompMap J K G P).app a).toFunctor.IsEquivalence :=
    isEquivalence_precompMap_app J K G P a.as.unop
  (precompMap J K G P).equivalenceOfIsEquivalence

/-- The equivalence `precompEquivalence` is `precompMap`. -/
@[simp]
lemma precompEquivalence_hom [P.IsCocontinuous K J] [(quotient K (G.precomp P)).IsStack K] :
    (precompEquivalence J K G P).hom = precompMap J K G P :=
  (rfl)

end TauCeti.Stack.quotient
