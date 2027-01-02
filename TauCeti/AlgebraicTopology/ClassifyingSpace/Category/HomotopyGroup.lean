/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ClassifyingSpace.Category.Homotopy
public import TauCeti.AlgebraicTopology.ClassifyingSpace.Category.Properties
public import TauCeti.Topology.Homotopy.HomotopyGroup.BasepointChange
import TauCeti.AlgebraicTopology.ClassifyingSpace.Category.Prod
import TauCeti.CategoryTheory.Category.ULift
import TauCeti.Topology.Homotopy.HomotopyGroup.HomotopyEquiv
import TauCeti.Topology.Homotopy.HomotopyGroup.Product

/-!
# Homotopy groups of classifying spaces

The classifying space `BF` of a functor `F : C ⥤ D` sends the vertex of an object `c` to the vertex
of `F c`. A morphism `f : F c ⟶ d` then compares base points: the homomorphism
`F.classifyingSpaceHomotopyGroupHom f` from the homotopy groups of `BC` at the vertex of `c` to
those of `BD` at the vertex of `d` is the map induced by `BF`, followed by base-point change along
the edge of `f`.

These homomorphisms are functorial in the pair `(F, f)`. The identity functor with an identity
morphism induces the identity, and the pairs `(F, f)` and `(G, g)` compose to
`(F ⋙ G, G.map f ≫ g)`. A natural transformation `η : F ⟶ F'` identifies the pairs
`(F, η.app c ≫ f)` and `(F', f)`, because the homotopy from `BF` to `BF'` that `η` induces moves the
vertex of `c` along the edge of `η.app c`.

A constant functor induces the trivial homomorphism. A functor `F` for which `BF` is a weak homotopy
equivalence induces bijections; a left adjoint, in particular an equivalence of categories, is such
a functor. If the functor `(F, G) : E ⥤ C × D` with components `F : E ⥤ C` and `G : E ⥤ D` induces a
weak homotopy equivalence of classifying spaces, for example if it is a left adjoint, then `F` and
`G` together identify the homotopy groups of `BE` with the products of those of `BC` and of `BD`.

## Main definitions

* `CategoryTheory.Functor.classifyingSpaceHomotopyGroupHom`: the homomorphism of homotopy groups
  of classifying spaces induced by a functor and a morphism out of the image of the base point.

## Main results

* `CategoryTheory.Functor.classifyingSpaceHomotopyGroupHom_id`: the identity functor with an
  identity morphism induces the identity.
* `CategoryTheory.Functor.classifyingSpaceHomotopyGroupHom_comp`: composite pairs induce composite
  homomorphisms.
* `CategoryTheory.NatTrans.classifyingSpaceHomotopyGroupHom_app_comp`: a natural transformation
  `η : F ⟶ F'` identifies the homomorphisms of `(F, η.app c ≫ f)` and `(F', f)`.
* `CategoryTheory.Functor.classifyingSpaceHomotopyGroupHom_bijective_of_isWeakHomotopyEquivalence`:
  if `BF` is a weak homotopy equivalence, `F` induces bijections.
* `CategoryTheory.Functor.classifyingSpaceHomotopyGroupHom_bijective`: a left adjoint induces
  bijections.
* `CategoryTheory.Functor.isWeakHomotopyEquivalence_classifyingSpaceMap`,
  `CategoryTheory.Functor.isWeakHomotopyEquivalence_classifyingSpaceMap_of_isRightAdjoint`: left
  and right adjoints induce weak homotopy equivalences of classifying spaces.
* `TauCeti.CategoryTheory.classifyingSpace.isWeakHomotopyEquivalence_mapOfFunctor`,
  `classifyingSpace.isWeakHomotopyEquivalence_mapOfFunctor_of_isRightAdjoint`:
  left and right adjoints between categories in different universes induce weak homotopy
  equivalences.
* `TauCeti.CategoryTheory.classifyingSpace.isWeakHomotopyEquivalence_mapOfFunctor_iff_of_natTrans`:
  if there is a natural transformation `F ⟶ G`, then `F` induces a weak homotopy equivalence exactly
  when `G` does.
* `CategoryTheory.Functor.isWeakHomotopyEquivalence_prodMk_classifyingSpaceMap`: the components
  of a functor `E ⥤ C × D` which induces a weak homotopy equivalence of classifying spaces, for
  example of a left adjoint, induce a weak homotopy equivalence `BE → BC × BD`.
* `CategoryTheory.Functor.classifyingSpaceHomotopyGroupHom_prod_bijective`: the components of
  such a functor `E ⥤ C × D` induce a bijection onto the product of homotopy groups.
* `CategoryTheory.Functor.classifyingSpaceHomotopyGroupHom_fst_prod_snd_bijective`: the
  projections of `C × D` induce such a bijection for `B(C × D)`.
* `CategoryTheory.Functor.classifyingSpaceHomotopyGroupHom_eq_sectL_mul_sectR`: a functor
  `C × D ⥤ E` induces the product of the homomorphisms induced by its restrictions to the factors.
-/

public section

universe v₁ v₂ v u₁ u₂ u

namespace CategoryTheory.Functor

open TauCeti TauCeti.CategoryTheory TauCeti.CategoryTheory.classifyingSpace

variable {C D E : Type u} [Category.{v} C] [Category.{v} D] [Category.{v} E]
  {N : Type*} [Fintype N] [DecidableEq N] [Nonempty N]

/-- **The homomorphism of homotopy groups of a functor and a morphism.** For a functor
`F : C ⥤ D` and a morphism `f : F c ⟶ d`, the homomorphism from the homotopy groups of `BC` at the
vertex of `c` to those of `BD` at the vertex of `d`: the map induced by `BF`, which sends the vertex
of `c` to the vertex of `F c`, followed by base-point change along the edge of `f`. -/
noncomputable def classifyingSpaceHomotopyGroupHom (F : C ⥤ D) {c : C} {d : D} (f : F.obj c ⟶ d) :
    HomotopyGroup N (classifyingSpace C) (vertex c) →*
      HomotopyGroup N (classifyingSpace D) (vertex d) :=
  (homotopyGroupMulEquivOfPath (edge f)).toMonoidHom.comp
    (HomotopyGroup.mapHom F.classifyingSpaceMap.hom (F.classifyingSpaceMap_vertex c))

/-- `F.classifyingSpaceHomotopyGroupHom f` applies the map induced by `BF` and then transports
along the edge of `f`. -/
theorem classifyingSpaceHomotopyGroupHom_apply (F : C ⥤ D) {c : C} {d : D} (f : F.obj c ⟶ d)
    (a : HomotopyGroup N (classifyingSpace C) (vertex c)) :
    F.classifyingSpaceHomotopyGroupHom f a = homotopyGroupTransport (edge f)
      (HomotopyGroup.map F.classifyingSpaceMap.hom (F.classifyingSpaceMap_vertex c) a) := by
  rw [classifyingSpaceHomotopyGroupHom, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    homotopyGroupMulEquivOfPath_apply, HomotopyGroup.mapHom_apply]

/-- The identity functor with an identity morphism induces the identity. -/
@[simp]
theorem classifyingSpaceHomotopyGroupHom_id (c : C) :
    (𝟭 C).classifyingSpaceHomotopyGroupHom (N := N) (𝟙 c) = MonoidHom.id _ := by
  refine MonoidHom.ext fun a => ?_
  rw [classifyingSpaceHomotopyGroupHom_apply, MonoidHom.id_apply]
  dsimp only [Functor.id_obj]
  rw [edge_id, homotopyGroupTransport_refl, id_eq]
  exact (HomotopyGroup.map_congr (by rw [Functor.classifyingSpaceMap_id, TopCat.hom_id]) _ rfl
    a).trans (HomotopyGroup.map_id_apply a)

/-- **Composition.** The homomorphism of the composite pair `(F ⋙ G, G.map f ≫ g)` is the
composite of the homomorphisms of `(F, f)` and of `(G, g)`. -/
theorem classifyingSpaceHomotopyGroupHom_comp (F : C ⥤ D) (G : D ⥤ E) {c : C} {d : D}
    {e : E} (f : F.obj c ⟶ d) (g : G.obj d ⟶ e) :
    (F ⋙ G).classifyingSpaceHomotopyGroupHom (N := N) (G.map f ≫ g) =
      (G.classifyingSpaceHomotopyGroupHom g).comp (F.classifyingSpaceHomotopyGroupHom f) := by
  refine MonoidHom.ext fun a => ?_
  rw [MonoidHom.comp_apply, classifyingSpaceHomotopyGroupHom_apply,
    classifyingSpaceHomotopyGroupHom_apply, classifyingSpaceHomotopyGroupHom_apply,
    ← homotopyGroupTransport_congr (edge_trans_homotopic (G.map f) g),
    homotopyGroupTransport_trans, Function.comp_apply,
    -- `BG` carries the edge of `f` to the edge of `G.map f`, read from the image of `F c`.
    map_homotopyGroupTransport_of_homotopic G.classifyingSpaceMap.hom (edge f)
      (G.classifyingSpaceMap_vertex d)
      (P := (edge (G.map f)).cast (G.classifyingSpaceMap_vertex (F.obj c)) rfl)
      (by rw [map_edge]; exact .refl _), HomotopyGroup.map_comp_apply,
    homotopyGroupTransport_cast_map (f₁ := (F ⋙ G).classifyingSpaceMap.hom)
      (by rw [Functor.classifyingSpaceMap_comp, TopCat.hom_comp])
      ((F ⋙ G).classifyingSpaceMap_vertex c)]

/-- A constant functor induces the trivial homomorphism of homotopy groups. -/
@[simp]
theorem classifyingSpaceHomotopyGroupHom_const {c : C} {d d' : D} (f : d ⟶ d') :
    ((Functor.const C).obj d).classifyingSpaceHomotopyGroupHom (N := N) (c := c) f = 1 := by
  have h : ((Functor.const C).obj d).classifyingSpaceMap.hom.Nullhomotopic := by
    rw [Functor.classifyingSpaceMap_const]
    exact ContinuousMap.nullhomotopic_of_constant _
  refine MonoidHom.ext fun a ↦ ?_
  rw [classifyingSpaceHomotopyGroupHom, MonoidHom.comp_apply, HomotopyGroup.mapHom_apply,
    HomotopyGroup.map_eq_one_of_nullhomotopic h, map_one, one_apply]

/-- The map of classifying spaces induced by a left adjoint, for example by an equivalence of
categories, is a weak homotopy equivalence. -/
theorem isWeakHomotopyEquivalence_classifyingSpaceMap (F : C ⥤ D) [F.IsLeftAdjoint] :
    F.classifyingSpaceMap.hom.IsWeakHomotopyEquivalence := by
  let adj := Adjunction.ofIsLeftAdjoint F
  have h : F.classifyingSpaceMap.hom = adj.classifyingSpaceHomotopyEquiv.toFun :=
    ContinuousMap.ext fun x ↦ (adj.classifyingSpaceHomotopyEquiv_apply x).symm
  rw [h]
  exact ContinuousMap.HomotopyEquiv.isWeakHomotopyEquivalence _

/-- A functor with a left adjoint induces a weak homotopy equivalence of classifying spaces. -/
theorem isWeakHomotopyEquivalence_classifyingSpaceMap_of_isRightAdjoint (F : C ⥤ D)
    [F.IsRightAdjoint] : F.classifyingSpaceMap.hom.IsWeakHomotopyEquivalence := by
  let adj := Adjunction.ofIsRightAdjoint F
  have h : F.classifyingSpaceMap.hom = adj.classifyingSpaceHomotopyEquiv.symm.toFun :=
    ContinuousMap.ext fun x ↦ (adj.classifyingSpaceHomotopyEquiv_symm_apply x).symm
  rw [h]
  exact ContinuousMap.HomotopyEquiv.isWeakHomotopyEquivalence _

/-- If `BF` is a weak homotopy equivalence, then `F` induces bijections of homotopy groups of
classifying spaces, for every morphism `f : F c ⟶ d` used to move the base point. -/
theorem classifyingSpaceHomotopyGroupHom_bijective_of_isWeakHomotopyEquivalence {F : C ⥤ D}
    (hF : F.classifyingSpaceMap.hom.IsWeakHomotopyEquivalence) {c : C} {d : D}
    (f : F.obj c ⟶ d) : Function.Bijective (F.classifyingSpaceHomotopyGroupHom (N := N) f) := by
  rw [classifyingSpaceHomotopyGroupHom, MonoidHom.coe_comp]
  exact (MulEquiv.bijective _).comp
    ((HomotopyGroup.bijective_map_congr rfl rfl _).1 (hF.map_bijective N _))

/-- **A left adjoint induces bijections of homotopy groups** of classifying spaces, for every
morphism `f : F c ⟶ d` used to move the base point. In particular an equivalence of categories
does. -/
theorem classifyingSpaceHomotopyGroupHom_bijective (F : C ⥤ D) [F.IsLeftAdjoint] {c : C} {d : D}
    (f : F.obj c ⟶ d) : Function.Bijective (F.classifyingSpaceHomotopyGroupHom (N := N) f) :=
  classifyingSpaceHomotopyGroupHom_bijective_of_isWeakHomotopyEquivalence
    F.isWeakHomotopyEquivalence_classifyingSpaceMap f

/-- If the functor `(F, G) : E ⥤ C × D` induces a weak homotopy equivalence of classifying spaces,
for example if it is a left adjoint, then the map `BE → BC × BD` with components `BF` and `BG` is a
weak homotopy equivalence. -/
theorem isWeakHomotopyEquivalence_prodMk_classifyingSpaceMap {F : E ⥤ C} {G : E ⥤ D}
    (hFG : (F.prod' G).classifyingSpaceMap.hom.IsWeakHomotopyEquivalence) :
    (F.classifyingSpaceMap.hom.prodMk G.classifyingSpaceMap.hom).IsWeakHomotopyEquivalence := by
  -- The map is `B(F, G)` followed by the comparison map `B(C × D) → BC × BD`.
  have h : F.classifyingSpaceMap.hom.prodMk G.classifyingSpaceMap.hom =
      (prodMap C D).comp (F.prod' G).classifyingSpaceMap.hom := by
    -- The composites of `(F, G)` with the two projections are `F` and `G` by definition.
    have hF : F.prod' G ⋙ CategoryTheory.Prod.fst C D = F := rfl
    have hG : F.prod' G ⋙ CategoryTheory.Prod.snd C D = G := rfl
    ext p <;> simp [mapOfFunctor_eq_classifyingSpaceMap, ← ConcreteCategory.comp_apply,
      ← Functor.classifyingSpaceMap_comp, hF, hG]
  rw [h]
  exact (isWeakHomotopyEquivalence_prodMap C D).comp hFG

/-- **Homotopy groups and products of categories.** If the functor `(F, G) : E ⥤ C × D` induces a
weak homotopy equivalence of classifying spaces, for example if it is a left adjoint, the
homomorphisms induced by `F` and `G` identify the homotopy groups of `BE` with the products of those
of `BC` and of `BD`. -/
theorem classifyingSpaceHomotopyGroupHom_prod_bijective {F : E ⥤ C} {G : E ⥤ D}
    (hFG : (F.prod' G).classifyingSpaceMap.hom.IsWeakHomotopyEquivalence)
    {e : E} {c : C} {d : D} (f : F.obj e ⟶ c) (g : G.obj e ⟶ d) :
    Function.Bijective ((F.classifyingSpaceHomotopyGroupHom (N := N) f).prod
      (G.classifyingSpaceHomotopyGroupHom g)) := by
  have hFe := F.classifyingSpaceMap_vertex e
  have hGe := G.classifyingSpaceMap_vertex e
  have h : ⇑((F.classifyingSpaceHomotopyGroupHom (N := N) f).prod
      (G.classifyingSpaceHomotopyGroupHom g)) =
      Prod.map (homotopyGroupMulEquivOfPath (edge f)) (homotopyGroupMulEquivOfPath (edge g)) ∘
        HomotopyGroup.prodEquiv _ _ ∘
          HomotopyGroup.map (F.classifyingSpaceMap.hom.prodMk G.classifyingSpaceMap.hom)
            (Prod.ext hFe hGe) := by
    funext a
    rw [Function.comp_apply, Function.comp_apply, HomotopyGroup.map_prodMk _ _ hFe hGe,
      HomotopyGroup.prodEquiv_apply, HomotopyGroup.map_fst_prod, HomotopyGroup.map_snd_prod]
    -- Both sides are now pairs of transports along `edge f` and `edge g`, by definition.
    rfl
  rw [h]
  exact ((MulEquiv.bijective _).prodMap (MulEquiv.bijective _)).comp
    ((Equiv.bijective _).comp
      ((HomotopyGroup.bijective_map_congr rfl rfl _).1
        ((isWeakHomotopyEquivalence_prodMk_classifyingSpaceMap hFG).map_bijective N _)))

variable (N) in
/-- The two projections of `C × D` identify the homotopy groups of `B(C × D)` with the products of
those of `BC` and of `BD`. -/
theorem classifyingSpaceHomotopyGroupHom_fst_prod_snd_bijective (c : C) (d : D) :
    Function.Bijective
      (((CategoryTheory.Prod.fst C D).classifyingSpaceHomotopyGroupHom (N := N) (c := (c, d))
          (𝟙 c)).prod
        ((CategoryTheory.Prod.snd C D).classifyingSpaceHomotopyGroupHom (c := (c, d)) (𝟙 d))) :=
  -- The functor with the two projections as components is the identity of `C × D` by definition.
  have : ((CategoryTheory.Prod.fst C D).prod' (CategoryTheory.Prod.snd C D)).IsEquivalence :=
    inferInstanceAs (𝟭 (C × D)).IsEquivalence
  classifyingSpaceHomotopyGroupHom_prod_bijective (F := CategoryTheory.Prod.fst C D)
    (G := CategoryTheory.Prod.snd C D) (isWeakHomotopyEquivalence_classifyingSpaceMap _)
    (e := (c, d)) (𝟙 c) (𝟙 d)

/-- **A functor out of a product of categories.** For a functor `F : C × D ⥤ E`, the homomorphism
of homotopy groups induced by `F` is the product of those induced by its restrictions
`X ↦ F (X, d)` and `Y ↦ F (c, Y)` to the two factors through the base point `(c, d)`, each applied
to the component in its factor. -/
theorem classifyingSpaceHomotopyGroupHom_eq_sectL_mul_sectR (F : C × D ⥤ E) {c : C} {d : D} {e : E}
    (f : F.obj (c, d) ⟶ e) (a : HomotopyGroup N (classifyingSpace (C × D)) (vertex (c, d))) :
    F.classifyingSpaceHomotopyGroupHom f a =
      (CategoryTheory.Prod.sectL C d ⋙ F).classifyingSpaceHomotopyGroupHom (c := c) f
          ((CategoryTheory.Prod.fst C D).classifyingSpaceHomotopyGroupHom (𝟙 c) a) *
        (CategoryTheory.Prod.sectR c D ⋙ F).classifyingSpaceHomotopyGroupHom (c := d) f
          ((CategoryTheory.Prod.snd C D).classifyingSpaceHomotopyGroupHom (𝟙 d) a) := by
  let p := (CategoryTheory.Prod.fst C D).classifyingSpaceHomotopyGroupHom (N := N) (c := (c, d))
    (𝟙 c)
  let q := (CategoryTheory.Prod.snd C D).classifyingSpaceHomotopyGroupHom (N := N) (c := (c, d))
    (𝟙 d)
  let l := (CategoryTheory.Prod.sectL C d).classifyingSpaceHomotopyGroupHom (N := N) (c := c)
    (𝟙 (c, d))
  let r := (CategoryTheory.Prod.sectR c D).classifyingSpaceHomotopyGroupHom (N := N) (c := d)
    (𝟙 (c, d))
  -- The composites of the sections with the projections are identities and constant functors, by
  -- definition.
  have hpl : p.comp l = .id _ := by
    rw [← classifyingSpaceHomotopyGroupHom_comp]
    exact (congrArg _ (Category.comp_id _)).trans (classifyingSpaceHomotopyGroupHom_id c)
  have hql : q.comp l = 1 := by
    rw [← classifyingSpaceHomotopyGroupHom_comp]
    exact classifyingSpaceHomotopyGroupHom_const _
  have hpr : p.comp r = 1 := by
    rw [← classifyingSpaceHomotopyGroupHom_comp]
    exact classifyingSpaceHomotopyGroupHom_const _
  have hqr : q.comp r = .id _ := by
    rw [← classifyingSpaceHomotopyGroupHom_comp]
    exact (congrArg _ (Category.comp_id _)).trans (classifyingSpaceHomotopyGroupHom_id d)
  -- So `a` is the product of the images of its components under the sections.
  have ha : l (p a) * r (q a) = a := by
    refine (classifyingSpaceHomotopyGroupHom_fst_prod_snd_bijective N c d).1 (Prod.ext ?_ ?_)
    · calc p (l (p a) * r (q a)) = (p.comp l) (p a) * (p.comp r) (q a) := map_mul p _ _
        _ = p a := by rw [hpl, hpr, MonoidHom.id_apply, one_apply, mul_one]
    · calc q (l (p a) * r (q a)) = (q.comp l) (p a) * (q.comp r) (q a) := map_mul q _ _
        _ = q a := by rw [hql, hqr, MonoidHom.id_apply, one_apply, one_mul]
  have hf : F.map (𝟙 (c, d)) ≫ f = f := by rw [F.map_id, Category.id_comp]
  have hl : (CategoryTheory.Prod.sectL C d ⋙ F).classifyingSpaceHomotopyGroupHom (N := N) (c := c) f
      = (F.classifyingSpaceHomotopyGroupHom f).comp l := by
    rw [← classifyingSpaceHomotopyGroupHom_comp, hf]
  have hr : (CategoryTheory.Prod.sectR c D ⋙ F).classifyingSpaceHomotopyGroupHom (N := N) (c := d) f
      = (F.classifyingSpaceHomotopyGroupHom f).comp r := by
    rw [← classifyingSpaceHomotopyGroupHom_comp, hf]
  rw [hl, hr, MonoidHom.comp_apply, MonoidHom.comp_apply, ← map_mul, ha]

end CategoryTheory.Functor

namespace CategoryTheory.NatTrans

open TauCeti TauCeti.CategoryTheory TauCeti.CategoryTheory.classifyingSpace

variable {C D : Type u} [Category.{v} C] [Category.{v} D]
  {N : Type*} [Fintype N] [DecidableEq N] [Nonempty N]

/-- **Naturality.** A natural transformation `η : F ⟶ F'` identifies the homomorphisms of the
pairs `(F, η.app c ≫ f)` and `(F', f)`: the homotopy from `BF` to `BF'` induced by `η` moves the
vertex of `c` along the edge of `η.app c`. -/
theorem classifyingSpaceHomotopyGroupHom_app_comp {F F' : C ⥤ D} (η : F ⟶ F') {c : C} {d : D}
    (f : F'.obj c ⟶ d) :
    F.classifyingSpaceHomotopyGroupHom (N := N) (η.app c ≫ f) =
      F'.classifyingSpaceHomotopyGroupHom f := by
  refine MonoidHom.ext fun a => ?_
  have hη : (η.classifyingSpaceHomotopy.evalAt (vertex c)).cast
      (F.classifyingSpaceMap_vertex c).symm (F'.classifyingSpaceMap_vertex c).symm =
        edge (η.app c) :=
    Path.ext <| funext fun t => η.classifyingSpaceHomotopy_apply_vertex t c
  rw [Functor.classifyingSpaceHomotopyGroupHom_apply,
    Functor.classifyingSpaceHomotopyGroupHom_apply,
    ← homotopyGroupTransport_map η.classifyingSpaceHomotopy (F.classifyingSpaceMap_vertex c)
      (F'.classifyingSpaceMap_vertex c) a, hη,
    ← homotopyGroupTransport_congr (edge_trans_homotopic (η.app c) f),
    homotopyGroupTransport_trans, Function.comp_apply]

end CategoryTheory.NatTrans

open CategoryTheory

namespace TauCeti.CategoryTheory.classifyingSpace

/-- **A left adjoint induces a weak homotopy equivalence** of classifying spaces, for categories in
arbitrary universes. In particular an equivalence of categories does. -/
theorem isWeakHomotopyEquivalence_mapOfFunctor {C : Type u₁} [Category.{v₁} C] {D : Type u₂}
    [Category.{v₂} D] (F : C ⥤ D) [F.IsLeftAdjoint] :
    (mapOfFunctor F).IsWeakHomotopyEquivalence := by
  -- Compare `F` with the functor `F'` which it induces between small categories in one universe.
  let F' : AsSmall.{max u₂ v₂} C ⥤ AsSmall.{max u₁ v₁} D := AsSmall.down ⋙ F ⋙ AsSmall.up
  have h : (asSmallHomeomorph D).toContinuousMap.comp (mapOfFunctor F) =
      F'.classifyingSpaceMap.hom.comp (asSmallHomeomorph C).toContinuousMap := by
    have hC : (asSmallHomeomorph.{max u₂ v₂} C).toContinuousMap = mapOfFunctor AsSmall.up :=
      ContinuousMap.ext asSmallHomeomorph_apply_eq_mapOfFunctor
    have hD : (asSmallHomeomorph.{max u₁ v₁} D).toContinuousMap = mapOfFunctor AsSmall.up :=
      ContinuousMap.ext asSmallHomeomorph_apply_eq_mapOfFunctor
    simp only [hC, hD, ← mapOfFunctor_eq_classifyingSpaceMap, ← mapOfFunctor_comp, F',
      ← Functor.assoc, AsSmall.up_comp_down, Functor.id_comp]
  rw [← (asSmallHomeomorph D).isWeakHomotopyEquivalence.postcomp_iff, h]
  exact F'.isWeakHomotopyEquivalence_classifyingSpaceMap.comp
    (asSmallHomeomorph C).isWeakHomotopyEquivalence

/-- **A right adjoint induces a weak homotopy equivalence** of classifying spaces, for categories
in arbitrary universes. -/
theorem isWeakHomotopyEquivalence_mapOfFunctor_of_isRightAdjoint {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] (F : C ⥤ D) [F.IsRightAdjoint] :
    (mapOfFunctor F).IsWeakHomotopyEquivalence := by
  -- The left adjoint `L` is a weak homotopy equivalence, and `F ∘ L` is homotopic to the identity.
  let adj := Adjunction.ofIsRightAdjoint F
  have : F.leftAdjoint.IsLeftAdjoint := adj.isLeftAdjoint
  refine (isWeakHomotopyEquivalence_mapOfFunctor F.leftAdjoint).of_precomp ?_
  rw [← mapOfFunctor_comp]
  refine ContinuousMap.IsWeakHomotopyEquivalence.of_homotopic ?_ (homotopic_mapOfFunctor adj.unit)
  rw [mapOfFunctor_id]
  exact .id

/-- Naturally isomorphic functors, and more generally functors related by a natural transformation,
induce weak homotopy equivalences of classifying spaces simultaneously. -/
theorem isWeakHomotopyEquivalence_mapOfFunctor_iff_of_natTrans {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] {F G : C ⥤ D} (η : F ⟶ G) :
    (mapOfFunctor F).IsWeakHomotopyEquivalence ↔ (mapOfFunctor G).IsWeakHomotopyEquivalence :=
  ⟨fun h ↦ h.of_homotopic (homotopic_mapOfFunctor η),
    fun h ↦ h.of_homotopic (homotopic_mapOfFunctor η).symm⟩

end TauCeti.CategoryTheory.classifyingSpace
