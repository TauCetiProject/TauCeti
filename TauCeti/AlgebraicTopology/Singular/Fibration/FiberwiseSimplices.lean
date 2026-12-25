/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Fibration.SimplexLifts
public import TauCeti.Topology.MappingSpace.Fiberwise

/-!
# The simplicial space of simplices in the fibres of a map

Let `p : E ⟶ B` be a continuous map. The maps `Δᵗ → E` with values in a fibre of `p`, topologized as
a subspace of the mapping space `C(Δᵗ, E)`, form a simplicial space
`TopCat.Hom.fiberwiseSimplices p`. Since `Δᵗ` is contractible, the inclusion of `E` as the constant
simplices is a homotopy equivalence in every degree
(`TopCat.Hom.constFiberwiseSimplices`, `TopCat.Hom.fiberwiseConstHomotopyEquiv`).

This simplicial space describes the simplicial space `TopCat.Hom.simplexLifts p` of lifts of
singular simplices of `B` in the other direction. A singular `t`-simplex of the space of lifts of
singular `s`-simplices is a map `Δᵗ → C(Δˢ, E)` whose composite with `p` is constant, as `Δᵗ` is
connected and the singular `s`-simplices of `B` are a discrete set; exchanging the two variables
gives a map from `Δˢ` to the space of maps `Δᵗ → E` with values in a fibre of `p`. This is a
bijection

`Sing_t (simplexLifts p s) ≃ Sing_s (fiberwiseSimplices p t)`

(`TopCat.Hom.simplexLiftsEquivFiberwiseSimplices`), natural in `s` and `t`. In other words, both
simplicial spaces have the same bisimplicial set of singular simplices: that of the maps
`Δˢ × Δᵗ → E` which, after composition with `p`, factor through the projection to `Δˢ`.

## Main definitions and results

* `TopCat.Hom.fiberwiseSimplices`: the simplicial space of simplices in the fibres of `p`.
* `TopCat.Hom.constFiberwiseSimplices`: the inclusion of `E` as the constant simplices.
* `TopCat.Hom.simplexLiftsEquivFiberwiseSimplices`: the exchange of the two variables, with its
  naturality `TopCat.Hom.simplexLiftsEquivFiberwiseSimplices_map_map`.
* `TopCat.Hom.constLift`: a singular simplex of `E`, as a singular `0`-simplex of the simplicial
  space of lifts. The exchange of variables sends it to the simplex of constant maps
  (`TopCat.Hom.simplexLiftsEquivFiberwiseSimplices_constLift`).

## References

* A. Dress, *Zur Spectralsequenz von Faserungen*, Invent. Math. 3 (1967), 172–178.
-/

public section

noncomputable section

open CategoryTheory TauCeti Opposite

open scoped Simplicial

universe u

namespace TopCat.Hom

variable {E B : TopCat.{u}} (p : E ⟶ B)

/-- **The simplicial space of simplices in the fibres** of `p : E ⟶ B`. In degree `n` it is the
space of maps `Δⁿ → E` whose composite with `p` is constant. -/
@[expose, simps]
def fiberwiseSimplices : SimplicialObject TopCat.{u} where
  obj n := p.fiberwiseMaps (SimplexCategory.toTop.obj n.unop)
  map α := p.fiberwisePrecomp (SimplexCategory.toTop.map α.unop)
  map_id n := by rw [unop_id, CategoryTheory.Functor.map_id, fiberwisePrecomp_id]
  map_comp α β := by rw [unop_comp, CategoryTheory.Functor.map_comp, fiberwisePrecomp_comp]

/-- The inclusion of `E`, as the constant simplices, in the simplicial space of simplices in the
fibres of `p : E ⟶ B`. -/
@[expose, simps]
def constFiberwiseSimplices :
    (SimplicialObject.const TopCat.{u}).obj E ⟶ p.fiberwiseSimplices where
  app n := p.fiberwiseConst (SimplexCategory.toTop.obj n.unop)
  naturality _ _ α :=
    (p.fiberwiseConst_comp_fiberwisePrecomp (SimplexCategory.toTop.map α.unop)).symm

/-! ### The exchange of the two variables -/

/-- The map `Δˢ → E` underlying a lift of a singular simplex, as a continuous function of the
lift. -/
private def underlyingLift (s : SimplexCategoryᵒᵖ) :
    C(p.simplexLiftsObj s, C(SimplexCategory.toTop.{u}.obj s.unop, E)) :=
  ⟨fun x ↦ x.2.val, continuous_sigma fun _ ↦ continuous_subtypeVal⟩

/-- The exchange of the variables of a map `X → C(Y, Z)`. -/
private def exchange {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    [LocallyCompactSpace Y] (f : C(X, C(Y, Z))) : C(Y, C(X, Z)) :=
  (f.uncurry.comp ContinuousMap.prodSwap).curry

/-- A singular `t`-simplex of the space of lifts consists of lifts of a single simplex of the base,
since `Δᵗ` is connected. So its values at a point `y` of `Δˢ` lie in a single fibre. -/
private lemma apply_simplexMap_simplexLifts {s t : SimplexCategoryᵒᵖ}
    (f : C(SimplexCategory.toTop.{u}.obj t.unop, p.simplexLiftsObj s))
    (x x' : SimplexCategory.toTop.{u}.obj t.unop) (y : SimplexCategory.toTop.{u}.obj s.unop) :
    p (p.underlyingLift s (f x) y) = p (p.underlyingLift s (f x') y) := by
  obtain ⟨σ, g, -, hg⟩ := f.continuous.exists_lift_sigma
  have h (z) : p (p.underlyingLift s (f z) y) = TopCat.simplexMap σ y := by
    rw [congrFun hg z]
    exact DFunLike.congr_fun (p.hom_comp_coe_mappingSpace_fiber (g z)) y
  rw [h, h]

/-- **The exchange of the two variables.** A singular `t`-simplex of the space of lifts along `p` of
singular `s`-simplices of `B` is the same thing as a singular `s`-simplex of the space of
`t`-simplices in the fibres of `p`: both are maps `Δˢ × Δᵗ → E` whose composite with `p` is
independent of the point of `Δᵗ`. -/
def simplexLiftsEquivFiberwiseSimplices (s t : SimplexCategoryᵒᵖ) :
    (TopCat.toSSet.obj (p.simplexLifts.obj s)).obj t ≃
      (TopCat.toSSet.obj (p.fiberwiseSimplices.obj t)).obj s where
  toFun σ :=
    let w := exchange ((p.underlyingLift s).comp (TopCat.simplexMap σ))
    ULift.up (TopCat.ofHom ⟨fun y ↦ ⟨w y, fun x x' ↦
      p.apply_simplexMap_simplexLifts (TopCat.simplexMap σ) x x' y⟩, w.continuous.subtype_mk _⟩)
  invFun τ :=
    let v := SimplexCategory.toTopInitialVertex.{u} t.unop
    let w := exchange ⟨fun y ↦ (TopCat.simplexMap τ y).val,
      continuous_subtypeVal.comp (TopCat.simplexMap τ).continuous⟩
    -- the simplex of the base which is lifted, read off at the initial vertex of `Δᵗ`
    let b : (TopCat.toSSet.obj B).obj s := ULift.up (TopCat.ofHom (p.hom.comp (w v)))
    ULift.up (TopCat.ofHom ⟨fun x ↦ ⟨b, ⟨w x, ContinuousMap.ext fun y ↦
      (TopCat.simplexMap τ y).property x v⟩⟩,
      continuous_sigmaMk.comp (w.continuous.subtype_mk _)⟩)
  left_inv _ := TopCat.simplexMap_injective <| ContinuousMap.ext fun _ ↦ simplexLifts_ext rfl
  right_inv _ := rfl

/-- The simplex obtained by the exchange of variables takes the same values in `E`. -/
@[simp]
lemma simplexLiftsEquivFiberwiseSimplices_apply {s t : SimplexCategoryᵒᵖ}
    (σ : (TopCat.toSSet.obj (p.simplexLifts.obj s)).obj t)
    (x : SimplexCategory.toTop.{u}.obj t.unop) (y : SimplexCategory.toTop.{u}.obj s.unop) :
    dsimp% (TopCat.simplexMap (p.simplexLiftsEquivFiberwiseSimplices s t σ) y).val x =
      (show C(SimplexCategory.toTop.{u}.obj s.unop, E) from (TopCat.simplexMap σ x).2.val) y :=
  (rfl)

/-- **Naturality of the exchange of variables** in both simplicial directions. -/
lemma simplexLiftsEquivFiberwiseSimplices_map_map {s s' t t' : SimplexCategoryᵒᵖ} (α : s ⟶ s')
    (β : t ⟶ t') (σ : (TopCat.toSSet.obj (p.simplexLifts.obj s)).obj t) :
    p.simplexLiftsEquivFiberwiseSimplices s' t' ((TopCat.toSSet.map (p.simplexLifts.map α)).app t'
        ((TopCat.toSSet.obj (p.simplexLifts.obj s)).map β σ)) =
      (TopCat.toSSet.map (p.fiberwiseSimplices.map β)).app s'
        ((TopCat.toSSet.obj (p.fiberwiseSimplices.obj t)).map α
          (p.simplexLiftsEquivFiberwiseSimplices s t σ)) := by
  refine TopCat.simplexMap_injective (ContinuousMap.ext fun y ↦ Subtype.ext
    (ContinuousMap.ext fun x ↦ ?_))
  refine (p.simplexLiftsEquivFiberwiseSimplices_apply _ x y).trans ?_
  refine (DFunLike.congr_fun (F := C(SimplexCategory.toTop.{u}.obj s'.unop, E))
    (p.coe_simplexLiftsMap_apply α _) y).trans ?_
  exact (DFunLike.congr_fun (F := C(SimplexCategory.toTop.{u}.obj t'.unop, E))
    (p.coe_fiberwisePrecomp_apply (SimplexCategory.toTop.map β.unop)
      (TopCat.simplexMap ((TopCat.toSSet.obj (p.fiberwiseSimplices.obj t)).map α
        (p.simplexLiftsEquivFiberwiseSimplices s t σ)) y)) x).symm

/-- The exchange of variables is natural in the space of lifts. -/
lemma simplexLiftsEquivFiberwiseSimplices_app_map {s s' : SimplexCategoryᵒᵖ} (α : s ⟶ s')
    (t : SimplexCategoryᵒᵖ) (σ : (TopCat.toSSet.obj (p.simplexLifts.obj s)).obj t) :
    p.simplexLiftsEquivFiberwiseSimplices s' t
        ((TopCat.toSSet.map (p.simplexLifts.map α)).app t σ) =
      (TopCat.toSSet.obj (p.fiberwiseSimplices.obj t)).map α
        (p.simplexLiftsEquivFiberwiseSimplices s t σ) := by
  simpa only [CategoryTheory.Functor.map_id, NatTrans.id_app, ConcreteCategory.id_apply] using
    p.simplexLiftsEquivFiberwiseSimplices_map_map α (𝟙 t) σ

/-- The exchange of variables is natural in the space of simplices in the fibres. -/
lemma simplexLiftsEquivFiberwiseSimplices_map (s : SimplexCategoryᵒᵖ) {t t' : SimplexCategoryᵒᵖ}
    (β : t ⟶ t') (σ : (TopCat.toSSet.obj (p.simplexLifts.obj s)).obj t) :
    p.simplexLiftsEquivFiberwiseSimplices s t'
        ((TopCat.toSSet.obj (p.simplexLifts.obj s)).map β σ) =
      (TopCat.toSSet.map (p.fiberwiseSimplices.map β)).app s
        (p.simplexLiftsEquivFiberwiseSimplices s t σ) := by
  simpa only [CategoryTheory.Functor.map_id, NatTrans.id_app, ConcreteCategory.id_apply] using
    p.simplexLiftsEquivFiberwiseSimplices_map_map (𝟙 s) β σ

/-! ### Constant lifts -/

/-- A singular simplex `σ` of `E` is a lift of the singular simplex `p ∘ σ` of `B`, that is, a point
of the simplicial space of lifts. This is the corresponding singular `0`-simplex. -/
def constLift {s : SimplexCategoryᵒᵖ} (σ : (TopCat.toSSet.obj E).obj s) :
    (TopCat.toSSet.obj (p.simplexLifts.obj s)).obj (op ⦋0⦌) :=
  ULift.up (TopCat.ofHom (ContinuousMap.const _
    ⟨(TopCat.toSSet.map p).app s σ, ⟨TopCat.simplexMap σ, rfl⟩⟩))

@[simp]
lemma coe_simplexMap_constLift {s : SimplexCategoryᵒᵖ} (σ : (TopCat.toSSet.obj E).obj s)
    (x : SimplexCategory.toTop.{u}.obj ⦋0⦌) :
    dsimp% (TopCat.simplexMap (p.constLift σ) x).2.val = TopCat.simplexMap σ :=
  (rfl)

/-- The exchange of variables sends the constant lift given by a singular simplex `σ` of `E` to the
composite of `σ` with the inclusion of `E` as the constant simplices. -/
@[simp]
lemma simplexLiftsEquivFiberwiseSimplices_constLift {s : SimplexCategoryᵒᵖ}
    (σ : (TopCat.toSSet.obj E).obj s) :
    p.simplexLiftsEquivFiberwiseSimplices s (op ⦋0⦌) (p.constLift σ) =
      (TopCat.toSSet.map (p.constFiberwiseSimplices.app (op ⦋0⦌))).app s σ :=
  TopCat.simplexMap_injective <| ContinuousMap.ext fun y ↦ Subtype.ext
    (p.coe_fiberwiseConst_apply _ (TopCat.simplexMap σ y)).symm

end TopCat.Hom
