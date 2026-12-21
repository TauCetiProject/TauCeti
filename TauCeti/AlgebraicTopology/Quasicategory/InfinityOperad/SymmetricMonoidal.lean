/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.InfinityOperad.Basic
public import TauCeti.AlgebraicTopology.Quasicategory.SymmetricMonoidal
import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.Composition
import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.Equivalence
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.ConstantFamily
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.MappingSpace
import TauCeti.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.Realization

/-!
# Symmetric monoidal quasicategories are `∞`-operads

Let `p : C^⊗ ⟶ N(Fin_*)` be a symmetric monoidal quasicategory (`SSet.SymmetricMonoidal`): a
coCartesian fibration whose transports along the inert projections `ρ i : ⟨n⟩ ⟶ ⟨1⟩` give
categorical equivalences `C^⊗_⟨n⟩ ⟶ ∏ᵢ C^⊗_⟨1⟩`. Then `p` is an `∞`-operad (`SSet.InfinityOperad`).

A family of colors `c₁, …, cₙ` is a vertex of the product of the fibers over `⟨1⟩`. By essential
surjectivity of the Segal map of fibers, it is equivalent to the family of transports of a vertex
`y` over `⟨n⟩`. Composing the transports with these equivalences gives coCartesian lifts of the
inert projections whose targets are exactly the colors `cᵢ`, also for `n = 0`.

The map of mapping spaces `Hom^R(x, y)_e ⟶ ∏ᵢ Hom^R(x, cᵢ)_{ρ i ∘ e}` is a weak equivalence by the
criterion `SSet.rightMappingSpaceOver.isWeakHomotopyEquivalence_lift_postcomp`, since the Segal map
of fibers remains a categorical equivalence after applying `Fun(K, -)`.

## Main results

* `SSet.IsSegal.exists_inertProjectionLifts`: every family of colors is the family of targets of
  coCartesian lifts of the inert projections.
* `SSet.IsSegal.weakEquivalence_segalMap`: the Segal maps of mapping spaces are weak equivalences.
* `SSet.SymmetricMonoidal.infinityOperad`: **a symmetric monoidal quasicategory is an `∞`-operad.**

## References

* J. Lurie, *Higher Algebra*, Proposition 2.1.2.12 and Definition 2.1.2.13.
-/

public section

universe u

open CategoryTheory Limits MonoidalClosed HomotopicalAlgebra Simplicial TauCeti

open scoped SSet.modelCategoryQuillen

namespace SSet

open HomotopyCategory

variable {X : SSet.{u}} {p : X ⟶ nerve FinPointed.{u}}

namespace IsSegal

/-- **Realization of families of colors.** Let `p : X ⟶ N(Fin_*)` be an inner fibration
satisfying the Segal condition. Every family `c` of vertices over `⟨1⟩` is exactly the family of
targets of `p`-coCartesian lifts of the inert projections from a vertex over `⟨n⟩`. -/
theorem exists_inertProjectionLifts [InnerFibration p] (hp : IsSegal p) (n : FinPointed.{u})
    (c : Fin n.len → X _⦋0⦌) (hc : ∀ i, p.app _ (c i) = (FinPointed.mk 1).vertex) :
    ∃ (y : X _⦋0⦌) (L : InertProjectionLifts p n y), L.color = c := by
  have := quasicategory_of_innerFibration p
  obtain ⟨T, hT⟩ := (isSegal_iff p).1 hp n
  let F : SSet.{u} := fiber p (FinPointed.mk 1).vertex
  obtain ⟨c', rfl⟩ : ∃ c' : Fin n.len → F _⦋0⦌, (fun i ↦ (fiber p _).ι.app _ (c' i)) = c :=
    ⟨fun i ↦ fiber.basePoint p (hc i), funext fun i ↦ fiber.ι_app_basePoint p (hc i)⟩
  obtain ⟨z, hz⟩ : ∃ z : (∏ᶜ fun _ : Fin n.len ↦ F) _⦋0⦌,
      ∀ i, (Pi.π (fun _ : Fin n.len ↦ F) i).app _ z = c' i :=
    ⟨yonedaEquiv (Pi.lift fun i ↦ yonedaEquiv.symm (c' i)), fun i ↦ by
      rw [← yonedaEquiv_comp, limit.lift_π, Fan.mk_π_app, Equiv.apply_symm_apply]⟩
  obtain ⟨a, g, hg⟩ := hT.exists_isEquivalence z
  -- The vertex `a` is sent by the transports to the colors, up to equivalences `g' i` in the fiber.
  -- The `i`-th component of the Segal map is the `i`-th transport.
  have ha (i : Fin n.len) : ∃ g' : Edge ((T i).functor.app _ a) (c' i), g'.IsEquivalence :=
    ⟨(g.map (Pi.π _ i)).ofEq (by
        rw [← CoCartesianTransport.piFunctor_π T i, NatTrans.comp_app_apply,
          ObjectProperty.homMk_hom]) (hz i),
      (Edge.isEquivalence_ofEq_iff _ _).2 (hg.map _)⟩
  choose g' hg' using ha
  have hf (i : Fin n.len) : ∃ f : Edge ((fiber p n.vertex).ι.app _ a)
      ((fiber p (FinPointed.mk 1).vertex).ι.app _ (c' i)),
      f.IsCoCartesian p ∧ (f.map p).edge = (nerve.edgeMk (FinPointed.ρ i)).edge := by
    obtain ⟨f, hf⟩ := homMk_surjective (homMk ((T i).toHomotopy.component a) ≫
      homMk ((g' i).map (fiber p (FinPointed.mk 1).vertex).ι))
    obtain ⟨d⟩ := (homMk_comp_homMk_eq_iff _ _ _).1 hf.symm
    refine ⟨f, ((T i).isCoCartesian_component a).of_compStruct (((hg' i).map _).isCoCartesian p) d,
      ?_⟩
    have hid : (((g' i).map (fiber p (FinPointed.mk 1).vertex).ι).map p).edge =
        (Edge.id (FinPointed.mk 1).vertex).edge := by
      rw [Edge.map_edge, Edge.map_edge, ← ConcreteCategory.comp_apply, ← NatTrans.comp_app,
        fiber.ι_comp, const_app_one]
    exact ((d.map p).edge_eq_of_isStrictSegal hid).trans ((T i).component_map_edge a)
  choose f hf hfp using hf
  exact ⟨_, ⟨by simp, _, f, hf, hfp⟩, rfl⟩

/-- **The Segal maps of mapping spaces are weak equivalences.** Let `p : X ⟶ N(Fin_*)` be an
inner fibration satisfying the Segal condition. For coCartesian lifts `y ⟶ cᵢ` of the inert
projections, a vertex `x` and an edge `e : p x ⟶ p y` admitting a coCartesian lift from `x`,
postcomposition with the lifts is a weak
equivalence `Hom^R(x, y)_e ⟶ ∏ᵢ Hom^R(x, cᵢ)_{ρ i ∘ e}`. -/
theorem weakEquivalence_segalMap [InnerFibration p] (hp : IsSegal p) {n : FinPointed.{u}}
    {y : X _⦋0⦌} (L : InertProjectionLifts p n y) (x : X _⦋0⦌)
    (e : Edge (p.app _ x) (p.app _ y))
    (hx : ∃ (x' : X _⦋0⦌) (f : Edge x x'), f.IsCoCartesian p ∧ (f.map p).edge = e.edge) :
    WeakEquivalence (L.segalMap x e) := by
  have := quasicategory_of_innerFibration p
  let transports (m : FinPointed.{u}) := ((isSegal_iff p).1 hp m).choose
  let T := transports n
  have hT := (isSegal_iff_isCategoricalEquivalence_piFunctor transports).1 hp n
  have hL : L.segalMap x e = Pi.lift fun i ↦ rightMappingSpaceOver.postcomp (L.edge i)
      (Equiv.apply_symm_apply _ _).symm := Pi.hom_ext _ _ fun i ↦ by simp
  have : IsWeakHomotopyEquivalence (L.segalMap x e) := by
    rw [hL]
    refine rightMappingSpaceOver.isWeakHomotopyEquivalence_lift_postcomp T (fun K a b ↦ ?_)
      L.app_eq L.isCoCartesian L.map_edge hx _
    have : (mapHomotopyCategory ((ihom K).map (CoCartesianTransport.piFunctor T))).IsEquivalence :=
      (hT.ihom_map K).isEquivalence_mapHomotopyCategory
    exact bijective_mapConstHom_of_comp_π
      (G := fun _ : Fin n.len ↦ (fiber p (FinPointed.mk 1).vertex : SSet.{u}))
      (CoCartesianTransport.piFunctor T) (CoCartesianTransport.piFunctor_π T) a b
  exact modelCategoryQuillen.weakEquivalence_of_isWeakHomotopyEquivalence _

end IsSegal

/-- **A symmetric monoidal quasicategory is an `∞`-operad.** -/
instance SymmetricMonoidal.infinityOperad [h : SymmetricMonoidal p] : InfinityOperad p where
  exists_isCoCartesian_lift_of_inert e _ := CoCartesianFibration.exists_isCoCartesian_lift e
  exists_inertProjectionLifts := h.isSegal.exists_inertProjectionLifts
  weakEquivalence_segalMap L x e := h.isSegal.weakEquivalence_segalMap L x e
    (CoCartesianFibration.exists_isCoCartesian_lift e)

end SSet
