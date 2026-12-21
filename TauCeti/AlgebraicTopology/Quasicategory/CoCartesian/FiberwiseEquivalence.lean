/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Functors
public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.SegalCondition
public import TauCeti.AlgebraicTopology.Quasicategory.CategoricalEquivalence.Product
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Uniqueness

/-!
# Equivalences of fibres and the Segal condition

A coCartesian functor commutes with coCartesian transport up to natural equivalence. Hence it
also commutes with the maps to products of transported fibres. For two fibrations satisfying
Segal conditions along the same family of base edges, categorical equivalence on each target
fibre implies categorical equivalence on the source fibre.
-/

public section

universe u v

open CategoryTheory Limits Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed

namespace SSet.CoCartesianFunctor

variable {X Y B : SSet.{u}} {p : X ⟶ B} {q : Y ⟶ B}

/-- The square of fibre functors defined by a coCartesian functor and two choices of transport
along a base edge commutes up to natural equivalence. -/
theorem exists_isEquivalence_transport [InnerFibration q] (F : CoCartesianFunctor p q)
    {s t : B _⦋0⦌} {e : Edge s t} (T : CoCartesianTransport p e) (U : CoCartesianTransport q e) :
    ∃ α : Edge ((ihomObj₀Equiv _ _).symm (T.functor ≫ F.fiberMap t))
      ((ihomObj₀Equiv _ _).symm (F.fiberMap s ≫ U.functor)), α.IsEquivalence := by
  let H : Homotopy ((fiber p s).ι ≫ F.hom)
      ((T.functor ≫ F.fiberMap t) ≫ (fiber q t).ι) :=
    .mk' (T.homotopy ≫ F.hom) (by simp) (by simp)
  let H' : Homotopy ((fiber p s).ι ≫ F.hom)
      ((F.fiberMap s ≫ U.functor) ≫ (fiber q t).ι) :=
    .mk' (F.fiberMap s ▷ Δ[1] ≫ U.homotopy)
      (by rw [ι₀_comp_assoc, U.ι₀_homotopy, fiber.map_ι])
      (by rw [ι₁_comp_assoc, U.ι₁_homotopy, Category.assoc])
  refine H.exists_isEquivalence_of_isCoCartesian (e := e) H' ?_ ?_ ?_ ?_
  · simp [H]
  · simp [H']
  · intro x
    apply (F.isCoCartesian_map _ (T.isCoCartesian x)).of_edge_eq
    rw [Edge.map_edge, Edge.mk'_edge, Edge.mk'_edge, Homotopy.mk'_h, ← yonedaEquiv_comp,
      Category.assoc]
  · intro x
    apply (U.isCoCartesian ((F.fiberMap s).app _ x)).of_edge_eq
    rw [Edge.mk'_edge, Edge.mk'_edge, Homotopy.mk'_h, ← Category.assoc, lift_whiskerRight,
      const_comp]

/-- The square defined by a coCartesian functor and product maps of transport functors
commutes up to natural equivalence. -/
theorem exists_isEquivalence_piFunctor [InnerFibration q] (F : CoCartesianFunctor p q)
    {ι : Type v} {s : B _⦋0⦌} {r : ι → B _⦋0⦌} {e : ∀ i, Edge s (r i)}
    [HasProduct fun i ↦ (fiber p (r i) : SSet)] [HasProduct fun i ↦ (fiber q (r i) : SSet)]
    (T : ∀ i, CoCartesianTransport p (e i)) (U : ∀ i, CoCartesianTransport q (e i)) :
    ∃ α : Edge ((ihomObj₀Equiv _ _).symm
      (CoCartesianTransport.piFunctor T ≫ Limits.Pi.map fun i ↦ F.fiberMap (r i)))
      ((ihomObj₀Equiv _ _).symm (F.fiberMap s ≫ CoCartesianTransport.piFunctor U)),
      α.IsEquivalence := by
  apply exists_isEquivalence_of_forall_comp_π (X := fun i ↦ (fiber q (r i) : SSet))
  intro i
  rw [Category.assoc, Pi.map_π, CoCartesianTransport.piFunctor_π_assoc, Category.assoc,
    CoCartesianTransport.piFunctor_π]
  exact F.exists_isEquivalence_transport (T i) (U i)

/-- A coCartesian functor between inner fibrations satisfying the Segal condition along a family
of base edges is a categorical equivalence on the source fibre if it is one on every target fibre.
This applies also to a Segal condition with no projections. -/
theorem isCategoricalEquivalence_fiberMap_of_isSegalAlong [InnerFibration p] [InnerFibration q]
    (F : CoCartesianFunctor p q) {ι : Type v} {s : B _⦋0⦌} {r : ι → B _⦋0⦌}
    {e : ∀ i, Edge s (r i)} [HasProduct fun i ↦ (fiber p (r i) : SSet)]
    [HasProduct fun i ↦ (fiber q (r i) : SSet)]
    (hp : IsSegalAlong p e) (hq : IsSegalAlong q e)
    (h : ∀ i, QCat.IsCategoricalEquivalence (X := ⟨fiber p (r i), inferInstance⟩)
      (Y := ⟨fiber q (r i), inferInstance⟩) (ObjectProperty.homMk (F.fiberMap (r i)))) :
    QCat.IsCategoricalEquivalence (X := ⟨fiber p s, inferInstance⟩)
      (Y := ⟨fiber q s, inferInstance⟩) (ObjectProperty.homMk (F.fiberMap s)) := by
  obtain ⟨T, -⟩ := (isSegalAlong_iff p e).1 hp
  obtain ⟨U, -⟩ := (isSegalAlong_iff q e).1 hq
  have hT := hp.isCategoricalEquivalence_piFunctor T
  have hU := hq.isCategoricalEquivalence_piFunctor U
  have hprod := QCat.IsCategoricalEquivalence.piMap h
  obtain ⟨α, hα⟩ := F.exists_isEquivalence_piFunctor T U
  exact hU.of_comp_right ((hT.comp hprod).of_isEquivalence α hα)

end SSet.CoCartesianFunctor
