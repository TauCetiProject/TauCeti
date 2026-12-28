/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.HomotopyCategory.MappingCocone.ChainComplex
public import TauCeti.AlgebraicTopology.CubicalModule.Connection.Retraction

/-!
# Refined normalized complexes and homotopy fibres

Let `φ : A ⟶ B` be a morphism of cubical modules with connections which commutes with the connection
maps. The retractions of the normalized complexes `N` of `A` and `B` onto the refined complexes `R`,
and the homotopies from them to the identity, commute with `φ`. Hence the homotopy fibre of
`R(A) ⟶ R(B)` is a deformation retract of the homotopy fibre of `N(A) ⟶ N(B)`, over any ring and
without denominators: the retraction applies those of `A` and `B` to the two components of the
fibre, and the homotopy is `(x, y) ↦ (h x, -h y)`.

For the cubical cycles of a scheme and of an open subscheme, the homotopy fibre of the restriction
is the complex of cycles with supports in the closed complement, and the comparison shows that it
may be computed with refined cycles.

The homotopy fibres are those of `CategoryTheory.Functor.intHomotopyFiber`, which are functorial in
the arrow `φ`.

## Main definitions

* `TauCeti.CubicalModule.Connection.refinedFiberRetraction`: the retraction of the homotopy fibre of
  normalized complexes onto that of refined complexes.
* `TauCeti.CubicalModule.Connection.refinedFiberHomotopy`: the homotopy from the retraction to the
  identity.
* `TauCeti.CubicalModule.Connection.refinedFiberHomotopyEquiv`: the homotopy equivalence between the
  two homotopy fibres.

## Main results

* `TauCeti.CubicalModule.Connection.refinedFiberRetraction_naturality`: the retraction is natural
  for the morphisms of arrows which commute with the connections.
* `TauCeti.CubicalModule.Connection.refinedFiberHomotopy_hom_fst_f`,
  `TauCeti.CubicalModule.Connection.refinedFiberHomotopy_hom_snd_v`: the components of the homotopy.
* `TauCeti.CubicalModule.Connection.refinedFiberHomotopy_hom_naturality`: the homotopy is natural
  for the same morphisms.
-/

public section

noncomputable section

open CategoryTheory
open ChainComplex (intHomotopyFiber)
open CochainComplex (mappingCocone)
open HomologicalComplex (extendMap)
open ComplexShape (embeddingDownNat)

universe v u

namespace TauCeti.CubicalModule.Connection

variable {R : Type u} [Ring R] {φ : Arrow (CubicalModule.{v} R)} {c : φ.left.Connection}
  {c' : φ.right.Connection}
  (hφ : ∀ {n : ℕ} (i : Fin (n + 1)) (x : φ.left.X (n + 1)),
    c'.conn i (φ.hom.f (n + 1) x) = φ.hom.f (n + 2) (c.conn i x))

/-- The **retraction** of the homotopy fibre of the normalized complexes onto the homotopy fibre of
the refined complexes, for a morphism of cubical modules commuting with the connections. -/
def refinedFiberRetraction :
    normalizedComplexFunctor.intHomotopyFiber.obj φ ⟶
      refinedComplexFunctor.intHomotopyFiber.obj φ :=
  intHomotopyFiber.map c.refinedComplexRetraction c'.refinedComplexRetraction
    (refinedComplexRetraction_naturality φ.hom hφ)

/-- The two components of the retraction of homotopy fibres are the retractions onto the refined
complexes. -/
theorem refinedFiberRetraction_def :
    refinedFiberRetraction hφ =
      intHomotopyFiber.map c.refinedComplexRetraction c'.refinedComplexRetraction
        (refinedComplexRetraction_naturality φ.hom hφ) :=
  (rfl)

/-- The retraction of homotopy fibres is a left inverse of the inclusion of the fibre of the refined
complexes. -/
@[reassoc (attr := simp)]
theorem intHomotopyFiber_refinedComplexFunctorι_app_comp_refinedFiberRetraction :
    (NatTrans.intHomotopyFiber refinedComplexFunctorι).app φ ≫ refinedFiberRetraction hφ =
      𝟙 _ := by
  rw [refinedFiberRetraction_def, NatTrans.intHomotopyFiber_app]
  simp only [refinedComplexFunctorι_app]
  -- The objects are values of the functors, which `rw` does not identify with the homotopy fibres,
  -- so the equalities are composed as terms.
  refine (intHomotopyFiber.map_comp ..).symm.trans (Eq.trans ?_ (intHomotopyFiber.map_id _))
  congr 1
  · exact c.refinedComplexι_comp_refinedComplexRetraction
  · exact c'.refinedComplexι_comp_refinedComplexRetraction

/-- The retraction of homotopy fibres followed by the inclusion is **homotopic to the identity**, by
the homotopy with components the homotopies
`TauCeti.CubicalModule.Connection.refinedComplexHomotopy` of the two cubical modules, the second
with a minus sign. -/
def refinedFiberHomotopy :
    Homotopy (refinedFiberRetraction hφ ≫ (NatTrans.intHomotopyFiber refinedComplexFunctorι).app φ)
      (𝟙 (normalizedComplexFunctor.intHomotopyFiber.obj φ)) :=
  (Homotopy.ofEq (by
    rw [refinedFiberRetraction_def, NatTrans.intHomotopyFiber_app]
    simp only [refinedComplexFunctorι_app]
    exact (intHomotopyFiber.map_comp ..).symm)).trans <|
    (intHomotopyFiber.mapHomotopy _ ((Category.comp_id _).trans (Category.id_comp _).symm)
      c.refinedComplexHomotopy c'.refinedComplexHomotopy
      (refinedComplexHomotopy_hom_naturality φ.hom hφ)).trans <|
    Homotopy.ofEq (intHomotopyFiber.map_id _)

private lemma refinedFiberHomotopy_hom (p q : ℤ) :
    (refinedFiberHomotopy hφ).hom p q =
      (intHomotopyFiber.mapHomotopy (f₁ := normalizedComplexFunctor.map φ.hom)
        (f₂ := normalizedComplexFunctor.map φ.hom)
        (a := c.refinedComplexRetraction ≫ φ.left.refinedComplexι)
        (b := c'.refinedComplexRetraction ≫ φ.right.refinedComplexι)
        ((CommSq.mk (refinedComplexRetraction_naturality φ.hom hφ)).vert_comp
          (CommSq.mk (by
            have h := refinedComplexFunctorι.naturality φ.hom
            simp only [refinedComplexFunctorι_app] at h
            exact h))).w
        ((Category.comp_id _).trans (Category.id_comp _).symm)
        c.refinedComplexHomotopy c'.refinedComplexHomotopy
        (refinedComplexHomotopy_hom_naturality φ.hom hφ)).hom p q := by
  -- Stated for arbitrary complexes, because `refinedFiberHomotopy` mixes the complexes with the
  -- values of the functors, and `simp` does not identify these.
  have key {K L : CochainComplex (ModuleCat.{v} R) ℤ} {f f' g g' : K ⟶ L} (h₁ : f = f')
      (H : Homotopy f' g') (h₂ : g' = g) :
      ((Homotopy.ofEq h₁).trans (H.trans (Homotopy.ofEq h₂))).hom p q = H.hom p q := by
    simp
  exact key _ _ _

/-- The first component of the homotopy is the homotopy for the source of `φ`. -/
@[reassoc (attr := simp)]
theorem refinedFiberHomotopy_hom_fst_f (p q : ℤ) :
    (refinedFiberHomotopy hφ).hom p q ≫
        (mappingCocone.fst (extendMap (normalizedComplexFunctor.map φ.hom) embeddingDownNat)).f q =
      (mappingCocone.fst (extendMap (normalizedComplexFunctor.map φ.hom) embeddingDownNat)).f p ≫
        (c.refinedComplexHomotopy.extend embeddingDownNat).hom p q := by
  rw [refinedFiberHomotopy_hom]
  exact intHomotopyFiber.mapHomotopy_hom_fst_f ..

/-- The second component of the homotopy is minus the homotopy for the target of `φ`. -/
@[reassoc (attr := simp)]
theorem refinedFiberHomotopy_hom_snd_v (p q : ℤ) :
    (refinedFiberHomotopy hφ).hom p q ≫
        (mappingCocone.snd (extendMap (normalizedComplexFunctor.map φ.hom) embeddingDownNat)).v q
          (q + -1) rfl =
      -((mappingCocone.snd (extendMap (normalizedComplexFunctor.map φ.hom) embeddingDownNat)).v p
          (p + -1) rfl ≫
        (c'.refinedComplexHomotopy.extend embeddingDownNat).hom (p + -1) (q + -1)) := by
  rw [refinedFiberHomotopy_hom]
  exact intHomotopyFiber.mapHomotopy_hom_snd_v ..

/-- The inclusion of the homotopy fibre of the refined complexes into that of the normalized
complexes is a **homotopy equivalence**, for a morphism of cubical modules commuting with the
connections. -/
def refinedFiberHomotopyEquiv :
    HomotopyEquiv (refinedComplexFunctor.intHomotopyFiber.obj φ)
      (normalizedComplexFunctor.intHomotopyFiber.obj φ) where
  hom := (NatTrans.intHomotopyFiber refinedComplexFunctorι).app φ
  inv := refinedFiberRetraction hφ
  homotopyHomInvId :=
    .ofEq (by simp)
  homotopyInvHomId := refinedFiberHomotopy hφ

@[simp]
theorem refinedFiberHomotopyEquiv_hom :
    (refinedFiberHomotopyEquiv hφ).hom = (NatTrans.intHomotopyFiber refinedComplexFunctorι).app φ :=
  (rfl)

@[simp]
theorem refinedFiberHomotopyEquiv_inv :
    (refinedFiberHomotopyEquiv hφ).inv = refinedFiberRetraction hφ :=
  (rfl)

@[simp]
theorem refinedFiberHomotopyEquiv_homotopyInvHomId_hom (p q : ℤ) :
    (refinedFiberHomotopyEquiv hφ).homotopyInvHomId.hom p q = (refinedFiberHomotopy hφ).hom p q :=
  (rfl)

section Naturality

variable {ψ : Arrow (CubicalModule.{v} R)} {d : ψ.left.Connection} {d' : ψ.right.Connection}
  (hψ : ∀ {n : ℕ} (i : Fin (n + 1)) (x : ψ.left.X (n + 1)),
    d'.conn i (ψ.hom.f (n + 1) x) = ψ.hom.f (n + 2) (d.conn i x)) (α : φ ⟶ ψ)
  (hl : ∀ {n : ℕ} (i : Fin (n + 1)) (x : φ.left.X (n + 1)),
    d.conn i (α.left.f (n + 1) x) = α.left.f (n + 2) (c.conn i x))
  (hr : ∀ {n : ℕ} (i : Fin (n + 1)) (x : φ.right.X (n + 1)),
    d'.conn i (α.right.f (n + 1) x) = α.right.f (n + 2) (c'.conn i x))
include hl hr

/-- The retraction of homotopy fibres is natural for the morphisms of arrows of cubical modules
whose two components commute with the connections. -/
@[reassoc]
theorem refinedFiberRetraction_naturality :
    normalizedComplexFunctor.intHomotopyFiber.map α ≫ refinedFiberRetraction hψ =
      refinedFiberRetraction hφ ≫ refinedComplexFunctor.intHomotopyFiber.map α := by
  rw [Functor.intHomotopyFiber_map, Functor.intHomotopyFiber_map, refinedFiberRetraction_def,
    refinedFiberRetraction_def]
  -- The objects are values of the functors, which `rw` does not identify with the homotopy fibres,
  -- so the equalities are composed as terms.
  refine (intHomotopyFiber.map_comp ..).symm.trans (Eq.trans ?_ (intHomotopyFiber.map_comp ..))
  congr 1
  · exact refinedComplexRetraction_naturality α.left hl
  · exact refinedComplexRetraction_naturality α.right hr

/-- The homotopy from the retraction of homotopy fibres to the identity is natural for the morphisms
of arrows of cubical modules whose two components commute with the connections. -/
@[reassoc]
theorem refinedFiberHomotopy_hom_naturality (p q : ℤ) :
    (normalizedComplexFunctor.intHomotopyFiber.map α).f p ≫ (refinedFiberHomotopy hψ).hom p q =
      (refinedFiberHomotopy hφ).hom p q ≫
        (normalizedComplexFunctor.intHomotopyFiber.map α).f q := by
  rw [Functor.intHomotopyFiber_map, refinedFiberHomotopy_hom, refinedFiberHomotopy_hom]
  exact intHomotopyFiber.map_f_comp_mapHomotopy_hom _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (refinedComplexHomotopy_hom_naturality α.left hl)
    (refinedComplexHomotopy_hom_naturality α.right hr) p q

end Naturality

end TauCeti.CubicalModule.Connection
