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
-/

public section

noncomputable section

open CategoryTheory
open ChainComplex (intHomotopyFiber)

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
complexes, which is `(NatTrans.intHomotopyFiber refinedComplexFunctorι).app φ`. The inclusion is
written in the form to which `simp` brings it, as a morphism between the values of the functors. -/
@[reassoc (attr := simp)]
theorem intHomotopyFiber_map_refinedComplexι_comp_refinedFiberRetraction :
    CategoryStruct.comp (X := refinedComplexFunctor.intHomotopyFiber.obj φ)
        (Y := normalizedComplexFunctor.intHomotopyFiber.obj φ)
        (intHomotopyFiber.map φ.left.refinedComplexι φ.right.refinedComplexι
          (refinedComplexι_naturality φ.hom))
        (refinedFiberRetraction hφ) = 𝟙 _ := by
  rw [refinedFiberRetraction_def]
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
    exact (intHomotopyFiber.map_comp _ _ (refinedComplexRetraction_naturality φ.hom hφ) _ _
      (refinedComplexι_naturality φ.hom)).symm)).trans <|
    (intHomotopyFiber.mapHomotopy _ ((Category.comp_id _).trans (Category.id_comp _).symm)
      c.refinedComplexHomotopy c'.refinedComplexHomotopy
      (refinedComplexHomotopy_hom_naturality φ.hom hφ)).trans <|
    Homotopy.ofEq (intHomotopyFiber.map_id _)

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

/-- The retraction of homotopy fibres is natural for the morphisms of arrows of cubical modules
whose two components commute with the connections. -/
@[reassoc]
theorem refinedFiberRetraction_naturality {ψ : Arrow (CubicalModule.{v} R)} {d : ψ.left.Connection}
    {d' : ψ.right.Connection}
    (hψ : ∀ {n : ℕ} (i : Fin (n + 1)) (x : ψ.left.X (n + 1)),
      d'.conn i (ψ.hom.f (n + 1) x) = ψ.hom.f (n + 2) (d.conn i x)) (α : φ ⟶ ψ)
    (hl : ∀ {n : ℕ} (i : Fin (n + 1)) (x : φ.left.X (n + 1)),
      d.conn i (α.left.f (n + 1) x) = α.left.f (n + 2) (c.conn i x))
    (hr : ∀ {n : ℕ} (i : Fin (n + 1)) (x : φ.right.X (n + 1)),
      d'.conn i (α.right.f (n + 1) x) = α.right.f (n + 2) (c'.conn i x)) :
    normalizedComplexFunctor.intHomotopyFiber.map α ≫ refinedFiberRetraction hψ =
      refinedFiberRetraction hφ ≫ refinedComplexFunctor.intHomotopyFiber.map α := by
  rw [Functor.intHomotopyFiber_map, Functor.intHomotopyFiber_map, refinedFiberRetraction_def,
    refinedFiberRetraction_def]
  refine (intHomotopyFiber.map_comp ..).symm.trans (Eq.trans ?_ (intHomotopyFiber.map_comp ..))
  congr 1
  · exact refinedComplexRetraction_naturality α.left hl
  · exact refinedComplexRetraction_naturality α.right hr

end TauCeti.CubicalModule.Connection
