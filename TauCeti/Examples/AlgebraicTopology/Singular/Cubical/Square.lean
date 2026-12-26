/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Cubical.Prod
public import TauCeti.Examples.AlgebraicTopology.Singular.Cubical.Interval
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Cubical.Circle
import TauCeti.Data.Fin.Tuple.Basic
import TauCeti.Topology.UnitInterval

/-!
# The fundamental chain of the square

The square `I × I = [0, 1] × [0, 1]` is a compact manifold with corners, with interior
`(0, 1) × (0, 1)` and boundary its four edges. Its fundamental chain relative to the boundary is
the identity square `y ↦ (y 0, y 1)` (`TauCeti.Examples.squareChain`).

* The identity square is the cross product of the `1`-cube `y ↦ y 0` of the interval with itself,
  on the nose (`TauCeti.Examples.crossProduct_intervalCube_intervalCube`,
  `TauCeti.Examples.crossProduct_ofCube_intervalCube`).
* So it represents a class of `H₂(I × I, ∂(I × I); ℤ)` generating the local homology at every
  interior point (`TauCeti.Examples.exists_isCubicalRepresentative_squareChain`): the interval is
  a fundamental chain of `[0, 1]` relative to its endpoints
  (`TauCeti.span_localHomologyRestriction_eq_top_of_isCubicalRepresentative_funUnique`), and the
  cross product of fundamental chains is a fundamental chain of the product
  (`TauCeti.span_localHomologyRestriction_prodPairMap_eq_top`,
  `TauCeti.isCubicalRepresentative_prodPairMap_crossProduct`).
* Its boundary is the signed sum of its four edges
  (`TauCeti.Examples.boundary_squareChain`),

  `∂(I × I) = [t ↦ (0, t)] - [t ↦ (1, t)] - [t ↦ (t, 0)] + [t ↦ (t, 1)]`,

  which is the cross-product formula `∂(ι × ι) = ∂ι × ι - ι × ∂ι` for the interval `ι`, with
  `∂ι = [0] - [1]`: the edges `t ↦ (a, t)` and `t ↦ (t, a)` are the cross products of the point `a`
  with the interval and of the interval with the point `a`
  (`TauCeti.Examples.crossProduct_point_intervalCube`,
  `TauCeti.Examples.crossProduct_intervalCube_point`).

The convention `∂c = Σᵢ (-1)ⁱ (c|_{yᵢ = 0} - c|_{yᵢ = 1})` is Massey's, used by Tau Ceti's
normalized cubical chains.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Proposition 5.2.6 (fundamental
  chains of manifolds with corners).
* W. S. Massey, *Singular Homology Theory*, Graduate Texts in Mathematics 70, Springer, 1980,
  Chapter II (the cubical boundary and the cross product).
-/

public section

noncomputable section

open CategoryTheory Limits Set Topology TopPair HomologicalComplex unitInterval

namespace TauCeti.Examples

/-- The identity square `y ↦ (y 0, y 1)` of `I × I`. -/
def squareCube : SingularCube (I × I) 2 := ⟨fun y ↦ (y 0, y 1), by fun_prop⟩

@[simp]
theorem squareCube_apply (y : Fin 2 → I) : squareCube y = (y 0, y 1) :=
  (rfl)

/-- The vertical edge `t ↦ (a, t)` of the square. -/
def verticalEdge (a : I) : SingularCube (I × I) 1 := ⟨fun y ↦ (a, y 0), by fun_prop⟩

@[simp]
theorem verticalEdge_apply (a : I) (y : Fin 1 → I) : verticalEdge a y = (a, y 0) :=
  (rfl)

/-- The horizontal edge `t ↦ (t, a)` of the square. -/
def horizontalEdge (a : I) : SingularCube (I × I) 1 := ⟨fun y ↦ (y 0, a), by fun_prop⟩

@[simp]
theorem horizontalEdge_apply (a : I) (y : Fin 1 → I) : horizontalEdge a y = (y 0, a) :=
  (rfl)

/-- **The cross product of the interval with itself is the identity square**, on the nose. -/
theorem crossProduct_intervalCube_intervalCube :
    SingularCube.crossProduct intervalCube intervalCube = squareCube := by
  ext y <;> simp

/-- The cross product of the point `a` with the interval is the vertical edge `t ↦ (a, t)`. -/
theorem crossProduct_point_intervalCube (a : I) :
    SingularCube.crossProduct (SingularCube.point a) intervalCube = verticalEdge a := by
  ext y <;> simp

/-- The cross product of the interval with the point `a` is the horizontal edge `t ↦ (t, a)`. -/
theorem crossProduct_intervalCube_point (a : I) :
    SingularCube.crossProduct intervalCube (SingularCube.point a) = horizontalEdge a := by
  ext y <;> simp

/-- The fundamental chain of the square: the class of the identity square. -/
def squareChain : NormalizedCubicalChain (I × I) ℤ 2 :=
  NormalizedCubicalChain.ofCube (I × I) ℤ squareCube

/-- The cross product of the fundamental chain of the interval with itself is the fundamental chain
of the square. -/
theorem crossProduct_ofCube_intervalCube :
    NormalizedCubicalChain.crossProduct I I ℤ 1 1 (NormalizedCubicalChain.ofCube I ℤ intervalCube)
      (NormalizedCubicalChain.ofCube I ℤ intervalCube) = squareChain := by
  rw [NormalizedCubicalChain.crossProduct_ofCube, crossProduct_intervalCube_intervalCube,
    squareChain]

/-- **The boundary of the square is the signed sum of its four edges**,
`[t ↦ (0, t)] - [t ↦ (1, t)] - [t ↦ (t, 0)] + [t ↦ (t, 1)]`. -/
theorem boundary_squareChain :
    NormalizedCubicalChain.boundary (I × I) ℤ 1 squareChain =
      NormalizedCubicalChain.ofCube _ ℤ (verticalEdge 0) -
        NormalizedCubicalChain.ofCube _ ℤ (verticalEdge 1) -
        NormalizedCubicalChain.ofCube _ ℤ (horizontalEdge 0) +
        NormalizedCubicalChain.ofCube _ ℤ (horizontalEdge 1) := by
  have h₀ (t : I) : SingularCube.face 0 t squareCube = verticalEdge t := by
    ext y <;> simp
  have h₁ (t : I) : SingularCube.face 1 t squareCube = horizontalEdge t := by
    ext y <;> simp
  simp only [squareChain, NormalizedCubicalChain.boundary_ofCube, Fin.sum_univ_succ,
    Fin.sum_univ_zero, Fin.succ_zero_eq_one, h₀, h₁]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul]
  abel

/-- **The fundamental chain of the square.** The identity square represents a class of
`H₂(I × I, ∂(I × I); ℤ)` which generates the local homology at every point of the interior
`(0, 1) × (0, 1)`. -/
theorem exists_isCubicalRepresentative_squareChain :
    ∃ μ, (ofSubset (X := TopCat.of (I × I))
        (range (Prod.map intervalInterior intervalInterior))ᶜ).IsCubicalRepresentative ℤ
          squareChain μ ∧
      ∀ r, (ℤ ∙ localHomologyRestriction (ModuleCat.of ℤ ℤ)
        (singleton_subset_iff.2 (mem_range_self (f := Prod.map intervalInterior intervalInterior)
          r)) 2 ((TopPair.singularCubicalHomologyIso ℤ _ 2).inv.hom μ)) = ⊤ := by
  -- The interval is a fundamental chain of `[0, 1]` relative to its endpoints.
  obtain ⟨μ, hμ⟩ := exists_isCubicalRepresentative_ofCube ℤ
    (P := ofSubset (X := TopCat.of I) (range intervalInterior)ᶜ) (n := 1) intervalCube
    mapsTo_intervalCube_cubeBoundary
  -- The interior of the interval is a manifold of dimension `1`, charted in `ℝ`.
  have : Nonempty (Ioo (0 : I) 1) := (nonempty_Ioo.2 zero_lt_one).to_subtype
  let : ChartedSpace ℝ (Ioo (0 : I) 1) := isOpenEmbedding_coe_Ioo.singletonChartedSpace
  have hj : IsOpenEmbedding intervalInterior := isOpen_Ioo.isOpenEmbedding_subtypeVal
  have hgen := span_localHomologyRestriction_prodPairMap_eq_top hj hj (Module.finrank_self ℝ)
    (rfl : 1 + 1 = 2) (span_localHomologyRestriction_eq_top_of_isCubicalRepresentative_funUnique hμ)
    (span_localHomologyRestriction_eq_top_of_isCubicalRepresentative_funUnique hμ)
  have hrep := isCubicalRepresentative_prodPairMap_crossProduct (n := 2) rfl hμ hμ
  have hsq : NormalizedCubicalChain.cast ℤ (rfl : 1 + 1 = 2)
      (NormalizedCubicalChain.crossProduct (TopCat.of I) (TopCat.of I) ℤ 1 1
        (NormalizedCubicalChain.ofCube (ofSubset (X := TopCat.of I) (range intervalInterior)ᶜ).fst
          ℤ intervalCube)
        (NormalizedCubicalChain.ofCube (ofSubset (X := TopCat.of I) (range intervalInterior)ᶜ).fst
          ℤ intervalCube)) = squareChain :=
    (NormalizedCubicalChain.cast_rfl ℤ _).trans crossProduct_ofCube_intervalCube
  -- `hrep` takes the cross product over the carrier of `TopCat.of I`, which is `I` only up to
  -- unfolding, so `hsq` is substituted rather than rewritten.
  exact ⟨_, hsq ▸ hrep, hgen⟩

end TauCeti.Examples
