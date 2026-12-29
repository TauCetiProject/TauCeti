/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.KnotTheory.Grid.Commutation.Homotopy.Equation
public import TauCeti.KnotTheory.Grid.Homology.Commutation.Basic

/-!
# Commutation invariance of `GH⁻`

Let `C` be validated data for a column commutation of a grid diagram `G`, exchanging the column
`a = C.column` with `b = finRotate n a`, and let `G' = G.swapColumns a b` be the commuted
diagram. The reverse data `C.reverse` commutes `G'` back to `G'.swapColumns a b`, which is `G`
again. Write `Φ : GC⁻(G) → GC⁻(G')` for the pentagon-counting map of `C`,
`Ψ : GC⁻(G') → GC⁻(G)` for that of `C.reverse`, and `H`, `H'` for the hexagon-counting maps of
`C` and `C.reverse`. Over a commutative semiring of characteristic two, the homotopy equation
`GridDiagram.unblockedDifferential_commutationHomotopy_add_eq` of `C.reverse` reads

  `∂' ∘ H' + H' ∘ ∂' = 1 + Φ ∘ Ψ`,

once the double swap is identified with `G`
(`GridDiagram.unblockedDifferential_commutationHomotopy_reverse_add_eq`), and `Ψ` is a chain map
`GC⁻(G') → GC⁻(G)` (`GridDiagram.commutationMap_reverse_comp_unblockedDifferential`). Together
with the homotopy equation of `C` itself, `Φ` and `Ψ` are mutually inverse chain homotopy
equivalences. In particular, on cycles, `Ψ ∘ Φ` and `Φ ∘ Ψ` are the identity up to a boundary.

Over a commutative ring of characteristic two this shows that the map `Φ_*` induced on `GH⁻`
(`GridDiagram.unblockedHomologyCommutationMap`) is bijective
(`GridDiagram.unblockedHomologyCommutationMap_bijective`). Since `Φ_*` preserves the
`(O-Maslov, Alexander)` bigrading and is semilinear along a renaming of the variables, for knot
grids it is a bigraded `R[U]`-isomorphism of degree zero, so `GH⁻` does not change under any
elementary commutation (`GridDiagram.IsKnot.bigradedUnblockedHomologyIsomorphic_of_isCommutation`,
in `Homology/Bigraded/Invariance.lean`).

We record `Φ_*` as a specified isomorphism of the move,
`GridDiagram.unblockedHomologyCommutationEquiv`. Its inverse is induced by the pentagon map `Ψ` of
the reverse commutation, and the commutation isomorphism of the move followed by that of its
reverse is the identity on `GH⁻`, once the doubly commuted diagram is identified with `G`.

## Main definitions

* `TauCeti.GridDiagram.unblockedHomologyCommutationEquiv`: the commutation isomorphism of `GH⁻`,
  the map induced by the pentagon map as a semilinear equivalence.

## Main results

* `TauCeti.GridDiagram.unblockedHomologyCommutationMap_bijective`: **commutation invariance of
  `GH⁻`**, the commutation map on unblocked grid homology is bijective.
* `TauCeti.GridDiagram.unblockedHomologyCommutationEquiv_symm_unblockedHomologyClass`: the inverse
  of the commutation isomorphism sends the class of a cycle `z` to the class of `Ψ z`.
* `TauCeti.GridDiagram.unblockedHomologyCommutationMap_reverse_unblockedHomologyCommutationMap`:
  the commutation map of a move followed by that of its reverse sends the class of a cycle to the
  class of the same chain in the doubly commuted diagram.

## References

Commutation invariance of grid homology is Ozsváth--Stipsicz--Szabó, *Grid Homology for Knots and
Links*, Section 5.1, and Manolescu--Ozsváth--Szabó--Thurston, *On combinatorial link Floer
homology*, Geom. Topol. 11 (2007), Section 3.1 (arXiv:math/0610559).
-/

public section

namespace TauCeti

namespace GridDiagram

variable {n : ℕ} (G : GridDiagram n) (C : ColumnCommutationData G) (R : Type*)

local notation "G'" => G.swapColumns C.column (finRotate n C.column)

/-! ### Bijectivity on homology -/

/-- The pentagon map `Ψ` of the reverse commutation sends cycles of `GC⁻(G')` to cycles of
`GC⁻(G)`: its natural target is the complex of `G'.swapColumns a b`, which is `G`. -/
theorem commutationMap_reverse_mem_ker_unblockedDifferential [CommSemiring R] [CharP R 2]
    {z : GridChainMinus R n} (hz : z ∈ LinearMap.ker ((G').unblockedDifferential R)) :
    (G').commutationMap R C.reverse z ∈ LinearMap.ker (G.unblockedDifferential R) := by
  have h := (G').commutationMap_mem_ker_unblockedDifferential R C.reverse hz
  simpa only [ColumnCommutationData.reverse_column, swapColumns_swapColumns] using h

/-- A cycle of `GC⁻(G)` is a cycle of the doubly commuted diagram `G'.swapColumns a b`, which is
`G`. -/
theorem mem_ker_unblockedDifferential_swapColumns_reverse [CommSemiring R]
    {z : GridChainMinus R n} (hz : z ∈ LinearMap.ker (G.unblockedDifferential R)) :
    z ∈ LinearMap.ker (((G').swapColumns C.reverse.column
      (finRotate n C.reverse.column)).unblockedDifferential R) := by
  simpa only [ColumnCommutationData.reverse_column, swapColumns_swapColumns] using hz

variable [CommRing R] [CharP R 2]

/-- The commutation map on `GH⁻` sends the class in `GH⁻(G)` of the reverse pentagon image `Ψ z` of
a cycle `z` of `GC⁻(G')` back to the class of `z`. -/
theorem unblockedHomologyCommutationMap_unblockedHomologyClass_commutationMap_reverse
    (z : LinearMap.ker ((G').unblockedDifferential R)) :
    G.unblockedHomologyCommutationMap R C (G.unblockedHomologyClass R
        ⟨_, G.commutationMap_reverse_mem_ker_unblockedDifferential C R z.property⟩) =
      (G').unblockedHomologyClass R z := by
  rw [unblockedHomologyCommutationMap_unblockedHomologyClass, ← sub_eq_zero, ← map_sub,
    unblockedHomologyClass_eq_zero_iff]
  -- `Φ Ψ z - z = ∂' H' z` for the hexagon map `H'` of the reverse commutation.
  refine ⟨(G').commutationHomotopy R C.reverse z, ?_⟩
  simp only [AddSubgroupClass.coe_sub,
    G.commutationMap_commutationMap_reverse_of_mem_ker C R z.property, add_sub_cancel_left]

/-- **Commutation invariance of `GH⁻`.** The map induced on unblocked grid homology by the
pentagon map of a validated column commutation is bijective. -/
theorem unblockedHomologyCommutationMap_bijective :
    Function.Bijective (G.unblockedHomologyCommutationMap R C) := by
  refine ⟨(injective_iff_map_eq_zero _).mpr fun y hy => ?_, fun y => ?_⟩
  · -- If `Φ z = ∂' w`, then `z = Ψ Φ z - ∂ H z = ∂ (Ψ w - H z)`.
    obtain ⟨z, rfl⟩ := G.unblockedHomologyClass_surjective R y
    rw [unblockedHomologyCommutationMap_unblockedHomologyClass,
      unblockedHomologyClass_eq_zero_iff] at hy
    obtain ⟨w, hw⟩ := hy
    rw [unblockedHomologyClass_eq_zero_iff]
    refine ⟨(G').commutationMap R C.reverse w - G.commutationHomotopy R C z, ?_⟩
    have hΨ := LinearMap.congr_fun (G.commutationMap_reverse_comp_unblockedDifferential R C) w
    simp only [LinearMap.comp_apply, hw] at hΨ
    rw [map_sub, ← hΨ, G.commutationMap_reverse_commutationMap_of_mem_ker C R z.property,
      add_sub_cancel_right]
  · -- The class of a cycle `z` of `GC⁻(G')` is the image of the class of `Ψ z`.
    obtain ⟨z, rfl⟩ := (G').unblockedHomologyClass_surjective R y
    exact ⟨_, G.unblockedHomologyCommutationMap_unblockedHomologyClass_commutationMap_reverse C R z⟩

/-! ### The commutation isomorphism and the reverse commutation -/

/-- **The commutation isomorphism of `GH⁻`.** The map induced on unblocked grid homology by the
pentagon map of a validated column commutation, as a semilinear equivalence along the renaming
that exchanges the variables of the two exchanged columns. -/
noncomputable def unblockedHomologyCommutationEquiv :
    G.unblockedHomology R ≃ₛₗ[((MvPolynomial.renameEquiv R
      (Equiv.swap C.column (finRotate n C.column))).toRingEquiv :
        MvPolynomial (Fin n) R →+* MvPolynomial (Fin n) R)] (G').unblockedHomology R :=
  LinearEquiv.ofBijective _ (G.unblockedHomologyCommutationMap_bijective C R)

/-- The commutation isomorphism of `GH⁻` is the map induced by the pentagon map. -/
@[simp]
theorem coe_unblockedHomologyCommutationEquiv :
    ⇑(G.unblockedHomologyCommutationEquiv C R) = G.unblockedHomologyCommutationMap R C :=
  (rfl)

/-- **The inverse of the commutation isomorphism of `GH⁻` is induced by the reverse commutation.**
It sends the class of a cycle `z` of `GC⁻(G')` to the class in `GH⁻(G)` of its image `Ψ z` under
the pentagon map of the reverse commutation. -/
@[simp]
theorem unblockedHomologyCommutationEquiv_symm_unblockedHomologyClass
    (z : LinearMap.ker ((G').unblockedDifferential R)) :
    (G.unblockedHomologyCommutationEquiv C R).symm ((G').unblockedHomologyClass R z) =
      G.unblockedHomologyClass R
        ⟨_, G.commutationMap_reverse_mem_ker_unblockedDifferential C R z.property⟩ :=
  (LinearEquiv.symm_apply_eq _).mpr
    (G.unblockedHomologyCommutationMap_unblockedHomologyClass_commutationMap_reverse C R z).symm

/-- **The commutation isomorphism of a move followed by that of its reverse is the identity on
`GH⁻`.** The map `Φ_*` induced by the pentagon map of a validated column commutation
`G → G' = G.swapColumns a b`, followed by the map `Ψ_*` of the reverse commutation
`G' → G'.swapColumns a b`, sends the class of every cycle `z` of `GC⁻(G)` to the class of the same
chain `z`, a cycle of the doubly commuted diagram `G'.swapColumns a b = G`. -/
theorem unblockedHomologyCommutationMap_reverse_unblockedHomologyCommutationMap
    (z : LinearMap.ker (G.unblockedDifferential R)) :
    (G').unblockedHomologyCommutationMap R C.reverse
        (G.unblockedHomologyCommutationMap R C (G.unblockedHomologyClass R z)) =
      ((G').swapColumns C.reverse.column (finRotate n C.reverse.column)).unblockedHomologyClass R
        ⟨z, G.mem_ker_unblockedDifferential_swapColumns_reverse C R z.property⟩ := by
  rw [unblockedHomologyCommutationMap_unblockedHomologyClass,
    unblockedHomologyCommutationMap_unblockedHomologyClass, ← sub_eq_zero, ← map_sub,
    unblockedHomologyClass_eq_zero_iff]
  -- `Ψ Φ z - z = ∂ H z` for the hexagon map `H` of the commutation.
  refine ⟨G.commutationHomotopy R C z, ?_⟩
  simp only [AddSubgroupClass.coe_sub,
    G.commutationMap_reverse_commutationMap_of_mem_ker C R z.property, add_sub_cancel_left,
    ColumnCommutationData.reverse_column, swapColumns_swapColumns]

end GridDiagram

end TauCeti
