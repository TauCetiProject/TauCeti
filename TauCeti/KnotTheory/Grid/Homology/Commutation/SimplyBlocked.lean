/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.KnotTheory.Grid.Commutation.SimplyBlocked
public import TauCeti.KnotTheory.Grid.Commutation.Components
public import TauCeti.KnotTheory.Grid.Homology.SimplyBlocked.Basic
import TauCeti.Algebra.CharP.Two
import TauCeti.KnotTheory.Grid.Commutation.Homotopy.Equation

/-!
# The commutation map on simply blocked grid homology

For a knot grid, the specialized pentagon map induces a specified semilinear map on `G-hat`.
The chosen blocked marking is transported by the column transposition, and the coefficient
ring is the polynomial ring on the remaining columns. The cycle-class formula retains the
underlying pentagon map, rather than only asserting existence of a homology map.

The construction uses the existing categorical chain identifications and cycles-modulo-boundaries
presentation of simply blocked homology.

This map is bijective, so `G-hat` is invariant under column commutation. The argument lifts
simply blocked chains to the unblocked complex `GC⁻`, where the pentagon map `Φ` of a commutation
and the pentagon map `Ψ` of the reverse commutation are chain maps whose composites are homotopic
to the identity through the hexagon maps
(`GridDiagram.unblockedDifferential_commutationHomotopy_add_eq` and
`GridDiagram.unblockedDifferential_commutationHomotopy_reverse_add_eq`). It then specializes
back. Specialization at `V_i = 0` kills exactly the multiples of `V_i`, and every map involved is
linear over the polynomial ring or semilinear along the column transposition, which carries `V_i`
to `V_{σ i}`. So each error term of an unblocked identity specializes to zero once the blocked
variable divides it. In particular the specialized maps of `Ψ` and of the hexagon maps never have
to be compared across the identification of the doubly commuted diagram with the original one.

The same identities describe the inverse of the commutation isomorphism, which is induced by the
reverse pentagon map `Ψ`, and show that the commutation map of a move followed by the commutation
map of the reverse move is the identity on `G-hat`. The reverse move takes `G'` to the doubly
commuted diagram `G'.swapColumns a b`, which is `G`, and moves the blocked marking back to the
column `i`; the round trip sends the class of a cycle to the class of the same cycle there.

## Main definitions

* `TauCeti.GridDiagram.IsKnot.simplyBlockedHomologyCommutationMap`: the map induced on `G-hat`
  by the pentagon map of a column commutation.
* `TauCeti.GridDiagram.IsKnot.simplyBlockedHomologyCommutationEquiv`: the same map as a
  semilinear equivalence.

## Main results

* `TauCeti.GridDiagram.IsKnot.simplyBlockedHomologyCommutationMap_bijective`: **commutation
  invariance of `G-hat`**, the commutation map on simply blocked grid homology is bijective.
* `IsKnot.simplyBlockedHomologyCommutationEquiv_symm_oneVariableSpecializationHomologyClass`: the
  inverse of the commutation isomorphism is induced by the pentagon map of the reverse commutation.
* `IsKnot.simplyBlockedHomologyCommutationMap_reverse_simplyBlockedHomologyCommutationMap`: the
  commutation map of a move followed by that of the reverse move is the identity on `G-hat`.

## References

Ozsváth--Stipsicz--Szabó, *Grid Homology for Knots and Links*, Sections 4.6 and 5.1;
Manolescu--Ozsváth--Szabó--Thurston, *On combinatorial link Floer homology*, Section 3.1
(arXiv:math/0610559).
-/

public section

open CategoryTheory

namespace TauCeti.GridDiagram

/-! ### Specializing the homotopy equations -/

section Chain

variable {n : ℕ} (G : GridDiagram n) (R : Type*) [CommRing R] [CharP R 2]
  (C : ColumnCommutationData G) (i : Fin n)

local notation "σ" => Equiv.swap C.column (finRotate n C.column)
local notation "G'" => G.swapColumns C.column (finRotate n C.column)

omit [CharP R 2] in
/-- The pentagon map of the reverse commutation carries multiples of `V_{σ i}` to multiples of
`V_i`. -/
private theorem commutationMap_reverse_X_smul (Q : GridChainMinus R n) :
    (G').commutationMap R C.reverse ((MvPolynomial.X (σ i) : MvPolynomial (Fin n) R) • Q) =
      (MvPolynomial.X i : MvPolynomial (Fin n) R) • (G').commutationMap R C.reverse Q := by
  rw [LinearMap.map_smulₛₗ]
  simp

/-- If the boundary of an unblocked chain `Z` vanishes at `V_i = 0`, and its pentagon image `Φ Z`
is a boundary at `V_{σ i} = 0`, then `Z` itself is a boundary at `V_i = 0`. -/
private theorem simplyBlockedSpecialization_mem_range_of_commutationMap
    {Z : GridChainMinus R n}
    (hZ : simplyBlockedSpecialization R i (G.unblockedDifferential R Z) = 0)
    (hΦ : simplyBlockedSpecialization R (σ i) (G.commutationMap R C Z) ∈
      LinearMap.range ((G').simplyBlockedDifferential R (σ i))) :
    simplyBlockedSpecialization R i Z ∈ LinearMap.range (G.simplyBlockedDifferential R i) := by
  obtain ⟨P, hP⟩ := (exact_X_smul_simplyBlockedSpecialization R i _).mp hZ
  obtain ⟨w, hw⟩ := hΦ
  obtain ⟨W, rfl⟩ := simplyBlockedSpecialization_surjective R (σ i) w
  rw [← simplyBlockedSpecialization_unblockedDifferential, eq_comm, ← sub_eq_zero, ← map_sub] at hw
  obtain ⟨Q, hQ⟩ : ∃ Q, (MvPolynomial.X (σ i) : MvPolynomial (Fin n) R) • Q = _ :=
    (exact_X_smul_simplyBlockedSpecialization R (σ i) _).mp hw
  -- In `GC⁻(G)`, `∂ (H Z - Ψ W) = Z + V_i • (Ψ Q - H P)`, by the homotopy equation of `C`.
  have hΦZ : G.commutationMap R C Z = (G').unblockedDifferential R W +
      (MvPolynomial.X (σ i) : MvPolynomial (Fin n) R) • Q := by
    rw [hQ, add_sub_cancel]
  have hΨ := LinearMap.congr_fun (G.commutationMap_reverse_comp_unblockedDifferential R C) W
  simp only [LinearMap.comp_apply] at hΨ
  have hH := G.unblockedDifferential_commutationHomotopy_add_eq C R Z
  rw [← hP, LinearMap.map_smul, hΦZ, map_add, commutationMap_reverse_X_smul, hΨ] at hH
  have key : G.unblockedDifferential R
        (G.commutationHomotopy R C Z - (G').commutationMap R C.reverse W) =
      Z + (MvPolynomial.X i : MvPolynomial (Fin n) R) •
        ((G').commutationMap R C.reverse Q - G.commutationHomotopy R C P) := by
    rw [map_sub, smul_sub, eq_sub_of_add_eq hH]
    abel
  refine ⟨simplyBlockedSpecialization R i
    (G.commutationHomotopy R C Z - (G').commutationMap R C.reverse W), ?_⟩
  rw [← simplyBlockedSpecialization_unblockedDifferential, key, map_add,
    simplyBlockedSpecialization_X_smul, add_zero]

/-- If the boundary of an unblocked chain `Y` of the commuted diagram vanishes at `V_{σ i} = 0`,
then the boundary of its image `Ψ Y` under the reverse pentagon map vanishes at `V_i = 0`. -/
theorem simplyBlockedSpecialization_unblockedDifferential_commutationMap_reverse
    {Y : GridChainMinus R n}
    (hY : simplyBlockedSpecialization R (σ i) ((G').unblockedDifferential R Y) = 0) :
    simplyBlockedSpecialization R i
      (G.unblockedDifferential R ((G').commutationMap R C.reverse Y)) = 0 := by
  obtain ⟨P, hP⟩ := (exact_X_smul_simplyBlockedSpecialization R (σ i) _).mp hY
  have hΨ := LinearMap.congr_fun (G.commutationMap_reverse_comp_unblockedDifferential R C) Y
  simp only [LinearMap.comp_apply] at hΨ
  rw [← hΨ, ← hP, commutationMap_reverse_X_smul]
  exact simplyBlockedSpecialization_X_smul R i _

/-- A chain homotopy `H` on `GC⁻(K)` with `∂ H + H ∂ = 1 + f` in characteristic two: if the
boundary of `Z` vanishes at `V_j = 0`, then at `V_j = 0` the chain `f Z` differs from `Z` by a
boundary, since `f Z - Z = ∂ (H Z) + H (∂ Z)` and `∂ Z` is a multiple of `V_j`. -/
private theorem simplyBlockedSpecialization_sub_mem_range_of_homotopy
    (K : GridDiagram n) (j : Fin n)
    (H : GridChainMinus R n →ₗ[MvPolynomial (Fin n) R] GridChainMinus R n)
    {Z W : GridChainMinus R n}
    (hH : K.unblockedDifferential R (H Z) + H (K.unblockedDifferential R Z) = Z + W)
    (hZ : simplyBlockedSpecialization R j (K.unblockedDifferential R Z) = 0) :
    simplyBlockedSpecialization R j W - simplyBlockedSpecialization R j Z ∈
      LinearMap.range (K.simplyBlockedDifferential R j) := by
  obtain ⟨P, hP⟩ := (exact_X_smul_simplyBlockedSpecialization R j _).mp hZ
  rw [← hP, LinearMap.map_smul] at hH
  have key : W - Z = K.unblockedDifferential R (H Z) +
      (MvPolynomial.X j : MvPolynomial (Fin n) R) • H P := by
    calc W - Z = (Z + W) - (Z + Z) := by abel
      _ = _ := by rw [← hH, add_self_eq_zero_of_charTwo (MvPolynomial (Fin n) R) Z, sub_zero]
  refine ⟨simplyBlockedSpecialization R j (H Z), ?_⟩
  rw [← simplyBlockedSpecialization_unblockedDifferential, ← map_sub, key, map_add,
    simplyBlockedSpecialization_X_smul, add_zero]

/-- If the boundary of an unblocked chain `Y` of the commuted diagram vanishes at
`V_{σ i} = 0`, then at `V_{σ i} = 0` the round trip `Φ Ψ Y` differs from `Y` by a boundary. -/
private theorem simplyBlockedSpecialization_commutationMap_commutationMap_reverse_sub_mem_range
    {Y : GridChainMinus R n}
    (hY : simplyBlockedSpecialization R (σ i) ((G').unblockedDifferential R Y) = 0) :
    simplyBlockedSpecialization R (σ i)
        (G.commutationMap R C ((G').commutationMap R C.reverse Y)) -
      simplyBlockedSpecialization R (σ i) Y ∈
        LinearMap.range ((G').simplyBlockedDifferential R (σ i)) :=
  -- The homotopy equation of the reverse commutation on `GC⁻(G')`.
  simplyBlockedSpecialization_sub_mem_range_of_homotopy R (G') (σ i) _
    (G.unblockedDifferential_commutationHomotopy_reverse_add_eq C R Y) hY

/-- If the boundary of an unblocked chain `Z` vanishes at `V_i = 0`, then at `V_i = 0` the
round trip `Ψ Φ Z` through the commuted diagram differs from `Z` by a boundary. -/
private theorem simplyBlockedSpecialization_commutationMap_reverse_commutationMap_sub_mem_range
    {Z : GridChainMinus R n}
    (hZ : simplyBlockedSpecialization R i (G.unblockedDifferential R Z) = 0) :
    simplyBlockedSpecialization R i
        ((G').commutationMap R C.reverse (G.commutationMap R C Z)) -
      simplyBlockedSpecialization R i Z ∈ LinearMap.range (G.simplyBlockedDifferential R i) :=
  -- The homotopy equation of the commutation on `GC⁻(G)`.
  simplyBlockedSpecialization_sub_mem_range_of_homotopy R G i _
    (G.unblockedDifferential_commutationHomotopy_add_eq C R Z) hZ

end Chain

end TauCeti.GridDiagram

namespace TauCeti.GridDiagram.IsKnot

variable {n : ℕ} {G : GridDiagram n} (hG : G.IsKnot)
  (R : Type*) [CommRing R] [CharP R 2] (C : ColumnCommutationData G) (i : Fin n)

local notation "σ" => Equiv.swap C.column (finRotate n C.column)
local notation "G'" => G.swapColumns C.column (finRotate n C.column)
local notation "hG'" => C.isColumnCommutation.isKnot_iff.mpr hG

/-- The pentagon comparison on simply blocked cycles, transporting the blocked marking. -/
noncomputable def simplyBlockedCommutationCyclesMap :
    hG.simplyBlockedCycles R i →ₛₗ[((simplyBlockedRenameEquiv R σ i).toRingEquiv :
      MvPolynomial {c : Fin n // c ≠ i} R →+*
        MvPolynomial {c : Fin n // c ≠ σ i} R)] (hG').simplyBlockedCycles R (σ i) :=
  oneVariableSpecializationCyclesMapOfIntertwining
    R i (σ i) (simplyBlockedRenameEquiv R σ i).toRingEquiv.toRingHom
    (G.simplyBlockedCommutationMap R C i)
    (G.simplyBlockedCommutationMap_simplyBlockedDifferential R C i)

/-- Under the explicit chain identifications, the map of cycles is the specialized pentagon map. -/
@[simp]
theorem simplyBlockedChainEquiv_simplyBlockedCommutationCyclesMap
    (z : hG.simplyBlockedCycles R i) :
    (G').simplyBlockedChainEquiv R (σ i) (hG.simplyBlockedCommutationCyclesMap R C i z) =
      G.simplyBlockedCommutationMap R C i (G.simplyBlockedChainEquiv R i z) :=
  simplyBlockedChainEquiv_oneVariableSpecializationCyclesMapOfIntertwining
    R i (σ i) (simplyBlockedRenameEquiv R σ i).toRingEquiv.toRingHom
    (G.simplyBlockedCommutationMap R C i)
    (G.simplyBlockedCommutationMap_simplyBlockedDifferential R C i) z

/-- The specified semilinear commutation map on simply blocked knot grid homology. -/
noncomputable def simplyBlockedHomologyCommutationMap :
    hG.simplyBlockedHomology R i →ₛₗ[((simplyBlockedRenameEquiv R σ i).toRingEquiv :
      MvPolynomial {c : Fin n // c ≠ i} R →+*
        MvPolynomial {c : Fin n // c ≠ σ i} R)] (hG').simplyBlockedHomology R (σ i) :=
  oneVariableSpecializationHomologyMapOfIntertwining
    R i (σ i) (simplyBlockedRenameEquiv R σ i).toRingEquiv.toRingHom
    (G.simplyBlockedCommutationMap R C i)
    (G.simplyBlockedCommutationMap_simplyBlockedDifferential R C i)

/-- The commutation map takes a cycle class to the class of its specified pentagon image. -/
@[simp]
theorem simplyBlockedHomologyCommutationMap_oneVariableSpecializationHomologyClass
    (z : hG.simplyBlockedCycles R i) :
    hG.simplyBlockedHomologyCommutationMap R C i (G.oneVariableSpecializationHomologyClass R i z) =
      (G').oneVariableSpecializationHomologyClass R (σ i)
        (hG.simplyBlockedCommutationCyclesMap R C i z) :=
  oneVariableSpecializationHomologyMapOfIntertwining_oneVariableSpecializationHomologyClass
    R i (σ i) (simplyBlockedRenameEquiv R σ i).toRingEquiv.toRingHom
    (G.simplyBlockedCommutationMap R C i)
    (G.simplyBlockedCommutationMap_simplyBlockedDifferential R C i) z

/-! ### Invariance of `G-hat` under commutation -/

/-- **Commutation invariance of `G-hat`.** The map induced on simply blocked grid homology by the
pentagon map of a validated column commutation is bijective. -/
theorem simplyBlockedHomologyCommutationMap_bijective :
    Function.Bijective (hG.simplyBlockedHomologyCommutationMap R C i) := by
  apply oneVariableSpecializationHomologyMapOfIntertwining_bijective
    R i (σ i) ((simplyBlockedRenameEquiv R σ i).toRingEquiv : _ →+* _)
    (G.simplyBlockedCommutationMap R C i)
    (G.simplyBlockedCommutationMap_simplyBlockedDifferential R C i)
  · intro x hx hfx
    obtain ⟨X, rfl⟩ := simplyBlockedSpecialization_surjective R i x
    rw [← simplyBlockedSpecialization_unblockedDifferential] at hx
    rw [simplyBlockedCommutationMap_simplyBlockedSpecialization] at hfx
    exact G.simplyBlockedSpecialization_mem_range_of_commutationMap R C i hx hfx
  · intro y hy
    obtain ⟨Y, rfl⟩ := simplyBlockedSpecialization_surjective R (σ i) y
    rw [← simplyBlockedSpecialization_unblockedDifferential] at hy
    refine ⟨simplyBlockedSpecialization R i ((G').commutationMap R C.reverse Y), ?_, ?_⟩
    · rw [← simplyBlockedSpecialization_unblockedDifferential]
      exact G.simplyBlockedSpecialization_unblockedDifferential_commutationMap_reverse R C i hy
    · rw [simplyBlockedCommutationMap_simplyBlockedSpecialization, ← neg_sub]
      exact neg_mem
        (G.simplyBlockedSpecialization_commutationMap_commutationMap_reverse_sub_mem_range R C i hy)

/-- The commutation map on simply blocked grid homology, as a semilinear equivalence along the
renaming of the surviving variables by the column transposition. -/
noncomputable def simplyBlockedHomologyCommutationEquiv :
    hG.simplyBlockedHomology R i ≃ₛₗ[((simplyBlockedRenameEquiv R σ i).toRingEquiv :
      MvPolynomial {c : Fin n // c ≠ i} R →+*
        MvPolynomial {c : Fin n // c ≠ σ i} R)] (hG').simplyBlockedHomology R (σ i) :=
  LinearEquiv.ofBijective (hG.simplyBlockedHomologyCommutationMap R C i)
    (hG.simplyBlockedHomologyCommutationMap_bijective R C i)

/-- The commutation equivalence on simply blocked grid homology is the commutation map. -/
@[simp]
theorem coe_simplyBlockedHomologyCommutationEquiv :
    ⇑(hG.simplyBlockedHomologyCommutationEquiv R C i) =
      hG.simplyBlockedHomologyCommutationMap R C i :=
  (rfl)

/-! ### The inverse and the round trip -/

/-- **The inverse of the commutation isomorphism of `G-hat` is induced by the reverse
commutation.** If `b` is an unblocked chain of `G'` whose specialization at `V_{σ i} = 0` is the
cycle `z`, the inverse sends the class of `z` to the class in `G-hat(G)` of the specialization at
`V_i = 0` of its image `Ψ b` under the pentagon map of the reverse commutation. -/
theorem simplyBlockedHomologyCommutationEquiv_symm_oneVariableSpecializationHomologyClass
    (z : (hG').simplyBlockedCycles R (σ i)) {b : GridChainMinus R n}
    (hb : simplyBlockedSpecialization R (σ i) b = (G').simplyBlockedChainEquiv R (σ i) z) :
    (hG.simplyBlockedHomologyCommutationEquiv R C i).symm
        ((G').oneVariableSpecializationHomologyClass R (σ i) z) =
      G.oneVariableSpecializationHomologyClass R i
        ⟨(G.simplyBlockedChainEquiv R i).symm
          (simplyBlockedSpecialization R i ((G').commutationMap R C.reverse b)), by
          rw [G.mem_ker_simplyBlockedComplex_d_iff, LinearEquiv.apply_symm_apply,
            ← simplyBlockedSpecialization_unblockedDifferential]
          refine G.simplyBlockedSpecialization_unblockedDifferential_commutationMap_reverse R C i ?_
          rw [simplyBlockedSpecialization_unblockedDifferential, hb]
          exact ((G').mem_ker_simplyBlockedComplex_d_iff R (σ i) z).mp z.property⟩ := by
  refine (LinearEquiv.symm_apply_eq _).mpr ?_
  rw [coe_simplyBlockedHomologyCommutationEquiv,
    simplyBlockedHomologyCommutationMap_oneVariableSpecializationHomologyClass,
    oneVariableSpecializationHomologyClass_eq_iff,
    mem_range_moduleCatToCycles_simplyBlockedComplex_iff, Submodule.coe_sub, map_sub,
    simplyBlockedChainEquiv_simplyBlockedCommutationCyclesMap, LinearEquiv.apply_symm_apply,
    simplyBlockedCommutationMap_simplyBlockedSpecialization, ← hb, ← neg_sub]
  exact neg_mem
    (G.simplyBlockedSpecialization_commutationMap_commutationMap_reverse_sub_mem_range R C i (by
      rw [simplyBlockedSpecialization_unblockedDifferential, hb]
      exact ((G').mem_ker_simplyBlockedComplex_d_iff R (σ i) z).mp z.property))

local notation "τ" => Equiv.swap C.reverse.column (finRotate n C.reverse.column)
local notation "G''" => GridDiagram.swapColumns C.reverse.column (finRotate n C.reverse.column)
  (G.swapColumns C.column (finRotate n C.column))

/-- **The commutation isomorphism of a move followed by that of its reverse is the identity on
`G-hat`.** The map `Φ_*` induced on simply blocked grid homology by the pentagon map of a validated
column commutation `G → G' = G.swapColumns a b`, followed by the map `Ψ_*` of the reverse
commutation `G' → G'' = G'.swapColumns a b`, sends the class of a cycle `z` blocking the column
`i` to the class of the same cycle in the doubly commuted diagram `G''`, which is `G`, blocking the
twice transported column, which is `i` again. The cycle is given as the specialization at
`V_i = 0` of an unblocked chain `b`. -/
theorem simplyBlockedHomologyCommutationMap_reverse_simplyBlockedHomologyCommutationMap
    (z : hG.simplyBlockedCycles R i) {b : GridChainMinus R n}
    (hb : simplyBlockedSpecialization R i b = G.simplyBlockedChainEquiv R i z) :
    (hG').simplyBlockedHomologyCommutationMap R C.reverse (σ i)
        (hG.simplyBlockedHomologyCommutationMap R C i
          (G.oneVariableSpecializationHomologyClass R i z)) =
      (G'').oneVariableSpecializationHomologyClass R (τ (σ i))
        ⟨((G'').simplyBlockedChainEquiv R (τ (σ i))).symm
          (simplyBlockedSpecialization R (τ (σ i)) b), by
          rw [mem_ker_simplyBlockedComplex_d_iff, LinearEquiv.apply_symm_apply,
            ← simplyBlockedSpecialization_unblockedDifferential,
            ColumnCommutationData.reverse_column, swapColumns_swapColumns, Equiv.swap_apply_self,
            simplyBlockedSpecialization_unblockedDifferential, hb]
          exact (G.mem_ker_simplyBlockedComplex_d_iff R i z).mp z.property⟩ := by
  rw [simplyBlockedHomologyCommutationMap_oneVariableSpecializationHomologyClass,
    simplyBlockedHomologyCommutationMap_oneVariableSpecializationHomologyClass,
    oneVariableSpecializationHomologyClass_eq_iff,
    mem_range_moduleCatToCycles_simplyBlockedComplex_iff, Submodule.coe_sub, map_sub,
    simplyBlockedChainEquiv_simplyBlockedCommutationCyclesMap,
    simplyBlockedChainEquiv_simplyBlockedCommutationCyclesMap, ← hb,
    simplyBlockedCommutationMap_simplyBlockedSpecialization,
    simplyBlockedCommutationMap_simplyBlockedSpecialization, LinearEquiv.apply_symm_apply]
  -- The doubly commuted diagram is `G`, and the twice transported blocked column is `i`.
  have hG'' : G'' = G := by rw [ColumnCommutationData.reverse_column, swapColumns_swapColumns]
  have hi : τ (σ i) = i := by rw [ColumnCommutationData.reverse_column, Equiv.swap_apply_self]
  rw [hG'', hi]
  exact G.simplyBlockedSpecialization_commutationMap_reverse_commutationMap_sub_mem_range R C i (by
    rw [simplyBlockedSpecialization_unblockedDifferential, hb]
    exact (G.mem_ker_simplyBlockedComplex_d_iff R i z).mp z.property)

end TauCeti.GridDiagram.IsKnot
