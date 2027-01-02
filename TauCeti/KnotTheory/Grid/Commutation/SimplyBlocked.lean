/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.KnotTheory.Grid.Commutation.InitialPentagon.Overlap.Residual.Assembly
public import TauCeti.KnotTheory.Grid.SimplyBlocked.Basic

/-!
# The simply blocked commutation chain map

A column commutation carries the `O`-marking in column `i` to column `σ i`, where `σ` is the
transposition of the commuted columns. Setting its variable to zero in the unblocked pentagon
map gives a semilinear map between the polynomial modules on the surviving columns. Both
terminal-side and initial-side pentagons contribute, and those covering the blocked marking
have zero weight. The specialization identity specifies this map on every chain, and the
unblocked chain-map identity descends through the surjective specialization.

The pentagon map of the reverse commutation carries multiples of `V_{σ i}` to multiples of `V_i`
(`TauCeti.GridDiagram.commutationMap_reverse_X_smul`), so it carries chains whose boundary vanishes
at `V_{σ i} = 0` to chains whose boundary vanishes at `V_i = 0`.

The construction applies to one-variable specializations of arbitrary grid diagrams. For a
knot grid, blocking one marking is the simply blocked theory `G-hat`; the induced map on `G-hat`
is bijective by the hexagon homotopy identities
(`TauCeti.GridDiagram.IsKnot.simplyBlockedHomologyCommutationMap_bijective`).

## References

Ozsváth--Stipsicz--Szabó, *Grid Homology for Knots and Links*, Sections 4.6 and 5.1;
Manolescu--Ozsváth--Szabó--Thurston, *On combinatorial link Floer homology*, Section 3.1
(arXiv:math/0610559). The map specializes the unblocked pentagon map in
`TauCeti.KnotTheory.Grid.Commutation.InitialPentagon.Basic`.
-/

public section

open MvPolynomial

namespace TauCeti.GridDiagram

variable {n : ℕ} (G : GridDiagram n) (R : Type*) [CommSemiring R]
  (C : ColumnCommutationData G) (i : Fin n)

local notation "σ" => Equiv.swap C.column (finRotate n C.column)
local notation "G'" => G.swapColumns C.column (finRotate n C.column)
local notation "S" => MvPolynomial {c : Fin n // c ≠ σ i} R

/-- The pentagon map after blocking the `O`-marking in column `i`. Its scalar homomorphism
renames the surviving variables by the column transposition. -/
noncomputable def simplyBlockedCommutationMap :
    GridChainHat R n i →ₛₗ[((simplyBlockedRenameEquiv R σ i).toRingEquiv :
      MvPolynomial {c : Fin n // c ≠ i} R →+* S)] GridChainHat R n (σ i) :=
  simplyBlockedMap R (σ i) i
    ((simplyBlockedRenameEquiv R σ i).toRingEquiv :
      MvPolynomial {c : Fin n // c ≠ i} R →+* S) (G.commutationMap R C)

/-- On a generator, the specialized map reads the pentagon coefficient with the transported
blocked variable set to zero. -/
theorem simplyBlockedCommutationMap_single_apply (x y : GridState n)
    (p : MvPolynomial {c : Fin n // c ≠ i} R) :
    G.simplyBlockedCommutationMap R C i (Finsupp.single x p) y =
      simplyBlockedRenameEquiv R σ i p *
        simplyBlockedRingHom R (σ i) (G.commutationPentagonCoefficient R C x y) := by
  simp only [simplyBlockedCommutationMap, simplyBlockedMap_single,
    smul_apply, smul_eq_mul, simplyBlockedSpecialization_apply,
    G.commutationMap_single_apply, RingHom.coe_coe, AlgEquiv.coe_toRingEquiv,
    simplyBlockedRingHom_apply]

/-- The matrix formula on an arbitrary simply blocked chain. -/
@[simp]
theorem simplyBlockedCommutationMap_apply_apply (c : GridChainHat R n i) (y : GridState n) :
    G.simplyBlockedCommutationMap R C i c y = c.sum fun x p =>
      simplyBlockedRenameEquiv R σ i p *
        simplyBlockedRingHom R (σ i) (G.commutationPentagonCoefficient R C x y) := by
  simpa only [simplyBlockedCommutationMap, RingHom.coe_coe, AlgEquiv.coe_toRingEquiv,
    G.commutationMap_single_apply] using
    simplyBlockedMap_apply_apply R (σ i) i
      ((simplyBlockedRenameEquiv R σ i).toRingEquiv :
        MvPolynomial {c : Fin n // c ≠ i} R →+* S) (G.commutationMap R C) c y

/-- Coefficient specialization intertwines the unblocked and simply blocked pentagon maps,
including when the blocked column is one of the commuted columns. -/
@[simp]
theorem simplyBlockedCommutationMap_simplyBlockedSpecialization (c : GridChainMinus R n) :
    G.simplyBlockedCommutationMap R C i (simplyBlockedSpecialization R i c) =
      simplyBlockedSpecialization R (σ i) (G.commutationMap R C c) := by
  apply simplyBlockedMap_simplyBlockedSpecialization
  intro p
  simpa only [RingHom.coe_coe, AlgEquiv.coe_toRingEquiv, renameEquiv_apply] using
    (simplyBlockedRingHom_rename R σ i p).symm

/-- The pentagon map of the reverse commutation carries multiples of `V_{σ i}` to multiples of
`V_i`. -/
theorem commutationMap_reverse_X_smul (Q : GridChainMinus R n) :
    (G').commutationMap R C.reverse ((MvPolynomial.X (σ i) : MvPolynomial (Fin n) R) • Q) =
      (MvPolynomial.X i : MvPolynomial (Fin n) R) • (G').commutationMap R C.reverse Q := by
  rw [LinearMap.map_smulₛₗ]
  simp

variable [CharP R 2]

/-- The simply blocked pentagon map intertwines the differentials. The blocked marking in the
target is the image of the chosen marking under the column transposition. -/
theorem simplyBlockedCommutationMap_simplyBlockedDifferential (c : GridChainHat R n i) :
    G.simplyBlockedCommutationMap R C i (G.simplyBlockedDifferential R i c) =
      (G.swapColumns C.column (finRotate n C.column)).simplyBlockedDifferential R (σ i)
        (G.simplyBlockedCommutationMap R C i c) := by
  apply map_simplyBlockedDifferential_of_simplyBlockedSpecialization
  · exact G.simplyBlockedCommutationMap_simplyBlockedSpecialization R C i
  · intro c
    exact LinearMap.congr_fun (G.commutationMap_comp_unblockedDifferential C R) c

/-- If the boundary of an unblocked chain `Y` of the commuted diagram vanishes at `V_{σ i} = 0`,
then the boundary of its image `Ψ Y` under the reverse pentagon map vanishes at `V_i = 0`. -/
theorem simplyBlockedSpecialization_unblockedDifferential_commutationMap_reverse_eq_zero
    {Y : GridChainMinus R n}
    (hY : simplyBlockedSpecialization R (σ i) ((G').unblockedDifferential R Y) = 0) :
    simplyBlockedSpecialization R i
      (G.unblockedDifferential R ((G').commutationMap R C.reverse Y)) = 0 := by
  obtain ⟨P, hP⟩ := (exact_X_smul_simplyBlockedSpecialization R (σ i) _).mp hY
  have hΨ := LinearMap.congr_fun (G.commutationMap_reverse_comp_unblockedDifferential R C) Y
  simp only [LinearMap.comp_apply] at hΨ
  rw [← hΨ, ← hP, commutationMap_reverse_X_smul]
  exact simplyBlockedSpecialization_X_smul R i _

end TauCeti.GridDiagram
