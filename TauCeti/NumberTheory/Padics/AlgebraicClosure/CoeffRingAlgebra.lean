/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.AlgebraicClosure.CoeffRing
public import TauCeti.NumberTheory.Padics.AlgebraicClosure.ResidueField
import TauCeti.Topology.Algebra.Valued.Integer

/-!
# Coefficient rings as rings of scalars for the residue field of `PadicAlgCl p`

The valuation ring `𝒪[PadicAlgCl p]` is an algebra over every coefficient ring `O : CoeffRing p`,
through the local homomorphism `TauCeti.PadicAlgCl.CoeffRing.toInteger`. Hence its residue field
`κ = 𝓀[PadicAlgCl p]` is an algebra over `O` and over the finite residue field of `O`, and the
`O`-module `κ` is topological for the discrete topology on `κ`. These instances let the
extension of scalars of representations be applied to `O → κ`.

## Main results

* `TauCeti.PadicAlgCl.CoeffRing.instAlgebraInteger`: `𝒪[PadicAlgCl p]` is an `O`-algebra.
* `TauCeti.PadicAlgCl.CoeffRing.instIsLocalHomAlgebraMapInteger`: its structure map is local.
* `TauCeti.PadicAlgCl.CoeffRing.continuous_algebraMap_residueField`: the reduction `O → κ` is
  continuous for the discrete topology on `κ`.
-/

public section

open IsLocalRing Valued

namespace TauCeti.PadicAlgCl.CoeffRing

variable {p : ℕ} [Fact p.Prime] (O : CoeffRing p)

/-- The valuation ring `𝒪[PadicAlgCl p]` is an algebra over each coefficient ring, by
inclusion. -/
noncomputable instance instAlgebraInteger : Algebra O.val 𝒪[PadicAlgCl p] :=
  O.toInteger.toAlgebra

/-- The structure map of the `O`-algebra `𝒪[PadicAlgCl p]` is the inclusion `O.toInteger`. -/
theorem algebraMap_integer_eq : algebraMap O.val 𝒪[PadicAlgCl p] = O.toInteger :=
  RingHom.algebraMap_toAlgebra _

/-- `O ⊆ 𝒪[PadicAlgCl p] ⊆ PadicAlgCl p` is a tower of algebras. -/
instance instIsScalarTowerInteger : IsScalarTower O.val 𝒪[PadicAlgCl p] (PadicAlgCl p) :=
  .of_algebraMap_eq fun x ↦ by
    rw [algebraMap_integer_eq]
    -- Both structure maps to `PadicAlgCl p` are the subtype coercions.
    exact (coe_toInteger x).symm

/-- The inclusion of a coefficient ring in `𝒪[PadicAlgCl p]` is a local homomorphism: in both
rings the units are the elements of norm `1`. -/
instance instIsLocalHomAlgebraMapInteger : IsLocalHom (algebraMap O.val 𝒪[PadicAlgCl p]) where
  map_nonunit x hx := by
    rw [algebraMap_integer_eq] at hx
    exact isUnit_iff_dvd_one.2 (toInteger_dvd_iff.1 (by simpa using hx.dvd))

/-- The reduction of `x : O` in the residue field of `PadicAlgCl p` is the residue of `x`. -/
theorem algebraMap_residueField_apply (x : O.val) :
    algebraMap O.val 𝓀[PadicAlgCl p] x = residue 𝒪[PadicAlgCl p] (O.toInteger x) := by
  rw [IsScalarTower.algebraMap_apply O.val 𝒪[PadicAlgCl p] 𝓀[PadicAlgCl p],
    algebraMap_integer_eq, ResidueField.algebraMap_eq]

/-- The inclusion of a coefficient ring in `PadicAlgCl p` is continuous. -/
theorem continuous_algebraMap : Continuous (algebraMap O.val (PadicAlgCl p)) :=
  continuous_subtypeVal

variable [TopologicalSpace 𝓀[PadicAlgCl p]] [DiscreteTopology 𝓀[PadicAlgCl p]]

/-- The reduction map from a coefficient ring to the residue field of `PadicAlgCl p`, with the
discrete topology, is continuous: its kernel is the open unit ball. -/
theorem continuous_algebraMap_residueField :
    Continuous (algebraMap O.val 𝓀[PadicAlgCl p]) := by
  refine continuous_of_continuousAt_zero (algebraMap O.val 𝓀[PadicAlgCl p]) ?_
  rw [ContinuousAt, map_zero, nhds_discrete 𝓀[PadicAlgCl p], Filter.tendsto_pure]
  have h : ∀ᶠ x : O.val in nhds 0, ‖(x : PadicAlgCl p)‖ < 1 :=
    (continuous_subtypeVal.norm).continuousAt.eventually_lt_const (by simp)
  filter_upwards [h] with x hx
  rw [algebraMap_residueField_apply, Valued.integer.residue_eq_zero_iff_norm_lt_one]
  rwa [coe_toInteger]

/-- The residue field of `PadicAlgCl p`, with the discrete topology, is a topological module over
each coefficient ring. -/
instance instContinuousSMulResidueField : ContinuousSMul O.val 𝓀[PadicAlgCl p] :=
  continuousSMul_of_algebraMap _ _ (continuous_algebraMap_residueField O)

end TauCeti.PadicAlgCl.CoeffRing
