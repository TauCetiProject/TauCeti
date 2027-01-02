/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Covolume
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.ArithmeticLattice.Witness
import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Connected
import Mathlib.Topology.Baire.LocallyCompactRegular

/-!
# Arithmetic lattices in `PU(1, q)`

A lattice `Γ` in `G = PU(1, q)` is arithmetic when there are a connected semisimple group `𝐇` over
`ℚ`, a faithful representation `𝐇 ⊆ GL_N`, and a continuous surjective homomorphism
`p : 𝐇(ℝ)⁰ → G` with compact kernel, such that `p(𝐇(ℤ) ∩ 𝐇(ℝ)⁰)` is commensurable with `Γ`
(`Subgroup.HasArithmeticWitness`, in the form for connected groups of
`Subgroup.hasArithmeticWitness_iff_exists_surjective`). This agrees with
`Subgroup.IsArithmeticLattice`, by
`Subgroup.isArithmeticLattice_iff_isLattice_and_hasArithmeticWitness`.

A subgroup with such a witness is discrete, so it is an arithmetic lattice exactly when the quotient
of the ball by it has finite volume. This file states that criterion. Classically the volume is
always finite, by the theorem of Borel and Harish-Chandra, which is not used here.

The invariance of arithmeticity under commensurability, passage to a subgroup of finite index and
conjugation in `G` holds in general: see `Subgroup.Commensurable.isArithmeticLattice_iff`,
`Subgroup.IsArithmeticLattice.of_le` and `Subgroup.IsArithmeticLattice.map_conj`.

## Main results

All declarations are in the namespace `TauCeti.Matrix.ProjectiveIndefiniteUnitaryGroup`.

* `isArithmeticLattice_iff_hasArithmeticWitness_and_covolume_ball_lt_top`: a subgroup is an
  arithmetic lattice exactly when it has an arithmetic witness and finite covolume on the ball.
* `isArithmeticLattice_iff_ballVolume_lt_top`: the criterion by the volume of a fundamental domain.

## References

* G. Baldi and E. Ullmo, *Special subvarieties of non-arithmetic ball quotients and Hodge theory*,
  Ann. of Math. 197 (2023).
* D. Witte Morris, *Introduction to Arithmetic Groups*, Deductive Press, 2015, Definition 5.1.19.
-/

public section

open MeasureTheory Metric
open scoped ENNReal

namespace TauCeti.Matrix.ProjectiveIndefiniteUnitaryGroup

variable {q : Type*} [Fintype q] [DecidableEq q]
  [MeasurableSpace (ProjectiveIndefiniteUnitaryGroup (Fin 1) q ℂ)]
  [BorelSpace (ProjectiveIndefiniteUnitaryGroup (Fin 1) q ℂ)]
  {Γ : Subgroup (ProjectiveIndefiniteUnitaryGroup (Fin 1) q ℂ)}
  {μ : Measure (ProjectiveIndefiniteUnitaryGroup (Fin 1) q ℂ)} [μ.IsHaarMeasure]

/-- **Arithmetic lattices in `PU(1, q)` and the volume of the quotient of the ball**: a subgroup of
`PU(1, q)` is an arithmetic lattice exactly when it has an arithmetic witness and its covolume on
the ball is finite. -/
theorem isArithmeticLattice_iff_hasArithmeticWitness_and_covolume_ball_lt_top :
    Γ.IsArithmeticLattice μ ↔ Γ.HasArithmeticWitness ∧
      covolume Γ (ball (0 : EuclideanSpace ℂ q) 1) (ballVolume q) < ∞ := by
  rw [Subgroup.isArithmeticLattice_iff_isLattice_and_hasArithmeticWitness,
    isLattice_iff_discreteTopology_and_covolume_ball_lt_top]
  exact ⟨fun h ↦ ⟨h.2, h.1.2⟩, fun h ↦ ⟨⟨h.1.discreteTopology, h.2⟩, h.1⟩⟩

/-- **The criterion by fundamental domains in the ball**: a subgroup of `PU(1, q)` with an
arithmetic witness is an arithmetic lattice exactly when a given fundamental domain in the ball has
finite volume. -/
theorem isArithmeticLattice_iff_ballVolume_lt_top (hΓ : Γ.HasArithmeticWitness)
    {F : Set (ball (0 : EuclideanSpace ℂ q) 1)} (hF : IsFundamentalDomain Γ F (ballVolume q)) :
    Γ.IsArithmeticLattice μ ↔ ballVolume q F < ∞ := by
  have := hΓ.discreteTopology
  rw [Subgroup.isArithmeticLattice_iff_isLattice_and_hasArithmeticWitness, and_iff_left hΓ,
    isLattice_iff_ballVolume_lt_top hF]

end TauCeti.Matrix.ProjectiveIndefiniteUnitaryGroup
