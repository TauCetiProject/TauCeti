/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ZLattice.Basic
public import TauCeti.NumberTheory.NumberField.Units.Log.Hyperplane

/-!
# Logarithmic lattices of subgroups of units

Let `K` be a number field with `r₁` real and `r₂` complex places. The weighted logarithms
`(mult w · log w(u))_w` of the units `u` of `𝓞 K` lie in the hyperplane of vectors on the infinite
places with coordinate sum zero, and by Dirichlet's unit theorem they form a full lattice there
(`TauCeti.fullUnitLattice`). The logarithmic image `Γ.unitLogLattice` of a finite-index subgroup
`Γ ≤ (𝓞 K)ˣ` is again a full lattice in the sum-zero hyperplane, of rank
`r₁ + r₂ − 1 = NumberField.Units.rank K`:
a positive power of every unit lies in `Γ`, so the logarithms of `Γ` span the same real subspace
as those of all units.

Finite-index subgroups of this kind are the congruence units and, more generally, the units of
`𝓞 K` lying in an open subgroup of the finite ideles, together with their totally positive
subgroups. The logarithms of the totally positive units at the level give the lattice used to
form the connected archimedean quotient for `GL₁`.

## Main results

* `Subgroup.isFiniteRelIndex_unitLogLattice`: logarithmic images preserve finite relative index.
* `Subgroup.isZLattice_unitLogLattice`: for a subgroup of finite index it is a full lattice.
* `Subgroup.finrank_unitLogLattice`: its rank is then `NumberField.Units.rank K`.

## References

* F. Calegari and D. Geraghty, *Modularity lifting beyond the Taylor–Wiles method*, Invent.
  Math. 211 (2018), §8.2.
-/

public noncomputable section

open Module NumberField TauCeti
open scoped NumberField

namespace Subgroup

variable {K : Type*} [Field K] [NumberField K]

/-- If `Γ` has finite relative index in `Δ`, their logarithmic lattices also have finite
relative index. -/
theorem isFiniteRelIndex_unitLogLattice (Γ Δ : Subgroup (𝓞 K)ˣ) (h : Γ.IsFiniteRelIndex Δ) :
    Γ.unitLogLattice.toAddSubgroup.IsFiniteRelIndex Δ.unitLogLattice.toAddSubgroup := by
  have hAdd : Γ.toAddSubgroup.IsFiniteRelIndex Δ.toAddSubgroup := by
    simpa only [AddSubgroup.isFiniteRelIndex_iff_relIndex_ne_zero, relIndex_toAddSubgroup]
      using h.relIndex_ne_zero
  simpa only [toAddSubgroup_unitLogLattice] using hAdd.map (unitLogEmbedding K)

/-- **A subgroup of finite index in the units has a full logarithmic lattice.** For a subgroup
`Γ ≤ (𝓞 K)ˣ` of finite index, the weighted logarithms of the units of `Γ` form a full lattice in
the hyperplane of vectors on the infinite places with coordinate sum zero. -/
instance isZLattice_unitLogLattice (Γ : Subgroup (𝓞 K)ˣ) [Γ.FiniteIndex] :
    IsZLattice ℝ Γ.unitLogLattice := by
  apply IsZLattice.of_relIndex_ne_zero (L₂ := fullUnitLattice K)
  rw [← unitLogLattice_top K]
  have h := Γ.isFiniteRelIndex_unitLogLattice ⊤ (isFiniteRelIndex_top_iff.mpr inferInstance)
  exact h.relIndex_ne_zero

/-- **The logarithmic lattice of a subgroup of finite index has rank `r₁ + r₂ − 1`**, the
dimension of the sum-zero hyperplane on the infinite places. -/
theorem finrank_unitLogLattice (Γ : Subgroup (𝓞 K)ˣ) [Γ.FiniteIndex] :
    finrank ℤ Γ.unitLogLattice = Units.rank K := by
  rw [ZLattice.rank ℝ, (unitLogCoordinates K).finrank_eq, NumberField.Units.finrank_eq_rank]

end Subgroup
