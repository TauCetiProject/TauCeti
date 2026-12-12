/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.ThetaSeries.SlashSpan
public import TauCeti.NumberTheory.ModularForms.ThetaSeries.Cusp
public import Mathlib.NumberTheory.ModularForms.BoundedAtCusp

/-!
# Boundedness of lattice theta series at rational cusps

For an even full lattice of rank `2k`, every coset theta series with offset in the dual lattice
is bounded at every rational cusp in weight `k`. This supplies the cusp-growth condition for
bundling these functions as modular forms, independently of their congruence transformation laws.

The modular group preserves the span of the coset theta series in weight `k`. Each constituent
is bounded at infinity by `ZLattice.isBoundedAtImInfty_thetaCoset`, so the entire span consists
of functions bounded at infinity.

## Main statements

* `ZLattice.IsEven.isBoundedAtImInfty_thetaCoset_slash`: every integral modular-group slash of
  a dual-coset theta series is bounded at infinity.
* `ZLattice.IsEven.isBoundedAt_thetaCoset`: boundedness at every cusp of `SL(2, ℤ)`.
* `ZLattice.IsEven.isBoundedAt_thetaSeries`: the lattice's own theta series has the same property.

## References

* W. Ebeling, *Lattices and Codes*, 3rd ed., Chapter 2.
-/

public section

open Module UpperHalfPlane
open scoped ModularForm UpperHalfPlane MatrixGroups

namespace ZLattice.IsEven

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {L : Submodule ℤ E} [DiscreteTopology L] [IsZLattice ℝ L]
  {k : ℕ}

/-- Every weight-`k` slash of a dual-coset theta series by an integral modular-group matrix
is bounded at infinity, for an even full lattice of rank `2k`. -/
theorem isBoundedAtImInfty_thetaCoset_slash (hL : IsEven L)
    (hk : finrank ℝ E = 2 * k) {γ : E} (hγ : γ ∈ dual L) (A : SL(2, ℤ)) :
    IsBoundedAtImInfty (thetaCoset L γ ∣[(k : ℤ)] A) := by
  have hspan : Submodule.span ℂ (Set.range (thetaCosetClass L)) ≤
      Filter.boundedFilterSubmodule ℂ atImInfty := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨δ, rfl⟩
    induction δ using Submodule.Quotient.induction_on with
    | H x =>
      rw [thetaCosetClass_mk]
      exact isBoundedAtImInfty_thetaCoset L (x : E)
  apply hspan
  rw [← thetaCosetClass_mk L ⟨γ, hγ⟩]
  exact hL.thetaCosetClass_slash_mem_span hk _ A

/-- Every integral modular-group slash of the theta series of an even full lattice of rank
`2k` is bounded at infinity in weight `k`. -/
theorem isBoundedAtImInfty_thetaSeries_slash (hL : IsEven L)
    (hk : finrank ℝ E = 2 * k) (A : SL(2, ℤ)) :
    IsBoundedAtImInfty (thetaSeries L ∣[(k : ℤ)] A) := by
  simpa using hL.isBoundedAtImInfty_thetaCoset_slash hk (zero_mem (dual L)) A

/-- The theta series of a coset with offset in the dual of an even full lattice of rank `2k`
is bounded at every rational cusp in weight `k`. -/
theorem isBoundedAt_thetaCoset (hL : IsEven L) (hk : finrank ℝ E = 2 * k)
    {γ : E} (hγ : γ ∈ dual L) {c : OnePoint ℝ} (hc : IsCusp c 𝒮ℒ) :
    c.IsBoundedAt (thetaCoset L γ) k := by
  apply (OnePoint.isBoundedAt_iff_forall_SL2Z hc).mpr
  intro A _
  exact hL.isBoundedAtImInfty_thetaCoset_slash hk hγ A

/-- The theta series of an even full lattice of rank `2k` is bounded at every rational cusp
in weight `k`. -/
theorem isBoundedAt_thetaSeries (hL : IsEven L) (hk : finrank ℝ E = 2 * k)
    {c : OnePoint ℝ} (hc : IsCusp c 𝒮ℒ) : c.IsBoundedAt (thetaSeries L) k := by
  simpa using hL.isBoundedAt_thetaCoset hk (zero_mem (dual L)) hc

end ZLattice.IsEven
