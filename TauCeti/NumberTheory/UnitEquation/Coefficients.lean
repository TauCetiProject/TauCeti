/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.UnitEquation.Nondegenerate
public import TauCeti.RingTheory.DedekindDomain.SInteger.Unit

import TauCeti.RingTheory.DedekindDomain.SInteger.Unit.FiniteSupport

/-!
# Absorbing coefficients in S-unit equations

For a fixed finite tuple of nonzero coefficients, one can enlarge the finite set of primes so
that the products of coefficients and unknowns are still S-units. This maps nondegenerate
solutions of a weighted equation to nondegenerate solutions of the equation with all coefficients
equal to one. Coordinatewise division by the coefficients recovers the original solution.

This reduction is used in the S-unit theorem of Bombieri–Gubler, *Heights in Diophantine
Geometry*, Theorem 7.4.2.
-/

public section

open IsDedekindDomain

namespace TauCeti

/-- One finite enlargement of `S` suffices to absorb the coefficients `a` into every
nondegenerate solution of the weighted S-unit equation. -/
theorem exists_finset_superset_mapsTo_mul_of_isNondegenerateSolution
    (R : Type*) {K ι : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
    [IsFractionRing R K] [Fintype ι] (S : Finset (HeightOneSpectrum R)) (a : ι → Kˣ) :
    ∃ T : Finset (HeightOneSpectrum R), S ⊆ T ∧
      Set.MapsTo (a * ·)
        {x : ι → Kˣ | (∀ i, x i ∈ (S : Set (HeightOneSpectrum R)).unit K) ∧
          IsNondegenerateSolution (fun i ↦ (a i : K)) (fun i ↦ (x i : K))}
        {y : ι → Kˣ | (∀ i, y i ∈ (T : Set (HeightOneSpectrum R)).unit K) ∧
          IsNondegenerateSolution 1 (fun i ↦ (y i : K))} := by
  classical
  have hfg : (Subgroup.closure (Set.range a)).FG :=
    (Subgroup.fg_iff _).mpr ⟨_, rfl, Set.finite_range a⟩
  obtain ⟨U, hU⟩ := hfg.exists_finset_le_unit R
  refine ⟨S ∪ U, Finset.subset_union_left, fun x hx ↦ ⟨fun i ↦ ?_, ?_⟩⟩
  · simp only [Pi.mul_apply]
    exact Subgroup.mul_mem _
      (Set.unit_mono K (Finset.coe_subset.mpr Finset.subset_union_right)
        (hU (Subgroup.subset_closure (Set.mem_range_self i))))
      (Set.unit_mono K (Finset.coe_subset.mpr Finset.subset_union_left) (hx.1 i))
  · simpa only [Pi.mul_def, Units.val_mul] using
      (isNondegenerateSolution_mul_iff (α := (1 : ι → K)) (c := fun i ↦ (a i : K))).mp
        (by simpa only [one_mul] using hx.2)

end TauCeti
