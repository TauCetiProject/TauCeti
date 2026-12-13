/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DedekindDomain.SInteger
public import TauCeti.NumberTheory.UnitEquation.Nondegenerate

import TauCeti.RingTheory.DedekindDomain.SInteger.Unit.FiniteSupport

/-!
# Absorbing coefficients in S-unit equations

For a fixed finite tuple of nonzero coefficients, one can enlarge the finite set of primes so
that the coefficients are units outside the enlarged set. Multiplying by the coefficients maps
nondegenerate solutions of a weighted equation to nondegenerate solutions of the equation with all
coefficients equal to one over the enlarged set. Coordinatewise division by the coefficients
recovers the original solution.

This reduction is used in the S-unit theorem of Bombieri–Gubler, *Heights in Diophantine
Geometry*, Theorem 7.4.2.
-/

public section

open IsDedekindDomain

namespace TauCeti

/-- In one finite enlargement `T` of `S`, every coefficient `a i` is a `T`-unit, and
coordinatewise multiplication by `a` sends every nondegenerate weighted `S`-unit solution
to a nondegenerate `T`-unit solution with all coefficients equal to one. -/
theorem exists_finset_superset_mapsTo_mul_of_isNondegenerateSolution
    (R : Type*) {K ι : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
    [IsFractionRing R K] [Fintype ι] (S : Finset (HeightOneSpectrum R)) (a : ι → Kˣ) :
    ∃ T : Finset (HeightOneSpectrum R), S ⊆ T ∧
      (∀ i, a i ∈ (T : Set (HeightOneSpectrum R)).unit K) ∧
      Set.MapsTo (a * ·)
        {x : ι → Kˣ | (∀ i, x i ∈ (S : Set (HeightOneSpectrum R)).unit K) ∧
          IsNondegenerateSolution (fun i ↦ (a i : K)) (fun i ↦ (x i : K))}
        {y : ι → Kˣ | (∀ i, y i ∈ (T : Set (HeightOneSpectrum R)).unit K) ∧
          IsNondegenerateSolution 1 (fun i ↦ (y i : K))} := by
  classical
  obtain ⟨U, hU⟩ := Subgroup.FG.exists_finset_le_pi_unit R
    (inferInstance : (Subgroup.zpowers a).FG)
  let T := S ∪ U
  have hST : S ⊆ T := Finset.subset_union_left
  have ha (i : ι) : a i ∈ (T : Set (HeightOneSpectrum R)).unit K :=
    Set.unit_mono K (Finset.coe_subset.mpr Finset.subset_union_right)
      ((Subgroup.mem_pi _).mp (hU (Subgroup.mem_zpowers a)) i (Set.mem_univ i))
  have hST' : Subgroup.pi Set.univ (fun _ : ι ↦ (S : Set (HeightOneSpectrum R)).unit K) ≤
      Subgroup.pi Set.univ (fun _ : ι ↦ (T : Set (HeightOneSpectrum R)).unit K) :=
    fun _ hx ↦ (Subgroup.mem_pi _).mpr fun i hi ↦
      Set.unit_mono K (Finset.coe_subset.mpr hST) ((Subgroup.mem_pi _).mp hx i hi)
  refine ⟨T, hST, ha, ?_⟩
  simpa only [Subgroup.mem_pi, Set.mem_univ, true_implies] using
    mapsTo_mul_of_isNondegenerateSolution hST' ((Subgroup.mem_pi _).mpr fun i _ ↦ ha i)

end TauCeti
