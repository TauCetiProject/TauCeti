/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Lattice.ValuationRing
import TauCeti.RingTheory.LocalRing.CovBy

/-!
# Counting a chain in a lattice interval

For a member `L` of a periodic lattice chain over a discrete valuation ring in positive
dimension, the count in `(𝔪 L, L]` equals the period (the number of homothety classes, see
`IsChain.ncard_inter_Ioc_maximalIdeal_smul`). The bounds on this count give the period bounds.

## Main results

* `IsChain.finite_and_ncard_inter_Ioc_maximalIdeal_smul_le_finrank`: for a full lattice `L` over a
  valuation ring, in a finite-dimensional vector space over the fraction field, the interval
  `(𝔪 L, L]` meets a chain of submodules in a finite set of size at most the dimension. The size
  is positive if the dimension is positive and the chain contains `L`.

## References

* F. Bruhat and J. Tits, *Schémas en groupes et immeubles des groupes classiques sur un corps
  local*, 1984, §1.9, p. 268.
* `Submodule.iccOrderIsoResidueSubmodule` and
  `Submodule.IsFullLattice.finrank_residueField_tensorProduct`
  give the subspace correspondence and dimension used here.
* OpenAI Codex (GPT-6.2 Sol) assisted with the formalization.
-/

public section

open IsLocalRing Module Submodule
open scoped TensorProduct

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- For a chain `C` of submodules and a full lattice `L` over a valuation ring in a
finite-dimensional vector space over its fraction field, the members strictly above
`maximalIdeal R • L` and contained in `L` form a finite set. Its cardinality is at most the
dimension, and is positive if the dimension is positive and `L` belongs to `C`. -/
theorem IsChain.finite_and_ncard_inter_Ioc_maximalIdeal_smul_le_finrank
    [IsDomain R] [ValuationRing R] (K : Type*) [Field K] [Algebra R K]
    [IsFractionRing R K] [Module K V] [IsScalarTower R K V]
    {C : Set (Submodule R V)} (hC : IsChain (· ≤ ·) C) (L : Submodule R V) [L.IsFullLattice K] :
    (C ∩ Set.Ioc (maximalIdeal R • L) L).Finite ∧
      (C ∩ Set.Ioc (maximalIdeal R • L) L).ncard ≤ finrank K V ∧
      (L ∈ C → 0 < finrank K V → 0 < (C ∩ Set.Ioc (maximalIdeal R • L) L).ncard) := by
  have := IsLattice.finite K L
  simpa only [IsFullLattice.finrank_residueField_tensorProduct K L] using
    hC.finite_and_ncard_inter_Ioc_maximalIdeal_smul_le_finrank_residueField L
