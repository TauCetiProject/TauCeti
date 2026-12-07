/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.ToLin
public import TauCeti.RingTheory.LocalRing.ResidueField.Pi

/-!
# The standard neighbouring lattice of a two-block parahoric

Let `R` be a commutative local ring with maximal ideal `𝔪`. The standard neighbour of type `r`
is the submodule of `R^k` whose first `r` coordinates lie in `𝔪`. It contains `𝔪 • R^k`, and,
when `π` generates `𝔪`, it is the column image of the diagonal matrix with `π` in the first `r`
diagonal entries and `1` elsewhere. Its translates under `GL_k(R)` are the edges leaving a
lattice in the minuscule Hecke correspondence.

## Main results

* `TauCeti.GeneralLinear.standardParahoricLattice`: the standard neighbour of type `r`.
* `TauCeti.GeneralLinear.maximalIdeal_smul_top_le_standardParahoricLattice`: it contains
  `𝔪 • R^k`.
* `TauCeti.GeneralLinear.range_diagonal_mulVecLin_eq_standardParahoricLattice`: it is the image
  of the minuscule diagonal matrix.

## Provenance

* The edge labels use the two-block convention of `New.ParahoricCosets` in
  `New/UpperBound/ElementaryDivisors/Edges.lean` of
  [lsernau/grh-lean](https://github.com/lsernau/grh-lean) at commit `72fead1` (Apache 2.0,
  Copyright 2026 Anthropic, PBC).
* sqrt-of-2, [Tau Ceti PR #51046](https://github.com/TauCetiProject/TauCeti/pull/51046):
  earlier formalization of the neighbouring lattices, whose approach is followed here.
-/

public section

open IsLocalRing Matrix
open scoped Pointwise

namespace TauCeti.GeneralLinear

variable {R : Type*} [CommRing R] [IsLocalRing R] {k r : ℕ}

/-- The residue subspace cut out by the vanishing of the first `r` coordinates. -/
private noncomputable def standardResidueSubspace (r : ℕ) :
    Submodule (ResidueField R) (Fin k → ResidueField R) :=
  Submodule.pi {i : Fin k | (i : ℕ) < r} fun _ ↦ ⊥

private theorem mem_standardResidueSubspace {v : Fin k → ResidueField R} :
    v ∈ standardResidueSubspace r ↔ ∀ i : Fin k, (i : ℕ) < r → v i = 0 := by
  simp [standardResidueSubspace]

variable (R k r) in
/-- The standard neighbour of type `r`: the vectors of `R^k` whose first `r` coordinates lie in
the maximal ideal. -/
noncomputable def standardParahoricLattice : Submodule R (Fin k → R) :=
  (standardResidueSubspace r).comap (residuePi R (Fin k))

/-- Membership in the standard neighbour tests only the coordinates below the block boundary. -/
@[simp]
theorem mem_standardParahoricLattice {v : Fin k → R} :
    v ∈ standardParahoricLattice R k r ↔ ∀ i : Fin k, (i : ℕ) < r → v i ∈ maximalIdeal R := by
  simp [standardParahoricLattice, mem_standardResidueSubspace, residue_eq_zero_iff]

/-- The standard neighbour contains `𝔪 • R^k`. -/
theorem maximalIdeal_smul_top_le_standardParahoricLattice :
    maximalIdeal R • (⊤ : Submodule R (Fin k → R)) ≤ standardParahoricLattice R k r := by
  rw [← ker_residuePi]
  exact Submodule.comap_mono bot_le

/-- When `π` generates the maximal ideal, the standard neighbour is the column image of the
diagonal matrix with `π` in the first `r` diagonal entries and `1` elsewhere. -/
theorem range_diagonal_mulVecLin_eq_standardParahoricLattice {π : R}
    (hπ : Ideal.span {π} = maximalIdeal R) :
    (diagonal fun i : Fin k ↦ if (i : ℕ) < r then π else 1).mulVecLin.range =
      standardParahoricLattice R k r := by
  refine Submodule.ext fun v ↦ ?_
  simp only [LinearMap.mem_range, mulVecLin_apply, mem_standardParahoricLattice, ← hπ,
    Ideal.mem_span_singleton]
  constructor
  · rintro ⟨x, rfl⟩ i hi
    exact ⟨x i, by simp only [mulVec_diagonal, ite_eq_left hi]⟩
  · intro hv
    have H (i : Fin k) : ∃ t : R, (if (i : ℕ) < r then π else 1) * t = v i := by
      by_cases hi : (i : ℕ) < r
      · obtain ⟨t, ht⟩ := hv i hi
        exact ⟨t, by simpa [hi] using ht.symm⟩
      · exact ⟨v i, by simp [hi]⟩
    choose x hx using H
    exact ⟨x, funext fun i ↦ (mulVec_diagonal _ _ i).trans (hx i)⟩

end TauCeti.GeneralLinear
