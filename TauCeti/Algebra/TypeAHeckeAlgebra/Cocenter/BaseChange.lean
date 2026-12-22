/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TypeAHeckeAlgebra.BaseChange
public import TauCeti.Algebra.TypeAHeckeAlgebra.Cocenter.Basic

/-!
# Coefficient change of the cycle-block elements

The cycle words `ζₘ` and the elements `ζ_μ` of the partitions `μ` of `n`, which span the cocenter
of the type-A Hecke algebra on `n` strands, are defined over every commutative ring and at every
unit parameter `q`. This file records that they are preserved by the coefficient-change maps
`Hₙ(q) → Hₙ(q')`. Consequently the value on `ζ_μ` of a character that is compatible with coefficient
change can be computed over the universal ring `ℤ[u, u⁻¹]`.

## Main results

* `TauCeti.InfiniteTypeAHeckeAlgebra.map_cycleWord`,
  `TauCeti.InfiniteTypeAHeckeAlgebra.map_cycleBlockWord`,
  `TauCeti.InfiniteTypeAHeckeAlgebra.map_cycleBlock`: coefficient change preserves the cycle words,
  the cycle-block words and the elements `ζ_μ` of the infinite algebra.
* `TauCeti.TypeAHeckeAlgebra.map_stageEquiv_symm_cycleBlock`: coefficient change preserves the
  element `ζ_μ` of the Hecke algebra on `n` strands.
-/

public section

namespace TauCeti

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] {q : Rˣ} {q' : Sˣ}

namespace InfiniteTypeAHeckeAlgebra

/-- Coefficient change preserves the descending products `T (n - 1) * ⋯ * T m`. -/
@[simp]
theorem map_cosetRep (h : algebraMap R S q = q') (n m : ℕ) :
    map h (cosetRep q n m) = cosetRep q' n m := by
  rcases le_or_gt n m with hnm | hmn
  · simp [cosetRep_of_le hnm]
  induction n, hmn using Nat.le_induction with
  | base => simp [cosetRep_succ le_rfl]
  | succ n hmn ih => rw [cosetRep_succ (by omega), cosetRep_succ (by omega), map_mul, map_T, ih]

/-- Coefficient change preserves the cycle words `ζₘ`. -/
@[simp]
theorem map_cycleWord (h : algebraMap R S q = q') (m : ℕ) :
    map h (cycleWord q m) = cycleWord q' m := by
  rw [cycleWord_def, cycleWord_def, map_smul, map_cosetRep, ← h, ← map_pow, algebraMap_smul]

/-- Coefficient change preserves the cycle-block words. -/
@[simp]
theorem map_cycleBlockWord (h : algebraMap R S q = q') (l : List ℕ) :
    map h (cycleBlockWord q l) = cycleBlockWord q' l := by
  induction l with
  | nil => simp
  | cons m l ih => simp [cycleBlockWord_cons, ih]

/-- Coefficient change preserves the element `ζ_μ` of a partition `μ`. -/
@[simp]
theorem map_cycleBlock (h : algebraMap R S q = q') {n : ℕ} (μ : n.Partition) :
    map h (cycleBlock q μ) = cycleBlock q' μ := by
  rw [cycleBlock_def, cycleBlock_def, map_cycleBlockWord]

end InfiniteTypeAHeckeAlgebra

namespace TypeAHeckeAlgebra

open InfiniteTypeAHeckeAlgebra (cycleBlock cycleBlock_mem_stage)

/-- Coefficient change preserves the element `ζ_μ` of a partition `μ` of `n`, viewed in the Hecke
algebra on `n` strands. -/
@[simp]
theorem map_stageEquiv_symm_cycleBlock (h : algebraMap R S q = q') {n : ℕ} (μ : n.Partition) :
    map n h ((stageEquiv R q n).symm ⟨cycleBlock q μ, cycleBlock_mem_stage μ⟩) =
      (stageEquiv S q' n).symm ⟨cycleBlock q' μ, cycleBlock_mem_stage μ⟩ :=
  toInfinite_injective S q' n (by simp)

end TypeAHeckeAlgebra

end TauCeti
