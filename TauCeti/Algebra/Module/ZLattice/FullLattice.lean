/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Lattice.Full
public import Mathlib.Algebra.Module.ZLattice.Basic
import TauCeti.Algebra.Module.ZLattice.Basic

/-!
# Discrete full lattices are full lattices in the algebraic sense

Mathlib has two notions of a full `ℤ`-lattice `L` in a vector space over a normed field `K`.
`IsZLattice K L`, for a discrete `L`, says that `L` spans the space. `Submodule.IsFullLattice K L`
replaces discreteness by an algebraic condition: `L` is finitely generated, and its `ℤ`-linearly
independent subsets are `K`-linearly independent.

If `K` is a linearly ordered field with a floor function, such as `ℝ`, and the space is
finite-dimensional and proper, then the first notion implies the second, so results about either
notion apply to a discrete full lattice. This fails for `K = ℂ`: the Gaussian integers are discrete
and span `ℂ`, but `1` and `i` are `ℤ`-linearly independent and not `ℂ`-linearly independent.

## Main statement

* `IsZLattice.isFullLattice`: a discrete full lattice satisfies `Submodule.IsFullLattice`.
-/

public section

variable (K : Type*) [NormedField K] [LinearOrder K] [IsStrictOrderedRing K] [HasSolidNorm K]
  [FloorRing K] {E : Type*} [NormedAddCommGroup E] [NormedSpace K E] [FiniteDimensional K E]
  [ProperSpace E]

/-- A discrete subgroup that spans the ambient space over `K` is a full lattice in the algebraic
sense: it is finitely generated, and its `ℤ`-linearly independent subsets are `K`-linearly
independent. -/
theorem IsZLattice.isFullLattice (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice K L] :
    L.IsFullLattice K := by
  obtain ⟨ι, _, _, b, rfl⟩ := ZLattice.exists_basis_span_eq K L
  infer_instance
