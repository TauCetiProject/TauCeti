/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Instances.ZMod
public import TauCeti.RepresentationTheory.Homological.ContCohomology.CyclicallyTrivial

import Mathlib.Topology.Algebra.Constructions

/-!
# A nonzero cyclically trivial class

The unit group `(ℤ/8)ˣ` acts on `ℤ/8` by multiplication. The cocycle with value `4` at the units
`5` and `7` and value `0` at `1` and `3` satisfies `b σ ∈ (σ - 1) (ℤ/8)` for every `σ`, but it is
not a coboundary. So `TauCeti.ContCohomology.H1Cyc` is not always zero: here the group is not
cyclic.
-/

public section

namespace TauCeti.ContCohomology.CyclicallyTrivialChecks

private def cocycle (u : (ZMod 8)ˣ) : ZMod 8 :=
  if (u : ZMod 8) = 5 ∨ (u : ZMod 8) = 7 then 4 else 0

/-- `H¹_cyc((ℤ/8)ˣ, ℤ/8)` is not zero. -/
theorem H1Cyc_units_zmod_eight_ne_bot : H1Cyc (ZMod 8)ˣ (ZMod 8) ≠ ⊥ := by
  have hcocycle : ∀ g h : (ZMod 8)ˣ, cocycle (g * h) = g • cocycle h + cocycle g := by decide
  let b : Z1 (ZMod 8)ˣ (ZMod 8) :=
    ⟨cocycle, mem_Z1_iff.mpr ⟨continuous_of_discreteTopology, hcocycle⟩⟩
  have hlocal : ∀ σ : (ZMod 8)ˣ, ∃ m : ZMod 8, σ • m - m = cocycle σ := by decide
  have hglobal : ¬ ∃ m : ZMod 8, ∀ σ : (ZMod 8)ˣ, σ • m - m = cocycle σ := by decide
  intro hbot
  have hmem : (b : H1 (ZMod 8)ˣ (ZMod 8)) ∈ H1Cyc (ZMod 8)ˣ (ZMod 8) :=
    (H1pi_mem_H1Cyc_iff b).2 hlocal
  rw [hbot, AddSubgroup.mem_bot, H1pi_eq_zero_iff, mem_B1_iff] at hmem
  exact hglobal hmem

end TauCeti.ContCohomology.CyclicallyTrivialChecks
