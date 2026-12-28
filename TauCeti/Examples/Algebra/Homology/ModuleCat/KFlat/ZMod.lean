/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ModuleCat.KFlat.Basic
public import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Flat.TorsionFree

/-!
# A nonzero finite cyclic group in a single degree is not K-flat over the integers

The cone criterion in `CochainComplex.isKFlat_single_iff_flat` detects the obstruction:
multiplication by `n` is injective on the integers but kills the unit of `ZMod n`.
-/

public section

open HomologicalComplex

namespace CochainComplex

/-- For every `n > 1`, the module `ℤ/n` in any single degree `i` is not K-flat over `ℤ`. -/
theorem not_isKFlat_single_zmod {n : ℕ} (hn : 1 < n) (i : ℤ) :
    ¬ IsKFlat ((single (ModuleCat ℤ) (.up ℤ) i).obj (ModuleCat.of ℤ (ZMod n))) := by
  rw [isKFlat_single_iff_flat]
  intro h
  have : Module.Flat ℤ (ZMod n) := h
  have : Fact (1 < n) := ⟨hn⟩
  have hn' : (n : ℤ) ≠ 0 := by positivity
  have hinj := Module.Flat.isSMulRegular_of_nonZeroDivisors (M := ZMod n)
    (mem_nonZeroDivisors_of_ne_zero hn')
  apply one_ne_zero (α := ZMod n)
  apply hinj
  simp [zsmul_eq_mul]

end CochainComplex
