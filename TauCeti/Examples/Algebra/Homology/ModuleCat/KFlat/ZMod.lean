/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ModuleCat.KFlat.Basic
public import Mathlib.Data.ZMod.Basic
import TauCeti.RingTheory.Flat.NonZeroDivisors

/-!
# A nonzero finite cyclic group in a single degree is not K-flat over the integers

By `ModuleCat.isKFlat_single_iff_flat`, a module in a single degree is K-flat exactly when
it is flat. For `n > 1`, the module `ZMod n` is not flat over `ℤ` because multiplication
by `n` is injective on `ℤ` but kills the unit of `ZMod n`.
-/

public section

open HomologicalComplex

namespace TauCeti.Examples

/-- For every `n > 1`, the module `ℤ/n` in any single degree `i` is not K-flat over `ℤ`. -/
theorem not_isKFlat_single_zmod {n : ℕ} (hn : 1 < n) (i : ℤ) :
    ¬ CochainComplex.IsKFlat ((single (ModuleCat ℤ) (.up ℤ) i).obj (ModuleCat.of ℤ (ZMod n))) := by
  rw [ModuleCat.isKFlat_single_iff_flat]
  exact TauCeti.not_flat_int_zmod hn

end TauCeti.Examples
