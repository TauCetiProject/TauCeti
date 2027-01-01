/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Normalizer

/-!
# The centralizer of a Lie subalgebra

The centralizer of a Lie subalgebra `H` of a Lie algebra `L` consists of the elements of `L` that
commute with every element of `H`. It is a Lie subalgebra of `L`, contained in the normalizer of
`H`, and its underlying submodule is the space of invariants of `H` in `L`. Its extension of scalars is
studied in `TauCeti.Algebra.Lie.BaseChange.Centralizer`.

For an ideal of `L` the centralizer is again an ideal, namely the kernel of the action of `L` on it
(`LieIdeal.mem_module_ker_iff`).

## Main definitions

* `LieSubalgebra.centralizer`: the centralizer of a Lie subalgebra, as a Lie subalgebra.

## Main results

* `LieSubalgebra.mem_centralizer_iff`: membership in the centralizer.
* `LieSubalgebra.le_centralizer_comm`: `H` centralizes `H'` exactly when `H'` centralizes `H`.
* `LieSubalgebra.centralizer_antitone`, `LieSubalgebra.centralizer_le_normalizer`: the centralizer
  reverses inclusions, and it is contained in the normalizer.
-/

public section

namespace LieSubalgebra

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- The centralizer of a Lie subalgebra `H` of `L`, as a Lie subalgebra of `L`: the elements that
commute with every element of `H`. -/
def centralizer (H : LieSubalgebra R L) : LieSubalgebra R L where
  __ := (LieModule.maxTrivSubmodule R H L).toSubmodule
  lie_mem' {a b} ha hb y := by rw [leibniz_lie, ha y, hb y, zero_lie, lie_zero, add_zero]

/-- The underlying submodule of the centralizer of `H` is the space of invariants of `H` in `L`. -/
theorem toSubmodule_centralizer (H : LieSubalgebra R L) :
    H.centralizer.toSubmodule = (LieModule.maxTrivSubmodule R H L).toSubmodule :=
  (rfl)

@[simp]
theorem mem_centralizer_iff {H : LieSubalgebra R L} {x : L} :
    x ∈ H.centralizer ↔ ∀ y ∈ H, ⁅y, x⁆ = 0 := by
  simp only [← mem_toSubmodule, toSubmodule_centralizer, LieSubmodule.mem_toSubmodule,
    LieModule.mem_maxTrivSubmodule, Subtype.forall, coe_bracket_of_module]

/-- Two Lie subalgebras centralize each other as soon as one of them centralizes the other. -/
theorem le_centralizer_comm {H H' : LieSubalgebra R L} :
    H ≤ H'.centralizer ↔ H' ≤ H.centralizer := by
  have key {H H' : LieSubalgebra R L} (h : H ≤ H'.centralizer) : H' ≤ H.centralizer :=
    fun x hx ↦ mem_centralizer_iff.mpr fun y hy ↦ by
      rw [← lie_skew, mem_centralizer_iff.mp (h hy) x hx, neg_zero]
  exact ⟨key, key⟩

/-- The centralizer reverses inclusions. -/
theorem centralizer_antitone :
    Antitone (centralizer : LieSubalgebra R L → LieSubalgebra R L) :=
  fun _ _ h _ hx ↦ mem_centralizer_iff.mpr fun y hy ↦ mem_centralizer_iff.mp hx y (h hy)

/-- The centralizer of a Lie subalgebra is contained in its normalizer. -/
theorem centralizer_le_normalizer (H : LieSubalgebra R L) : H.centralizer ≤ H.normalizer :=
  fun x hx ↦ (H.mem_normalizer_iff' x).mpr fun y hy ↦ by
    rw [mem_centralizer_iff.mp hx y hy]
    exact H.zero_mem

end LieSubalgebra
