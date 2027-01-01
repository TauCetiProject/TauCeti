/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Normalizer
public import TauCeti.Algebra.Lie.BaseChange.Subalgebra
public import Mathlib.RingTheory.Flat.Basic
import TauCeti.Algebra.Lie.BaseChange.MaxTrivSubmodule

/-!
# The centralizer of a Lie subalgebra

The centralizer of a Lie subalgebra `H` of a Lie algebra `L` consists of the elements of `L` that
commute with every element of `H`. It is a Lie subalgebra of `L`, contained in the normalizer of
`H`, and its underlying submodule is the space of invariants of `H` in `L`. For a flat extension of
scalars and a finitely generated `H`, the extension of the centralizer is the centralizer of the
extension.

For an ideal of `L` the centralizer is again an ideal, namely the kernel of the action of `L` on it
(`LieIdeal.mem_module_ker_iff`).

## Main definitions

* `LieSubalgebra.centralizer`: the centralizer of a Lie subalgebra, as a Lie subalgebra.

## Main results

* `LieSubalgebra.mem_centralizer_iff`: membership in the centralizer.
* `LieSubalgebra.le_centralizer_comm`: `H` centralizes `H'` exactly when `H'` centralizes `H`.
* `LieSubalgebra.mem_baseChange_centralizer_iff`, `LieSubalgebra.baseChange_centralizer`: the
  centralizer commutes with flat extension of scalars.
-/

public section

open scoped TensorProduct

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
  rw [← mem_toSubmodule, toSubmodule_centralizer, LieSubmodule.mem_toSubmodule,
    LieModule.mem_maxTrivSubmodule, Subtype.forall]
  exact Iff.rfl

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

section BaseChange

variable {A : Type*} [CommRing A] [Algebra R A] [Module.Flat R A] {H : LieSubalgebra R L}
  [Module.Finite R H]

/-- **The extension of a centralizer, elementwise.** Over a flat coefficient algebra, and for a
finitely generated Lie subalgebra `H`, an element of `A ⊗ L` lies in the extension of the
centralizer of `H` exactly when it commutes with every `1 ⊗ y` for `y ∈ H`. -/
theorem mem_baseChange_centralizer_iff {x : A ⊗[R] L} :
    x ∈ H.centralizer.baseChange A ↔ ∀ y ∈ H, ⁅(1 : A) ⊗ₜ[R] y, x⁆ = 0 := by
  have h (y : H) : ⁅(1 : A) ⊗ₜ[R] y, x⁆ = ⁅(1 : A) ⊗ₜ[R] (y : L), x⁆ := by
    rw [← LieModule.toEnd_apply_apply A (A ⊗[R] H) (A ⊗[R] L),
      ← LieModule.toEnd_apply_apply A (A ⊗[R] L) (A ⊗[R] L),
      LieModule.toEnd_baseChange, LieModule.toEnd_baseChange, toEnd_eq]
  rw [mem_baseChange_iff, toSubmodule_centralizer]
  refine LieModule.mem_baseChange_maxTrivSubmodule_iff.trans ?_
  rw [Subtype.forall]
  exact forall₂_congr fun y hy ↦ by rw [h ⟨y, hy⟩]

variable (A H) in
/-- **The centralizer commutes with flat extension of scalars**, for a finitely generated Lie
subalgebra. -/
theorem baseChange_centralizer :
    H.centralizer.baseChange A = (H.baseChange A).centralizer := by
  ext x
  rw [mem_baseChange_centralizer_iff, mem_centralizer_iff]
  refine ⟨fun h y hy ↦ ?_, fun h y hy ↦ h _ (tmul_mem_baseChange 1 hy)⟩
  rw [mem_baseChange_iff, Submodule.baseChange_eq_span] at hy
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨y, hy, rfl⟩ := hy
    exact h y hy
  | zero => exact zero_lie x
  | add y z _ _ hy hz => rw [add_lie, hy, hz, add_zero]
  | smul a y _ hy => rw [smul_lie, hy, smul_zero]

end BaseChange

end LieSubalgebra
