/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.ZMod
public import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Cyclic `ℤ/nℤ`-modules

On a `ZMod n`-module `M` whose additive group is cyclic, every additive endomorphism is
multiplication by a scalar of `ZMod n`. If moreover `M` has order `n` (for `n = 0`: if `M` is
infinite cyclic), a scalar is determined by its action, so the scalar of an endomorphism is unique.

## Main results

* `AddMonoidHom.exists_eq_zmod_smul_of_isAddCyclic`: an additive endomorphism of a cyclic
  `ZMod n`-module is multiplication by a scalar.
* `ZMod.eq_of_forall_smul_eq`: scalars of `ZMod n` acting alike on a cyclic `ZMod n`-module of
  order `n` are equal.
-/

public section

variable {n : ℕ} {M : Type*} [AddCommGroup M] [Module (ZMod n) M] [IsAddCyclic M]

/-- An additive endomorphism of a cyclic `ZMod n`-module is multiplication by a scalar of
`ZMod n`. -/
theorem AddMonoidHom.exists_eq_zmod_smul_of_isAddCyclic (f : M →+ M) :
    ∃ c : ZMod n, ∀ x, f x = c • x := by
  obtain ⟨m, hm⟩ := f.map_addCyclic
  exact ⟨m, fun x ↦ by rw [hm x, Int.cast_smul_eq_zsmul]⟩

/-- A scalar of `ZMod n` is determined by its action on a cyclic `ZMod n`-module of order `n`. For
`n = 0` the hypothesis `Nat.card M = 0` says that `M` is infinite cyclic. -/
theorem ZMod.eq_of_forall_smul_eq (hcard : Nat.card M = n) {c c' : ZMod n}
    (h : ∀ x : M, c • x = c' • x) : c = c' := by
  obtain ⟨y, hy⟩ := IsAddCyclic.exists_generator (α := M)
  have horder : addOrderOf y = n := by
    rw [addOrderOf_eq_card_of_forall_mem_zmultiples hy, hcard]
  have hy0 : ((c - c').cast : ℤ) • y = 0 := by
    rw [← Int.cast_smul_eq_zsmul (ZMod n), ZMod.intCast_zmod_cast, sub_smul, h y, sub_self]
  have hdvd := addOrderOf_dvd_iff_zsmul_eq_zero.mpr hy0
  rw [horder] at hdvd
  rw [← sub_eq_zero, ← ZMod.intCast_zmod_cast (c - c')]
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd
