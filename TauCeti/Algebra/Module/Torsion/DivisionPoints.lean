/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Submodule.Range
import Mathlib.Algebra.GroupWithZero.Action.Units

/-!
# Division points modulo a subgroup

Let `f : Λ → E` be an injective additive map into a vector space over a division ring `K`, and let
`m` be a natural number which is invertible in `K`. The division points `m⁻¹ • f l` are
`m`-torsion modulo the image of `f`. This file shows that two of them agree modulo the image of `f`
exactly when the elements `l` agree modulo `m Λ`.

## Main declarations

* `Function.Injective.inv_natCast_smul_sub_mem_range_iff`: `m⁻¹ • f l` and `m⁻¹ • f l'` are
  congruent modulo the image of `f` if and only if `l` and `l'` are congruent modulo `m`.
-/

public section

/-- **Division points modulo a subgroup.** For an injective additive map `f` into a vector space
over a division ring in which `m` is invertible, the division points `m⁻¹ • f l` and `m⁻¹ • f l'`
agree modulo the image of `f` exactly when `l` and `l'` agree modulo `m`. -/
theorem Function.Injective.inv_natCast_smul_sub_mem_range_iff {K Λ E : Type*} [DivisionRing K]
    [AddCommGroup Λ] [AddCommGroup E] [Module K E] {f : Λ →ₗ[ℤ] E} (hf : Function.Injective f)
    {m : ℕ} (hm : (m : K) ≠ 0) (l l' : Λ) :
    (m : K)⁻¹ • f l - (m : K)⁻¹ • f l' ∈ LinearMap.range f ↔ ∃ ν, l = l' + m • ν := by
  rw [← smul_sub, ← map_sub, LinearMap.mem_range]
  refine exists_congr fun ν ↦ ?_
  rw [eq_inv_smul_iff₀ hm, Nat.cast_smul_eq_nsmul, ← map_nsmul, hf.eq_iff, eq_comm,
    sub_eq_iff_eq_add']
