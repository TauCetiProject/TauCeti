/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.Quotient

/-!
# The translates of a block

Let a group `Γ` act on `Y`, and let `C ⊂ Y` be such that `γ ∈ Γ` carries a point of `C` into `C`
exactly when `γ` lies in a subgroup `S`. Then the translates `γ C` depend only on the coset `γ S`,
they are pairwise disjoint for different cosets, and `S` permutes the points of `C`. This file
states the resulting bijection of `(Γ / S) × C` with the union `D` of the translates.

For `C` a single point and `S` its stabiliser, `D` is the orbit. In general it writes a sum over
`D` as a sum over `Γ / S` of sums over `C`. The conditions on `C` and `D` are those of
`Subgroup.integral_tsum_block`.

## Main results

* `MulAction.exists_equiv_quotient_prod_block`: the bijection of `(Γ / S) × C` with `D`, taking
  `(q, y)` to `r q • y`, for any choice `r q` of coset representatives.

## References

Adapted from `New.exists_equiv_quotient_prod_block` in `src/Lib/Weil/Periods/Unfolding.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean), where the representatives are `Quotient.out`.
-/

public section

namespace MulAction

/-- **The translates of a block.** Let `γ ∈ Γ` carry a point of `C ⊂ Y` into `C` exactly when
`γ ∈ S`, and let `D` be the union of the translates of `C`. For any choice `r` of representatives
of the cosets of `S`, `(q, y) ↦ r q • y` is a bijection from `(Γ / S) × C` onto `D`. -/
theorem exists_equiv_quotient_prod_block {Γ Y : Type*} [Group Γ] [MulAction Γ Y] {S : Subgroup Γ}
    {C D : Set Y} (hC : ∀ γ : Γ, ∀ y ∈ C, γ • y ∈ C ↔ γ ∈ S)
    (hD : ∀ y, y ∈ D ↔ ∃ γ : Γ, γ • y ∈ C) {r : Γ ⧸ S → Γ}
    (hr : Function.RightInverse r QuotientGroup.mk) :
    ∃ e : (Γ ⧸ S) × C ≃ D, ∀ q y, (e (q, y) : Y) = r q • (y : Y) := by
  let f (p : (Γ ⧸ S) × C) : D := ⟨r p.1 • (p.2 : Y), (hD _).2 ⟨(r p.1)⁻¹, by simp⟩⟩
  have f_inj : Function.Injective f := by
    rintro ⟨q, y⟩ ⟨q', y'⟩ h
    have h_smul : r q • (y : Y) = r q' • (y' : Y) := congrArg Subtype.val h
    have h_mem : (r q)⁻¹ * r q' ∈ S :=
      (hC _ _ y'.property).1 (by simp [mul_smul, ← h_smul])
    obtain rfl : q = q' := by rw [← hr q, ← hr q', QuotientGroup.eq.2 h_mem]
    exact Prod.ext rfl (Subtype.ext (MulAction.injective _ h_smul))
  have f_surj : Function.Surjective f := by
    rintro ⟨y, hy⟩
    obtain ⟨γ, hγ⟩ := (hD y).1 hy
    let q : Γ ⧸ S := (γ⁻¹ : Γ)
    have h_mem : (r q)⁻¹ * γ⁻¹ ∈ S := QuotientGroup.eq.1 (hr q)
    have h_block : (r q)⁻¹ • y ∈ C := by simpa [mul_smul] using (hC _ _ hγ).2 h_mem
    exact ⟨(q, ⟨(r q)⁻¹ • y, h_block⟩), Subtype.ext (smul_inv_smul (r q) y)⟩
  exact ⟨.ofBijective f ⟨f_inj, f_surj⟩, fun _ _ ↦ rfl⟩

end MulAction
