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
constructs the resulting bijection of `(Γ / S) × C` with the union `D` of the translates.

For `C` a single point and `S` its stabiliser, `D` is the orbit. In general it writes a sum over
`D` as a sum over `Γ / S` of sums over `C`. The conditions on `C` and `D` are those of
`Subgroup.integral_tsum_block`.

## Main results

* `MulAction.quotientProdBlockEquiv`: the bijection of `(Γ / S) × C` with `D`, taking
  `(q, y)` to `r q • y`, for any choice `r q` of coset representatives.
* `MulAction.smul_quotientProdBlockEquiv_symm_apply`: the components `(q, y)` of the inverse image
  of `z` satisfy `r q • y = z`.
* `MulAction.quotientProdBlockEquiv_symm_apply_fst`,
  `MulAction.coe_quotientProdBlockEquiv_symm_apply_snd`: its inverse takes `z` to the coset `q` of
  `γ⁻¹` and the point `(r q)⁻¹ • z`, for any `γ` carrying `z` into `C`.

## References

Adapted from `New.exists_equiv_quotient_prod_block` in `src/Lib/Weil/Periods/Unfolding.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean), where the representatives are `Quotient.out`.
-/

public section

namespace MulAction

variable {Γ Y : Type*} [Group Γ] [MulAction Γ Y] {S : Subgroup Γ} {C D : Set Y}
  (hC : ∀ γ : Γ, ∀ y ∈ C, γ • y ∈ C ↔ γ ∈ S) (hD : ∀ y, y ∈ D ↔ ∃ γ : Γ, γ • y ∈ C)
  {r : Γ ⧸ S → Γ} (hr : Function.RightInverse r QuotientGroup.mk)

/-- The map `(q, y) ↦ r q • y` underlying `quotientProdBlockEquiv`. -/
private def quotientProdBlockMap (p : (Γ ⧸ S) × C) : D :=
  ⟨r p.1 • (p.2 : Y), (hD _).2 ⟨(r p.1)⁻¹, by simp⟩⟩

include hC hr in
private theorem quotientProdBlockMap_bijective :
    Function.Bijective (quotientProdBlockMap hD (r := r)) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨q, y⟩ ⟨q', y'⟩ h
    have h_smul : r q • (y : Y) = r q' • (y' : Y) := congrArg Subtype.val h
    have h_mem : (r q)⁻¹ * r q' ∈ S :=
      (hC _ _ y'.property).1 (by simp [mul_smul, ← h_smul])
    obtain rfl : q = q' := by rw [← hr q, ← hr q', QuotientGroup.eq.2 h_mem]
    exact Prod.ext rfl (Subtype.ext (MulAction.injective _ h_smul))
  · rintro ⟨y, hy⟩
    obtain ⟨γ, hγ⟩ := (hD y).1 hy
    let q : Γ ⧸ S := (γ⁻¹ : Γ)
    have h_mem : (r q)⁻¹ * γ⁻¹ ∈ S := QuotientGroup.eq.1 (hr q)
    have h_block : (r q)⁻¹ • y ∈ C := by simpa [mul_smul] using (hC _ _ hγ).2 h_mem
    exact ⟨(q, ⟨(r q)⁻¹ • y, h_block⟩), Subtype.ext (smul_inv_smul (r q) y)⟩

/-- **The translates of a block.** Let `γ ∈ Γ` carry a point of `C ⊂ Y` into `C` exactly when
`γ ∈ S`, and let `D` be the union of the translates of `C`. For any choice `r` of representatives
of the cosets of `S`, `(q, y) ↦ r q • y` is a bijection from `(Γ / S) × C` onto `D`. -/
noncomputable def quotientProdBlockEquiv : (Γ ⧸ S) × C ≃ D :=
  .ofBijective (quotientProdBlockMap hD) (quotientProdBlockMap_bijective hC hD hr)

/-- `quotientProdBlockEquiv` takes `(q, y)` to `r q • y`. -/
@[simp]
theorem coe_quotientProdBlockEquiv_apply (q : Γ ⧸ S) (y : C) :
    (quotientProdBlockEquiv hC hD hr (q, y) : Y) = r q • (y : Y) := by
  rw [quotientProdBlockEquiv, Equiv.ofBijective_apply, quotientProdBlockMap]

/-- `quotientProdBlockEquiv` carries the components of the inverse image of `z` back to `z`. -/
@[simp]
theorem smul_quotientProdBlockEquiv_symm_apply (z : D) :
    r ((quotientProdBlockEquiv hC hD hr).symm z).1 •
      (((quotientProdBlockEquiv hC hD hr).symm z).2 : Y) = z := by
  have h := coe_quotientProdBlockEquiv_apply hC hD hr
    ((quotientProdBlockEquiv hC hD hr).symm z).1 ((quotientProdBlockEquiv hC hD hr).symm z).2
  rwa [Prod.mk.eta, Equiv.apply_symm_apply, eq_comm] at h

/-- The coset of a point `z` of `D` under `quotientProdBlockEquiv` is that of `γ⁻¹`, for any
`γ` carrying `z` into `C`. -/
theorem quotientProdBlockEquiv_symm_apply_fst {z : D} {γ : Γ} (hγ : γ • (z : Y) ∈ C) :
    ((quotientProdBlockEquiv hC hD hr).symm z).1 = (γ⁻¹ : Γ) := by
  set p := (quotientProdBlockEquiv hC hD hr).symm z
  have h_mem : γ * r p.1 ∈ S := (hC _ _ p.2.property).1
    (by rwa [mul_smul, smul_quotientProdBlockEquiv_symm_apply hC hD hr])
  rw [← hr p.1, QuotientGroup.eq, ← mul_inv_rev]
  exact inv_mem h_mem

/-- The point of `C` corresponding to a point `z` of `D` under
`quotientProdBlockEquiv` is `(r q)⁻¹ • z`, for `q` the coset of `γ⁻¹` and any `γ` carrying
`z` into `C`. -/
theorem coe_quotientProdBlockEquiv_symm_apply_snd {z : D} {γ : Γ} (hγ : γ • (z : Y) ∈ C) :
    (((quotientProdBlockEquiv hC hD hr).symm z).2 : Y) = (r (γ⁻¹ : Γ))⁻¹ • (z : Y) := by
  rw [← quotientProdBlockEquiv_symm_apply_fst hC hD hr hγ, eq_inv_smul_iff,
    smul_quotientProdBlockEquiv_symm_apply hC hD hr]

end MulAction
