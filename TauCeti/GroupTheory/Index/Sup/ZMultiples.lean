/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Tactic.Abel
import TauCeti.GroupTheory.Index.Basic
import TauCeti.GroupTheory.Index.Sup.Disjoint
import TauCeti.LinearAlgebra.Span.Basic

/-!
# The index of a subgroup with one vector adjoined

Let `H` and `D` be additive subgroups of a vector space `E` over an ordered division ring, and let
`V` be a linear subspace containing `H`. For a vector `w ∈ D` outside `V`, the relative index
`[D : H + ℤ w]`, that is, the index of `(H + ℤ w) ∩ D` in `D`, measures how far `w` is from `V`: if
`w₀ ∈ D` and `w` is `r` times `w₀` modulo `V`, then `[D : H + ℤ w] = |r| · [D : H + ℤ w₀]`. For
lattices this says that replacing the last vector of a basis multiplies the determinant by its last
coordinate, but here neither `H` nor `D` has to be a lattice, and the indices may be infinite.

## Main statements

* `Subgroup.relIndex_sup_zpowers_zpow`: if `H` is normal and meets `⟨g⟩` trivially, then
  `H ⊔ ⟨g ^ k⟩` has index `gcd(k, orderOf g)` in `H ⊔ ⟨g⟩`, with additive form
  `AddSubgroup.relIndex_sup_zmultiples_zsmul`. For `g` of infinite order this is `|k|`.
* `AddSubgroup.relIndex_sup_zmultiples_eq_abs_mul`: the displayed formula.
-/

public section

/-- If a normal subgroup `H` meets `⟨g⟩` trivially, the index of `H ⊔ ⟨g ^ k⟩` in `H ⊔ ⟨g⟩` is the
gcd of `k` and the order of `g`. For `g` of infinite order this is `|k|`. -/
@[to_additive /-- If a normal additive subgroup `H` meets `ℤ g` trivially, the index of
`H + ℤ (k g)` in `H + ℤ g` is the gcd of `k` and the order of `g`. For `g` of infinite order this is
`|k|`. -/]
theorem Subgroup.relIndex_sup_zpowers_zpow {G : Type*} [Group G] {H : Subgroup G} [H.Normal] {g : G}
    (h : Disjoint (zpowers g) H) (k : ℤ) :
    (H ⊔ zpowers (g ^ k)).relIndex (H ⊔ zpowers g) = k.gcd (orderOf g) := by
  rw [sup_comm H, sup_comm H, relIndex_sup_sup_of_disjoint
    (zpowers_le_of_mem (zpow_mem_zpowers g k)) h, relIndex_zpowers_zpow]

namespace AddSubgroup

variable {𝕜 E : Type*} [DivisionRing 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [AddCommGroup E]
  [Module 𝕜 E] {H D : AddSubgroup E} {V : Submodule 𝕜 E} {w w₀ : E}

/-- A vector outside a linear subspace containing `H` has infinite order modulo `H`, so the index of
`H + ℤ (n w)` in `H + ℤ w` is `|n|`. -/
private theorem relIndex_sup_zmultiples_zsmul_of_notMem (hHV : H ≤ V.toAddSubgroup) (hwV : w ∉ V)
    (n : ℤ) : (H ⊔ zmultiples (n • w)).relIndex (H ⊔ zmultiples w) = n.natAbs := by
  have hfree (l : ℤ) (hl : l • w ∈ H) : l = 0 := by
    by_contra h0
    rw [← Int.cast_smul_eq_zsmul 𝕜] at hl
    exact hwV ((V.smul_mem_iff (Int.cast_ne_zero.2 h0)).1 (hHV hl))
  have hdisj : Disjoint (zmultiples w) H := by
    rw [disjoint_def]
    rintro _ ⟨l, rfl⟩ hl
    simp [hfree l hl]
  have horder : addOrderOf w = 0 := addOrderOf_eq_zero_iff'.2 fun l hl h0 ↦
    hl.ne' (Int.natCast_eq_zero.1 (hfree l (by simp [h0])))
  rw [relIndex_sup_zmultiples_zsmul hdisj, horder, Nat.cast_zero, Int.gcd_zero_right]

/-- The case of `relIndex_sup_zmultiples_eq_abs_mul` in which `H ≤ D` and the index on the right is
finite. -/
private theorem relIndex_sup_zmultiples_eq_abs_mul_of_ne_zero
    (hHV : H ≤ V.toAddSubgroup) (hHD : H ≤ D) (hw : w ∈ D) (hw₀ : w₀ ∈ D)
    (hwV : w ∉ V) {r : 𝕜} (hr : w - r • w₀ ∈ V) (h0 : (H ⊔ zmultiples w₀).relIndex D ≠ 0) :
    ((H ⊔ zmultiples w).relIndex D : 𝕜) = |r| * (H ⊔ zmultiples w₀).relIndex D := by
  have hw₀V : w₀ ∉ V := fun h ↦ hwV ((V.sub_mem_iff_left (V.smul_mem r h)).1 hr)
  obtain ⟨m, hm0, -, hm⟩ := exists_nsmul_mem_of_relIndex_ne_zero h0 hw
  obtain ⟨h, hh, _, ⟨k, rfl⟩, hk⟩ := mem_sup.1 hm.1
  -- Compare both subgroups with `H ⊔ ⟨m • w⟩ = H ⊔ ⟨k • w₀⟩`.
  simp only at hk
  have hsup : H ⊔ zmultiples ((m : ℤ) • w) = H ⊔ zmultiples (k • w₀) := by
    have hmem : (m : ℤ) • w - k • w₀ ∈ toIntSubmodule H := by
      rwa [natCast_zsmul, ← hk, add_sub_cancel_right, ← SetLike.mem_coe, coe_toIntSubmodule,
        SetLike.mem_coe]
    simpa only [Submodule.sup_toAddSubgroup, Submodule.span_singleton_toAddSubgroup_eq_zmultiples,
      toIntSubmodule_toAddSubgroup] using
      congrArg Submodule.toAddSubgroup (Submodule.sup_span_singleton_eq_of_sub_mem hmem)
  have hzD (a : E) (ha : a ∈ D) (n : ℤ) : H ⊔ zmultiples (n • a) ≤ H ⊔ zmultiples a ∧
      H ⊔ zmultiples a ≤ D :=
    ⟨sup_le_sup_left (zmultiples_le_of_mem (zsmul_mem_zmultiples a n)) _,
      sup_le hHD (zmultiples_le_of_mem ha)⟩
  have h₁ := relIndex_mul_relIndex _ _ _ (hzD w hw m).1 (hzD w hw m).2
  have h₂ := relIndex_mul_relIndex _ _ _ (hzD w₀ hw₀ k).1 (hzD w₀ hw₀ k).2
  rw [relIndex_sup_zmultiples_zsmul_of_notMem hHV hwV, Int.natAbs_natCast] at h₁
  rw [relIndex_sup_zmultiples_zsmul_of_notMem hHV hw₀V, ← hsup, ← h₁] at h₂
  -- The coefficient `r` is `k / m`.
  have hrk : (m : 𝕜) * r = k := by
    by_contra hne
    refine hw₀V ((V.smul_mem_iff (sub_ne_zero.2 hne)).1 ?_)
    have : ((m : 𝕜) * r - k) • w₀ = h - (m : 𝕜) • (w - r • w₀) := by
      rw [Nat.cast_smul_eq_nsmul, smul_sub, ← hk, sub_smul, mul_smul, Int.cast_smul_eq_zsmul,
        Nat.cast_smul_eq_nsmul]
      abel
    rw [this]
    exact V.sub_mem (hHV hh) (V.smul_mem _ hr)
  have hm' : (0 : 𝕜) < m := Nat.cast_pos.2 (Nat.pos_of_ne_zero (by omega))
  have h₂' : (|(k : 𝕜)|) * (H ⊔ zmultiples w₀).relIndex D = m * (H ⊔ zmultiples w).relIndex D := by
    have := congrArg (Nat.cast : ℕ → 𝕜) h₂
    simpa [Nat.cast_natAbs] using this
  rw [← hrk, abs_mul, abs_of_pos hm', mul_assoc] at h₂'
  exact (mul_left_cancel₀ hm'.ne' h₂').symm

/-- **The index after adjoining a vector.** Let `H` and `D` be additive subgroups of a vector space,
`V` a linear subspace containing `H`, and `w, w₀ ∈ D` with `w ∉ V` and `w - r • w₀ ∈ V`. Then
`[D : H + ℤ w] = |r| · [D : H + ℤ w₀]`. If one index is infinite, so is the other, and both sides
are `0`. -/
theorem relIndex_sup_zmultiples_eq_abs_mul (hHV : H ≤ V.toAddSubgroup)
    (hw : w ∈ D) (hw₀ : w₀ ∈ D) (hwV : w ∉ V) {r : 𝕜} (hr : w - r • w₀ ∈ V) :
    ((H ⊔ zmultiples w).relIndex D : 𝕜) = |r| * (H ⊔ zmultiples w₀).relIndex D := by
  -- Adjoining `H` to `D` changes neither index.
  rw [← relIndex_sup_left_of_le le_sup_left D, ← relIndex_sup_left_of_le le_sup_left D]
  replace hw : w ∈ H ⊔ D := mem_sup_right hw
  replace hw₀ : w₀ ∈ H ⊔ D := mem_sup_right hw₀
  by_cases h0 : (H ⊔ zmultiples w₀).relIndex (H ⊔ D) = 0
  · rw [h0, Nat.cast_zero, mul_zero, Nat.cast_eq_zero]
    by_contra h1
    have hr0 : r ≠ 0 := by
      rintro rfl
      exact hwV (by simpa using hr)
    have hw₀V : w₀ ∉ V := fun h ↦ hwV ((V.sub_mem_iff_left (V.smul_mem r h)).1 hr)
    have := relIndex_sup_zmultiples_eq_abs_mul_of_ne_zero hHV le_sup_left hw₀ hw hw₀V (r := r⁻¹)
      (by simpa [smul_sub, smul_smul, hr0, neg_add_eq_sub] using V.smul_mem (-r⁻¹) hr) h1
    rw [h0, Nat.cast_zero, eq_comm, mul_eq_zero] at this
    simp [hr0, h1] at this
  · exact relIndex_sup_zmultiples_eq_abs_mul_of_ne_zero hHV le_sup_left hw hw₀ hwV hr h0

end AddSubgroup
