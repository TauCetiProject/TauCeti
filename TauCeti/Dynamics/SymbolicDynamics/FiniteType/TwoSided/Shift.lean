/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Homeomorph.Defs
public import TauCeti.Dynamics.SymbolicDynamics.FiniteType.Shift
public import TauCeti.Dynamics.SymbolicDynamics.FiniteType.TwoSided
import TauCeti.Dynamics.SymbolicDynamics.Shift
import TauCeti.Topology.Homeomorph.Semiconj

/-!
# The shift of a two-sided subshift of finite type

The shift `(σ x) k = x (k + 1)` is a permutation `TauCeti.sftTwoSidedShift A` of the two-sided
subshift of finite type `sftTwoSided A`, and a homeomorphism `TauCeti.sftTwoSidedShiftHomeomorph A`
(`TauCeti.continuous_sftTwoSidedShift`, `TauCeti.continuous_sftTwoSidedShift_symm`). Reading a point
at the nonnegative coordinates is a map `TauCeti.sftFuture` to the one-sided subshift
`sftOneSided A` that intertwines the shifts (`TauCeti.semiconj_sftFuture`).

If a point `z` of `sftTwoSided A` and a point `y` of `sftOneSided A` have the same symbol at `0`,
then `(…, z (-2), z (-1), y 0, y 1, …)` is a point with the past of `z` and the future `y`
(`TauCeti.exists_sftFuture_eq_of_apply_zero_eq`). So `y` is the future of a point of
`sftTwoSided A` exactly when its first symbol occurs at the coordinate `0` of such a point
(`TauCeti.mem_range_sftFuture_iff`). If the alphabet is discrete and `sftTwoSided A` is nonempty,
choosing one past for every such symbol gives a continuous map on all of `sftOneSided A` that is a
right inverse of `TauCeti.sftFuture` on the range of `TauCeti.sftFuture`
(`TauCeti.exists_continuous_rightInvOn_range_sftFuture`).

## Main definitions

* `TauCeti.sftTwoSidedShift A`: the shift as a permutation of `sftTwoSided A`.
* `TauCeti.sftTwoSidedShiftHomeomorph A`: the shift as a homeomorphism of `sftTwoSided A`.
* `TauCeti.sftFuture`: the map `sftTwoSided A → sftOneSided A` that forgets the negative
  coordinates.
-/

public section

open Filter Function Set SymbolicDynamics.FullShift Topology

namespace TauCeti

variable {α : Type*} {A : α → α → Bool}

/-! ### The shift -/

/-- The shift `(σ x) k = x (k + 1)` as a permutation of the two-sided subshift of finite type of
`A`. -/
def sftTwoSidedShift (A : α → α → Bool) : Equiv.Perm (sftTwoSided A) where
  toFun := (mapsTo_shift_sftTwoSided A 1).restrict _ _ _
  invFun := (mapsTo_shift_sftTwoSided A (-1)).restrict _ _ _
  left_inv x := Subtype.ext <| funext fun k ↦ by simp [shift_apply]
  right_inv x := Subtype.ext <| funext fun k ↦ by simp [shift_apply]

/-- The map underlying `sftTwoSidedShift A` is the restriction of the shift of `ℤ → α`. -/
theorem coe_sftTwoSidedShift :
    ⇑(sftTwoSidedShift A) = (mapsTo_shift_sftTwoSided A 1).restrict _ _ _ :=
  (rfl)

@[simp]
theorem sftTwoSidedShift_apply (x : sftTwoSided A) (k : ℤ) :
    (sftTwoSidedShift A x).val k = x.val (k + 1) := by
  rw [coe_sftTwoSidedShift, MapsTo.val_restrict_apply, shift_apply, add_comm]

@[simp]
theorem sftTwoSidedShift_symm_apply (x : sftTwoSided A) (k : ℤ) :
    ((sftTwoSidedShift A).symm x).val k = x.val (k - 1) := by
  obtain ⟨y, rfl⟩ := (sftTwoSidedShift A).surjective x
  simp

/-- The subtype inclusion `Subtype.val` intertwines `sftTwoSidedShift A` with the full shift
`shift 1`. -/
theorem semiconj_val_sftTwoSidedShift :
    Semiconj (Subtype.val : sftTwoSided A → ℤ → α) (sftTwoSidedShift A) (shift (1 : ℤ)) :=
  fun x ↦ funext fun k ↦ by rw [sftTwoSidedShift_apply, shift_apply, add_comm]

/-- The subtype inclusion `Subtype.val` intertwines `(sftTwoSidedShift A).symm` with the inverse
full shift `shift (-1)`. -/
theorem semiconj_val_sftTwoSidedShift_symm :
    Semiconj (Subtype.val : sftTwoSided A → ℤ → α) (sftTwoSidedShift A).symm (shift (-1 : ℤ)) :=
  fun x ↦ funext fun k ↦ by rw [sftTwoSidedShift_symm_apply, shift_apply, sub_eq_neg_add]

@[simp]
theorem sftTwoSidedShift_symm_iterate_apply (n : ℕ) (x : sftTwoSided A) (k : ℤ) :
    ((sftTwoSidedShift A).symm^[n] x).val k = x.val (k - n) := by
  have h := (semiconj_val_sftTwoSidedShift_symm (A := A)).iterate_right n x
  rw [h, shift_iterate, shift_apply, nsmul_eq_mul, mul_neg, mul_one, sub_eq_neg_add]

@[simp]
theorem sftTwoSidedShift_iterate_apply (n : ℕ) (x : sftTwoSided A) (k : ℤ) :
    ((sftTwoSidedShift A)^[n] x).val k = x.val (k + n) := by
  rw [coe_sftTwoSidedShift, MapsTo.coe_iterate_restrict, shift_iterate, shift_apply, nsmul_eq_mul,
    mul_one, add_comm]

/-- The `n`-th integer power of `sftTwoSidedShift A` shifts coordinates by `n`. -/
@[simp]
theorem sftTwoSidedShift_zpow_apply (n : ℤ) (x : sftTwoSided A) (k : ℤ) :
    ((sftTwoSidedShift A ^ n) x).val k = x.val (k + n) := by
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · rw [zpow_natCast, Equiv.Perm.coe_pow, sftTwoSidedShift_iterate_apply]
  · rw [zpow_neg, zpow_natCast, ← inv_pow, Equiv.Perm.coe_pow, Equiv.Perm.inv_def,
      sftTwoSidedShift_symm_iterate_apply, sub_eq_add_neg]

section Topology

variable [TopologicalSpace α]

/-- The shift of a two-sided subshift of finite type is continuous. -/
@[fun_prop]
theorem continuous_sftTwoSidedShift : Continuous (sftTwoSidedShift A) :=
  (continuous_shift (1 : ℤ)).restrict (mapsTo_shift_sftTwoSided A 1)

/-- The inverse of the shift of a two-sided subshift of finite type is continuous. -/
@[fun_prop]
theorem continuous_sftTwoSidedShift_symm : Continuous (sftTwoSidedShift A).symm :=
  (continuous_shift (-1 : ℤ)).restrict (mapsTo_shift_sftTwoSided A (-1))

/-- The shift `(σ x) k = x (k + 1)` as a homeomorphism of the two-sided subshift of finite type of
`A`. -/
def sftTwoSidedShiftHomeomorph (A : α → α → Bool) : sftTwoSided A ≃ₜ sftTwoSided A where
  toEquiv := sftTwoSidedShift A
  continuous_toFun := continuous_sftTwoSidedShift
  continuous_invFun := continuous_sftTwoSidedShift_symm

@[simp]
theorem coe_sftTwoSidedShiftHomeomorph :
    ⇑(sftTwoSidedShiftHomeomorph A) = sftTwoSidedShift A :=
  (rfl)

@[simp]
theorem coe_sftTwoSidedShiftHomeomorph_symm :
    ⇑(sftTwoSidedShiftHomeomorph A).symm = (sftTwoSidedShift A).symm :=
  (rfl)

@[simp]
theorem toEquiv_sftTwoSidedShiftHomeomorph :
    (sftTwoSidedShiftHomeomorph A).toEquiv = sftTwoSidedShift A :=
  (rfl)

/-- The `n`-th integer power of `sftTwoSidedShiftHomeomorph A` shifts coordinates by `n`. -/
@[simp]
theorem sftTwoSidedShiftHomeomorph_zpow_apply (n : ℤ) (x : sftTwoSided A) (k : ℤ) :
    ((sftTwoSidedShiftHomeomorph A ^ n) x).val k = x.val (k + n) := by
  rw [Homeomorph.coe_zpow, toEquiv_sftTwoSidedShiftHomeomorph, sftTwoSidedShift_zpow_apply]

end Topology

/-! ### The future of a point -/

/-- The future `(x 0, x 1, …)` of a point `x` of a two-sided subshift of finite type, as a point of
the one-sided subshift. -/
def sftFuture (x : sftTwoSided A) : sftOneSided A :=
  ⟨restrictNat 0 x.val, restrictNat_mem_sftOneSided x.property 0⟩

/-- The sequence underlying `sftFuture x` is the restriction of `x` to the nonnegative
coordinates. -/
theorem coe_sftFuture (x : sftTwoSided A) : (sftFuture x).val = restrictNat 0 x.val :=
  (rfl)

@[simp]
theorem sftFuture_apply (x : sftTwoSided A) (k : ℕ) : (sftFuture x).val k = x.val k := by
  rw [coe_sftFuture, restrictNat_apply, zero_add]

theorem sftFuture_eq_iff {x : sftTwoSided A} {y : sftOneSided A} :
    sftFuture x = y ↔ ∀ k : ℕ, x.val k = y.val k := by
  simp [Subtype.ext_iff, funext_iff]

/-- The future intertwines the two-sided and the one-sided shift. -/
theorem semiconj_sftFuture : Semiconj sftFuture (sftTwoSidedShift A) (sftShift A) := fun x ↦
  Subtype.ext <| by
    rw [coe_sftShift, coe_sftFuture, coe_sftFuture, coe_sftTwoSidedShift, MapsTo.val_restrict_apply]
    exact semiconj_restrictNat 0 x.val

/-- The future is a continuous function of the point. -/
@[fun_prop]
theorem continuous_sftFuture [TopologicalSpace α] : Continuous (sftFuture (A := A)) :=
  continuous_induced_rng.2 <| continuous_pi fun k ↦ by
    simp only [comp_apply, sftFuture_apply]
    exact (continuous_apply (k : ℤ)).comp continuous_subtypeVal

/-! ### Points with a given future -/

variable {y : sftOneSided A}

/-- If `z` and `y` have the same symbol at `0`, some point of the two-sided subshift of finite type
has the past of `z` and the future `y`. -/
theorem exists_sftFuture_eq_of_apply_zero_eq {z : sftTwoSided A} (h : z.val 0 = y.val 0) :
    ∃ x : sftTwoSided A, sftFuture x = y ∧ ∀ k ≤ 0, x.val k = z.val k := by
  obtain ⟨x, hx, hxy, hxz⟩ := exists_mem_sftTwoSided_restrictNat_zero_eq_of_flip y.property
    (z := fun n ↦ z.val (-n))
    (mem_sftOneSided.2 fun k ↦ by simpa [flip] using mem_sftTwoSided.1 z.property (-(k + 1)))
    (by simpa using h.symm)
  refine ⟨⟨x, hx⟩, Subtype.ext ((coe_sftFuture _).trans hxy), fun k hk ↦ ?_⟩
  obtain ⟨n, rfl⟩ := Int.exists_eq_neg_ofNat hk
  exact hxz n

/-- A point of the one-sided subshift is the future of a point of the two-sided one if and only if
its first symbol is the symbol at `0` of a point of the two-sided one. -/
theorem mem_range_sftFuture_iff : y ∈ range sftFuture ↔ ∃ z : sftTwoSided A, z.val 0 = y.val 0 :=
  ⟨fun ⟨z, hz⟩ ↦ ⟨z, sftFuture_eq_iff.1 hz 0⟩, fun ⟨_, hz⟩ ↦
    let ⟨x, hx, _⟩ := exists_sftFuture_eq_of_apply_zero_eq hz
    ⟨x, hx⟩⟩

/-- **Choice of a past for every symbol.** Over a discrete alphabet, if the two-sided subshift of
finite type is nonempty, there is a continuous map `s` to it from the whole one-sided subshift with
the following properties. If `y` is the future of some point, then `s y` has the future `y`; nothing
is claimed about the future of `s y` for the other `y`. For every `y`, the past of `s y` depends
only on the symbol `y 0`, and if `y` and `y'` agree on the first `m > 0` coordinates, then `s y` and
`s y'` agree at every coordinate below `m`. -/
theorem exists_continuous_rightInvOn_range_sftFuture [TopologicalSpace α] [DiscreteTopology α]
    [Nonempty (sftTwoSided A)] : ∃ s : sftOneSided A → sftTwoSided A, Continuous s ∧
      RightInvOn s sftFuture (range sftFuture) ∧
      ∀ (m : ℕ) (y y' : sftOneSided A), 0 < m → (∀ k < m, y.val k = y'.val k) →
        ∀ k : ℤ, k < m → (s y).val k = (s y').val k := by
  classical
  -- `q a` has the symbol `a` at the coordinate `0`, if there is such a point.
  let q : α → sftTwoSided A := invFun fun z ↦ z.val 0
  have hq (z : sftTwoSided A) : (q (z.val 0)).val 0 = z.val 0 :=
    invFun_eq (f := fun z : sftTwoSided A ↦ z.val 0) ⟨z, rfl⟩
  -- `s y` has the past of `q (y 0)`, and the future `y` if `q (y 0)` has the symbol `y 0` at `0`.
  have hex (y : sftOneSided A) : ∃ x : sftTwoSided A, (∀ k ≤ 0, x.val k = (q (y.val 0)).val k) ∧
      if (q (y.val 0)).val 0 = y.val 0 then sftFuture x = y else x = q (y.val 0) := by
    split_ifs with h
    · obtain ⟨x, hx, hxq⟩ := exists_sftFuture_eq_of_apply_zero_eq h
      exact ⟨x, hxq, hx⟩
    · exact ⟨_, fun _ _ ↦ rfl, rfl⟩
  choose s hpast hfut using hex
  have hs (m : ℕ) (y y' : sftOneSided A) (hm : 0 < m) (hy : ∀ k < m, y.val k = y'.val k) (k : ℤ)
      (hk : k < m) : (s y).val k = (s y').val k := by
    have h0 := hy 0 hm
    rcases le_or_gt k 0 with hk₀ | hk₀
    · rw [hpast y k hk₀, hpast y' k hk₀, h0]
    have h := hfut y
    have h' := hfut y'
    rw [← h0] at h'
    split_ifs at h h'
    · lift k to ℕ using hk₀.le
      rw [sftFuture_eq_iff.1 h, sftFuture_eq_iff.1 h', hy k (by exact_mod_cast hk)]
    · rw [h, h']
  refine ⟨s, ?_, forall_mem_range.2 fun x ↦ ?_, hs⟩
  · refine continuous_induced_rng.2 <| continuous_pi fun k ↦
      continuous_iff_continuousAt.2 fun y ↦ ?_
    -- The coordinate `k` of `s y` depends only on the first `k + 1` coordinates of `y`.
    have hagree : ∀ᶠ y' : sftOneSided A in 𝓝 y, ∀ i ∈ Finset.range (k.toNat + 1),
        y'.val i = y.val i :=
      ((isOpen_cylinder _ y.val).preimage continuous_subtypeVal).mem_nhds
        (mem_cylinder.2 fun _ _ ↦ rfl)
    exact tendsto_const_nhds.congr' <| hagree.mono fun y' hy' ↦
      (hs _ y' y (Nat.succ_pos _) (fun i hi ↦ hy' i (Finset.mem_range.2 hi)) k (by omega)).symm
  · have h : (q ((sftFuture x).val 0)).val 0 = (sftFuture x).val 0 := by simpa using hq x
    simpa only [h, ↓reduceIte] using hfut (sftFuture x)

/-- If every symbol has a predecessor, every point of the one-sided subshift is the future of a
point of the two-sided one. -/
theorem sftFuture_surjective (hcol : ∀ j, ∃ i, A i j) : Surjective (sftFuture (A := A)) := fun y ↦
  let ⟨x, hx, hxy⟩ := exists_mem_sftTwoSided_restrictNat_eq hcol 0 y.property
  ⟨⟨x, hx⟩, Subtype.ext ((coe_sftFuture _).trans hxy)⟩

end TauCeti
