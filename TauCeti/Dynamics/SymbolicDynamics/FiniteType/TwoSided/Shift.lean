/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.SymbolicDynamics.FiniteType.Shift
public import TauCeti.Dynamics.SymbolicDynamics.FiniteType.TwoSided

/-!
# The shift of a two-sided subshift of finite type

The shift `(σ x) k = x (k + 1)` is a permutation `TauCeti.sftTwoSidedShift A` of the two-sided
subshift of finite type `sftTwoSided A`, and a homeomorphism
(`TauCeti.continuous_sftTwoSidedShift`, `TauCeti.continuous_sftTwoSidedShift_symm`). Reading a point
at the nonnegative coordinates is a map `TauCeti.sftFuture` to the one-sided subshift
`sftOneSided A` that intertwines the shifts (`TauCeti.semiconj_sftFuture`).

A point `z` of `sftTwoSided A` and a point `y` of `sftOneSided A` with the same symbol at `0` splice
to the point `(…, z (-2), z (-1), y 0, y 1, …)` with the past of `z` and the future `y`
(`TauCeti.sftTwoSidedSplice`). So `y` is the future of a point of `sftTwoSided A` exactly when its
first symbol occurs at the coordinate `0` of such a point
(`TauCeti.mem_range_sftFuture_iff`). Choosing one past for every such symbol gives a continuous
right inverse of `TauCeti.sftFuture` on its range
(`TauCeti.exists_continuous_sftFuture_section`).

## Main definitions

* `TauCeti.sftTwoSidedShift A`: the shift as a permutation of `sftTwoSided A`.
* `TauCeti.sftFuture`: the map `sftTwoSided A → sftOneSided A` that forgets the negative
  coordinates.
* `TauCeti.sftTwoSidedSplice z y h`: the point with the past of `z` and the future `y`.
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

@[simp]
theorem sftTwoSidedShift_iterate_apply (n : ℕ) (x : sftTwoSided A) (k : ℤ) :
    ((sftTwoSidedShift A)^[n] x).val k = x.val (k + n) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply, ih, sftTwoSidedShift_apply]
    push_cast
    rw [add_assoc]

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

end Topology

/-! ### The future of a point -/

/-- The future `(x 0, x 1, …)` of a point `x` of a two-sided subshift of finite type, as a point of
the one-sided subshift. -/
def sftFuture (x : sftTwoSided A) : sftOneSided A :=
  ⟨restrictNat 0 x.val, restrictNat_mem_sftOneSided x.property 0⟩

@[simp]
theorem sftFuture_apply (x : sftTwoSided A) (k : ℕ) : (sftFuture x).val k = x.val k :=
  (restrictNat_apply 0 x.val k).trans (by rw [zero_add])

theorem sftFuture_eq_iff {x : sftTwoSided A} {y : sftOneSided A} :
    sftFuture x = y ↔ ∀ k : ℕ, x.val k = y.val k := by
  simp [Subtype.ext_iff, funext_iff]

/-- The future intertwines the two-sided and the one-sided shift. -/
theorem semiconj_sftFuture : Semiconj sftFuture (sftTwoSidedShift A) (sftShift A) := fun x ↦
  sftFuture_eq_iff.2 fun k ↦ by simp

/-- The future is a continuous function of the point. -/
@[fun_prop]
theorem continuous_sftFuture [TopologicalSpace α] : Continuous (sftFuture (A := A)) :=
  continuous_induced_rng.2 <| continuous_pi fun k ↦ by
    simp only [comp_apply, sftFuture_apply]
    exact (continuous_apply (k : ℤ)).comp continuous_subtypeVal

/-! ### Splicing -/

/-- The point `(…, z (-2), z (-1), y 0, y 1, …)` of a two-sided subshift of finite type, for a point
`z` and a point `y` of the one-sided subshift with `z 0 = y 0`. -/
def sftTwoSidedSplice (z : sftTwoSided A) (y : sftOneSided A) (h : z.val 0 = y.val 0) :
    sftTwoSided A :=
  ⟨fun k ↦ if 0 ≤ k then y.val k.toNat else z.val k, mem_sftTwoSided.2 fun k ↦ by
    rcases lt_trichotomy k (-1) with hk | rfl | hk
    · simpa [show ¬ 0 ≤ k by omega, show ¬ 0 ≤ k + 1 by omega] using
        mem_sftTwoSided.1 z.property k
    · simpa [← h] using mem_sftTwoSided.1 z.property (-1)
    · simpa [show 0 ≤ k by omega, show 0 ≤ k + 1 by omega,
        show (k + 1).toNat = k.toNat + 1 by omega] using mem_sftOneSided.1 y.property k.toNat⟩

variable {z : sftTwoSided A} {y : sftOneSided A}

@[simp]
theorem sftTwoSidedSplice_apply_natCast (h : z.val 0 = y.val 0) (k : ℕ) :
    (sftTwoSidedSplice z y h).val k = y.val k := by
  simp [sftTwoSidedSplice]

@[simp]
theorem sftTwoSidedSplice_apply_of_neg (h : z.val 0 = y.val 0) {k : ℤ} (hk : k < 0) :
    (sftTwoSidedSplice z y h).val k = z.val k :=
  ite_eq_right hk.not_ge

@[simp]
theorem sftFuture_sftTwoSidedSplice (h : z.val 0 = y.val 0) :
    sftFuture (sftTwoSidedSplice z y h) = y :=
  sftFuture_eq_iff.2 (sftTwoSidedSplice_apply_natCast h)

/-- Splicing the past of `z` to the future of `z` gives back `z`. -/
@[simp]
theorem sftTwoSidedSplice_sftFuture (h : z.val 0 = (sftFuture z).val 0) :
    sftTwoSidedSplice z (sftFuture z) h = z :=
  Subtype.ext <| funext fun k ↦ by
    rcases lt_or_ge k 0 with hk | hk
    · exact sftTwoSidedSplice_apply_of_neg h hk
    · lift k to ℕ using hk
      rw [sftTwoSidedSplice_apply_natCast, sftFuture_apply]

/-- A point of the one-sided subshift is the future of a point of the two-sided one if and only if
its first symbol is the symbol at `0` of a point of the two-sided one. -/
theorem mem_range_sftFuture_iff : y ∈ range sftFuture ↔ ∃ z : sftTwoSided A, z.val 0 = y.val 0 :=
  ⟨fun ⟨z, hz⟩ ↦ ⟨z, sftFuture_eq_iff.1 hz 0⟩, fun ⟨_, hz⟩ ↦ ⟨_, sftFuture_sftTwoSidedSplice hz⟩⟩

/-- **Choice of a past for every symbol.** There is a continuous map `s` from the one-sided to the
two-sided subshift of finite type such that `s y` has the future `y` whenever `y` is the future of
some point, and whose value at `y` has a past that depends only on the symbol `y 0`: if `y` and `y'`
agree on the first `m > 0` coordinates, then `s y` and `s y'` agree at every coordinate below
`m`. -/
theorem exists_continuous_sftFuture_section [TopologicalSpace α] [DiscreteTopology α]
    [Nonempty (sftTwoSided A)] : ∃ s : sftOneSided A → sftTwoSided A, Continuous s ∧
      (∀ x : sftTwoSided A, sftFuture (s (sftFuture x)) = sftFuture x) ∧
      ∀ (m : ℕ) (y y' : sftOneSided A), 0 < m → (∀ k < m, y.val k = y'.val k) →
        ∀ k : ℤ, k < m → (s y).val k = (s y').val k := by
  classical
  -- `q a` has the symbol `a` at the coordinate `0`, if there is such a point.
  let q : α → sftTwoSided A := invFun fun z ↦ z.val 0
  have hq (z : sftTwoSided A) : (q (z.val 0)).val 0 = z.val 0 :=
    invFun_eq (f := fun z : sftTwoSided A ↦ z.val 0) ⟨z, rfl⟩
  let s (y : sftOneSided A) : sftTwoSided A :=
    if h : (q (y.val 0)).val 0 = y.val 0 then sftTwoSidedSplice (q (y.val 0)) y h else q (y.val 0)
  have hs (m : ℕ) (y y' : sftOneSided A) (hm : 0 < m) (hy : ∀ k < m, y.val k = y'.val k) (k : ℤ)
      (hk : k < m) : (s y).val k = (s y').val k := by
    have h0 := hy 0 hm
    by_cases h : (q (y.val 0)).val 0 = y.val 0
    · have h' : (q (y'.val 0)).val 0 = y'.val 0 := by rwa [← h0]
      simp only [s, h, h', ↓reduceDIte]
      rcases lt_or_ge k 0 with hk₀ | hk₀
      · rw [sftTwoSidedSplice_apply_of_neg h hk₀, sftTwoSidedSplice_apply_of_neg h' hk₀, h0]
      · lift k to ℕ using hk₀
        simpa using hy k (by exact_mod_cast hk)
    · have h' : ¬ (q (y'.val 0)).val 0 = y'.val 0 := by rwa [← h0]
      simp only [s, h', ↓reduceDIte, h0]
  refine ⟨s, ?_, fun x ↦ ?_, hs⟩
  · refine continuous_induced_rng.2 <| continuous_pi fun k ↦
      continuous_iff_continuousAt.2 fun y ↦ ?_
    -- The coordinate `k` of `s y` depends only on the first `k + 1` coordinates of `y`.
    have hagree : ∀ᶠ y' : sftOneSided A in 𝓝 y, ∀ i ∈ Finset.range (k.toNat + 1),
        y'.val i = y.val i := (Finset.eventually_all _).2 fun i _ ↦
      ((continuous_apply i).comp continuous_subtypeVal).continuousAt.eventually_mem
        ((isOpen_discrete {y.val i}).mem_nhds rfl)
    exact tendsto_const_nhds.congr' <| hagree.mono fun y' hy' ↦
      (hs _ y' y (Nat.succ_pos _) (fun i hi ↦ hy' i (Finset.mem_range.2 hi)) k (by omega)).symm
  · have h : (q ((sftFuture x).val 0)).val 0 = (sftFuture x).val 0 := by simpa using hq x
    simp only [s, h, ↓reduceDIte, sftFuture_sftTwoSidedSplice]

/-- If every symbol has a predecessor, every point of the one-sided subshift is the future of a
point of the two-sided one. -/
theorem sftFuture_surjective (hcol : ∀ j, ∃ i, A i j) : Surjective (sftFuture (A := A)) := fun y ↦
  let ⟨x, hx, hxy⟩ := exists_mem_sftTwoSided_restrictNat_eq hcol 0 y.property
  ⟨⟨x, hx⟩, Subtype.ext hxy⟩

end TauCeti
