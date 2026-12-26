/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.WanderingSet
public import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Checks for wandering open sets

* `(0, 1)` is a wandering domain of the translation `x ↦ x + 1` of `ℝ`, and `(1, 2)` is one of the
  doubling map `x ↦ 2 * x`. No open set containing the fixed point `0` is wandering for the
  doubling map.
* A rotation of a circle has no nonempty wandering open set, whatever the angle.
* Testing the first image alone is not enough: the rotation of the circle of length `1` by `1/2`
  moves the arc `(0, 1/4)` off itself, and its square is the identity.
* The images of a wandering open set need not be pairwise disjoint: `(-2, -1)` is a wandering domain
  of `x ↦ |x|`, all of whose images are `(1, 2)`. No open set containing `-3/2` has pairwise
  disjoint images, although `-3/2` is not non-wandering.
-/

open Set Function MeasureTheory

public section

namespace TauCeti.Examples.WanderingSet

/-- The interval `(0, 1)` is a wandering domain of the translation `x ↦ x + 1` of the line. -/
theorem isWanderingDomain_add_one : IsWanderingDomain (· + 1 : ℝ → ℝ) (Ioo 0 1) where
  toIsWanderingOpen := isWanderingOpen_iff_forall_iterate_notMem.2 ⟨isOpen_Ioo, fun n hn x hx h ↦ by
    rw [add_right_iterate_apply, nsmul_eq_mul, mul_one] at h
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith [hx.1, h.2]⟩
  isConnected := isConnected_Ioo one_pos

/-- The interval `(1, 2)` is a wandering domain of the doubling map of the line. -/
theorem isWanderingDomain_two_mul : IsWanderingDomain (2 * · : ℝ → ℝ) (Ioo 1 2) where
  toIsWanderingOpen := isWanderingOpen_iff_forall_iterate_notMem.2 ⟨isOpen_Ioo, fun n hn x hx h ↦ by
    rw [mul_left_iterate_apply] at h
    have : (2 : ℝ) ≤ 2 ^ n := le_self_pow₀ one_le_two hn.ne'
    nlinarith [hx.1, h.2]⟩
  isConnected := isConnected_Ioo one_lt_two

/-- No open set containing the fixed point `0` is wandering for the doubling map. -/
theorem not_isWanderingOpen_two_mul {U : Set ℝ} (hU : (0 : ℝ) ∈ U) :
    ¬ IsWanderingOpen (2 * · : ℝ → ℝ) U := fun h ↦
  disjoint_left.1 h.disjoint_nonwanderingSet hU (IsFixedPt.mem_nonwanderingSet (mul_zero 2))

/-- A rotation of a circle, by any angle, has no nonempty wandering open set. -/
theorem eq_empty_of_isWanderingOpen_rotation {p : ℝ} [Fact (0 < p)] (α : AddCircle p)
    {U : Set (AddCircle p)} (hU : IsWanderingOpen (· + α) U) : U = ∅ :=
  nonwanderingSet_eq_univ_iff.1
    (measurePreserving_add_right volume α).nonwanderingSet_eq_univ U hU

/-- **The first image alone does not decide wandering.** The rotation of the circle of length `1`
by `1/2` moves the open arc `(0, 1/4)` off itself, but the arc is not wandering. -/
theorem disjoint_image_and_not_isWanderingOpen_rotation_half :
    let f : AddCircle (1 : ℝ) → AddCircle (1 : ℝ) := (· + ((1 / 2 : ℝ) : AddCircle (1 : ℝ)))
    let U : Set (AddCircle (1 : ℝ)) := ((↑) : ℝ → AddCircle (1 : ℝ)) '' Ioo 0 (1 / 4)
    IsOpen U ∧ Disjoint (f '' U) U ∧ f^[2] '' U = U ∧ ¬ IsWanderingOpen f U := by
  intro f U
  have hne : U.Nonempty := (nonempty_Ioo.2 (by norm_num)).image _
  have hf : f^[2] = id := by
    ext x
    have h : ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) + ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) = 0 := by
      rw [← AddCircle.coe_add, add_halves, AddCircle.coe_period]
    simp only [f, iterate_succ_apply', iterate_zero, id_eq, add_assoc, h, add_zero]
  refine ⟨QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo, ?_, by rw [hf, image_id], fun h ↦
    hne.ne_empty (eq_empty_of_isWanderingOpen_rotation _ h)⟩
  rw [disjoint_left]
  rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩ ⟨y, hy, hxy⟩
  have h := (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1 : ℝ)) (a := 0)
    ⟨by linarith [hy.1], by linarith [hy.2]⟩ ⟨by linarith [hx.1], by linarith [hx.2]⟩).1
    (hxy.trans (AddCircle.coe_add 1 x (1 / 2)).symm)
  linarith [hx.1, hy.2]

/-- The images of an interval of negative numbers under the iterates of the absolute value. -/
theorem image_iterate_abs_Ioo {n : ℕ} (hn : 0 < n) :
    (|·| : ℝ → ℝ)^[n] '' Ioo (-2) (-1) = Ioo 1 2 := by
  have h : ∀ x : ℝ, (|·| : ℝ → ℝ)^[n] x = |x| := by
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ n _ ih => simp [iterate_succ_apply', ih]
  ext y
  simp only [h, mem_image, mem_Ioo]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [abs_of_neg (by linarith)]
    constructor <;> linarith
  · exact fun hy ↦ ⟨-y, by constructor <;> linarith, by rw [abs_neg, abs_of_pos (by linarith)]⟩

/-- **The images of a wandering domain can coincide.** The interval `(-2, -1)` is a wandering domain
of `x ↦ |x|`, although by `image_iterate_abs_Ioo` all its images are `(1, 2)`. -/
theorem isWanderingDomain_abs : IsWanderingDomain (|·| : ℝ → ℝ) (Ioo (-2) (-1)) where
  isOpen := isOpen_Ioo
  disjoint_image_iterate n hn := by
    rw [image_iterate_abs_Ioo hn, disjoint_left]
    intro x hx hx'
    linarith [hx.1, hx'.2]
  isConnected := isConnected_Ioo (by norm_num)

/-- The point `-3/2` is not non-wandering for `x ↦ |x|`. -/
theorem notMem_nonwanderingSet_abs : (-3 / 2 : ℝ) ∉ nonwanderingSet (|·| : ℝ → ℝ) :=
  notMem_nonwanderingSet_iff.2 ⟨_, isWanderingDomain_abs.toIsWanderingOpen, by norm_num⟩

/-- No set containing `-3/2` has pairwise disjoint images under the iterates of `x ↦ |x|`. -/
theorem not_pairwise_disjoint_image_iterate_abs {W : Set ℝ} (hW : (-3 / 2 : ℝ) ∈ W) :
    ¬ Pairwise (Disjoint on fun n : ℕ ↦ (|·| : ℝ → ℝ)^[n] '' W) := fun h ↦
  disjoint_left.1 (h one_lt_two.ne) (mem_image_of_mem _ hW)
    ⟨_, hW, abs_abs _⟩

end TauCeti.Examples.WanderingSet
