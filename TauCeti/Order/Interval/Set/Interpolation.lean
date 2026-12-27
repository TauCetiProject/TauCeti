/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Bounds.Basic
public import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Group.OrderIso
import Mathlib.Algebra.Order.GroupWithZero.OrderIso
import Mathlib.Data.Nat.Order.Lemmas
import Mathlib.Order.Interval.Set.LinearOrder
import Mathlib.Order.Interval.Set.OrderIso
import TauCeti.Order.Hom.Basic
import TauCeti.Order.Hom.Set

/-!
# Interpolating decreasing sequences by an order isomorphism

Two strictly decreasing sequences with the same initial value and the same infimum cut
an interval into corresponding half-open pieces. Order isomorphisms between these pieces
glue to an order isomorphism of the whole line, fixed outside the interval. Over an ordered
field one can take the affine interpolant on each piece. For radial coordinates this allows
infinitely many changes of scale accumulating at the origin.
-/

public section

open Set

variable {α : Type*} [LinearOrder α] {x y : ℕ → α} {a : α}

/-- A point above the infimum and at most the initial value lies in a consecutive band. -/
theorem IsGLB.exists_mem_Ioc_succ (hx : IsGLB (range x) a) {t : α}
    (ht : t ∈ Ioc a (x 0)) : ∃ n, t ∈ Ioc (x (n + 1)) (x n) := by
  obtain ⟨_, ⟨k, rfl⟩, _, hk⟩ := hx.exists_between ht.1
  obtain ⟨n, hn, hn'⟩ := Nat.exists_not_and_succ_of_not_zero_of_exists
    (p := fun n ↦ x n < t) ht.2.not_gt ⟨k, hk⟩
  exact ⟨n, hn', not_lt.mp hn⟩

namespace StrictAnti

-- Index each point by the set of grid entries strictly below it. The two exterior
-- fibres have indices ∅ and univ, and each intermediate fibre has index Ioi n.
private theorem preimage_Ioi_eq_Ioc (hx : StrictAnti x) (n : ℕ) :
    (fun t ↦ {i | x i < t}) ⁻¹' {Ioi n} = Ioc (x (n + 1)) (x n) := by
  ext t
  simp only [mem_preimage, mem_singleton_iff, Set.ext_iff, mem_ofPred_eq, mem_Ioi]
  constructor
  · intro h
    exact ⟨(h _).mpr (Nat.lt_succ_self n), le_of_not_gt fun ht ↦ lt_irrefl n ((h n).mp ht)⟩
  · intro ht i
    exact ⟨fun hi ↦ hx.lt_iff_gt.mp (hi.trans_le ht.2),
      fun hi ↦ (hx.antitone hi).trans_lt ht.1⟩

private theorem exterior_fibre_subset (hx : StrictAnti x) (hy : StrictAnti y)
    (lx : IsGLB (range x) a) (ly : IsGLB (range y) a) (h₀ : x 0 = y 0)
    {s : Set ℕ} (hs : s ∉ range Ioi) :
    (fun t ↦ {i | x i < t}) ⁻¹' {s} ⊆ (fun t ↦ {i | y i < t}) ⁻¹' {s} := by
  intro t ht
  have heq : {i | x i < t} = s := ht
  suffices {i | y i < t} = {i | x i < t} from this.trans heq
  rcases le_or_gt t a with h | h
  · ext i
    simp [not_lt_of_ge (h.trans (lx.1 (mem_range_self i))),
      not_lt_of_ge (h.trans (ly.1 (mem_range_self i)))]
  rcases le_or_gt t (x 0) with h' | h'
  · obtain ⟨n, hn⟩ := lx.exists_mem_Ioc_succ ⟨h, h'⟩
    rw [← hx.preimage_Ioi_eq_Ioc] at hn
    exact (hs ⟨n, Eq.trans (Eq.symm hn) heq⟩).elim
  · ext i
    simp [(hx.antitone (Nat.zero_le i)).trans_lt h',
      (hy.antitone (Nat.zero_le i)).trans_lt (h₀.symm.trans_lt h')]

/-- Glue strictly increasing maps taking consecutive intervals onto the corresponding
intervals of another sequence with the same initial value and infimum. -/
theorem exists_orderIso_eqOn_Ioc (hx : StrictAnti x)
    (lx : IsGLB (range x) a) (ly : IsGLB (range y) a) (h₀ : x 0 = y 0)
    (e : ℕ → α → α) (hmono : ∀ n, StrictMonoOn (e n) (Ioc (x (n + 1)) (x n)))
    (himg : ∀ n, e n '' Ioc (x (n + 1)) (x n) = Ioc (y (n + 1)) (y n)) :
    ∃ h : α ≃o α, EqOn h id (Ioo a (x 0))ᶜ ∧
      ∀ n, EqOn h (e n) (Ioc (x (n + 1)) (x n)) := by
  have hy : StrictAnti y := strictAnti_nat_of_succ_lt fun n ↦ by
    rw [← nonempty_Ioc, ← himg, image_nonempty, nonempty_Ioc]
    exact hx (Nat.lt_succ_self n)
  let p (z : ℕ → α) (t : α) := {i | z i < t}
  have hp (z : ℕ → α) : Monotone (p z) := fun _ _ h _ hi ↦ lt_of_lt_of_le hi h
  let f := Function.extend Ioi e (fun _ ↦ id)
  have hf (s : Set ℕ) : StrictMonoOn (f s) (p x ⁻¹' {s}) ∧
      f s '' (p x ⁻¹' {s}) = p y ⁻¹' {s} := by
    by_cases hs : s ∈ range Ioi
    · obtain ⟨n, rfl⟩ := hs
      simp only [f, Ioi_injective.extend_apply, p, hx.preimage_Ioi_eq_Ioc, hy.preimage_Ioi_eq_Ioc]
      exact ⟨hmono n, himg n⟩
    · unfold f
      rw [Function.extend_apply' _ _ _ hs, image_id]
      exact ⟨strictMono_id.strictMonoOn _, Subset.antisymm
        (hx.exterior_fibre_subset hy lx ly h₀ hs) (hy.exterior_fibre_subset hx ly lx h₀.symm hs)⟩
  let E (s : Set ℕ) := ((hf s).1.orderIso _ _).trans (Set.orderIsoOfEq _ _ (hf s).2)
  let h := OrderIso.ofPreimageEquiv (hp x) (hp y) E
  have he {t : α} {s : Set ℕ} (ht : p x t = s) : h t = f s t := by
    unfold h
    rw [OrderIso.ofPreimageEquiv_apply_of_eq (hp x) (hp y) E ht]
    simp [E]
  have hpiece (n : ℕ) : EqOn h (e n) (Ioc (x (n + 1)) (x n)) := by
    rw [← hx.preimage_Ioi_eq_Ioc]
    intro t ht
    exact (he (s := Ioi n) ht).trans (congrFun (Ioi_injective.extend_apply e _ n) t)
  refine ⟨h, ?_, hpiece⟩
  intro t ht
  by_cases htop : t = x 0
  · subst t
    have him := (hpiece 0).image_eq.trans (himg 0)
    rw [OrderIso.image_Ioc] at him
    exact ((Ioc_eq_Ioc_iff (.inr (hy zero_lt_one))).mp him).2.trans h₀.symm
  have hs : p x t ∉ range Ioi := by
    rintro ⟨n, hn⟩
    have hm : t ∈ Ioc (x (n + 1)) (x n) := by
      rw [← hx.preimage_Ioi_eq_Ioc]
      exact hn.symm
    exact ht ⟨(lx.1 (mem_range_self _)).trans_lt hm.1,
      (hm.2.trans (hx.antitone (Nat.zero_le n))).lt_of_ne htop⟩
  exact (he rfl).trans (congrFun (Function.extend_apply' e (fun _ ↦ id) _ hs) t)

/-- Piecewise affine interpolation of two strictly decreasing sequences with a common
initial value and infimum. The interpolant fixes both endpoints and everything outside. -/
theorem exists_orderIso_interpolate {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {u v : ℕ → K} {b : K}
    (hu : StrictAnti u) (hv : StrictAnti v) (lu : IsGLB (range u) b)
    (lv : IsGLB (range v) b) (h₀ : u 0 = v 0) :
    ∃ h : K ≃o K, EqOn h id (Ioo b (u 0))ᶜ ∧ (∀ n, h (u n) = v n) ∧
      ∀ n, ∀ t ∈ Icc (u (n + 1)) (u n),
        h t = (t - u (n + 1)) * ((v n - v (n + 1)) / (u n - u (n + 1))) + v (n + 1) := by
  let m (n : ℕ) := (v n - v (n + 1)) / (u n - u (n + 1))
  have du (n : ℕ) := sub_pos.mpr (hu (Nat.lt_succ_self n))
  have hm (n : ℕ) : 0 < m n := div_pos (sub_pos.mpr (hv (Nat.lt_succ_self n))) (du n)
  let e (n : ℕ) := ((OrderIso.subRight (u (n + 1))).trans
    (OrderIso.mulRight₀ (m n) (hm n))).trans (OrderIso.addRight (v (n + 1)))
  have he (n : ℕ) (t : K) : e n t =
      (t - u (n + 1)) * ((v n - v (n + 1)) / (u n - u (n + 1))) + v (n + 1) := by
    simp [e, m]
  have hl (n : ℕ) : e n (u (n + 1)) = v (n + 1) := by simp [he]
  have hr (n : ℕ) : e n (u n) = v n := by
    rw [he, mul_div_cancel₀ _ (du n).ne', sub_add_cancel]
  obtain ⟨h, hfix, hpiece⟩ := hu.exists_orderIso_eqOn_Ioc lu lv h₀ (fun n ↦ e n)
    (fun n ↦ (e n).strictMono.strictMonoOn _) (fun n ↦ by rw [OrderIso.image_Ioc, hl, hr])
  have hgrid (n : ℕ) : h (u n) = v n :=
    (hpiece n ⟨hu (Nat.lt_succ_self n), le_rfl⟩).trans (hr n)
  refine ⟨h, hfix, hgrid, fun n t ht ↦ ?_⟩
  rw [← he n t]
  rcases ht.1.eq_or_lt with rfl | hlt
  · exact (hgrid _).trans (hl n).symm
  · exact hpiece n ⟨hlt, ht.2⟩

end StrictAnti
