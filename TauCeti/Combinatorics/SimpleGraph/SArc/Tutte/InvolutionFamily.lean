/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.GroupTheory.Subgroup.Simple
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring

/-!
# Commutator reduction for Tutte's involution family

Given a `ℤ`-indexed family of involutions `a : ℤ → Γ` shifted by conjugation by `h : Γ`
satisfying the commutator containment and minimal non-commuting gap `m` arising from a cubic
`s`-arc-regular graph with `s ≥ 6`, this file proves that `m = 4`, `s = 7`, and
`a 0 * a 4 * a 0 * a 4 = a 2`.

## Main results

* `SimpleGraph.TutteInvFamily`: the axiomatized involution family.
* `SimpleGraph.TutteInvFamily.eq_four_and_seven`: forces `m = 4` and `s = 7`.
-/

public section

namespace SimpleGraph

/-! ### Section 3: Pure group-theoretic commutator reduction -/

/-- A `ℤ`-indexed family of involutions shifted by `h` with commutator containment and minimal
non-commuting gap `m`. -/
structure TutteInvFamily (Γ : Type*) [Group Γ] (s m : ℕ) where
  /-- The `ℤ`-indexed family of involutions. -/
  a : ℤ → Γ
  /-- The shifting element conjugating `a k` to `a (k + 1)`. -/
  h : Γ
  h_conj : ∀ k : ℤ, h * a k * h⁻¹ = a (k + 1)
  sq : ∀ k, a k * a k = 1
  hm_ge : 2 ≤ m
  hm_le : m + 3 ≤ s
  h2m : 2 * m ≤ s + 1
  comm_lt : ∀ i j : ℤ, |i - j| < m → a i * a j = a j * a i
  comm_m_ne : a 0 * a m ≠ a m * a 0
  comm_mem : ∀ (k : ℤ) (j : ℕ), 1 ≤ j → j + 2 ≤ s →
    a k * a (k + j) * a k * a (k + j) ∈
      Subgroup.closure (a '' Set.Icc (k + 1) (k + j - 1))

namespace TutteInvFamily

variable {Γ : Type*} [Group Γ] {s m : ℕ} (F : TutteInvFamily Γ s m)

/-- The commutator `a k * a (k + m) * a k * a (k + m)`. -/
def c (k : ℤ) : Γ := F.a k * F.a (k + m) * F.a k * F.a (k + m)

/-- Explicit formula for `c 0`. -/
theorem c_zero_eq : F.c 0 = F.a 0 * F.a m * F.a 0 * F.a m := by
  simp [c]

private theorem inv_a (k : ℤ) : (F.a k)⁻¹ = F.a k :=
  inv_eq_of_mul_eq_one_right (F.sq k)

private theorem h_inv_conj (k : ℤ) : F.h⁻¹ * F.a k * F.h = F.a (k - 1) := by
  have := F.h_conj (k - 1)
  have hk : k - 1 + 1 = k := by ring
  rw [hk] at this
  calc F.h⁻¹ * F.a k * F.h = F.h⁻¹ * (F.h * F.a (k - 1) * F.h⁻¹) * F.h := by rw [this]
    _ = F.a (k - 1) := by group

private theorem zpow_h_conj (n k : ℤ) : F.h ^ n * F.a k * (F.h ^ n)⁻¹ = F.a (k + n) := by
  induction n using Int.induction_on generalizing k with
  | zero => simp
  | succ n ih =>
    rw [zpow_add, zpow_one, mul_inv_rev]
    calc F.h ^ (n : ℤ) * F.h * F.a k * (F.h⁻¹ * (F.h ^ (n : ℤ))⁻¹)
        = F.h ^ (n : ℤ) * (F.h * F.a k * F.h⁻¹) * (F.h ^ (n : ℤ))⁻¹ := by group
      _ = F.h ^ (n : ℤ) * F.a (k + 1) * (F.h ^ (n : ℤ))⁻¹ := by rw [F.h_conj]
      _ = F.a (k + 1 + n) := by rw [ih]
      _ = F.a (k + ((n : ℤ) + 1)) := by ring_nf
  | pred n ih =>
    rw [zpow_sub, zpow_one, mul_inv_rev, inv_inv]
    calc F.h ^ (-(n : ℤ)) * F.h⁻¹ * F.a k * (F.h * (F.h ^ (-(n : ℤ)))⁻¹)
        = F.h ^ (-(n : ℤ)) * (F.h⁻¹ * F.a k * F.h) * (F.h ^ (-(n : ℤ)))⁻¹ := by group
      _ = F.h ^ (-(n : ℤ)) * F.a (k - 1) * (F.h ^ (-(n : ℤ)))⁻¹ := by rw [F.h_inv_conj]
      _ = F.a (k - 1 + -(n : ℤ)) := by rw [ih]
      _ = F.a (k + (-(n : ℤ) - 1)) := by ring_nf

private theorem zpow_h_conj_c (n k : ℤ) : F.h ^ n * F.c k * (F.h ^ n)⁻¹ = F.c (k + n) := by
  have ha1 := F.zpow_h_conj n k
  have ha2 := F.zpow_h_conj n (k + m)
  rw [show k + m + n = k + n + m by ring] at ha2
  set g := F.h ^ n
  calc g * F.c k * g⁻¹
      = (g * F.a k * g⁻¹) * (g * F.a (k + m) * g⁻¹) *
        (g * F.a k * g⁻¹) * (g * F.a (k + m) * g⁻¹) := by
          simp only [c]; group
    _ = F.c (k + n) := by rw [ha1, ha2]; rfl

private theorem c_ne_one (k : ℤ) : F.c k ≠ 1 := by
  intro hc
  have h0 : F.c 0 = 1 := by
    have h1 := F.zpow_h_conj_c (-k) k
    rw [show k + -k = 0 by ring, hc, mul_one, mul_inv_cancel] at h1
    exact h1.symm
  apply F.comm_m_ne
  have hmul := congrArg (fun g => g * F.a m * F.a 0) h0
  simp only [c, zero_add, one_mul, mul_assoc] at hmul
  rw [← mul_assoc (F.a m) (F.a m), F.sq m, one_mul, F.sq 0, mul_one] at hmul
  exact hmul

private theorem comm_closure {l r : ℤ} {x : Γ}
    (hx : ∀ i ∈ Set.Icc l r, x * F.a i = F.a i * x)
    {g : Γ} (hg : g ∈ Subgroup.closure (F.a '' Set.Icc l r)) : x * g = g * x := by
  refine Subgroup.closure_induction (p := fun g _ => x * g = g * x) ?_ ?_ ?_ ?_ hg
  · rintro _ ⟨i, hi, rfl⟩; exact hx i hi
  · simp
  · intro u v _ _ hu hv
    calc x * (u * v) = (x * u) * v := by group
      _ = u * (x * v) := by rw [hu]; group
      _ = u * v * x := by rw [hv]; group
  · intro u _ hu
    calc x * u⁻¹ = u⁻¹ * (u * x) * u⁻¹ := by group
      _ = u⁻¹ * (x * u) * u⁻¹ := by rw [hu]
      _ = u⁻¹ * x := by group

private def toggle (k : ℤ) : List ℤ → List ℤ
  | [] => [k]
  | x :: xs => if k < x then k :: x :: xs else if k = x then xs else x :: toggle k xs

private theorem mem_toggle_subset {k y : ℤ} {L : List ℤ} (hy : y ∈ toggle k L) :
    y = k ∨ y ∈ L := by
  induction L with
  | nil => simpa [toggle] using hy
  | cons x xs ih =>
    simp only [toggle] at hy
    split_ifs at hy with h1 h2
    · rcases List.mem_cons.1 hy with rfl | hy'; exacts [Or.inl rfl, Or.inr hy']
    · exact Or.inr (List.mem_cons_of_mem x hy)
    · rcases List.mem_cons.1 hy with rfl | hy'
      · exact Or.inr (List.mem_cons_self ..)
      · rcases ih hy' with rfl | h; exacts [Or.inl rfl, Or.inr (List.mem_cons_of_mem x h)]

private theorem pairwise_toggle {k : ℤ} {L : List ℤ} (hL : L.Pairwise (· < ·)) :
    (toggle k L).Pairwise (· < ·) := by
  induction L with
  | nil => simp [toggle]
  | cons x xs ih =>
    simp only [toggle]
    obtain ⟨hx, hxs⟩ := List.pairwise_cons.1 hL
    split_ifs with h1 h2
    · exact List.pairwise_cons.2 ⟨fun y hy => by
        rcases List.mem_cons.1 hy with rfl | hy'; exacts [h1, h1.trans (hx y hy')], hL⟩
    · exact hxs
    · refine List.pairwise_cons.2 ⟨fun y hy => ?_, ih hxs⟩
      rcases mem_toggle_subset hy with rfl | hy'
      · omega
      · exact hx y hy'

private theorem mem_toggle_iff {k y : ℤ} {L : List ℤ} (hL : L.Pairwise (· < ·)) :
    y ∈ toggle k L ↔ (y ∈ L ∧ y ≠ k) ∨ (y = k ∧ k ∉ L) := by
  induction L with
  | nil => simp [toggle]
  | cons x xs ih =>
    obtain ⟨hx, hxs⟩ := List.pairwise_cons.1 hL
    simp only [toggle]
    split_ifs with h1 h2
    · simp only [List.mem_cons]
      have hk : k ∉ xs := fun h => absurd (hx k h) (by omega)
      constructor
      · rintro (rfl | rfl | hy)
        · exact Or.inr ⟨rfl, by simp [ne_of_lt h1, hk]⟩
        · exact Or.inl ⟨Or.inl rfl, ne_of_gt h1⟩
        · exact Or.inl ⟨Or.inr hy, ne_of_gt (h1.trans (hx y hy))⟩
      · rintro (⟨rfl | hy, -⟩ | ⟨rfl, -⟩)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr hy)
        · exact Or.inl rfl
    · subst h2
      have hk : k ∉ xs := fun h => absurd (hx k h) (by omega)
      constructor
      · intro hy; exact Or.inl ⟨List.mem_cons_of_mem k hy, fun h => hk (h ▸ hy)⟩
      · rintro (⟨hy, hne⟩ | ⟨rfl, hnot⟩)
        · rcases List.mem_cons.1 hy with rfl | hy'; exacts [absurd rfl hne, hy']
        · exact absurd (List.mem_cons_self ..) hnot
    · simp only [List.mem_cons, ih hxs]
      have hxk : x ≠ k := fun h => h2 h.symm
      constructor
      · rintro (rfl | ⟨hy, hne⟩ | ⟨rfl, hnot⟩)
        · exact Or.inl ⟨Or.inl rfl, hxk⟩
        · exact Or.inl ⟨Or.inr hy, hne⟩
        · exact Or.inr ⟨rfl, by simp [Ne.symm hxk, hnot]⟩
      · rintro (⟨rfl | hy, hne⟩ | ⟨rfl, hnot⟩)
        · exact Or.inl rfl
        · exact Or.inr (Or.inl ⟨hy, hne⟩)
        · exact Or.inr (Or.inr ⟨rfl, fun h => hnot (Or.inr h)⟩)

private theorem prod_toggle {l r k : ℤ} (hlr : r - l < m) (hk : k ∈ Set.Icc l r)
    {L : List ℤ} (hL : ∀ i ∈ L, i ∈ Set.Icc l r) :
    ((toggle k L).map F.a).prod = F.a k * (L.map F.a).prod := by
  induction L with
  | nil => simp [toggle]
  | cons x xs ih =>
    simp only [toggle]
    split_ifs with h1 h2
    · simp
    · subst h2; simp [← mul_assoc, F.sq]
    · have hx : x ∈ Set.Icc l r := hL x (List.mem_cons_self ..)
      have hcomm : F.a k * F.a x = F.a x * F.a k := by
        apply F.comm_lt; rw [abs_lt]
        have := hk.1; have := hk.2; have := hx.1; have := hx.2; omega
      simp only [List.map_cons, List.prod_cons,
        ih (fun i hi => hL i (List.mem_cons_of_mem x hi))]
      calc F.a x * (F.a k * (xs.map F.a).prod)
          = (F.a x * F.a k) * (xs.map F.a).prod := by group
        _ = (F.a k * F.a x) * (xs.map F.a).prod := by rw [← hcomm]
        _ = F.a k * (F.a x * (xs.map F.a).prod) := by group

private theorem closure_sq_eq_one {l r : ℤ} (hlr : r - l < m)
    {g : Γ} (hg : g ∈ Subgroup.closure (F.a '' Set.Icc l r)) : g * g = 1 := by
  have hab : ∀ u ∈ Subgroup.closure (F.a '' Set.Icc l r),
      ∀ v ∈ Subgroup.closure (F.a '' Set.Icc l r), u * v = v * u := fun u hu v hv =>
    F.comm_closure (fun i hi => (F.comm_closure (fun j hj => by
      apply F.comm_lt; rw [abs_lt]
      have := hi.1; have := hi.2; have := hj.1; have := hj.2; omega) hu).symm) hv
  refine Subgroup.closure_induction (p := fun g _ => g * g = 1) ?_ ?_ ?_ ?_ hg
  · rintro _ ⟨i, -, rfl⟩; exact F.sq i
  · simp
  · intro u v hu hv hsq_u hsq_v
    calc u * v * (u * v) = u * (v * u) * v := by group
      _ = u * (u * v) * v := by rw [hab v hv u hu]
      _ = (u * u) * (v * v) := by group
      _ = 1 := by rw [hsq_u, hsq_v, mul_one]
  · intro u _ hsq_u
    have : u⁻¹ = u := inv_eq_of_mul_eq_one_right hsq_u
    rw [this, hsq_u]

private theorem exists_word_of_mem_closure {l r : ℤ} (hlr : r - l < m)
    {g : Γ} (hg : g ∈ Subgroup.closure (F.a '' Set.Icc l r)) :
    ∃ L : List ℤ, L.Pairwise (· < ·) ∧ (∀ i ∈ L, i ∈ Set.Icc l r) ∧ g = (L.map F.a).prod := by
  refine Subgroup.closure_induction
    (p := fun g _ => ∃ L : List ℤ, L.Pairwise (· < ·) ∧
      (∀ i ∈ L, i ∈ Set.Icc l r) ∧ g = (L.map F.a).prod) ?_ ?_ ?_ ?_ hg
  · rintro _ ⟨i, hi, rfl⟩; exact ⟨[i], by simp, by simpa using hi, by simp⟩
  · exact ⟨[], by simp, by simp, by simp⟩
  · rintro u v hu hv ⟨Lu, hLu_p, hLu_m, rfl⟩ ⟨Lv, hLv_p, hLv_m, rfl⟩
    clear hg hu hv
    induction Lu with
    | nil => exact ⟨Lv, hLv_p, hLv_m, by simp⟩
    | cons x xs ih =>
      obtain ⟨L', hL'_p, hL'_m, hL'_eq⟩ :=
        ih (List.pairwise_cons.1 hLu_p).2 (fun i hi => hLu_m i (List.mem_cons_of_mem x hi))
      have hx : x ∈ Set.Icc l r := hLu_m x (List.mem_cons_self ..)
      refine ⟨toggle x L', pairwise_toggle hL'_p, fun y hy => ?_, ?_⟩
      · rcases (mem_toggle_iff hL'_p).1 hy with ⟨hy', -⟩ | ⟨rfl, -⟩
        exacts [hL'_m y hy', hx]
      · rw [F.prod_toggle hlr hx hL'_m, ← hL'_eq]; simp [mul_assoc]
  · rintro u hu ⟨L, hLp, hLm, rfl⟩
    exact ⟨L, hLp, hLm, inv_eq_of_mul_eq_one_right (F.closure_sq_eq_one hlr hu)⟩

private theorem prod_mem_closure {l r : ℤ} {L : List ℤ} (hL : ∀ i ∈ L, i ∈ Set.Icc l r) :
    (L.map F.a).prod ∈ Subgroup.closure (F.a '' Set.Icc l r) := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.prod_cons]
    exact Subgroup.mul_mem _ (Subgroup.subset_closure ⟨x, hL x (List.mem_cons_self ..), rfl⟩)
      (ih fun i hi => hL i (List.mem_cons_of_mem x hi))

private theorem comm_conj_by_a {k : ℤ} {x : Γ}
    (hx : F.a k * x * F.a k = x) : F.a k * x = x * F.a k := by
  calc F.a k * x = (F.a k * x * F.a k) * F.a k := by rw [mul_assoc, F.sq, mul_one]
    _ = x * F.a k := by rw [hx]

private theorem not_mem_word_of_comm {l r k q : ℤ} (hlr : r - l < m)
    {L : List ℤ} (hLp : L.Pairwise (· < ·)) (hLm : ∀ i ∈ L, i ∈ Set.Icc l r)
    (hq : q ∈ Set.Icc l r) (hcomm : F.a k * (L.map F.a).prod = (L.map F.a).prod * F.a k)
    (hother : ∀ i ∈ L, i ≠ q → |k - i| < m) (hne : F.a k * F.a q ≠ F.a q * F.a k) :
    q ∉ L := by
  intro hq_in
  let L' := toggle q L
  have hL'_m : ∀ i ∈ L', i ∈ L ∧ i ≠ q := fun i hi => by
    rcases (mem_toggle_iff hLp).1 hi with h | ⟨rfl, hnot⟩
    · exact h
    · exact absurd hq_in hnot
  have hk_w : F.a k * (L'.map F.a).prod = (L'.map F.a).prod * F.a k := by
    have hw : (L'.map F.a).prod ∈ Subgroup.closure (F.a '' {i | i ∈ L ∧ i ≠ q}) := by
      suffices ∀ M : List ℤ, (∀ i ∈ M, i ∈ L ∧ i ≠ q) →
          (M.map F.a).prod ∈ Subgroup.closure (F.a '' {i | i ∈ L ∧ i ≠ q}) from this L' hL'_m
      intro M hM
      induction M with
      | nil => simp
      | cons x xs ih =>
        simp only [List.map_cons, List.prod_cons]
        exact Subgroup.mul_mem _
          (Subgroup.subset_closure ⟨x, hM x (List.mem_cons_self ..), rfl⟩)
          (ih (fun i hi => hM i (List.mem_cons_of_mem x hi)))
    refine Subgroup.closure_induction (p := fun g _ => F.a k * g = g * F.a k) ?_ ?_ ?_ ?_ hw
    · rintro _ ⟨i, ⟨hiL, hneq⟩, rfl⟩; exact F.comm_lt _ _ (hother i hiL hneq)
    · simp
    · intro u v _ _ hu hv
      calc F.a k * (u * v) = (F.a k * u) * v := by group
        _ = u * (F.a k * v) := by rw [hu]; group
        _ = u * v * F.a k := by rw [hv]; group
    · intro u _ hu
      calc F.a k * u⁻¹ = u⁻¹ * (u * F.a k) * u⁻¹ := by group
        _ = u⁻¹ * (F.a k * u) * u⁻¹ := by rw [hu]
        _ = u⁻¹ * F.a k := by group
  have hsplit : (L.map F.a).prod = F.a q * (L'.map F.a).prod := by
    have := F.prod_toggle hlr hq hLm
    calc (L.map F.a).prod = F.a q * (F.a q * (L.map F.a).prod) := by rw [← mul_assoc, F.sq, one_mul]
      _ = F.a q * (L'.map F.a).prod := by rw [this]
  apply hne
  have : F.a k * F.a q * (L'.map F.a).prod = F.a q * F.a k * (L'.map F.a).prod := by
    calc F.a k * F.a q * (L'.map F.a).prod = F.a k * (L.map F.a).prod := by rw [hsplit, mul_assoc]
      _ = (L.map F.a).prod * F.a k := hcomm
      _ = F.a q * ((L'.map F.a).prod * F.a k) := by rw [hsplit, mul_assoc]
      _ = F.a q * (F.a k * (L'.map F.a).prod) := by rw [← hk_w]
      _ = F.a q * F.a k * (L'.map F.a).prod := by rw [mul_assoc]
  exact mul_right_cancel this

private theorem comm_k_ne (k : ℤ) : F.a k * F.a (k + m) ≠ F.a (k + m) * F.a k := by
  intro heq
  apply F.c_ne_one k
  calc F.c k = F.a k * F.a (k + m) * F.a k * F.a (k + m) := rfl
    _ = (F.a (k + m) * F.a k) * F.a k * F.a (k + m) := by rw [heq]
    _ = F.a (k + m) * (F.a k * F.a k) * F.a (k + m) := by group
    _ = 1 := by rw [F.sq, mul_one, F.sq]

private theorem comm_zero_m_add_one_mem :
    F.a 0 * F.a (m + 1) * F.a 0 * F.a (m + 1) ∈ Subgroup.closure (F.a '' Set.Icc 2 (m - 1)) := by
  have hmg := F.hm_ge; have hml := F.hm_le
  set d := F.a 0 * F.a (m + 1) * F.a 0 * F.a (m + 1)
  have hd_mem : d ∈ Subgroup.closure (F.a '' Set.Icc 1 (m : ℤ)) := by
    simpa [d] using F.comm_mem 0 (m + 1) (by omega) (by omega)
  have hd_inv : d⁻¹ = d := inv_eq_of_mul_eq_one_right (F.closure_sq_eq_one (by omega) hd_mem)
  have hcomm_0d : F.a 0 * d = d * F.a 0 := F.comm_conj_by_a <| by
    calc F.a 0 * d * F.a 0 = F.a (m + 1) * F.a 0 * F.a (m + 1) * F.a 0 := by
            simp only [d, ← mul_assoc, F.sq, one_mul]
      _ = d⁻¹ := by simp only [d, mul_inv_rev, F.inv_a, mul_assoc]
      _ = d := hd_inv
  have hcomm_md : F.a (m + 1) * d = d * F.a (m + 1) := F.comm_conj_by_a <| by
    calc F.a (m + 1) * d * F.a (m + 1) = F.a (m + 1) * F.a 0 * F.a (m + 1) * F.a 0 := by
            simp only [d, mul_assoc, F.sq, mul_one]
      _ = d⁻¹ := by simp only [d, mul_inv_rev, F.inv_a, mul_assoc]
      _ = d := hd_inv
  obtain ⟨L, hLp, hLm, hd_eq⟩ := F.exists_word_of_mem_closure (l := 1) (r := m) (by omega) hd_mem
  have hm_not : (m : ℤ) ∉ L := F.not_mem_word_of_comm (by omega) hLp hLm ⟨by omega, le_rfl⟩
    (hd_eq ▸ hcomm_0d) (fun i hi hne => by
      rw [abs_lt]; obtain ⟨h1, h2⟩ := hLm i hi; omega) F.comm_m_ne
  have h1_not : (1 : ℤ) ∉ L := F.not_mem_word_of_comm (by omega) hLp hLm ⟨le_rfl, by omega⟩
    (hd_eq ▸ hcomm_md)
    (fun i hi hne => by
      rw [abs_lt]; obtain ⟨h1, h2⟩ := hLm i hi
      have hnem : i ≠ m := fun h => hm_not (h ▸ hi); omega)
    (fun h => F.comm_k_ne 1 (by simpa [add_comm] using h.symm))
  rw [hd_eq]
  refine F.prod_mem_closure fun i hi => ?_
  obtain ⟨h1, h2⟩ := hLm i hi
  exact ⟨by have : i ≠ 1 := fun h => h1_not (h ▸ hi); omega,
         by have : i ≠ m := fun h => hm_not (h ▸ hi); omega⟩

private theorem conj_c_by_comm_inv {k : ℤ} (hcomm_km : F.a k * F.a m = F.a m * F.a k)
    (hd_m : F.a m * (F.a 0 * F.a k * F.a 0 * F.a k) =
      (F.a 0 * F.a k * F.a 0 * F.a k) * F.a m)
    (hd_c0 : F.c 0 * (F.a 0 * F.a k * F.a 0 * F.a k) =
      (F.a 0 * F.a k * F.a 0 * F.a k) * F.c 0) :
    F.a k * F.c 0 * F.a k = F.c 0 := by
  set d := F.a 0 * F.a k * F.a 0 * F.a k
  have h1 : F.a k * F.a 0 * F.a k = F.a 0 * d := by
    simp only [d, ← mul_assoc, F.sq, one_mul]
  have h1_sq : (F.a 0 * d) * (F.a 0 * d) = 1 := by
    rw [← h1]
    calc F.a k * F.a 0 * F.a k * (F.a k * F.a 0 * F.a k)
        = F.a k * F.a 0 * (F.a k * F.a k) * F.a 0 * F.a k := by group
      _ = 1 := by rw [F.sq, mul_one, mul_assoc (F.a k) (F.a 0), F.sq, mul_one, F.sq]
  have h1_inv : F.a 0 * d = d⁻¹ * F.a 0 := by
    have := inv_eq_of_mul_eq_one_right h1_sq
    rw [mul_inv_rev, F.inv_a] at this
    exact this.symm
  have h2 : F.a k * F.a m * F.a k = F.a m := by rw [hcomm_km, mul_assoc, F.sq, mul_one]
  calc F.a k * F.c 0 * F.a k
      = (F.a k * F.a 0 * F.a k) * (F.a k * F.a m * F.a k) *
        (F.a k * F.a 0 * F.a k) * (F.a k * F.a m * F.a k) := by
          have hsq : ∀ x : Γ, F.a k * (F.a k * x) = x := fun x => by rw [← mul_assoc, F.sq, one_mul]
          simp only [c, zero_add, mul_assoc, hsq]
    _ = (F.a 0 * d) * F.a m * (F.a 0 * d) * F.a m := by rw [h1, h2]
    _ = (d⁻¹ * F.a 0) * F.a m * (F.a 0 * d) * F.a m := by rw [h1_inv]
    _ = d⁻¹ * F.a 0 * F.a m * F.a 0 * (d * F.a m) := by group
    _ = d⁻¹ * F.a 0 * F.a m * F.a 0 * (F.a m * d) := by rw [← hd_m]
    _ = d⁻¹ * (F.c 0 * d) := by simp [c, mul_assoc]
    _ = d⁻¹ * (d * F.c 0) := by rw [hd_c0]
    _ = F.c 0 := by group

private theorem c_zero_mem_inner :
    F.c 0 ∈ Subgroup.closure (F.a '' Set.Icc 2 (m - 2)) := by
  have hmg := F.hm_ge; have hml := F.hm_le
  have hc0_mem : F.c 0 ∈ Subgroup.closure (F.a '' Set.Icc 1 (m - 1)) := by
    simpa [c] using F.comm_mem 0 m (by omega) (by omega)
  have hd_mem := F.comm_zero_m_add_one_mem
  have hd_m : F.a m * (F.a 0 * F.a (m + 1) * F.a 0 * F.a (m + 1)) =
      (F.a 0 * F.a (m + 1) * F.a 0 * F.a (m + 1)) * F.a m :=
    F.comm_closure (fun i hi => F.comm_lt _ _ (by rw [abs_lt]; have := hi.1; have := hi.2; omega))
      hd_mem
  have hd_c0 : F.c 0 * (F.a 0 * F.a (m + 1) * F.a 0 * F.a (m + 1)) =
      (F.a 0 * F.a (m + 1) * F.a 0 * F.a (m + 1)) * F.c 0 :=
    F.comm_closure (fun i hi => (F.comm_closure (fun j hj => F.comm_lt _ _ (by
      rw [abs_lt]; have := hi.1; have := hi.2; have := hj.1; have := hj.2; omega)) hc0_mem).symm)
      hd_mem
  have hcomm_m1_c0 : F.a (m + 1) * F.c 0 = F.c 0 * F.a (m + 1) :=
    F.comm_conj_by_a <| F.conj_c_by_comm_inv (F.comm_lt _ _ (by rw [abs_lt]; omega)) hd_m hd_c0
  obtain ⟨L, hLp, hLm, hc0_eq⟩ := F.exists_word_of_mem_closure (l := 1) (r := m - 1)
    (by omega) hc0_mem
  have h1_not : (1 : ℤ) ∉ L := F.not_mem_word_of_comm (by omega) hLp hLm ⟨le_rfl, by omega⟩
    (hc0_eq ▸ hcomm_m1_c0) (fun i hi hne => by
      rw [abs_lt]; obtain ⟨h1, h2⟩ := hLm i hi; omega)
    (fun h => F.comm_k_ne 1 (by simpa [add_comm] using h.symm))
  have hcomm_0_c1 : F.a 0 * F.c 1 = F.c 1 * F.a 0 := by
    -- Use symmetry via F.h_conj on d = [a 0, a (m + 1)]
    set d := F.a 0 * F.a (m + 1) * F.a 0 * F.a (m + 1)
    have hd_1 : F.a 1 * d = d * F.a 1 :=
      F.comm_closure (fun i hi => F.comm_lt _ _ (by rw [abs_lt]; have := hi.1; have := hi.2; omega))
        hd_mem
    have hd_m1 : F.a (m + 1) * d = d * F.a (m + 1) :=
      F.comm_closure (fun i hi => F.comm_lt _ _ (by rw [abs_lt]; have := hi.1; have := hi.2; omega))
        hd_mem
    have h_0_1 : F.a 0 * F.a 1 * F.a 0 = F.a 1 := by
      rw [F.comm_lt 0 1 (by rw [abs_lt]; omega), mul_assoc, F.sq, mul_one]
    have h_0_m1 : F.a 0 * F.a (m + 1) * F.a 0 = d * F.a (m + 1) := by
      simp only [d, mul_assoc, F.sq, mul_one]
    have hd_sq : d * d = 1 := F.closure_sq_eq_one (by omega) hd_mem
    have heq : (1 : ℤ) + m = m + 1 := by ring
    apply F.comm_conj_by_a
    calc F.a 0 * F.c 1 * F.a 0
        = (F.a 0 * F.a 1 * F.a 0) * (F.a 0 * F.a (m + 1) * F.a 0) *
          (F.a 0 * F.a 1 * F.a 0) * (F.a 0 * F.a (m + 1) * F.a 0) := by
            have hsq : ∀ x : Γ, F.a 0 * (F.a 0 * x) = x := fun x => by
              rw [← mul_assoc, F.sq, one_mul]
            simp only [c, heq, mul_assoc, hsq]
      _ = F.a 1 * (d * F.a (m + 1)) * F.a 1 * (d * F.a (m + 1)) := by rw [h_0_1, h_0_m1]
      _ = F.a 1 * (F.a (m + 1) * d) * F.a 1 * (F.a (m + 1) * d) := by rw [hd_m1]
      _ = F.a 1 * F.a (m + 1) * (d * F.a 1) * F.a (m + 1) * d := by group
      _ = F.a 1 * F.a (m + 1) * (F.a 1 * d) * F.a (m + 1) * d := by rw [← hd_1]
      _ = F.a 1 * F.a (m + 1) * F.a 1 * (d * F.a (m + 1)) * d := by group
      _ = F.a 1 * F.a (m + 1) * F.a 1 * (F.a (m + 1) * d) * d := by rw [hd_m1]
      _ = F.c 1 * (d * d) := by simp [c, heq, mul_assoc]
      _ = F.c 1 := by rw [hd_sq, mul_one]
  have hcomm_neg1_c0 : F.a (-1) * F.c 0 = F.c 0 * F.a (-1) := by
    have h1 := congrArg (fun g => F.h ^ (-1 : ℤ) * g * (F.h ^ (-1 : ℤ))⁻¹) hcomm_0_c1
    have ha0 : F.h ^ (-1 : ℤ) * F.a 0 * (F.h ^ (-1 : ℤ))⁻¹ = F.a (-1) := by
      simpa using F.zpow_h_conj (-1) 0
    have hc1 : F.h ^ (-1 : ℤ) * F.c 1 * (F.h ^ (-1 : ℤ))⁻¹ = F.c 0 := by
      simpa using F.zpow_h_conj_c (-1) 1
    calc F.a (-1) * F.c 0
        = F.h ^ (-1 : ℤ) * (F.a 0 * F.c 1) * (F.h ^ (-1 : ℤ))⁻¹ := by
            rw [← ha0, ← hc1]; group
      _ = F.h ^ (-1 : ℤ) * (F.c 1 * F.a 0) * (F.h ^ (-1 : ℤ))⁻¹ := h1
      _ = F.c 0 * F.a (-1) := by rw [← ha0, ← hc1]; group
  have hm1_not : ((m : ℤ) - 1) ∉ L := F.not_mem_word_of_comm (by omega) hLp hLm ⟨by omega, le_rfl⟩
    (hc0_eq ▸ hcomm_neg1_c0) (fun i hi hne => by
      rw [abs_lt]; obtain ⟨h1, h2⟩ := hLm i hi; omega)
    (fun h => F.comm_k_ne (-1) (by simpa [sub_eq_add_neg, add_comm] using h))
  rw [hc0_eq]
  refine F.prod_mem_closure fun i hi => ?_
  obtain ⟨h1, h2⟩ := hLm i hi
  exact ⟨by have : i ≠ 1 := fun h => h1_not (h ▸ hi); omega,
         by have : i ≠ m - 1 := fun h => hm1_not (h ▸ hi); omega⟩

/-- The commutator `a 0 * a m * a 0 * a m` equals `a (m - 2)` and `2 * m = s + 1`. -/
theorem comm_zero_m_eq : 2 * m = s + 1 ∧ F.c 0 = F.a (m - 2) := by
  have hmg := F.hm_ge; have h2m := F.h2m
  have hc0_mem := F.c_zero_mem_inner
  obtain ⟨L, hLp, hLm, hc0_eq⟩ := F.exists_word_of_mem_closure (l := 2) (r := m - 2)
    (by omega) hc0_mem
  cases L with
  | nil => exact absurd (by simpa using hc0_eq) (F.c_ne_one 0)
  | cons p rest =>
    have hp : p ∈ Set.Icc (2 : ℤ) (m - 2) := hLm p (List.mem_cons_self ..)
    obtain ⟨hp1, hp2⟩ := hp
    have hrest_m : ∀ i ∈ rest, i ∈ Set.Icc (p + 1) (m - 2) := fun i hi => by
      have hlt := (List.pairwise_cons.1 hLp).1 i hi
      exact ⟨by omega, (hLm i (List.mem_cons_of_mem p hi)).2⟩
    by_cases hpm : p + m ≤ s - 2
    · exfalso
      set j : ℕ := (p + m).toNat
      have hj_eq : (j : ℤ) = p + m := by omega
      have hd_mem : F.a 0 * F.a (p + m) * F.a 0 * F.a (p + m) ∈
          Subgroup.closure (F.a '' Set.Icc 1 (p + m - 1)) := by
        simpa [hj_eq] using F.comm_mem 0 j (by omega) (by omega)
      have hd_m : F.a m * (F.a 0 * F.a (p + m) * F.a 0 * F.a (p + m)) =
          (F.a 0 * F.a (p + m) * F.a 0 * F.a (p + m)) * F.a m :=
        F.comm_closure (fun i hi => F.comm_lt _ _ (by
          rw [abs_lt]; obtain ⟨hi1, hi2⟩ := hi; omega)) hd_mem
      have hd_c0 : F.c 0 * (F.a 0 * F.a (p + m) * F.a 0 * F.a (p + m)) =
          (F.a 0 * F.a (p + m) * F.a 0 * F.a (p + m)) * F.c 0 := by
        have hc0_p : F.c 0 ∈ Subgroup.closure (F.a '' Set.Icc p (m - 2)) := by
          rw [hc0_eq]; exact F.prod_mem_closure fun i hi => by
            rcases List.mem_cons.1 hi with rfl | hi'
            · exact ⟨le_rfl, hp2⟩
            · obtain ⟨hr1, hr2⟩ := hrest_m i hi'; exact ⟨by omega, hr2⟩
        refine F.comm_closure (fun i hi => ?_) hd_mem
        exact (F.comm_closure (fun k hk => F.comm_lt _ _ (by
          rw [abs_lt]; obtain ⟨hi1, hi2⟩ := hi; obtain ⟨hk1, hk2⟩ := hk; omega)) hc0_p).symm
      have hcomm_pm_c0 : F.a (p + m) * F.c 0 = F.c 0 * F.a (p + m) :=
        F.comm_conj_by_a <| F.conj_c_by_comm_inv
          (F.comm_lt _ _ (by rw [abs_lt]; omega)) hd_m hd_c0
      have hp_not : p ∉ p :: rest := F.not_mem_word_of_comm (by omega) hLp hLm ⟨hp1, hp2⟩
        (hc0_eq ▸ hcomm_pm_c0)
        (fun i hi hne => by
          rcases List.mem_cons.1 hi with rfl | hi'
          · exact absurd rfl hne
          · rw [abs_lt]; obtain ⟨hr1, hr2⟩ := hrest_m i hi'; omega)
        (fun h => F.comm_k_ne p h.symm)
      exact hp_not (List.mem_cons_self ..)
    · have hp_eq : p = m - 2 := by omega
      have h2m_eq : 2 * m = s + 1 := by omega
      have hrest_nil : rest = [] := by
        cases rest with
        | nil => rfl
        | cons q _ => obtain ⟨hr1, hr2⟩ := hrest_m q (List.mem_cons_self ..); omega
      refine ⟨h2m_eq, ?_⟩
      rw [hc0_eq, hrest_nil, hp_eq]; simp

private def rev : TutteInvFamily Γ s m where
  a := fun k => F.a (-k)
  h := F.h⁻¹
  h_conj := fun k => by
    rw [inv_inv]
    simpa [show -(k + 1) = -k - 1 by ring] using F.h_inv_conj (-k)
  sq := fun k => F.sq (-k)
  hm_ge := F.hm_ge
  hm_le := F.hm_le
  h2m := F.h2m
  comm_lt := fun i j hij => F.comm_lt (-i) (-j) (by
    rwa [show -i - -j = -(i - j) by ring, abs_neg])
  comm_m_ne := fun h => F.comm_k_ne (-m) (by simpa using h.symm)
  comm_mem := fun k j hj1 hj2 => by
    have h1 := F.comm_mem (-k - j) j hj1 hj2
    have hinv : (F.a (-k - j) * F.a (-k - j + j) * F.a (-k - j) * F.a (-k - j + j))⁻¹ ∈
        Subgroup.closure (F.a '' Set.Icc (-k - j + 1) (-k - j + j - 1)) :=
      Subgroup.inv_mem _ h1
    have heq1 : (F.a (-k - j) * F.a (-k - j + j) * F.a (-k - j) * F.a (-k - j + j))⁻¹ =
        F.a (-k) * F.a (-(k + j)) * F.a (-k) * F.a (-(k + j)) := by
      simp only [mul_inv_rev, F.inv_a, mul_assoc, show -k - j + j = -k by ring,
        show -(k + j) = -k - j by ring]
    rw [heq1] at hinv
    have hset : F.a '' Set.Icc (-k - j + 1) (-k - j + j - 1) =
        (fun i => F.a (-i)) '' Set.Icc (k + 1) (k + j - 1) := by
      ext g
      simp only [Set.mem_image, Set.mem_Icc]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact ⟨-i, by omega, by simp⟩
      · rintro ⟨i, hi, rfl⟩; exact ⟨-i, by omega, rfl⟩
    rwa [hset] at hinv

/-- Under injectivity on indices at distance at most `s`, the parameters satisfy `m = 4` and
`s = 7`. -/
theorem eq_four_and_seven (hinj : ∀ i j : ℤ, 0 < |i - j| → |i - j| ≤ s → F.a i ≠ F.a j) :
    m = 4 ∧ s = 7 := by
  obtain ⟨h2m, hc0⟩ := F.comm_zero_m_eq
  obtain ⟨-, hcrev⟩ := F.rev.comm_zero_m_eq
  have h1 : F.a (-2) = F.a (-(m - 2 : ℤ)) := by
    have hconj := F.zpow_h_conj_c (-m : ℤ) 0
    rw [zero_add, hc0, F.zpow_h_conj] at hconj
    rw [show (m : ℤ) - 2 + -(m : ℤ) = -2 by ring] at hconj
    have hrev_c : F.rev.c 0 = (F.c (-m : ℤ))⁻¹ := by
      simp only [c, rev, zero_add, neg_zero, mul_inv_rev, F.inv_a, mul_assoc,
        show -(m : ℤ) + m = 0 by ring]
    have hinv_neg2 : (F.a (-2))⁻¹ = F.a (-2) := F.inv_a (-2)
    rw [← hconj, hinv_neg2] at hrev_c
    exact hrev_c.symm.trans hcrev
  by_contra hne
  have hm_ne : m ≠ 4 := fun h => hne ⟨h, by omega⟩
  have hdiff : 0 < |(-2 : ℤ) - -(m - 2 : ℤ)| ∧ |(-2 : ℤ) - -(m - 2 : ℤ)| ≤ s := by
    have := F.hm_ge; have := F.hm_le
    rw [show (-2 : ℤ) - -(m - 2 : ℤ) = (m : ℤ) - 4 by ring]
    rw [abs_of_pos (by omega)]
    omega
  exact hinj (-2) (-(m - 2 : ℤ)) hdiff.1 hdiff.2 h1

end TutteInvFamily

end SimpleGraph
