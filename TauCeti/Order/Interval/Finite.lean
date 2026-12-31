/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Group.Pointwise.Interval
public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.Order.Filter.Basic
import Mathlib.Basic.Finite.Prod
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Order.Interval.Set.Infinite
import TauCeti.Data.Fintype.Lattice

/-!
# Intervals avoiding a finite set of points

A finite family of points of a nonempty preorder without a maximal element misses a nonempty open
interval. In a linear order, a set meeting an open interval `(a, b)` in a finite set has no points
accumulating at `a` from the right: its points above `a` are bounded below by some `c > a`
(`TauCeti.exists_lt_forall_le_of_finite_inter_Ioo`).

A finite set of points cuts every closed interval of a linear order into finitely many closed
pieces whose interiors avoid it. `TauCeti.Icc_induction_of_disjoint_Ioo` proves a two-endpoint
property of closed intervals by checking it on such pieces and gluing at shared endpoints.

Between two points `a₀ < a₁` of a finite set `C` in a linear order, the points of `C ∩ [a₀, a₁]` can
be listed in increasing order `a₀ = d 0 < ⋯ < d (m + 1) = a₁`, with no point of `C` between two
consecutive ones (`Set.Finite.exists_strictMono_fin_consecutive`). Any two points `a ≤ b` are
likewise joined by a grid `a = τ 0 < ⋯ < τ n = b` with no point of a given finset `D` strictly
between two consecutive terms (`Finset.exists_strictMonoOn_Iic_forall_notMem_Ioo`): a finite sum of
indicators of intervals `(s, t]` with endpoints in `D` is constant on each `(τ k, τ (k + 1)]`. A
single point `t` of `(a, b]`, for `a` and `b` in `D`, lies in `(l, r]` for two consecutive points
`l` and `r` of `D` (`Finset.exists_mem_Ioc_forall_notMem_Ioo`).

In a densely ordered linear
order there is also a finite version with exactly one point of `C` in each band: points
`b 0 < ⋯ < b m` chosen strictly between consecutive points of `C ∩ [a₀, a₁]` avoid `C`, and
`[a₀, b 0]`, each `[b i, b (i + 1)]` and `[b m, a₁]` contain exactly one point of `C`
(`Set.Finite.exists_strictMono_notMem_inter_Icc_eq_singleton`).

In a linearly ordered additive commutative group, sufficiently short closed intervals meet a
fixed finite set in at most one point. In particular, this holds eventually along any filter
on which the gaps between the endpoints shrink to zero
(`Set.Finite.eventually_subsingleton_inter_uIcc`).

If a map `θ` takes no value on a finite set `Q` in a gap `(c, d)`, is at most `c` at the least
point of `Q` and at least `d` at another, then it crosses the gap between two consecutive points of
`Q` (`Finset.exists_consecutive_of_notMem_Ioo`).

A nondegenerate closed interval of a densely ordered linear order contains `k` increasing points,
for every `k` (`Set.exists_strictMono_fin_Icc`).
-/

public section

open Set

namespace TauCeti

/-- There is a nonempty open interval avoiding a finite family of points in a nonempty preorder
without a maximal element. -/
theorem exists_Ioo_disjoint_range_of_finite {α ι : Type*} [Preorder α] [Nonempty α]
    [NoMaxOrder α] [Finite ι] (a : ι → α) :
    ∃ p q x : α, (∀ i, a i ∉ Ioo p q) ∧ x ∈ Ioo p q := by
  obtain ⟨f, hf⟩ := Nat.exists_strictMono α
  -- Each point lies in `Ioo (f n) (f (n + 2))` for at most two consecutive indices `n`.
  have hfin (i : ι) : {n : ℕ | a i ∈ Ioo (f n) (f (n + 2))}.Finite := by
    rcases {n : ℕ | a i ∈ Ioo (f n) (f (n + 2))}.eq_empty_or_nonempty with h | ⟨n₀, hn₀⟩
    · rw [h]
      exact Set.finite_empty
    refine (Set.finite_le_nat (n₀ + 1)).subset fun m hm => ?_
    by_contra hlt
    exact (hn₀.2.trans_le (hf.monotone (Nat.succ_le_of_lt (not_le.1 hlt)))).not_gt hm.1
  obtain ⟨n, hn⟩ := (Set.finite_iUnion hfin).exists_notMem
  simp only [Set.mem_iUnion, not_exists] at hn
  exact ⟨f n, f (n + 2), f (n + 1), hn, hf (Nat.lt_succ_self n), hf (Nat.lt_succ_self (n + 1))⟩

/-- If a set `S` in a linear order meets some nonempty open interval `(a, b)` in a finite set,
then the points of `S` above `a` are bounded below by some `c > a`: take for `c` the least
element of `(S ∩ (a, b)) ∪ {b}`. -/
theorem exists_lt_forall_le_of_finite_inter_Ioo {α : Type*} [LinearOrder α] {S : Set α}
    {a b : α} (hab : a < b) (hS : (S ∩ Ioo a b).Finite) :
    ∃ c, a < c ∧ ∀ x ∈ S, a < x → c ≤ x := by
  obtain ⟨c, hc, hmin⟩ := Set.exists_min_image _ id (hS.insert b) (Set.insert_nonempty _ _)
  refine ⟨c, ?_, fun x hx hax ↦ ?_⟩
  · rcases hc with rfl | hc
    exacts [hab, hc.2.1]
  · rcases lt_or_ge x b with hxb | hbx
    · exact hmin x (Or.inr ⟨hx, hax, hxb⟩)
    · exact (hmin b (Or.inl rfl)).trans hbx

/-- **Induction over closed intervals cut by a finite set.** Let `Q c d` be a property of the
endpoints of closed intervals `[c, d]` contained in `s`. If `Q` holds on every such interval
whose interior avoids the finite set `p`, and `Q` is preserved by concatenation at a shared
endpoint inside `s`, then `Q` holds on every closed interval contained in `s`. -/
theorem Icc_induction_of_disjoint_Ioo {α : Type*} [LinearOrder α] {p : Finset α} {s : Set α}
    {Q : α → α → Prop}
    (hbase : ∀ c d : α, c ≤ d → Icc c d ⊆ s → Disjoint (↑p : Set α) (Ioo c d) → Q c d)
    (hglue : ∀ c m d : α, c ≤ m → m ≤ d → Icc c d ⊆ s → Q c m → Q m d → Q c d) {c d : α}
    (hcd : c ≤ d) (hs : Icc c d ⊆ s) : Q c d := by
  -- Induct on `p`: a new point `m` inside `(c, d)` splits `[c, d]` into `[c, m]` and `[m, d]`.
  induction p using Finset.induction_on generalizing c d with
  | empty => exact hbase c d hcd hs (by simp)
  | insert m p _ ih =>
    refine ih (fun c d hcd hs hdisj => ?_) hcd hs
    simp only [Finset.coe_insert, disjoint_insert_left] at hbase
    by_cases hm : m ∈ Ioo c d
    · exact hglue c m d hm.1.le hm.2.le hs
        (hbase c m hm.1.le ((Icc_subset_Icc_right hm.2.le).trans hs)
          ⟨by simp, hdisj.mono_right (Ioo_subset_Ioo_right hm.2.le)⟩)
        (hbase m d hm.2.le ((Icc_subset_Icc_left hm.1.le).trans hs)
          ⟨by simp, hdisj.mono_right (Ioo_subset_Ioo_left hm.1.le)⟩)
    · exact hbase c d hcd hs ⟨hm, hdisj⟩

end TauCeti

/-- **Listing the points of a finite set between two of its points.** Let `C` be a finite subset
of a linear order and let `a₀ < a₁` be two of its points. The points of `C` in `[a₀, a₁]` can
be listed in increasing order `a₀ = d 0 < d 1 < ⋯ < d (m + 1) = a₁`, and no point of `C` lies
strictly between two consecutive ones. -/
theorem Set.Finite.exists_strictMono_fin_consecutive {α : Type*} [LinearOrder α] {C : Set α}
    (hC : C.Finite) {a₀ a₁ : α} (h₀ : a₀ ∈ C) (h₁ : a₁ ∈ C) (h : a₀ < a₁) :
    ∃ m : ℕ, ∃ d : Fin (m + 2) → α, StrictMono d ∧ (∀ j, d j ∈ C) ∧ d 0 = a₀ ∧
      d (Fin.last (m + 1)) = a₁ ∧
      ∀ (i : Fin (m + 1)) {x : α}, x ∈ C → d i.castSucc < x → x < d i.succ → False := by
  set s := (hC.inter_of_left (Icc a₀ a₁)).toFinset with hs
  have hmem {x : α} : x ∈ s ↔ x ∈ C ∧ x ∈ Icc a₀ a₁ := by simp [hs]
  have hcard : 2 ≤ s.card := by
    have hsub : ({a₀, a₁} : Finset α) ⊆ s := by
      intro x hx
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact hmem.2 ⟨h₀, le_rfl, h.le⟩
      · rw [Finset.mem_singleton.1 hx]
        exact hmem.2 ⟨h₁, h.le, le_rfl⟩
    simpa [Finset.card_pair h.ne] using Finset.card_le_card hsub
  obtain ⟨m, hm⟩ : ∃ m, s.card = m + 2 := ⟨s.card - 2, by omega⟩
  set d := s.orderEmbOfFin hm
  have hdI (j : Fin (m + 2)) : d j ∈ Icc a₀ a₁ := (hmem.1 (s.orderEmbOfFin_mem hm j)).2
  -- Every point of `C` in `[a₀, a₁]` is some `d j`.
  have hd {x : α} (hx : x ∈ C) (hxI : x ∈ Icc a₀ a₁) : ∃ j, d j = x := by
    have hx' : x ∈ Set.range d := by
      rw [Finset.range_orderEmbOfFin]
      exact Finset.mem_coe.2 (hmem.2 ⟨hx, hxI⟩)
    exact Set.mem_range.1 hx'
  refine ⟨m, d, d.strictMono, fun j ↦ (hmem.1 (s.orderEmbOfFin_mem hm j)).1, ?_, ?_,
    fun i x hx hx₁ hx₂ ↦ ?_⟩
  · obtain ⟨j, hj⟩ := hd h₀ ⟨le_rfl, h.le⟩
    exact le_antisymm (hj ▸ d.monotone (Fin.zero_le j)) (hdI 0).1
  · obtain ⟨j, hj⟩ := hd h₁ ⟨h.le, le_rfl⟩
    exact le_antisymm (hdI _).2 (hj ▸ d.monotone (Fin.le_last j))
  · obtain ⟨j, rfl⟩ := hd hx ⟨(hdI _).1.trans hx₁.le, hx₂.le.trans (hdI _).2⟩
    have h₁ := d.lt_iff_lt.1 hx₁
    have h₂ := d.lt_iff_lt.1 hx₂
    rw [Fin.lt_def, Fin.val_castSucc] at h₁
    rw [Fin.lt_def, Fin.val_succ] at h₂
    omega

/-- **Consecutive points of a finite set around a point.** If `t` lies in `(a, b]` for two points
`a` and `b` of a finset `D` of a linear order, then it lies in `(l, r]` for two points `l` and `r`
of `D` with no point of `D` strictly between them. -/
theorem Finset.exists_mem_Ioc_forall_notMem_Ioo {α : Type*} [LinearOrder α] {D : Finset α}
    {a b t : α} (ha : a ∈ D) (hb : b ∈ D) (ht : t ∈ Ioc a b) :
    ∃ l ∈ D, ∃ r ∈ D, t ∈ Ioc l r ∧ ∀ x ∈ D, x ∉ Ioo l r := by
  -- `l` is the last point of `D` before `t`, and `r` is the first point of `D` after `l`.
  obtain ⟨l, hl, hlt, hlmax⟩ := Finset.exists_next_left ⟨a, ha, ht.1⟩
  obtain ⟨r, hr, hlr, hrmin⟩ := Finset.exists_next_right ⟨b, hb, hlt.trans_le ht.2⟩
  exact ⟨l, hl, r, hr, ⟨hlt, le_of_not_gt fun h ↦ (hlmax r hr h).not_gt hlr⟩,
    fun x hx h ↦ (hrmin x hx h.1).not_gt h.2⟩

/-- For `a ≤ b` and a finset `D` of a linear order, there is a strictly increasing finite sequence
from `a` to `b` with no point of `D` strictly between two consecutive terms. -/
theorem Finset.exists_strictMonoOn_Iic_forall_notMem_Ioo {α : Type*} [LinearOrder α]
    (D : Finset α) {a b : α} (hab : a ≤ b) :
    ∃ (n : ℕ) (τ : ℕ → α), StrictMonoOn τ (Iic n) ∧ τ 0 = a ∧ τ n = b ∧
      ∀ k < n, ∀ x ∈ D, x ∉ Ioo (τ k) (τ (k + 1)) := by
  rcases hab.eq_or_lt with rfl | hab
  · exact ⟨0, fun _ ↦ a, by simp [StrictMonoOn], rfl, rfl, by simp⟩
  -- List the points of `D` in `[a, b]`, together with `a` and `b`, and freeze the list at `b`.
  obtain ⟨m, d, hd, -, hd0, hdl, hgap⟩ :=
    ((D.finite_toSet.insert b).insert a).exists_strictMono_fin_consecutive (by simp) (by simp) hab
  let τ (k : ℕ) : α := d ⟨min k (m + 1), by omega⟩
  have hτ {k : ℕ} (hk : k ≤ m + 1) : τ k = d ⟨k, by omega⟩ := by
    simp only [τ, min_eq_left hk]
  refine ⟨m + 1, τ, fun i hi j hj hij ↦ ?_, (hτ (Nat.zero_le _)).trans hd0,
    (hτ le_rfl).trans hdl, fun k hk x hx hxk ↦ ?_⟩
  · rw [hτ hi, hτ hj]
    exact hd hij
  · rw [hτ hk.le, hτ hk] at hxk
    exact hgap ⟨k, hk⟩ (.inr (.inr hx)) hxk.1 hxk.2

/-- **Finitely many points separating a finite set between two of its points.** Let `C` be a
finite subset of a densely ordered linear order and let `a₀ < a₁` be two of its points. There are
strictly increasing points `b 0 < ⋯ < b m` in `(a₀, a₁)`, none of them in `C`, such that `a₀`
is the only point of `C` in `[a₀, b 0]`, `a₁` is the only point of `C` in `[b m, a₁]`, and each
`[b i, b (i + 1)]` contains exactly one point of `C`. -/
theorem Set.Finite.exists_strictMono_notMem_inter_Icc_eq_singleton {α : Type*} [LinearOrder α]
    [DenselyOrdered α] {C : Set α} (hC : C.Finite) {a₀ a₁ : α} (h₀ : a₀ ∈ C) (h₁ : a₁ ∈ C)
    (h : a₀ < a₁) :
    ∃ m : ℕ, ∃ b : Fin (m + 1) → α, StrictMono b ∧ (∀ i, b i ∉ C) ∧ a₀ < b 0 ∧
      b (Fin.last m) < a₁ ∧ C ∩ Icc a₀ (b 0) = {a₀} ∧ C ∩ Icc (b (Fin.last m)) a₁ = {a₁} ∧
      ∀ i : Fin m, ∃ c, C ∩ Icc (b i.castSucc) (b i.succ) = {c} := by
  -- The points of `C` in `[a₀, a₁]`, in increasing order `a₀ = d 0 < d 1 < ⋯ < d (m + 1) = a₁`.
  obtain ⟨m, d, hdm, hdC, hd0, hdl, hgap⟩ := hC.exists_strictMono_fin_consecutive h₀ h₁ h
  -- `b i` lies strictly between `d i` and `d (i + 1)`.
  choose b hbl hbu using fun i : Fin (m + 1) ↦ exists_between (hdm (Fin.castSucc_lt_succ (i := i)))
  have hb0 : a₀ < b 0 := by simpa [hd0] using hbl 0
  have hbm : b (Fin.last m) < a₁ := by simpa [hdl] using hbu (Fin.last m)
  -- `d (i + 1)` lies strictly between `b i` and `b (i + 1)`.
  have hbd (i : Fin m) : b i.castSucc < d i.succ.castSucc ∧ d i.succ.castSucc < b i.succ :=
    ⟨Fin.succ_castSucc i ▸ hbu i.castSucc, hbl i.succ⟩
  refine ⟨m, b, Fin.strictMono_iff_lt_succ.2 fun i ↦ ?_, fun i hi ↦ hgap i hi (hbl i) (hbu i),
    hb0, hbm, ?_, ?_, fun i ↦ ?_⟩
  · exact (hbd i).1.trans (hbd i).2
  · refine Set.eq_singleton_iff_unique_mem.2 ⟨⟨h₀, le_rfl, hb0.le⟩, fun x ⟨hx, hx₁, hx₂⟩ ↦ ?_⟩
    by_contra hne
    exact hgap 0 hx (by simpa [hd0] using lt_of_le_of_ne hx₁ (Ne.symm hne))
      (hx₂.trans_lt (hbu 0))
  · refine Set.eq_singleton_iff_unique_mem.2 ⟨⟨h₁, hbm.le, le_rfl⟩, fun x ⟨hx, hx₁, hx₂⟩ ↦ ?_⟩
    by_contra hne
    exact hgap (Fin.last m) hx ((hbl _).trans_le hx₁)
      (by simpa [hdl] using lt_of_le_of_ne hx₂ hne)
  · -- The only point of `C` in `[b i, b (i + 1)]` is `d (i + 1)`.
    refine ⟨d i.succ.castSucc, Set.eq_singleton_iff_unique_mem.2
      ⟨⟨hdC _, (hbd i).1.le, (hbd i).2.le⟩, fun x ⟨hx, hx₁, hx₂⟩ ↦ ?_⟩⟩
    rcases lt_trichotomy x (d i.succ.castSucc) with hlt' | heq | hgt
    · exact (hgap i.castSucc hx ((hbl _).trans_le hx₁)
        (by rw [Fin.succ_castSucc]; exact hlt')).elim
    · exact heq
    · exact (hgap i.succ hx hgt (hx₂.trans_lt (hbu _))).elim

namespace Set.Finite

variable {K : Type*} [AddCommGroup K] [LinearOrder K] [IsOrderedAddMonoid K] {s : Set K}

/-- In a nontrivial linearly ordered additive commutative group, there is a positive length
below which every closed interval meets a given finite set in at most one point. -/
theorem exists_pos_forall_subsingleton_inter_uIcc [Nontrivial K] (hs : s.Finite) :
    ∃ δ > 0, ∀ {a b : K}, |a - b| < δ → (s ∩ uIcc a b).Subsingleton := by
  have := hs.to_subtype
  obtain ⟨δ, hδ, hsep⟩ := TauCeti.Finite.exists_pos_forall_le_of_pos
    (fun p : s × s ↦ |(p.1 : K) - p.2|)
  refine ⟨δ, hδ, fun {a b} hab x hx y hy ↦ ?_⟩
  rw [mem_inter_iff] at hx hy
  by_contra hxy
  have hle := hsep (⟨x, hx.1⟩, ⟨y, hy.1⟩) (abs_pos.mpr (sub_ne_zero.mpr hxy))
  rw [abs_sub_comm] at hab
  exact hab.not_ge (hle.trans (abs_sub_le_of_uIcc_subset_uIcc (uIcc_subset_uIcc hy.2 hx.2)))

/-- Along any filter where the gap between the endpoints shrinks to zero, the closed intervals
between them eventually meet a given finite set in at most one point. -/
theorem eventually_subsingleton_inter_uIcc {ι : Type*} {l : Filter ι} {a b : ι → K}
    (hs : s.Finite) (h : ∀ ε > 0, ∀ᶠ i in l, |a i - b i| < ε) :
    ∀ᶠ i in l, (s ∩ uIcc (a i) (b i)).Subsingleton := by
  rcases subsingleton_or_nontrivial K with hK | hK
  · exact Filter.Eventually.of_forall fun _ ↦ subsingleton_of_subsingleton
  obtain ⟨δ, hδ, hsep⟩ := hs.exists_pos_forall_subsingleton_inter_uIcc
  exact (h δ hδ).mono fun _ hi ↦ hsep hi

end Set.Finite

/-- A nondegenerate closed interval `[a, b]` of a densely ordered linear order contains `k`
increasing points, for every `k`. -/
theorem Set.exists_strictMono_fin_Icc {α : Type*} [LinearOrder α] [DenselyOrdered α] {a b : α}
    (hab : a < b) (k : ℕ) : ∃ x : Fin k → Icc a b, StrictMono x := by
  have := (Icc_infinite hab).to_subtype
  obtain ⟨s, hs⟩ := _root_.Infinite.exists_subset_card_eq (Icc a b) k
  exact ⟨s.orderEmbOfFin hs, (s.orderEmbOfFin hs).strictMono⟩

/-- **Consecutive points of a finite set across a gap.** Let `a` be the least point of a finite set
`Q`, and let `θ` take no value on `Q` in `(c, d)`, with `θ a ≤ c < d ≤ θ b` for some `b ∈ Q`. Then
there are two points `q < q'` of `Q`, with no point of `Q` between them, such that `θ q ≤ c` and
`d ≤ θ q'`. -/
theorem Finset.exists_consecutive_of_notMem_Ioo {α β : Type*} [LinearOrder α] [LinearOrder β]
    {Q : Finset α} {θ : α → β} {a b : α} {c d : β} (haQ : a ∈ Q) (hbQ : b ∈ Q)
    (ha : ∀ x ∈ Q, a ≤ x) (hcd : c < d) (hc : θ a ≤ c) (hd : d ≤ θ b)
    (hgap : ∀ x ∈ Q, θ x ∉ Ioo c d) :
    ∃ q ∈ Q, ∃ q' ∈ Q, q < q' ∧ θ q ≤ c ∧ d ≤ θ q' ∧ ∀ x ∈ Q, x ∉ Ioo q q' := by
  classical
  -- `q'` is the first point of `Q` above the gap and `q` the last point of `Q` before it.
  set H := Q.filter (fun x ↦ d ≤ θ x)
  have hH : H.Nonempty := ⟨b, Finset.mem_filter.2 ⟨hbQ, hd⟩⟩
  obtain ⟨hq'Q, hθq'⟩ := Finset.mem_filter.1 (H.min'_mem hH)
  have haq' : a < H.min' hH :=
    lt_of_le_of_ne (ha _ hq'Q) fun h ↦ not_le.2 (hc.trans_lt hcd) (h ▸ hθq')
  set L := Q.filter (· < H.min' hH)
  have hL : L.Nonempty := ⟨a, Finset.mem_filter.2 ⟨haQ, haq'⟩⟩
  obtain ⟨hqQ, hqq'⟩ := Finset.mem_filter.1 (L.max'_mem hL)
  refine ⟨_, hqQ, _, hq'Q, hqq', not_lt.1 fun hcq ↦ ?_, hθq', fun x hx ⟨hqx, hxq'⟩ ↦ ?_⟩
  · have hdq : d ≤ θ (L.max' hL) := not_lt.1 fun hlt ↦ hgap _ hqQ ⟨hcq, hlt⟩
    exact absurd (H.min'_le _ (Finset.mem_filter.2 ⟨hqQ, hdq⟩)) (not_le.2 hqq')
  · exact absurd (L.le_max' x (Finset.mem_filter.2 ⟨hx, hxq'⟩)) (not_le.2 hqx)
