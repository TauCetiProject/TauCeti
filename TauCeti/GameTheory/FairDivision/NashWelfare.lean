/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GameTheory.FairDivision.Allocation
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Lattice
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset

/-!
# Pareto optimality and maximum Nash welfare for indivisible goods

This module defines Pareto optimality (`IsParetoOptimal`) for allocations of indivisible goods and
proves the Caragiannis–Kurokawa–Moulin–Procaccia–Shah–Wang theorem that, for additive nonnegative
valuations, every allocation maximizing Nash social welfare in the two-stage sense
(`IsMaxNashWelfare`) is both envy-free up to one good (`IsEF1`) and Pareto optimal
(`IsParetoOptimal`).

For an allocation `a : α → ι` and additive valuations `v : ι → α → R`, the positive-utility support
`nashSupport v a` is the finset of players receiving strictly positive total value, and
`nashWelfare v a` is the product of those positive values. An allocation satisfies
`IsMaxNashWelfare v a` when it first maximizes `(nashSupport v a).card` and, among allocations
attaining that cardinality, maximizes `nashWelfare v a` (Caragiannis, Kurokawa, Moulin, Procaccia,
Shah and Wang, *The Unreasonable Fairness of Maximum Nash Welfare*, ACM TEAC 7(3), Article 12,
Definitions 2.4 and 3.1, Theorem 3.2).

The proofs avoid division and subtraction, working over any linearly ordered strictly ordered
commutative semiring `R`. Moreover, `exists_isEF1_isParetoOptimal` requires only `[Nonempty ι]`
(not finiteness of `ι`) by maximizing `nashWelfare` with a fixed maximum-cardinality support.
-/

public section

namespace TauCeti.FairDivision

variable {ι α R : Type*}

section Pareto

variable [Fintype α] [DecidableEq ι]

/-- Pareto optimality: every allocation that makes no player worse off makes no player strictly
better off (Caragiannis, Kurokawa, Moulin, Procaccia, Shah and Wang, *The Unreasonable Fairness of
Maximum Nash Welfare*, ACM TEAC 7(3), Article 12, Definition 2.4). -/
def IsParetoOptimal [LE R] (u : ι → Finset α → R) (a : α → ι) : Prop :=
  ∀ b : α → ι, (∀ i, u i (bundle a i) ≤ u i (bundle b i)) →
    ∀ i, u i (bundle b i) ≤ u i (bundle a i)

/-- Characterization of `IsParetoOptimal` in terms of player bundles. -/
theorem isParetoOptimal_iff [LE R] {u : ι → Finset α → R} {a : α → ι} :
    IsParetoOptimal u a ↔
      ∀ b : α → ι, (∀ i, u i (bundle a i) ≤ u i (bundle b i)) →
        ∀ i, u i (bundle b i) ≤ u i (bundle a i) := .rfl

/-- An allocation is Pareto optimal if and only if no allocation weakly improves every player and
strictly improves at least one player. -/
theorem isParetoOptimal_iff_not_exists [Preorder R] {u : ι → Finset α → R} {a : α → ι} :
    IsParetoOptimal u a ↔
      ¬ ∃ b : α → ι, (∀ i, u i (bundle a i) ≤ u i (bundle b i)) ∧
        ∃ i, u i (bundle a i) < u i (bundle b i) := by
  constructor
  · rintro h ⟨b, hle, i, hlt⟩
    exact not_le_of_gt hlt (h b hle i)
  · intro h b hle i
    by_contra hlt
    exact h ⟨b, hle, i, lt_of_le_not_ge (hle i) hlt⟩

/-- Over a partial order, an allocation is Pareto optimal if and only if every weak Pareto
improvement leaves every player's valuation unchanged. -/
theorem isParetoOptimal_iff_eq [PartialOrder R] {u : ι → Finset α → R} {a : α → ι} :
    IsParetoOptimal u a ↔
      ∀ b : α → ι, (∀ i, u i (bundle a i) ≤ u i (bundle b i)) →
        ∀ i, u i (bundle b i) = u i (bundle a i) :=
  ⟨fun h b hle i => le_antisymm (h b hle i) (hle i),
   fun h b hle i => (h b hle i).le⟩

/-- An allocation maximizing the sum of player valuations (utilitarian welfare) is Pareto
optimal. -/
theorem isParetoOptimal_of_max_sum [Fintype ι] [AddCommMonoid R] [PartialOrder R]
    [IsOrderedCancelAddMonoid R] {u : ι → Finset α → R} {a : α → ι}
    (hmax : ∀ b : α → ι, ∑ i, u i (bundle b i) ≤ ∑ i, u i (bundle a i)) :
    IsParetoOptimal u a := by
  rw [isParetoOptimal_iff_not_exists]
  rintro ⟨b, hle, i, hlt⟩
  exact not_le_of_gt (Finset.sum_lt_sum (fun j _ => hle j) ⟨i, Finset.mem_univ i, hlt⟩) (hmax b)

end Pareto

section NashWelfare

variable [Fintype α] [DecidableEq ι]

/-- The finset of players receiving strictly positive additive value under allocation `a`. -/
noncomputable def nashSupport [AddCommMonoid R] [LT R] (v : ι → α → R) (a : α → ι) : Finset ι :=
  open Classical in
  (Finset.univ.image a).filter fun i => 0 < ∑ g ∈ bundle a i, v i g

/-- A player belongs to `nashSupport v a` if and only if its bundle has strictly positive value. -/
@[simp]
theorem mem_nashSupport [AddCommMonoid R] [Preorder R] {v : ι → α → R} {a : α → ι} {i : ι} :
    i ∈ nashSupport v a ↔ 0 < ∑ g ∈ bundle a i, v i g := by
  classical
  simp only [nashSupport, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
    and_iff_right_iff_imp]
  intro hpos
  rcases (bundle a i).eq_empty_or_nonempty with hemp | ⟨g, hg⟩
  · simp [hemp] at hpos
  · exact ⟨g, mem_bundle.mp hg⟩

/-- The number of players with positive additive utility is at most the number of goods. -/
theorem card_nashSupport_le [AddCommMonoid R] [LT R] (v : ι → α → R) (a : α → ι) :
    (nashSupport v a).card ≤ Fintype.card α := by
  classical
  exact (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans (by simp))

/-- The Nash social welfare of allocation `a`: the product of positive additive utilities over
`nashSupport v a`. -/
noncomputable def nashWelfare [CommSemiring R] [LT R] (v : ι → α → R) (a : α → ι) : R :=
  ∏ i ∈ nashSupport v a, ∑ g ∈ bundle a i, v i g

/-- Unfolding lemma for `nashWelfare`. -/
theorem nashWelfare_def [CommSemiring R] [LT R] (v : ι → α → R) (a : α → ι) :
    nashWelfare v a = ∏ i ∈ nashSupport v a, ∑ g ∈ bundle a i, v i g := by
  rfl

/-- The Nash social welfare over `nashSupport v a` is always strictly positive. -/
theorem nashWelfare_pos [CommSemiring R] [PartialOrder R] [IsStrictOrderedRing R]
    (v : ι → α → R) (a : α → ι) : 0 < nashWelfare v a :=
  Finset.prod_pos fun _ hi => mem_nashSupport.mp hi

/-- Maximum Nash welfare in the two-stage sense (Caragiannis, Kurokawa, Moulin, Procaccia, Shah
and Wang, *The Unreasonable Fairness of Maximum Nash Welfare*, ACM TEAC 7(3), Article 12,
Definition 3.1): `a` first maximizes the number of players receiving positive utility, and among
allocations attaining that number maximizes the product of their utilities. -/
def IsMaxNashWelfare [CommSemiring R] [Preorder R] (v : ι → α → R) (a : α → ι) : Prop :=
  (∀ b : α → ι, (nashSupport v b).card ≤ (nashSupport v a).card) ∧
    ∀ b : α → ι, (nashSupport v b).card = (nashSupport v a).card →
      nashWelfare v b ≤ nashWelfare v a

/-- Characterization of `IsMaxNashWelfare`. -/
theorem isMaxNashWelfare_iff [CommSemiring R] [Preorder R] {v : ι → α → R} {a : α → ι} :
    IsMaxNashWelfare v a ↔
      (∀ b : α → ι, (nashSupport v b).card ≤ (nashSupport v a).card) ∧
        ∀ b : α → ι, (nashSupport v b).card = (nashSupport v a).card →
          nashWelfare v b ≤ nashWelfare v a := .rfl

/-- For finitely many players (at least one) and finitely many goods, a maximum Nash welfare
allocation exists for any additive valuation profile. -/
theorem exists_isMaxNashWelfare [Finite ι] [Nonempty ι] [CommSemiring R] [LinearOrder R]
    (v : ι → α → R) : ∃ a : α → ι, IsMaxNashWelfare v a := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  obtain ⟨a₀, ha₀⟩ := Finite.exists_max fun b : α → ι => (nashSupport v b).card
  let M : Finset (α → ι) := Finset.univ.filter fun b =>
    (nashSupport v b).card = (nashSupport v a₀).card
  have hMne : M.Nonempty := ⟨a₀, Finset.mem_filter.mpr ⟨Finset.mem_univ a₀, rfl⟩⟩
  obtain ⟨a, haM, hmax⟩ := M.exists_max_image (nashWelfare v) hMne
  have hacard : (nashSupport v a).card = (nashSupport v a₀).card := (Finset.mem_filter.mp haM).right
  refine ⟨a, fun b => (ha₀ b).trans_eq hacard.symm, fun b hb => ?_⟩
  exact hmax b (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hb.trans hacard⟩)

end NashWelfare

section MainTheorem

private theorem isParetoOptimal_of_maxSupport_maxProd [Fintype α] [DecidableEq ι]
    [CommSemiring R] [LinearOrder R] [IsStrictOrderedRing R] {v : ι → α → R} {a : α → ι}
    (hv : ∀ i g, 0 ≤ v i g)
    (hcard : ∀ b : α → ι, (nashSupport v b).card ≤ (nashSupport v a).card)
    (hprod : ∀ b : α → ι, nashSupport v b = nashSupport v a → nashWelfare v b ≤ nashWelfare v a) :
    IsParetoOptimal (fun i A => ∑ g ∈ A, v i g) a := by
  rw [isParetoOptimal_iff_not_exists]
  rintro ⟨b, hle, k, hlt⟩
  have hsub : nashSupport v a ⊆ nashSupport v b := fun i hi =>
    mem_nashSupport.mpr ((mem_nashSupport.mp hi).trans_le (hle i))
  have hsupp : nashSupport v b = nashSupport v a :=
    (Finset.eq_of_subset_of_card_le hsub (hcard b)).symm
  have hk : k ∈ nashSupport v a := by
    rw [← hsupp, mem_nashSupport]
    exact (Finset.sum_nonneg fun g _ => hv k g).trans_lt hlt
  have hgt : nashWelfare v a < nashWelfare v b := by
    rw [nashWelfare_def, nashWelfare_def, hsupp]
    exact Finset.prod_lt_prod₀ (fun i hi => mem_nashSupport.mp hi) (fun i _ => hle i) ⟨k, hk, hlt⟩
  exact not_le_of_gt hgt (hprod b hsupp)

private theorem exists_pos_of_sum_pos [AddCommMonoid R] [LinearOrder R] [IsOrderedAddMonoid R]
    {s : Finset α} {f : α → R} (hpos : 0 < ∑ g ∈ s, f g) : ∃ g ∈ s, 0 < f g := by
  by_contra h
  push Not at h
  exact not_le_of_gt hpos (Finset.sum_nonpos h)

private theorem bundle_update_eq_of_ne [Fintype α] [DecidableEq ι] [DecidableEq α]
    {a : α → ι} {g : α} {k r : ι} (hrk : r ≠ k) (hra : r ≠ a g) :
    bundle (Function.update a g k) r = bundle a r := by
  rw [bundle_update, ite_eq_right hrk.symm]
  exact Finset.erase_eq_of_notMem fun hg => hra (mem_bundle.mp hg).symm

private theorem nashSupport_update_of_notMem [Fintype α] [DecidableEq ι] [DecidableEq α]
    [CommSemiring R] [LinearOrder R] [IsStrictOrderedRing R] {v : ι → α → R} {a : α → ι}
    (hv : ∀ i g, 0 ≤ v i g) {j k : ι} {g : α} (hj : j ∉ nashSupport v a)
    (hg : g ∈ bundle a j) (hvpos : 0 < v k g) :
    nashSupport v (Function.update a g k) = insert k (nashSupport v a) := by
  have hkj : k ≠ j := fun h => hj (mem_nashSupport.mpr <|
    hvpos.trans_le (h ▸ Finset.single_le_sum (fun x _ => hv j x) hg))
  have hag : a g = j := mem_bundle.mp hg
  have hga : g ∉ bundle a k := fun h => hkj (hag.symm.trans (mem_bundle.mp h)).symm
  ext r
  simp only [Finset.mem_insert, mem_nashSupport]
  rcases eq_or_ne r k with rfl | hrk
  · simp only [true_or, iff_true]
    rw [bundle_update, ite_eq_left rfl, Finset.sum_insert hga]
    exact add_pos_of_pos_of_nonneg hvpos (Finset.sum_nonneg fun x _ => hv r x)
  · rcases eq_or_ne r j with rfl | hrj
    · have hle : ∑ x ∈ bundle (Function.update a g k) r, v r x ≤ ∑ x ∈ bundle a r, v r x := by
        rw [bundle_update, ite_eq_right hkj]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset g _)
          fun x _ _ => hv r x
      have h0 : ¬ 0 < ∑ x ∈ bundle a r, v r x := mt mem_nashSupport.mpr hj
      exact ⟨fun h => False.elim (h0 (h.trans_le hle)),
        fun h => h.elim (fun he => False.elim (hrk he)) fun hpos => False.elim (h0 hpos)⟩
    · rw [bundle_update_eq_of_ne hrk (hag.symm ▸ hrj)]
      exact ⟨Or.inr, fun h => h.elim (fun he => False.elim (hrk he)) id⟩

private theorem eq_zero_of_notMem_nashSupport [Fintype α] [DecidableEq ι]
    [CommSemiring R] [LinearOrder R] [IsStrictOrderedRing R] {v : ι → α → R} {a : α → ι}
    (hv : ∀ i g, 0 ≤ v i g)
    (hcard : ∀ b : α → ι, (nashSupport v b).card ≤ (nashSupport v a).card)
    (hprod : ∀ b : α → ι, nashSupport v b = nashSupport v a → nashWelfare v b ≤ nashWelfare v a)
    {j k : ι} {g : α} (hj : j ∉ nashSupport v a) (hg : g ∈ bundle a j) : v k g = 0 := by
  classical
  by_contra hne
  have hvpos : 0 < v k g := lt_of_le_of_ne (hv k g) (Ne.symm hne)
  have hkj : k ≠ j := fun h => hj (mem_nashSupport.mpr <|
    hvpos.trans_le (h ▸ Finset.single_le_sum (fun x _ => hv j x) hg))
  set a' := Function.update a g k
  have hag : a g = j := mem_bundle.mp hg
  have hga : g ∉ bundle a k := fun h => hkj (hag.symm.trans (mem_bundle.mp h)).symm
  have hbk : ∑ x ∈ bundle a' k, v k x = v k g + ∑ x ∈ bundle a k, v k x := by
    rw [bundle_update, ite_eq_left rfl, Finset.sum_insert hga]
  have hsupp : nashSupport v a' = insert k (nashSupport v a) :=
    nashSupport_update_of_notMem hv hj hg hvpos
  by_cases hk : k ∈ nashSupport v a
  · have heq : nashSupport v a' = nashSupport v a := by rw [hsupp, Finset.insert_eq_of_mem hk]
    have hgt : nashWelfare v a < nashWelfare v a' := by
      rw [nashWelfare_def, nashWelfare_def, heq]
      refine Finset.prod_lt_prod₀ (fun r hr => mem_nashSupport.mp hr) (fun r hr => ?_)
        ⟨k, hk, by rw [hbk]; exact lt_add_of_pos_left _ hvpos⟩
      rcases eq_or_ne r k with rfl | hrk
      · rw [hbk]; exact le_add_of_nonneg_left hvpos.le
      · have hrj : r ≠ j := fun h => hj (h ▸ hr)
        rw [bundle_update_eq_of_ne hrk (hag.symm ▸ hrj)]
    exact not_le_of_gt hgt (hprod a' heq)
  · have hlt : (nashSupport v a).card < (nashSupport v a').card := by
      rw [hsupp, Finset.card_insert_of_notMem hk]; exact Nat.lt_succ_self _
    exact not_le_of_gt hlt (hcard a')

private theorem exists_min_ratio [CommSemiring R] [LinearOrder R] [IsStrictOrderedRing R]
    {s : Finset α} (hs : s.Nonempty) {p q : α → R} (hp : ∀ x ∈ s, 0 < p x) :
    ∃ g ∈ s, ∀ h ∈ s, q g * p h ≤ q h * p g := by
  classical
  induction s using Finset.induction_on with
  | empty => exact False.elim (Finset.not_nonempty_empty hs)
  | @insert x t hxt ih =>
    rcases t.eq_empty_or_nonempty with rfl | ht
    · exact ⟨x, Finset.mem_singleton_self x, fun h hh => by rw [Finset.mem_singleton.mp hh]⟩
    · obtain ⟨g, hg, hmin⟩ := ih ht fun y hy => hp y (Finset.mem_insert_of_mem hy)
      rcases le_total (q x * p g) (q g * p x) with hle | hle
      · refine ⟨x, Finset.mem_insert_self x t, fun h hh => ?_⟩
        rcases Finset.mem_insert.mp hh with rfl | hht
        · exact le_rfl
        · have hpg : 0 < p g := hp g (Finset.mem_insert_of_mem hg)
          have hph : 0 < p h := hp h (Finset.mem_insert_of_mem hht)
          have hpx : 0 < p x := hp x (Finset.mem_insert_self x t)
          have hmul : (q x * p h) * p g ≤ (q h * p x) * p g := calc
            (q x * p h) * p g = (q x * p g) * p h := by ac_rfl
            _ ≤ (q g * p x) * p h := mul_le_mul_of_nonneg_right hle hph.le
            _ = (q g * p h) * p x := by ac_rfl
            _ ≤ (q h * p g) * p x := mul_le_mul_of_nonneg_right (hmin h hht) hpx.le
            _ = (q h * p x) * p g := by ac_rfl
          exact le_of_mul_le_mul_right hmul hpg
      · refine ⟨g, Finset.mem_insert_of_mem hg, fun h hh => ?_⟩
        rcases Finset.mem_insert.mp hh with rfl | hht
        · exact hle
        · exact hmin h hht

private theorem isEF1_of_notMem_mem [Fintype α] [DecidableEq ι] [DecidableEq α]
    [CommSemiring R] [LinearOrder R] [IsStrictOrderedRing R] {v : ι → α → R} {a : α → ι}
    (hv : ∀ i g, 0 ≤ v i g)
    (hcard : ∀ b : α → ι, (nashSupport v b).card ≤ (nashSupport v a).card)
    {i j : ι} (hi : i ∉ nashSupport v a) (hj : j ∈ nashSupport v a) :
    ∃ h ∈ bundle a j, ∑ x ∈ (bundle a j).erase h, v i x ≤ ∑ x ∈ bundle a i, v i x := by
  obtain ⟨h, hh, hvh⟩ := exists_pos_of_sum_pos (mem_nashSupport.mp hj)
  refine ⟨h, hh, ?_⟩
  have hzero : ∀ g ∈ (bundle a j).erase h, v i g = 0 := by
    intro g hg
    by_contra hne
    have hvig : 0 < v i g := lt_of_le_of_ne (hv i g) (Ne.symm hne)
    obtain ⟨hgh, hgj⟩ := Finset.mem_erase.mp hg
    have hij : i ≠ j := fun he => hi (he ▸ hj)
    set a' := Function.update a g i
    have hsub : insert i (nashSupport v a) ⊆ nashSupport v a' := by
      intro r hr
      rw [mem_nashSupport]
      rcases Finset.mem_insert.mp hr with rfl | hrs
      · refine hvig.trans_le (Finset.single_le_sum (fun x _ => hv r x) ?_)
        rw [bundle_update, ite_eq_left rfl]
        exact Finset.mem_insert_self g _
      · rcases eq_or_ne r j with rfl | hrj
        · refine hvh.trans_le (Finset.single_le_sum (fun x _ => hv r x) ?_)
          rw [bundle_update, ite_eq_right hij]
          exact Finset.mem_erase.mpr ⟨hgh.symm, hh⟩
        · have hri : r ≠ i := fun he => hi (he ▸ hrs)
          rw [bundle_update_eq_of_ne hri ((mem_bundle.mp hgj).symm ▸ hrj)]
          exact mem_nashSupport.mp hrs
    have hlt : (nashSupport v a).card < (nashSupport v a').card := by
      calc (nashSupport v a).card < (insert i (nashSupport v a)).card := by
            rw [Finset.card_insert_of_notMem hi]; exact Nat.lt_succ_self _
        _ ≤ (nashSupport v a').card := Finset.card_le_card hsub
    exact not_le_of_gt hlt (hcard a')
  rw [Finset.sum_eq_zero hzero]
  exact Finset.sum_nonneg fun x _ => hv i x

private theorem exists_transfer_of_not_ef1 [Fintype α] [DecidableEq ι] [DecidableEq α]
    [CommSemiring R] [LinearOrder R] [IsStrictOrderedRing R] {v : ι → α → R} {a : α → ι}
    (hv : ∀ i g, 0 ≤ v i g) {i j : ι}
    (hi : 0 < ∑ x ∈ bundle a i, v i x) (hj : 0 < ∑ x ∈ bundle a j, v j x)
    (h1 : ∑ x ∈ bundle a i, v i x < ∑ x ∈ bundle a j, v i x)
    (h2 : ∀ g ∈ bundle a j, ∑ x ∈ bundle a i, v i x < ∑ x ∈ (bundle a j).erase g, v i x) :
    ∃ g ∈ bundle a j, 0 < v i g ∧ 0 < ∑ x ∈ (bundle a j).erase g, v j x ∧
      (∑ x ∈ bundle a i, v i x) * (∑ x ∈ bundle a j, v j x) <
        (v i g + ∑ x ∈ bundle a i, v i x) * (∑ x ∈ (bundle a j).erase g, v j x) := by
  obtain ⟨g₀, hg₀, hvg₀⟩ := exists_pos_of_sum_pos (hi.trans h1)
  obtain ⟨g, hgP, hminP⟩ := exists_min_ratio (s := (bundle a j).filter fun g => 0 < v i g)
    ⟨g₀, Finset.mem_filter.mpr ⟨hg₀, hvg₀⟩⟩ (p := v i) (q := v j)
    fun x hx => (Finset.mem_filter.mp hx).right
  obtain ⟨hg, hvig⟩ := Finset.mem_filter.mp hgP
  have hmin : ∀ h ∈ bundle a j, v j g * v i h ≤ v j h * v i g := fun h hh => by
    by_cases hvih : 0 < v i h
    · exact hminP h (Finset.mem_filter.mpr ⟨hh, hvih⟩)
    · rw [le_antisymm (le_of_not_gt hvih) (hv i h), mul_zero]; exact mul_nonneg (hv j h) hvig.le
  set ui := ∑ x ∈ bundle a i, v i x
  set uj := ∑ x ∈ bundle a j, v j x
  set uj' := ∑ x ∈ (bundle a j).erase g, v j x
  have huj : uj' + v j g = uj := Finset.sum_erase_add (bundle a j) (v j) hg
  have hsum : v j g * (∑ x ∈ bundle a j, v i x) ≤ uj * v i g := by
    rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_le_sum hmin
  have hkey : v j g * ui < uj' * v i g := by
    rcases (hv j g).eq_or_lt with h0 | hvjg
    · rw [← h0, add_zero] at huj; rw [← h0, zero_mul, huj]; exact mul_pos hj hvig
    · have hlt_i : ui + v i g < ∑ x ∈ bundle a j, v i x := by
        rw [← Finset.sum_erase_add (bundle a j) (v i) hg]
        exact add_lt_add_left (h2 g hg) (v i g)
      have hmul : v j g * ui + v j g * v i g < uj' * v i g + v j g * v i g := calc
        v j g * ui + v j g * v i g = v j g * (ui + v i g) := (mul_add _ _ _).symm
        _ < v j g * (∑ x ∈ bundle a j, v i x) := mul_lt_mul_of_pos_left hlt_i hvjg
        _ ≤ uj * v i g := hsum
        _ = uj' * v i g + v j g * v i g := by rw [← huj, add_mul]
      exact lt_of_add_lt_add_right hmul
  have huj' : 0 < uj' := pos_of_mul_pos_left ((mul_nonneg (hv j g) hi.le).trans_lt hkey) hvig.le
  refine ⟨g, hg, hvig, huj', ?_⟩
  calc ui * uj = ui * (uj' + v j g) := by rw [huj]
    _ = ui * uj' + v j g * ui := by rw [mul_add, mul_comm ui (v j g)]
    _ < ui * uj' + uj' * v i g := add_lt_add_right hkey (ui * uj')
    _ = (v i g + ui) * uj' := by rw [add_mul, add_comm, mul_comm uj' (v i g)]

private theorem nashSupport_update_of_mem_mem [Fintype α] [DecidableEq ι] [DecidableEq α]
    [CommSemiring R] [LinearOrder R] [IsStrictOrderedRing R] {v : ι → α → R} {a : α → ι}
    {i j : ι} {g : α} (hij : i ≠ j) (hi : i ∈ nashSupport v a) (hj : j ∈ nashSupport v a)
    (hg : g ∈ bundle a j) (hvig : 0 < v i g)
    (huj' : 0 < ∑ x ∈ (bundle a j).erase g, v j x) :
    nashSupport v (Function.update a g i) = nashSupport v a := by
  have hag : a g = j := mem_bundle.mp hg
  have hga : g ∉ bundle a i := fun h => hij ((mem_bundle.mp h).symm.trans hag)
  ext r
  simp only [mem_nashSupport]
  rcases eq_or_ne r i with rfl | hri
  · rw [bundle_update, ite_eq_left rfl, Finset.sum_insert hga]
    exact ⟨fun _ => mem_nashSupport.mp hi, fun h => add_pos hvig h⟩
  · rcases eq_or_ne r j with rfl | hrj
    · rw [bundle_update, ite_eq_right hij]
      exact ⟨fun _ => mem_nashSupport.mp hj, fun _ => huj'⟩
    · rw [bundle_update_eq_of_ne hri (hag.symm ▸ hrj)]

private theorem nashWelfare_update_gt [Fintype α] [DecidableEq ι] [DecidableEq α]
    [CommSemiring R] [LinearOrder R] [IsStrictOrderedRing R] {v : ι → α → R} {a : α → ι}
    {i j : ι} {g : α} (hij : i ≠ j) (hi : i ∈ nashSupport v a) (hj : j ∈ nashSupport v a)
    (hg : g ∈ bundle a j) (hvig : 0 < v i g)
    (huj' : 0 < ∑ x ∈ (bundle a j).erase g, v j x)
    (hmul : (∑ x ∈ bundle a i, v i x) * (∑ x ∈ bundle a j, v j x) <
      (v i g + ∑ x ∈ bundle a i, v i x) * (∑ x ∈ (bundle a j).erase g, v j x)) :
    nashWelfare v a < nashWelfare v (Function.update a g i) := by
  set a' := Function.update a g i
  have hag : a g = j := mem_bundle.mp hg
  have hga : g ∉ bundle a i := fun h => hij ((mem_bundle.mp h).symm.trans hag)
  have hbi : ∑ x ∈ bundle a' i, v i x = v i g + ∑ x ∈ bundle a i, v i x := by
    rw [bundle_update, ite_eq_left rfl, Finset.sum_insert hga]
  have hbj : ∑ x ∈ bundle a' j, v j x = ∑ x ∈ (bundle a j).erase g, v j x := by
    rw [bundle_update, ite_eq_right hij]
  have hsupp : nashSupport v a' = nashSupport v a :=
    nashSupport_update_of_mem_mem hij hi hj hg hvig huj'
  rw [nashWelfare_def, nashWelfare_def, hsupp]
  set S := nashSupport v a
  set S' := (S.erase i).erase j
  have hjS : j ∈ S.erase i := Finset.mem_erase.mpr ⟨hij.symm, hj⟩
  have hsplit (b : α → ι) :
      ∏ r ∈ S, ∑ x ∈ bundle b r, v r x =
        ((∑ x ∈ bundle b i, v i x) * (∑ x ∈ bundle b j, v j x)) *
          ∏ r ∈ S', ∑ x ∈ bundle b r, v r x := by
    rw [← Finset.mul_prod_erase S _ hi, ← Finset.mul_prod_erase (S.erase i) _ hjS, mul_assoc]
  rw [hsplit a, hsplit a', hbi, hbj]
  have hS'_eq : ∏ r ∈ S', ∑ x ∈ bundle a' r, v r x = ∏ r ∈ S', ∑ x ∈ bundle a r, v r x := by
    refine Finset.prod_congr rfl fun r hr => ?_
    obtain ⟨hrj, hri'⟩ := Finset.mem_erase.mp hr
    obtain ⟨hri, _⟩ := Finset.mem_erase.mp hri'
    rw [bundle_update_eq_of_ne hri (hag.symm ▸ hrj)]
  have hS'_pos : 0 < ∏ r ∈ S', ∑ x ∈ bundle a r, v r x :=
    Finset.prod_pos fun r hr => mem_nashSupport.mp
      (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hr))
  rw [hS'_eq]
  exact mul_lt_mul_of_pos_right hmul hS'_pos

private theorem isEF1_of_maxSupport_maxProd [Fintype α] [DecidableEq ι] [DecidableEq α]
    [CommSemiring R] [LinearOrder R] [IsStrictOrderedRing R] {v : ι → α → R} {a : α → ι}
    (hv : ∀ i g, 0 ≤ v i g)
    (hcard : ∀ b : α → ι, (nashSupport v b).card ≤ (nashSupport v a).card)
    (hprod : ∀ b : α → ι, nashSupport v b = nashSupport v a → nashWelfare v b ≤ nashWelfare v a) :
    IsEF1 (fun i A => ∑ g ∈ A, v i g) a := by
  refine isEF1_iff.mpr fun i j => ?_
  by_cases hj : j ∈ nashSupport v a
  · by_cases hi : i ∈ nashSupport v a
    · by_cases hij : i = j
      · subst hij; exact Or.inl le_rfl
      · by_contra hnot
        push Not at hnot
        obtain ⟨g, hg, hvig, huj', hmul⟩ := exists_transfer_of_not_ef1 hv
          (mem_nashSupport.mp hi) (mem_nashSupport.mp hj) hnot.left hnot.right
        have hsupp := nashSupport_update_of_mem_mem hij hi hj hg hvig huj'
        have hgt := nashWelfare_update_gt hij hi hj hg hvig huj' hmul
        exact not_le_of_gt hgt (hprod _ hsupp)
    · exact Or.inr (isEF1_of_notMem_mem hv hcard hi hj)
  · left
    rw [Finset.sum_eq_zero fun g hg => eq_zero_of_notMem_nashSupport hv hcard hprod hj hg]
    exact Finset.sum_nonneg fun g _ => hv i g

private theorem exists_maxSupport_maxProd [Nonempty ι] [DecidableEq ι] [Fintype α]
    [CommSemiring R] [LinearOrder R] (v : ι → α → R) :
    ∃ a : α → ι,
      (∀ b : α → ι, (nashSupport v b).card ≤ (nashSupport v a).card) ∧
      (∀ b : α → ι, nashSupport v b = nashSupport v a → nashWelfare v b ≤ nashWelfare v a) := by
  classical
  let C : Finset ℕ := (Finset.range (Fintype.card α + 1)).filter fun n =>
    ∃ b : α → ι, (nashSupport v b).card = n
  have hCmem : ∀ b : α → ι, (nashSupport v b).card ∈ C := fun b =>
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (card_nashSupport_le v b)),
      b, rfl⟩
  let aInit : α → ι := fun _ => Classical.arbitrary ι
  obtain ⟨m, hmC, hmmax⟩ := C.exists_max_image id ⟨(nashSupport v aInit).card, hCmem aInit⟩
  obtain ⟨a₀, ha₀⟩ := (Finset.mem_filter.mp hmC).right
  set S := nashSupport v a₀
  let f : (S → Finset α) → R := fun B => ∏ i : S, ∑ g ∈ B i, v i.val g
  let W : Finset R := (Finset.univ.image f).filter fun r =>
    ∃ b : α → ι, nashSupport v b = S ∧ nashWelfare v b = r
  have hWmem : ∀ b : α → ι, nashSupport v b = S → nashWelfare v b ∈ W := fun b hb => by
    refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨fun i => bundle b i.val,
      Finset.mem_univ _, ?_⟩, b, hb, rfl⟩
    rw [nashWelfare_def, hb, ← Finset.prod_coe_sort]
  obtain ⟨r, hrW, hrmax⟩ := W.exists_max_image id ⟨nashWelfare v a₀, hWmem a₀ rfl⟩
  obtain ⟨a, haS, har⟩ := (Finset.mem_filter.mp hrW).right
  refine ⟨a, fun b => ?_, fun b hb => ?_⟩
  · have hle : (nashSupport v b).card ≤ m := hmmax _ (hCmem b)
    rw [haS, ha₀]; exact hle
  · rw [har]; exact hrmax _ (hWmem b (hb.trans haS))

/-- Every allocation of maximum Nash welfare is Pareto optimal for nonnegative additive valuations
(Caragiannis, Kurokawa, Moulin, Procaccia, Shah and Wang, *The Unreasonable Fairness of Maximum
Nash Welfare*, ACM TEAC 7(3), Article 12, Theorem 3.2). -/
theorem IsMaxNashWelfare.isParetoOptimal [Fintype α] [DecidableEq ι]
    [CommSemiring R] [LinearOrder R] [IsStrictOrderedRing R] {v : ι → α → R} {a : α → ι}
    (h : IsMaxNashWelfare v a) (hv : ∀ i g, 0 ≤ v i g) :
    IsParetoOptimal (fun i A => ∑ g ∈ A, v i g) a := by
  rcases h with ⟨hcard, hprod⟩
  exact isParetoOptimal_of_maxSupport_maxProd hv hcard fun b hb =>
    hprod b (congrArg Finset.card hb)

/-- Every allocation of maximum Nash welfare is envy-free up to one good for nonnegative additive
valuations (Caragiannis, Kurokawa, Moulin, Procaccia, Shah and Wang, *The Unreasonable Fairness of
Maximum Nash Welfare*, ACM TEAC 7(3), Article 12, Theorem 3.2). -/
theorem IsMaxNashWelfare.isEF1 [Fintype α] [DecidableEq ι] [DecidableEq α]
    [CommSemiring R] [LinearOrder R] [IsStrictOrderedRing R] {v : ι → α → R} {a : α → ι}
    (h : IsMaxNashWelfare v a) (hv : ∀ i g, 0 ≤ v i g) :
    IsEF1 (fun i A => ∑ g ∈ A, v i g) a := by
  rcases h with ⟨hcard, hprod⟩
  exact isEF1_of_maxSupport_maxProd hv hcard fun b hb => hprod b (congrArg Finset.card hb)

/-- Existence of an allocation that is both envy-free up to one good and Pareto optimal for
nonnegative additive valuations (Caragiannis, Kurokawa, Moulin, Procaccia, Shah and Wang,
*The Unreasonable Fairness of Maximum Nash Welfare*, ACM TEAC 7(3), Article 12, Theorem 3.2). -/
theorem exists_isEF1_isParetoOptimal [DecidableEq ι] [Nonempty ι] [Fintype α] [DecidableEq α]
    [CommSemiring R] [LinearOrder R] [IsStrictOrderedRing R]
    (v : ι → α → R) (hv : ∀ i g, 0 ≤ v i g) :
    ∃ a : α → ι, IsEF1 (fun i A => ∑ g ∈ A, v i g) a ∧
      IsParetoOptimal (fun i A => ∑ g ∈ A, v i g) a := by
  obtain ⟨a, hcard, hprod⟩ := exists_maxSupport_maxProd v
  exact ⟨a, isEF1_of_maxSupport_maxProd hv hcard hprod,
    isParetoOptimal_of_maxSupport_maxProd hv hcard hprod⟩

end MainTheorem

section Sharpness

/-- Nonnegativity of `v` is necessary for `exists_isEF1_isParetoOptimal` and
`IsMaxNashWelfare.isEF1`: with one good valued `-1` by both players, every allocation maximizes
Nash welfare (empty support) yet none is EF1. -/
example :
    let v : Bool → Unit → ℤ := fun _ _ => -1
    (∀ a : Unit → Bool, IsMaxNashWelfare v a) ∧
      ¬ ∃ a : Unit → Bool, IsEF1 (fun i A => ∑ g ∈ A, v i g) a := by
  intro v
  have hsupp : ∀ a : Unit → Bool, nashSupport v a = ∅ := fun a => by
    ext i; simp only [mem_nashSupport, Finset.notMem_empty, iff_false, not_lt]
    exact Finset.sum_nonpos fun _ _ => by decide
  refine ⟨fun a => ⟨fun b => by rw [hsupp, hsupp], fun b _ => by
    simp [nashWelfare_def, hsupp]⟩, ?_⟩
  rintro ⟨a, ha⟩
  have h := isEF1_iff.mp ha (a ()) (!a ())
  have hba : bundle a (a ()) = {()} := by ext g; cases g; simp
  have hbo : bundle a (!a ()) = ∅ := by ext g; cases g; simp
  rw [hba, hbo] at h
  rcases h with hle | ⟨g, hg, _⟩
  · simp [v] at hle
  · exact Finset.notMem_empty g hg

/-- Nonnegativity of `v` is necessary for `IsMaxNashWelfare.isParetoOptimal`: with one good valued
`0` by player `false` and `-1` by player `true`, giving the good to `true` maximizes Nash welfare
(empty support) yet is strictly Pareto dominated by giving it to `false`. -/
example :
    let v : Bool → Unit → ℤ := fun i _ => if i then -1 else 0
    let a : Unit → Bool := fun _ => true
    IsMaxNashWelfare v a ∧ ¬ IsParetoOptimal (fun i A => ∑ g ∈ A, v i g) a := by
  intro v a
  have hsupp : ∀ b : Unit → Bool, nashSupport v b = ∅ := fun b => by
    ext i; simp only [mem_nashSupport, Finset.notMem_empty, iff_false, not_lt]
    exact Finset.sum_nonpos fun _ _ => by cases i <;> decide
  have hbf : bundle (fun _ : Unit => false) true = ∅ := by ext g; cases g; simp
  have hbt : bundle a true = {()} := by ext g; cases g; simp [a]
  refine ⟨⟨fun b => by rw [hsupp, hsupp], fun b _ => by simp [nashWelfare_def, hsupp]⟩, ?_⟩
  rw [isParetoOptimal_iff_not_exists, not_not]
  refine ⟨fun _ => false, fun i => ?_, true, ?_⟩
  · cases i
    · simp [v]
    · simp [v, hbf, hbt]
  · simp [v, hbf, hbt]

/-- Finiteness of `ι` is necessary for `exists_isMaxNashWelfare`: with infinitely many players
`i : ℕ` valuing a single good at `i + 1`, every allocation has support cardinality `1` and strictly
smaller Nash welfare than giving the good to player `a () + 1`. -/
example :
    let v : ℕ → Unit → ℕ := fun i _ => i + 1
    ∀ a : Unit → ℕ, ¬ IsMaxNashWelfare v a := by
  intro v a h
  have hconst (k : ℕ) : bundle (fun _ : Unit => k) k = {()} := by ext g; cases g; simp
  have hsupp : ∀ k : ℕ, nashSupport v (fun _ : Unit => k) = {k} := fun k => by
    ext i
    simp only [mem_nashSupport, Finset.mem_singleton]
    rcases eq_or_ne i k with rfl | hik
    · simp [hconst, v]
    · have hemp : bundle (fun _ : Unit => k) i = ∅ := by ext g; cases g; simp [Ne.symm hik]
      simp [hemp, hik]
  have haeq : a = fun _ => a () := funext fun g => by cases g; rfl
  let b : Unit → ℕ := fun _ => a () + 1
  have hcard : (nashSupport v b).card = (nashSupport v a).card := by
    rw [haeq, hsupp, hsupp, Finset.card_singleton, Finset.card_singleton]
  have hle := (isMaxNashWelfare_iff.mp h).right b hcard
  have hwa : nashWelfare v a = a () + 1 := by
    rw [haeq, nashWelfare_def, hsupp]; simp [hconst, v]
  have hwb : nashWelfare v b = a () + 2 := by
    rw [nashWelfare_def, hsupp]; simp [b, hconst, v]
  rw [hwa, hwb] at hle
  omega

/-- Pareto optimality alone does not imply EF1: for two goods valued `1` each by player `false` and
`2` each by player `true`, giving both goods to `true` maximizes total value `4` (hence is Pareto
optimal) yet is not EF1. -/
example :
    let v : Bool → Bool → ℕ := fun i _ => if i then 2 else 1
    let aUtil : Bool → Bool := fun _ => true
    IsParetoOptimal (fun i A => ∑ g ∈ A, v i g) aUtil ∧
      ¬ IsEF1 (fun i A => ∑ g ∈ A, v i g) aUtil := by
  intro v aUtil
  have hbf : bundle aUtil false = ∅ := by ext g; simp [aUtil]
  have hbt : bundle aUtil true = Finset.univ := by ext g; simp [aUtil]
  refine ⟨isParetoOptimal_of_max_sum fun b => ?_, fun hef1 => ?_⟩
  · have hcard : (bundle b false).card + (bundle b true).card = 2 := by
      have hunion : bundle b false ∪ bundle b true = Finset.univ := by
        ext g; cases h : b g <;> simp [h]
      rw [← Finset.card_union_of_disjoint (disjoint_bundle b Bool.false_ne_true), hunion]; decide
    have hsum : ∑ i : Bool, ∑ g ∈ bundle b i, v i g =
        (bundle b false).card + 2 * (bundle b true).card := by
      simp [v, mul_comm, add_comm]
    have ha : ∑ i : Bool, ∑ g ∈ bundle aUtil i, v i g = 4 := by
      simp [hbf, hbt, v]
    rw [hsum, ha]; omega
  · rcases isEF1_iff.mp hef1 false true with hle | ⟨g, _, hle⟩
    · simp [hbf, hbt, v] at hle
    · rw [hbf, hbt] at hle; cases g <;> simp [v] at hle

/-- In the same two-good instance, splitting the goods maximizes Nash welfare (product `2`) and
therefore gives an allocation that is both EF1 and Pareto optimal. -/
example :
    let v : Bool → Bool → ℕ := fun i _ => if i then 2 else 1
    let aSplit : Bool → Bool := id
    IsMaxNashWelfare v aSplit ∧
      IsEF1 (fun i A => ∑ g ∈ A, v i g) aSplit ∧
      IsParetoOptimal (fun i A => ∑ g ∈ A, v i g) aSplit := by
  intro v aSplit
  have hbSplit (i : Bool) : bundle aSplit i = {i} := by ext g; simp [aSplit]
  have hsupp : nashSupport v aSplit = Finset.univ := by
    ext i; cases i <;> simp [hbSplit, v]
  have hmnw : IsMaxNashWelfare v aSplit := by
    refine ⟨fun b => by rw [hsupp]; exact Finset.card_le_univ _, fun b hb => ?_⟩
    have hbsupp : nashSupport v b = Finset.univ :=
      Finset.eq_univ_of_card _ (hb.trans (by rw [hsupp, Finset.card_univ]))
    have hne : ∀ i, 1 ≤ (bundle b i).card := fun i => by
      have hpos := mem_nashSupport.mp (hbsupp.symm ▸ Finset.mem_univ i)
      rcases (bundle b i).eq_empty_or_nonempty with hemp | hne
      · simp [hemp] at hpos
      · exact Finset.Nonempty.card_pos hne
    have hcard : (bundle b false).card + (bundle b true).card = 2 := by
      have hunion : bundle b false ∪ bundle b true = Finset.univ := by
        ext g; cases h : b g <;> simp [h]
      rw [← Finset.card_union_of_disjoint (disjoint_bundle b Bool.false_ne_true), hunion]; decide
    have hbf : (bundle b false).card = 1 := by have := hne false; have := hne true; omega
    have hbt : (bundle b true).card = 1 := by have := hne false; have := hne true; omega
    simp [nashWelfare_def, hbsupp, hsupp, hbSplit, v, hbf, hbt]
  exact ⟨hmnw, hmnw.isEF1 fun _ _ => Nat.zero_le _, hmnw.isParetoOptimal fun _ _ => Nat.zero_le _⟩

/-- Nonemptiness of `ι` is necessary for `exists_isEF1_isParetoOptimal` and
`exists_isMaxNashWelfare`: with no players and one good, no allocation exists. -/
example : ¬ Nonempty (Unit → Empty) := fun ⟨a⟩ => (a ()).elim

end Sharpness

end TauCeti.FairDivision
