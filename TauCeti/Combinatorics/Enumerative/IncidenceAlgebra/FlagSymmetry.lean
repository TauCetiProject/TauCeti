/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finset.Interval
public import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra.MobiusChains
import Mathlib.Data.Nat.Choose.Sum
import TauCeti.Order.Chain
import TauCeti.Order.Interval.Finset.Basic

/-!
# Symmetry of the flag h-vector of an Eulerian poset

A finite bounded poset `P` graded by `ℕ` is *Eulerian* if `μ(s, t) = (-1) ^ (ρ(t) - ρ(s))` for all
`s ≤ t`, where `ρ = grade ℕ`. Let `n = ρ(⊤)` be its rank. We prove that the flag h-vector of an
Eulerian poset is invariant under complementation of sets of grades in `{1, …, n - 1}`
(`TauCeti.flagH_compl`).

The proof counts chains. Fix a chain `C` from `a` to `b`. If the Eulerian condition holds in
`[a, b]`, then the alternating sum `∑ (-1) ^ (#D - 1)` over the chains `D ⊇ C` from `a` to `b` is
`(-1) ^ (ρ(b) - ρ(a))`, whatever `C` is; for `C = {a, b}` this is Philip Hall's theorem. Summing
over the chains `C` from `⊥` to `⊤` with a given set `T` of grades strictly between `0` and `n`
gives linear relations between the entries of the flag f-vector:
`∑ (-1) ^ (n - 1 - #V) α(V) = α(T)`, the sum over `T ⊆ V ⊆ {1, …, n - 1}`. By inclusion–exclusion
these relations say that the flag h-vector is symmetric.

## Main results

* `TauCeti.sum_chainsBetween_superset_neg_one_pow`: the alternating sum over the chains that
  contain a given chain.
* `TauCeti.sum_Icc_neg_one_pow_mul_flagF`: the relations between the entries of the flag f-vector
  of an Eulerian poset.
* `TauCeti.flagH_compl`: the flag h-vector of an Eulerian poset is symmetric.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 1, second edition, Corollary 3.16.6.
* M. M. Bayer and L. J. Billera, *Generalized Dehn–Sommerville relations for polytopes, spheres and
  Eulerian partially ordered sets*, Invent. Math. 79 (1985), 143–157, for linear relations between
  the entries of the flag f-vector.
* The statement of `TauCeti.flagH_compl` is adapted from `flagH_sdiff_eq` in
  `EnumerativeCombinatorics/Poset/Eulerian/EulerianPoset.lean` of
  [AxiomMath/EnumerativeCombinatorics](https://github.com/AxiomMath/EnumerativeCombinatorics),
  commit `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa` (Apache-2.0, by Colin Defant). The proof there
  uses Möbius functions of complementary subposets instead.
-/

public section

namespace TauCeti

open Finset IncidenceAlgebra

section Refinements

variable {P : Type*} [PartialOrder P] [LocallyFiniteOrder P] [DecidableEq P] {R : Type*} [Ring R]

/-- Let `C` be a chain from `a` to `b`, all of whose elements other than `b` are at most `y`. Then
replacing `b` by `y` gives a chain from `a` to `y`. -/
private theorem insert_erase_mem_chainsBetween {a b y : P} (hab : a ≠ b) (hay : a ≤ y)
    {C : Finset P} (hC : C ∈ chainsBetween a b) (hCy : ∀ z ∈ C.erase b, z ≤ y) :
    insert y (C.erase b) ∈ chainsBetween a y := by
  obtain ⟨hCsub, hCch, haC, -⟩ := mem_chainsBetween.1 hC
  refine mem_chainsBetween.2 ⟨insert_subset (mem_Icc.2 ⟨hay, le_rfl⟩) fun z hz =>
    mem_Icc.2 ⟨(mem_Icc.1 (hCsub (mem_of_mem_erase hz))).1, hCy z hz⟩, ?_,
    mem_insert_of_mem (mem_erase.2 ⟨hab, haC⟩), mem_insert_self _ _⟩
  rw [coe_insert]
  exact (hCch.mono (by simp)).insert fun z hz _ => Or.inr (hCy z hz)

/-- The signed count of the chains from `a` to `y < b` that contain `C` once `b` is added on top. -/
private theorem sum_chainsBetween_subset_insert {a b y : P} (hyb : y < b) (C : Finset P) :
    (∑ D ∈ chainsBetween a y, if C ⊆ insert b D then (-1 : R) ^ (#(insert b D) - 1) else 0) =
      -∑ D ∈ chainsBetween a y with insert y (C.erase b) ⊆ D, (-1 : R) ^ (#D - 1) := by
  rw [sum_filter, ← sum_neg_distrib]
  refine sum_congr rfl fun D hD => ?_
  obtain ⟨-, -, -, hyD⟩ := mem_chainsBetween.1 hD
  have hpos : #D ≠ 0 := card_ne_zero_of_mem hyD
  simp only [insert_subset_iff, hyD, true_and, ← subset_insert_iff,
    card_insert_of_notMem (notMem_of_mem_chainsBetween hyb hD), Nat.add_sub_cancel]
  split_ifs
  · rw [← Nat.sub_one_add_one hpos, pow_succ, Nat.add_sub_cancel, mul_neg_one]
  · rw [neg_zero]

variable [GradeOrder ℕ P]

/-- In an interval `[m, b]` with `m < b` whose Möbius values `μ(m, y)` are the signs of an Eulerian
poset, the signs of the elements other than `b` add up to minus the sign of `b`. -/
private theorem sum_Ico_neg_one_pow_grade {m b : P} (hmb : m < b)
    (h : ∀ y, m ≤ y → y ≤ b → mu R m y = (-1) ^ (grade ℕ y - grade ℕ m)) :
    ∑ y ∈ Ico m b, (-1 : R) ^ (grade ℕ y - grade ℕ m) = -(-1) ^ (grade ℕ b - grade ℕ m) := by
  rw [← h b hmb.le le_rfl, mu_eq_neg_sum_Ico_of_ne hmb.ne, neg_neg]
  exact sum_congr rfl fun y hy => (h y (mem_Ico.1 hy).1 (mem_Ico.1 hy).2.le).symm

/-- **The alternating sum over the chains that contain a given chain.** Suppose that
`μ(s, t) = (-1) ^ (ρ(t) - ρ(s))` for all `a ≤ s ≤ t ≤ b`, where `ρ = grade ℕ`. Then for every chain
`C` from `a` to `b`, the sum of `(-1) ^ (#D - 1)` over the chains `D ⊇ C` from `a` to `b` is
`(-1) ^ (ρ(b) - ρ(a))`. -/
theorem sum_chainsBetween_superset_neg_one_pow {a b : P}
    (h : ∀ s t, a ≤ s → s ≤ t → t ≤ b → mu R s t = (-1) ^ (grade ℕ t - grade ℕ s))
    {C : Finset P} (hC : C ∈ chainsBetween a b) :
    ∑ D ∈ chainsBetween a b with C ⊆ D, (-1 : R) ^ (#D - 1) =
      (-1) ^ (grade ℕ b - grade ℕ a) := by
  classical
  induction hN : #(Icc a b) using Nat.strong_induction_on generalizing b C with
  | _ N ih =>
  obtain ⟨hCsub, hCch, haC, hbC⟩ := mem_chainsBetween.1 hC
  have hab : a ≤ b := (mem_Icc.1 (hCsub haC)).2
  rcases hab.eq_or_lt with rfl | hab
  · obtain rfl : C = {a} := by simpa using hC
    simp [filter_singleton]
  -- Let `m` be the predecessor of `b` in `C`.
  obtain ⟨m, hm, hmax⟩ := (hCch.mono (by simp)).exists_isGreatest (C.erase b).finite_toSet
    (coe_nonempty.2 ⟨a, mem_erase.2 ⟨hab.ne, haC⟩⟩)
  obtain ⟨hmb, hmC⟩ := mem_erase.1 (mem_coe.1 hm)
  obtain ⟨ham, hmb'⟩ := mem_Icc.1 (hCsub hmC)
  replace hmb : m < b := hmb'.lt_of_ne hmb
  -- The chains `D ⊇ C` whose predecessor of `b` is `y` contribute `0` unless `m ≤ y`, in which case
  -- the induction hypothesis applies to the chain `insert y (C.erase b)` from `a` to `y`.
  have key : ∀ y ∈ Ico a b, (∑ D ∈ chainsBetween a y,
      if C ⊆ insert b D then (-1 : R) ^ (#(insert b D) - 1) else 0) =
      if m ≤ y then -(-1) ^ (grade ℕ y - grade ℕ a) else 0 := fun y hy => by
    obtain ⟨hay, hyb⟩ := mem_Ico.1 hy
    split_ifs with hmy
    · rw [sum_chainsBetween_subset_insert hyb, ih _ (hN ▸ card_Icc_lt_card_Icc_right hab.le
        le_rfl hyb) (fun s t hs hst ht => h s t hs hst (ht.trans hyb.le))
        (insert_erase_mem_chainsBetween hab.ne hay hC fun z hz => (hmax hz).trans hmy) rfl]
    · refine sum_eq_zero fun D hD => ite_eq_right fun hCD => hmy ?_
      have hmD := (mem_insert.1 (hCD hmC)).resolve_left hmb.ne
      exact (mem_Icc.1 ((mem_chainsBetween.1 hD).1 hmD)).2
  have hsplit : ∀ y, m ≤ y → (-1 : R) ^ (grade ℕ y - grade ℕ a) =
      (-1) ^ (grade ℕ m - grade ℕ a) * (-1) ^ (grade ℕ y - grade ℕ m) := fun y hy => by
    have h1 : grade ℕ a ≤ grade ℕ m := grade_mono ham
    have h2 : grade ℕ m ≤ grade ℕ y := grade_mono hy
    rw [← pow_add]
    congr 1
    omega
  calc _ = ∑ y ∈ Ico a b, if m ≤ y then -(-1 : R) ^ (grade ℕ y - grade ℕ a) else 0 := by
        rw [sum_filter, sum_chainsBetween_eq_sum_Ico hab.ne]
        exact sum_congr rfl key
    _ = ∑ y ∈ Ico m b, -((-1 : R) ^ (grade ℕ m - grade ℕ a) *
        (-1) ^ (grade ℕ y - grade ℕ m)) := by
        rw [← sum_filter, Ico_filter_le_of_left_le ham]
        exact sum_congr rfl fun y hy => congrArg Neg.neg (hsplit y (mem_Ico.1 hy).1)
    _ = _ := by
        rw [sum_neg_distrib, ← mul_sum,
          sum_Ico_neg_one_pow_grade hmb fun y hy hyb => h m y ham hy hyb, mul_neg, neg_neg,
          hsplit b hmb.le]

end Refinements

section Eulerian

variable {P : Type*} [PartialOrder P] [BoundedOrder P] [DecidableEq P] [LocallyFiniteOrder P]
  [GradeMinOrder ℕ P]

/-- For a set `V` of grades strictly between `0` and the grade of `⊤`, the flag f-vector at `V`
counts the chains from `⊥` to `⊤` that have exactly the grades `V` strictly between. -/
private theorem flagF_eq_card_chainsBetween {V : Finset ℕ} (hV : V ⊆ Ioo 0 (grade ℕ (⊤ : P))) :
    flagF P V = #{C ∈ chainsBetween (⊥ : P) ⊤ |
      C.image (grade ℕ) ∩ Ioo 0 (grade ℕ (⊤ : P)) = V} := by
  classical
  have hbot : ∀ {C : Finset P}, ⊥ ∈ C ↔ 0 ∈ C.image (grade ℕ) := fun {C} => by
    simp only [mem_image, ← bot_eq_zero, grade_eq_bot_iff, exists_eq_right]
  have htop : ∀ {C : Finset P}, ⊤ ∈ C ↔ grade ℕ (⊤ : P) ∈ C.image (grade ℕ) := fun {C} =>
    ⟨mem_image_of_mem _, fun h => by
      obtain ⟨y, hy, hyt⟩ := mem_image.1 h
      exact le_top.eq_of_not_lt (fun hlt => (grade_strictMono hlt).ne hyt) ▸ hy⟩
  have hle : ∀ {C : Finset P}, ∀ i ∈ C.image (grade ℕ), i ≤ grade ℕ (⊤ : P) := fun i hi => by
    obtain ⟨y, -, rfl⟩ := mem_image.1 hi
    exact grade_mono le_top
  rw [← flagF_insert_grade (x := (⊤ : P)) (fun _ => Or.inl le_top),
    ← flagF_insert_grade (x := (⊥ : P)) (fun _ => Or.inr bot_le), flagF_eq_natCard,
    grade_bot, bot_eq_zero, Nat.subtype_card]
  intro C
  rw [mem_filter, mem_chainsBetween, hbot, htop]
  constructor
  · rintro ⟨⟨-, hC, h0, hn⟩, hCV⟩
    refine ⟨hC, ?_⟩
    ext i
    have hi : i ∈ C.image (grade ℕ) ∧ i ∈ Ioo 0 (grade ℕ (⊤ : P)) ↔ i ∈ V := by
      rw [← hCV, mem_inter]
    have := hle (C := C) i
    grind
  · rintro ⟨hC, hCV⟩
    refine ⟨⟨fun y _ => mem_Icc.2 ⟨bot_le, le_top⟩, hC, by simp [hCV], by simp [hCV]⟩, ?_⟩
    rw [hCV, insert_inter_of_notMem (by simp), insert_inter_of_notMem (by simp),
      inter_eq_left.2 hV]

/-- Let `D` be a chain from `⊥` to `⊤`, and `T` a set of natural numbers. If every element of `T` is
the grade of an element of `D` other than `⊥` and `⊤`, then exactly one chain `C ⊆ D` from `⊥` to
`⊤` has exactly the grades `T` strictly between; otherwise there is none. -/
private theorem card_chainsBetween_subset {D : Finset P} (hD : D ∈ chainsBetween (⊥ : P) ⊤)
    (T : Finset ℕ) :
    #{C ∈ chainsBetween (⊥ : P) ⊤ | C.image (grade ℕ) ∩ Ioo 0 (grade ℕ (⊤ : P)) = T ∧ C ⊆ D} =
      if T ⊆ D.image (grade ℕ) ∩ Ioo 0 (grade ℕ (⊤ : P)) then 1 else 0 := by
  classical
  obtain ⟨-, hDch, hbD, htD⟩ := mem_chainsBetween.1 hD
  have hmid : ∀ x : P, grade ℕ x ∈ Ioo 0 (grade ℕ (⊤ : P)) ↔ x ≠ ⊥ ∧ x ≠ ⊤ := fun x => by
    rw [mem_Ioo, ← bot_eq_zero, bot_lt_iff_ne_bot, ne_eq, grade_eq_bot_iff]
    refine and_congr_right fun _ => ⟨fun h hx => h.ne (hx ▸ rfl), fun h =>
      grade_strictMono (lt_top_iff_ne_top.2 h)⟩
  split_ifs with hT
  · rw [card_eq_one]
    refine ⟨D.filter fun x => x = ⊥ ∨ x = ⊤ ∨ grade ℕ x ∈ T, ?_⟩
    have hinj := hDch.injOn_of_strictMonoOn
      ((grade_strictMono : StrictMono (grade ℕ : P → ℕ)).strictMonoOn _)
    ext C
    rw [mem_filter, mem_singleton]
    constructor
    · rintro ⟨hC, hCT, hCD⟩
      obtain ⟨-, -, hbC, htC⟩ := mem_chainsBetween.1 hC
      ext x
      rw [mem_filter]
      refine ⟨fun hx => ⟨hCD hx, ?_⟩, ?_⟩
      · by_contra! hne
        exact hne.2.2 (hCT ▸ mem_inter.2 ⟨mem_image_of_mem _ hx, (hmid x).2 ⟨hne.1, hne.2.1⟩⟩)
      · rintro ⟨hxD, rfl | rfl | hxT⟩
        · exact hbC
        · exact htC
        · rw [← hCT, mem_inter, mem_image] at hxT
          obtain ⟨⟨y, hy, hyx⟩, -⟩ := hxT
          exact hinj (hCD hy) hxD hyx ▸ hy
    · rintro rfl
      refine ⟨mem_chainsBetween.2 ⟨fun y _ => mem_Icc.2 ⟨bot_le, le_top⟩,
        hDch.mono (coe_subset.2 (filter_subset _ _)), by simp [hbD], by simp [htD]⟩, ?_,
        filter_subset _ _⟩
      ext i
      simp only [mem_inter, mem_image, mem_filter]
      constructor
      · rintro ⟨⟨x, ⟨-, hx⟩, rfl⟩, hi⟩
        exact (hx.resolve_left ((hmid x).1 hi).1).resolve_left ((hmid x).1 hi).2
      · intro hi
        obtain ⟨hiD, hiI⟩ := mem_inter.1 (hT hi)
        obtain ⟨x, hx, rfl⟩ := mem_image.1 hiD
        exact ⟨⟨x, ⟨hx, Or.inr (Or.inr hi)⟩, rfl⟩, hiI⟩
  · rw [card_eq_zero, filter_eq_empty_iff]
    rintro C - ⟨rfl, hCD⟩
    exact hT (inter_subset_inter_right (image_subset_image hCD))

/-- The sign of a chain `D` from `⊥` to `⊤`, in terms of its grades strictly between `0` and the
grade of `⊤`. -/
private theorem neg_one_pow_card_sdiff_image_grade (hpos : 0 < grade ℕ (⊤ : P)) {D : Finset P}
    (hD : D ∈ chainsBetween (⊥ : P) ⊤) :
    (-1 : ℤ) ^ #(Ioo 0 (grade ℕ (⊤ : P)) \ (D.image (grade ℕ) ∩ Ioo 0 (grade ℕ (⊤ : P)))) =
      (-1) ^ grade ℕ (⊤ : P) * (-1) ^ (#D - 1) := by
  obtain ⟨-, hDch, hbD, htD⟩ := mem_chainsBetween.1 hD
  have hcard : #(D.image (grade ℕ)) = #D := card_image_of_injOn <|
    hDch.injOn_of_strictMonoOn ((grade_strictMono : StrictMono (grade ℕ : P → ℕ)).strictMonoOn _)
  have h0 : 0 ∈ D.image (grade ℕ) := mem_image.2 ⟨⊥, hbD, by simp⟩
  have h1 : grade ℕ (⊤ : P) ∈ (D.image (grade ℕ)).erase 0 :=
    mem_erase.2 ⟨hpos.ne', mem_image_of_mem _ htD⟩
  have hI : D.image (grade ℕ) ∩ Ioo 0 (grade ℕ (⊤ : P)) =
      ((D.image (grade ℕ)).erase 0).erase (grade ℕ (⊤ : P)) := by
    ext i
    have hi : i ∈ D.image (grade ℕ) → i ≤ grade ℕ (⊤ : P) := fun hi => by
      obtain ⟨y, -, rfl⟩ := mem_image.1 hi
      exact grade_mono le_top
    simp only [mem_inter, mem_erase, mem_Ioo]
    grind
  have h2 := card_erase_add_one h1
  have h3 := card_erase_add_one h0
  have h4 := card_sdiff_add_card_eq_card
    (inter_subset_right : D.image (grade ℕ) ∩ Ioo 0 (grade ℕ (⊤ : P)) ⊆ _)
  rw [Nat.card_Ioo] at h4
  rw [← hI] at h2
  rw [← pow_add, neg_one_pow_congr]
  grind

/-- **Linear relations between the entries of the flag f-vector of an Eulerian poset.** Let `P` be
an Eulerian poset of rank `n`, that is, `μ(s, t) = (-1) ^ (ρ(t) - ρ(s))` for all `s ≤ t`, where
`ρ = grade ℕ` and `n = ρ(⊤)`. Then for every `T ⊆ {1, …, n - 1}`, the sum of
`(-1) ^ (n - 1 - #V) * flagF P V` over the sets `V` with `T ⊆ V ⊆ {1, …, n - 1}` is `flagF P T`. -/
theorem sum_Icc_neg_one_pow_mul_flagF
    (hP : ∀ s t : P, s ≤ t → mu ℤ s t = (-1) ^ (grade ℕ t - grade ℕ s))
    {T : Finset ℕ} (hT : T ⊆ Ioo 0 (grade ℕ (⊤ : P))) :
    ∑ V ∈ Icc T (Ioo 0 (grade ℕ (⊤ : P))),
      (-1 : ℤ) ^ #(Ioo 0 (grade ℕ (⊤ : P)) \ V) * flagF P V = flagF P T := by
  classical
  set n := grade ℕ (⊤ : P) with hn
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · have hI : Ioo 0 n = ∅ := by simp [h0]
    rw [hI, subset_empty] at hT
    simp [hI, hT]
  calc _ = ∑ V ∈ Icc T (Ioo 0 n), ∑ D ∈ chainsBetween (⊥ : P) ⊤ with
        D.image (grade ℕ) ∩ Ioo 0 n = V, (-1 : ℤ) ^ n * (-1) ^ (#D - 1) := by
        refine sum_congr rfl fun V hV => ?_
        rw [flagF_eq_card_chainsBetween (mem_Icc.1 hV).2, mul_comm, ← nsmul_eq_mul, ← sum_const]
        refine sum_congr rfl fun D hD => ?_
        rw [← (mem_filter.1 hD).2]
        exact neg_one_pow_card_sdiff_image_grade hpos (mem_filter.1 hD).1
    _ = ∑ D ∈ chainsBetween (⊥ : P) ⊤,
        ∑ C ∈ chainsBetween (⊥ : P) ⊤ with C.image (grade ℕ) ∩ Ioo 0 n = T ∧ C ⊆ D,
          (-1 : ℤ) ^ n * (-1) ^ (#D - 1) := by
        rw [sum_fiberwise_eq_sum_filter, sum_filter]
        refine sum_congr rfl fun D hD => ?_
        rw [sum_const, card_chainsBetween_subset hD, ← hn]
        simp [mem_Icc]
    _ = ∑ C ∈ chainsBetween (⊥ : P) ⊤ with C.image (grade ℕ) ∩ Ioo 0 n = T,
        ∑ D ∈ chainsBetween (⊥ : P) ⊤ with C ⊆ D, (-1 : ℤ) ^ n * (-1) ^ (#D - 1) :=
        sum_comm' fun D C => by simp only [mem_filter]; tauto
    _ = ∑ C ∈ chainsBetween (⊥ : P) ⊤ with C.image (grade ℕ) ∩ Ioo 0 n = T, 1 := by
        refine sum_congr rfl fun C hC => ?_
        rw [← mul_sum, sum_chainsBetween_superset_neg_one_pow (fun s t _ hst _ => hP s t hst)
          (mem_filter.1 hC).1, grade_bot, bot_eq_zero, Nat.sub_zero, ← hn, ← mul_pow]
        simp
    _ = flagF P T := by rw [flagF_eq_card_chainsBetween hT, card_eq_sum_ones]; simp [hn]

/-- **Symmetry of the flag h-vector of an Eulerian poset.** Let `P` be an Eulerian poset of rank
`n`, that is, `μ(s, t) = (-1) ^ (ρ(t) - ρ(s))` for all `s ≤ t`, where `ρ = grade ℕ` and `n = ρ(⊤)`.
Then `flagH P ({1, …, n - 1} \ S) = flagH P S` for every `S ⊆ {1, …, n - 1}`. -/
theorem flagH_compl (hP : ∀ s t : P, s ≤ t → mu ℤ s t = (-1) ^ (grade ℕ t - grade ℕ s))
    {S : Finset ℕ} (hS : S ⊆ Ioo 0 (grade ℕ (⊤ : P))) :
    flagH P (Ioo 0 (grade ℕ (⊤ : P)) \ S) = flagH P S := by
  refine (flagH_eq_of_forall_flagF_eq_sum P
    (fun U => flagH P (Ioo 0 (grade ℕ (⊤ : P)) \ U)) fun T hTS => ?_).symm
  rw [← sum_Icc_neg_one_pow_mul_flagF hP (hTS.trans hS)]
  set N := Ioo 0 (grade ℕ (⊤ : P))
  -- Exchange the sums over `U ⊆ T` and `V ⊆ N \ U`; the sum over `U ⊆ T \ V` of the signs vanishes
  -- unless `T ⊆ V`.
  have hsign : ∀ V, ∀ U ∈ (T \ V).powerset,
      (-1 : ℤ) ^ #((N \ U) \ V) = (-1) ^ #(N \ V) * (-1) ^ #U := by
    intro V U hU
    obtain ⟨hUT, hUV⟩ := subset_sdiff.1 (mem_powerset.1 hU)
    have h := card_sdiff_add_card_eq_card
      (subset_sdiff.2 ⟨hUT.trans (hTS.trans hS), hUV⟩ : U ⊆ N \ V)
    rw [sdiff_right_comm, ← h, pow_add, mul_assoc, ← mul_pow]
    simp
  symm
  calc _ = ∑ U ∈ T.powerset, ∑ V ∈ (N \ U).powerset, (-1 : ℤ) ^ #((N \ U) \ V) * flagF P V :=
        sum_congr rfl fun U _ => flagH_def ..
    _ = ∑ V ∈ N.powerset, ∑ U ∈ (T \ V).powerset, (-1 : ℤ) ^ #((N \ U) \ V) * flagF P V :=
        sum_comm' fun U V => by
          simp only [mem_powerset, subset_sdiff, disjoint_comm (a := U)]
          tauto
    _ = ∑ V ∈ N.powerset, if T ⊆ V then (-1 : ℤ) ^ #(N \ V) * flagF P V else 0 := by
        refine sum_congr rfl fun V _ => ?_
        rw [← sum_mul, sum_congr rfl (hsign V), ← mul_sum, sum_powerset_neg_one_pow_card]
        simp only [sdiff_eq_empty_iff_subset, mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
    _ = _ := by
        rw [← sum_filter]
        refine sum_congr ?_ fun _ _ => rfl
        ext V
        simp [and_comm]

end Eulerian

end TauCeti
