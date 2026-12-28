/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.BackAndForth.Equivalence
public import Mathlib.Data.Set.Card
import Mathlib.Data.Fin.Tuple.Reflection

/-!
# Back-and-forth levels in unary languages

The unary profile of a point is the set of unary relation symbols it satisfies. In a relational
language of arity at most one, a move either repeats an entry of the current tuple or uses up
one new point of a specified profile. Thus two tuples agree at level `k` exactly when they have
the same atomic type and, for each profile, the numbers of unused points agree up to `k`
(`TauCeti.bfEquiv_natCast_iff_of_unary`). The atomic type accounts for nullary symbols as well.

The proof generalizes the original pure-set calculation in
`TauCeti.ModelTheory.BackAndForth.PureSet`, which now follows by taking the unique profile.
If the unused counts agree without truncation, the same argument works at every ordinal
(`TauCeti.SameAtomicType.bfEquiv_of_encard_unaryProfile_eq`).
From level `ω` on, this agreement is also necessary (`TauCeti.bfEquiv_iff_of_omega0_le_of_unary`).
There is no bound on the number of predicates. Even with infinitely many, a single move tests
the entire profile of the chosen point.
-/

public section

universe u v w w' o

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure Fin Set

namespace FirstOrder.Language

/-- The set of unary relation symbols true of a point. -/
def unaryProfile (L : Language.{u, v}) {M : Type w} [L.Structure M] (x : M) :
    Set (L.Relations 1) :=
  {R | RelMap R ![x]}

@[simp]
theorem mem_unaryProfile {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {x : M} {R : L.Relations 1} :
    R ∈ L.unaryProfile x ↔ RelMap R ![x] :=
  Iff.rfl

end FirstOrder.Language

namespace TauCeti

variable {L : Language.{u, v}} [L.IsRelational]
  {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]
  {n : ℕ} {a : Fin n → M} {b : Fin n → N} {x : M} {y : N}

/-- Corresponding entries of tuples of the same atomic type have the same unary profile. -/
theorem SameAtomicType.unaryProfile_eq (h : SameAtomicType (L := L) a b) (i : Fin n) :
    L.unaryProfile (a i) = L.unaryProfile (b i) := by
  ext R
  simpa only [mem_unaryProfile, Matrix.cons_fin_one, Function.comp_def] using h.rel_iff R ![i]

variable [∀ m, IsEmpty (L.Relations (m + 2))]

/-- In a unary language a matching extension must repeat the same entries and match the new
profile. These conditions suffice, since the original tuples already agree on nullary symbols. -/
theorem SameAtomicType.snoc_iff_of_unary (h : SameAtomicType (L := L) a b) :
    SameAtomicType (L := L) (snoc a x) (snoc b y) ↔
      (∀ i, a i = x ↔ b i = y) ∧ L.unaryProfile x = L.unaryProfile y := by
  constructor
  · intro hs
    exact ⟨(forall_snoc_eq_iff_snoc_eq.mp hs.eq_iff).2, by
      simpa only [snoc_last] using hs.unaryProfile_eq (last n)⟩
  rintro ⟨he, hp⟩
  refine (sameAtomicType_iff _ _).2 ⟨forall_snoc_eq_iff_snoc_eq.mpr ⟨h.eq_iff, he⟩, ?_⟩
  intro m R f
  match m, R, f with
  | 0, R, f =>
    rw [Subsingleton.elim (snoc a x ∘ f) (a ∘ Fin.elim0),
      Subsingleton.elim (snoc b y ∘ f) (b ∘ Fin.elim0)]
    exact h.rel_iff R Fin.elim0
  | 1, R, f =>
    have hp' : ∀ i, L.unaryProfile ((snoc a x : Fin (n + 1) → M) i) =
        L.unaryProfile ((snoc b y : Fin (n + 1) → N) i) := by
      rw [forall_fin_succ']
      simpa only [snoc_castSucc, snoc_last] using And.intro h.unaryProfile_eq hp
    have hf : f = ![f 0] := (FinVec.etaExpand_eq f).symm
    rw [hf]
    simpa only [mem_unaryProfile, Matrix.cons_fin_one, Function.comp_def] using
      Set.ext_iff.mp (hp' (f 0)) R
  | _ + 2, R, _ => exact isEmptyElim R

omit [L.IsRelational] [∀ m, IsEmpty (L.Relations (m + 2))] in
/-- Playing a fresh point reduces both the supply of its profile and the cutoff by one. -/
private theorem min_encard_profile_snoc_iff {p : Set (L.Relations 1)} {k : ℕ∞}
    (hx : x ∈ {z | L.unaryProfile z = p} \ range a)
    (hy : y ∈ {z | L.unaryProfile z = p} \ range b) :
    min ({z | L.unaryProfile z = p} \ range (snoc a x)).encard k =
        min ({z | L.unaryProfile z = p} \ range (snoc b y)).encard k ↔
      min ({z | L.unaryProfile z = p} \ range a).encard (k + 1) =
        min ({z | L.unaryProfile z = p} \ range b).encard (k + 1) := by
  simp only [range_snoc, ← union_singleton, ← Set.sdiff_sdiff]
  rw [← encard_sdiff_singleton_add_one hx, ← encard_sdiff_singleton_add_one hy,
    min_add_add_right, min_add_add_right]
  exact (ENat.add_left_injective_of_ne_top ENat.one_ne_top).eq_iff.symm

/-- A match for one more round, keeping all the counts needed in the remaining rounds. -/
private theorem exists_snoc_of_min_encard_profile_eq (hab : SameAtomicType (L := L) a b)
    {k : ℕ∞} (h : ∀ p : Set (L.Relations 1),
      min ({z | L.unaryProfile z = p} \ range a).encard (k + 1) =
        min ({z | L.unaryProfile z = p} \ range b).encard (k + 1)) (x : M) :
    ∃ y : N, SameAtomicType (L := L) (snoc a x) (snoc b y) ∧
      ∀ p : Set (L.Relations 1),
        min ({z | L.unaryProfile z = p} \ range (snoc a x)).encard k =
          min ({z | L.unaryProfile z = p} \ range (snoc b y)).encard k := by
  have lower (p) := congrArg (min · k) (h p)
  simp only [min_assoc, min_eq_right le_self_add] at lower
  by_cases hx : x ∈ range a
  · obtain ⟨i, rfl⟩ := hx
    refine ⟨b i, hab.snoc_iff_of_unary.mpr ⟨fun j => hab.eq_iff j i, hab.unaryProfile_eq i⟩,
      fun p => ?_⟩
    simpa only [range_snoc, insert_eq_of_mem (mem_range_self i)] using lower p
  have hx' : x ∈ {z | L.unaryProfile z = L.unaryProfile x} \ range a := ⟨rfl, hx⟩
  obtain ⟨y, hy⟩ : ({z | L.unaryProfile z = L.unaryProfile x} \ range b).Nonempty := by
    rw [← one_le_encard_iff_nonempty]
    apply le_trans _ (min_le_left _ (k + 1))
    rw [← h]
    exact le_min (one_le_encard_iff_nonempty.mpr ⟨x, hx'⟩) le_add_self
  have hp : L.unaryProfile y = L.unaryProfile x := hy.1
  refine ⟨y, hab.snoc_iff_of_unary.mpr ⟨fun i =>
    iff_of_false (fun e => hx ⟨i, e⟩) (fun e => hy.2 ⟨i, e⟩), hp.symm⟩, fun p => ?_⟩
  by_cases he : L.unaryProfile x = p
  · subst p
    exact (min_encard_profile_snoc_iff hx' hy).mpr (h _)
  rw [range_snoc, range_snoc, sdiff_insert_of_notMem he,
    sdiff_insert_of_notMem (hp ▸ he : L.unaryProfile y ≠ p)]
  exact lower p

/-- In a unary language, tuples of the same atomic type are equivalent at every level if
each profile has the same number of unused realizations in both structures, counting all
infinite supplies as `⊤`. -/
theorem SameAtomicType.bfEquiv_of_encard_unaryProfile_eq (hab : SameAtomicType (L := L) a b)
    (h : ∀ p : Set (L.Relations 1),
      ({z | L.unaryProfile z = p} \ range a).encard =
        ({z | L.unaryProfile z = p} \ range b).encard) (α : Ordinal.{o}) :
    BFEquiv (L := L) α n a b := by
  induction α using Ordinal.limitRecOn generalizing n with
  | zero => exact BFEquiv.zero.mpr hab
  | add_one α ih =>
    refine (BFEquiv.add_one α a b).mpr ⟨ih hab h, fun x => ?_, fun y => ?_⟩
    · obtain ⟨y, hs, hm⟩ := exists_snoc_of_min_encard_profile_eq hab (k := ⊤) (by simpa) x
      exact ⟨y, ih hs (by simpa using hm)⟩
    · obtain ⟨x, hs, hm⟩ := exists_snoc_of_min_encard_profile_eq hab.symm (k := ⊤)
        (by simpa using fun p => (h p).symm) y
      exact ⟨x, ih hs.symm (fun p => by simpa using (hm p).symm)⟩
  | limit α hα ih => exact (BFEquiv.limit hα a b).mpr fun β hβ => ih β hβ hab h

/-- **Finite back-and-forth equivalence in unary languages.** For each exact unary profile,
count the elements outside the tuple realizing that profile, stopping at `k`. Agreement of all
these counts and of the atomic types is equivalent to agreement at level `k`. -/
theorem bfEquiv_natCast_iff_of_unary (k : ℕ) (a : Fin n → M) (b : Fin n → N) :
    BFEquiv (L := L) (k : Ordinal.{o}) n a b ↔
      SameAtomicType (L := L) a b ∧ ∀ p : Set (L.Relations 1),
        min ({z | L.unaryProfile z = p} \ range a).encard k =
          min ({z | L.unaryProfile z = p} \ range b).encard k := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ, BFEquiv.add_one]
    simp only [ih, Nat.cast_succ]
    constructor
    · rintro ⟨⟨hab, -⟩, hf, hb⟩
      refine ⟨hab, fun p => ?_⟩
      by_cases hM : ({z | L.unaryProfile z = p} \ range a).Nonempty
      · obtain ⟨x, hx⟩ := hM
        obtain ⟨y, hs, hm⟩ := hf x
        obtain ⟨he, hp⟩ := hab.snoc_iff_of_unary.mp hs
        exact (min_encard_profile_snoc_iff hx (y := y) (b := b)
          ⟨hp.symm.trans hx.1, fun ⟨i, e⟩ => hx.2 ⟨i, (he i).mpr e⟩⟩).mp (hm p)
      by_cases hN : ({z | L.unaryProfile z = p} \ range b).Nonempty
      · obtain ⟨y, hy⟩ := hN
        obtain ⟨x, hs, -⟩ := hb y
        obtain ⟨he, hp⟩ := hab.snoc_iff_of_unary.mp hs
        exact (hM ⟨x, hp.trans hy.1, fun ⟨i, e⟩ => hy.2 ⟨i, (he i).mp e⟩⟩).elim
      simp [not_nonempty_iff_eq_empty.mp hM, not_nonempty_iff_eq_empty.mp hN]
    · rintro ⟨hab, hm⟩
      refine ⟨⟨hab, fun p => ?_⟩, exists_snoc_of_min_encard_profile_eq hab hm, fun y => ?_⟩
      · simpa only [min_assoc, min_eq_right le_self_add] using
          congrArg (min · (k : ℕ∞)) (hm p)
      obtain ⟨x, hs, hx⟩ := exists_snoc_of_min_encard_profile_eq hab.symm
        (fun p => (hm p).symm) y
      exact ⟨x, hs.symm, fun p => (hx p).symm⟩

/-- From level `ω` on, tuples in a unary language are back-and-forth equivalent exactly when
they have the same atomic type and each profile has the same number of unused realizations,
counting all infinite supplies as `⊤`. -/
theorem bfEquiv_iff_of_omega0_le_of_unary {α : Ordinal.{o}} (hα : Ordinal.omega0 ≤ α)
    (a : Fin n → M) (b : Fin n → N) :
    BFEquiv (L := L) α n a b ↔
      SameAtomicType (L := L) a b ∧ ∀ p : Set (L.Relations 1),
        ({z | L.unaryProfile z = p} \ range a).encard =
          ({z | L.unaryProfile z = p} \ range b).encard := by
  refine ⟨fun h => ?_, fun h => h.1.bfEquiv_of_encard_unaryProfile_eq h.2 α⟩
  have hk (k : ℕ) := (bfEquiv_natCast_iff_of_unary k a b).mp
    (h.mono ((Ordinal.natCast_lt_omega0 k).le.trans hα))
  refine ⟨(hk 0).1, fun p => ENat.eq_of_forall_natCast_le_iff fun k => ?_⟩
  simp only [← min_eq_left_iff, min_comm (k : ℕ∞), (hk k).2 p]

end TauCeti
