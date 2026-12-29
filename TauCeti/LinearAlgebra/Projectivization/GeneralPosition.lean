/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Projectivization.Collinear
public import TauCeti.LinearAlgebra.Projectivization.Independence
import Mathlib.GroupTheory.CosetCover
import TauCeti.LinearAlgebra.Projectivization.Collinear

/-!
# Points of a projective space in general position

A family of points of the projective space `ℙ K V` of a vector space `V` of dimension `d` is in
**general position** if any finite number `r ≤ d` of its points, for distinct indices, are
independent (`Projectivization.IsGeneralPosition`). If `d ≥ 2`, such a family is injective, and on
the projective line this is the whole condition. In the projective plane the condition is that the
points are pairwise distinct and that no three of them are collinear
(`Projectivization.isGeneralPosition_iff_of_rank_eq_three`).

Over an infinite field, finitely many finite families in general position can be extended by one
common point (`Projectivization.exists_forall_isGeneralPosition_cons`), since `V` is not the union
of finitely many proper subspaces.

The analogous notion for vectors instead of points is `TauCeti.generalPositionSystem`.

## References

* C. A. Weibel, *The K-book: an introduction to algebraic K-theory*, Graduate Studies in
  Mathematics 145, AMS, 2013, Example VI.5.9.1.
-/

public section

open Submodule
open scoped LinearAlgebra.Projectivization

namespace Projectivization

variable {ι κ K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]

/-- A family of points of `ℙ K V` is in **general position** if any finite number of its points, at
most the dimension of `V`, are independent, for distinct indices. -/
def IsGeneralPosition (x : ι → ℙ K V) : Prop :=
  ∀ s : Finset ι, (s.card : Cardinal) ≤ Module.rank K V → Independent fun i : s ↦ x i

/-- Defining property of general position. -/
theorem isGeneralPosition_iff {x : ι → ℙ K V} :
    IsGeneralPosition x ↔
      ∀ s : Finset ι, (s.card : Cardinal) ≤ Module.rank K V → Independent fun i : s ↦ x i :=
  Iff.rfl

/-- General position in terms of the representatives of the points. -/
theorem isGeneralPosition_iff_linearIndepOn {x : ι → ℙ K V} :
    IsGeneralPosition x ↔
      ∀ s : Finset ι, (s.card : Cardinal) ≤ Module.rank K V →
        LinearIndepOn K (fun i ↦ (x i).rep) (s : Set ι) :=
  forall₂_congr fun _ _ ↦ independent_iff

/-- The empty family is in general position. -/
theorem isGeneralPosition_of_isEmpty [IsEmpty ι] (x : ι → ℙ K V) : IsGeneralPosition x :=
  isGeneralPosition_iff_linearIndepOn.2 fun s _ ↦ by simp [s.eq_empty_of_isEmpty]

/-- A family obtained from one in general position by omitting and permuting points is in general
position. -/
theorem IsGeneralPosition.comp {x : ι → ℙ K V} (hx : IsGeneralPosition x) {e : κ → ι}
    (he : Function.Injective e) : IsGeneralPosition (x ∘ e) := by
  rw [isGeneralPosition_iff_linearIndepOn] at hx ⊢
  intro s hs
  have h := hx (s.map ⟨e, he⟩) (by rwa [Finset.card_map])
  rw [Finset.coe_map] at h
  exact h.comp_of_image he.injOn

/-- A group acting linearly on `V` preserves and reflects general position. -/
@[simp]
theorem isGeneralPosition_smul_iff {G : Type*} [Group G] [DistribMulAction G V]
    [SMulCommClass G K V] (g : G) {x : ι → ℙ K V} :
    IsGeneralPosition (g • x) ↔ IsGeneralPosition x :=
  forall₂_congr fun s _ ↦ independent_smul_iff g (x := fun i : s ↦ x i)

/-- Finitely many points of a family in general position, for distinct indices, are independent if
their number is at most the dimension of `V`. -/
theorem IsGeneralPosition.independent_comp [Fintype κ] {x : ι → ℙ K V} (hx : IsGeneralPosition x)
    (h : (Fintype.card κ : Cardinal) ≤ Module.rank K V) {e : κ → ι} (he : Function.Injective e) :
    Independent (x ∘ e) := by
  have := isGeneralPosition_iff_linearIndepOn.1 (hx.comp he) Finset.univ h
  rw [Finset.coe_univ, linearIndepOn_univ_iff] at this
  exact independent_iff.2 this

/-- If `V` has dimension at least two, points in general position are pairwise distinct. -/
theorem IsGeneralPosition.injective {x : ι → ℙ K V} (hx : IsGeneralPosition x)
    (h : 1 < Module.rank K V) : Function.Injective x := by
  intro i j hij
  by_contra hne
  have := (hx.independent_comp (by simpa using Cardinal.two_le_iff_one_lt.2 h)
    (Matrix.injective_pair_iff_ne.2 hne)).injective (a₁ := 0) (a₂ := 1) hij
  exact zero_ne_one this

/-- At most two points of a family of pairwise distinct points are independent. -/
private theorem linearIndepOn_rep_of_card_le_two {x : ι → ℙ K V} (hx : Function.Injective x)
    {s : Finset ι} (hs : s.card ≤ 2) : LinearIndepOn K (fun i ↦ (x i).rep) (s : Set ι) := by
  classical
  obtain h | h | h : s.card = 0 ∨ s.card = 1 ∨ s.card = 2 := by omega
  · simp [Finset.card_eq_zero.1 h]
  · obtain ⟨i, rfl⟩ := Finset.card_eq_one.1 h
    simpa using rep_ne_zero (x i)
  · obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.1 h
    rw [Finset.coe_pair, LinearIndepOn.pair_iff _ hij, ← LinearIndependent.pair_iff,
      linearIndependent_pair_iff_ne]
    exact hx.ne hij

/-- If `V` has dimension two, points of the projective line `ℙ K V` are in general position exactly
when they are pairwise distinct. -/
theorem isGeneralPosition_iff_injective_of_rank_eq_two (h : Module.rank K V = 2)
    {x : ι → ℙ K V} : IsGeneralPosition x ↔ Function.Injective x :=
  ⟨fun hx ↦ hx.injective (h ▸ Cardinal.one_lt_two),
    fun hx ↦ isGeneralPosition_iff_linearIndepOn.2 fun _ hs ↦
      linearIndepOn_rep_of_card_le_two hx (by exact_mod_cast h ▸ hs)⟩

/-- If `V` has dimension three, points of the projective plane `ℙ K V` are in general position
exactly when they are pairwise distinct and no three of them are collinear. -/
theorem isGeneralPosition_iff_of_rank_eq_three (h : Module.rank K V = 3) {x : ι → ℙ K V} :
    IsGeneralPosition x ↔ Function.Injective x ∧
      ∀ i j k, i ≠ j → i ≠ k → j ≠ k → ¬ IsCollinear {x i, x j, x k} := by
  classical
  have key (i j k : ι) : ¬ IsCollinear {x i, x j, x k} ↔
      LinearIndependent K ((fun i ↦ (x i).rep) ∘ ![i, j, k]) := by
    have := linearIndependent_iff_not_isCollinear_mk (K := K) (x i).rep_ne_zero
      (x j).rep_ne_zero (x k).rep_ne_zero
    rw [mk_rep, mk_rep, mk_rep] at this
    rw [← this]
    congr! 1
    ext a
    fin_cases a <;> rfl
  have hinj {i j k : ι} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
      Function.Injective ![i, j, k] := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all
  refine ⟨fun hx ↦ ⟨hx.injective (by rw [h]; norm_num), fun i j k hij hik hjk ↦ (key i j k).2 <|
    independent_iff.1 (hx.independent_comp (by simp [h]) (hinj hij hik hjk))⟩, fun ⟨hx, hc⟩ ↦
    isGeneralPosition_iff_linearIndepOn.2 fun s hs ↦ ?_⟩
  obtain hs | hs := Nat.le_succ_iff.1 (show s.card ≤ 2 + 1 by exact_mod_cast h ▸ hs)
  · exact linearIndepOn_rep_of_card_le_two hx hs
  · obtain ⟨i, j, k, hij, hik, hjk, rfl⟩ := Finset.card_eq_three.1 hs
    have := (linearIndepOn_univ_iff.2 ((key i j k).1 (hc i j k hij hik hjk))).image_of_comp
    convert this using 1
    ext a
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.image_univ, Matrix.range_cons,
      Matrix.range_empty, Set.union_empty, Set.singleton_union]

/-- A family indexed by `Fin (n + 1)` is in general position if its tail is, and the representative
of its first point avoids the span of any finite number, less than the dimension of `V`, of the
other representatives. -/
private theorem isGeneralPosition_of_succ {n : ℕ} {x : Fin (n + 1) → ℙ K V}
    (hx : IsGeneralPosition fun i : Fin n ↦ x i.succ)
    (hp : ∀ s : Finset (Fin n), (s.card : Cardinal) < Module.rank K V →
      (x 0).rep ∉ span K ((fun i : Fin n ↦ (x i.succ).rep) '' (s : Set (Fin n)))) :
    IsGeneralPosition x := by
  classical
  rw [isGeneralPosition_iff_linearIndepOn] at hx ⊢
  intro s hs
  -- the indices chosen from the tail
  let t : Finset (Fin n) := Finset.univ.filter fun i ↦ i.succ ∈ s
  have ht : (s : Set (Fin (n + 1))) \ {0} = Fin.succ '' (t : Set (Fin n)) := by
    ext i
    cases i using Fin.cases <;> simp [t]
  have hcard : (s.erase 0).card = t.card := by
    rw [← Finset.card_image_of_injective t (Fin.succ_injective n)]
    congr 1
    exact_mod_cast ht
  have hsucc : LinearIndepOn K (fun i ↦ (x i).rep) ((s : Set (Fin (n + 1))) \ {0}) := by
    rw [ht]
    exact (hx t (hcard ▸ (Nat.cast_le.2 Finset.card_erase_le).trans hs)).image_of_comp
      (f := Fin.succ) (g := fun i ↦ (x i).rep)
  by_cases h0 : 0 ∈ s
  · rw [← Set.insert_sdiff_self_of_mem (Finset.mem_coe.2 h0), linearIndepOn_insert (by simp)]
    refine ⟨hsucc, ?_⟩
    rw [ht, Set.image_image]
    exact hp t (hcard ▸ (Nat.cast_lt.2 (Finset.card_erase_lt_of_mem h0)).trans_le hs)
  · rwa [Set.sdiff_singleton_eq_self (by simpa using h0)] at hsucc

/-- **General position can be extended.** If `V` is a nonzero vector space over an infinite
field, or division ring, then finitely many `n`-tuples of points of `ℙ K V` in general
position can be extended by one common point. -/
theorem exists_forall_isGeneralPosition_cons [Infinite K] [Nontrivial V] {n : ℕ}
    {S : Set (Fin n → ℙ K V)} (hS : S.Finite) (hx : ∀ x ∈ S, IsGeneralPosition x) :
    ∃ p : ℙ K V, ∀ x ∈ S, IsGeneralPosition (Fin.cons p x : Fin (n + 1) → ℙ K V) := by
  classical
  have := hS.to_subtype
  -- the point has to avoid zero, and the spans of the points of each tuple, taken in numbers less
  -- than the dimension of `V`
  let W : Option (S × {s : Finset (Fin n) // (s.card : Cardinal) < Module.rank K V}) →
      Submodule K V :=
    fun o ↦ o.elim ⊥ fun a ↦ span K ((fun i ↦ (a.1.val i).rep) '' (a.2.val : Set (Fin n)))
  have hW (o) : W o ≠ ⊤ := by
    cases o with
    | none => exact bot_ne_top
    | some a =>
      intro (htop : span K _ = ⊤)
      have hle := rank_span_finset_le (R := K) (a.2.val.image fun i ↦ (a.1.val i).rep)
      rw [Finset.coe_image, htop, rank_top] at hle
      exact (hle.trans (Nat.cast_le.2 Finset.card_image_le)).not_gt a.2.property
  obtain ⟨v, hv⟩ : ∃ v, ∀ o, v ∉ W o := by
    by_contra! hcov
    obtain ⟨o, ho⟩ := Subspace.exists_eq_top_of_iUnion_eq_univ (p := W)
      (Set.eq_univ_of_forall fun v ↦ Set.mem_iUnion.2 (hcov v))
    exact hW o ho
  have hv0 : v ≠ 0 := fun h0 ↦ hv none (h0 ▸ zero_mem _)
  refine ⟨mk K v hv0, fun x hxS ↦ isGeneralPosition_of_succ (by simpa using hx x hxS)
    fun s hs hmem ↦ hv (some ⟨⟨x, hxS⟩, s, hs⟩) ?_⟩
  simp only [Fin.cons_zero, Fin.cons_succ] at hmem
  obtain ⟨a, ha⟩ := exists_smul_eq_mk_rep K v hv0
  rw [← ha] at hmem
  exact (Submodule.smul_mem_iff_of_isUnit _ a.isUnit).1 hmem

end Projectivization
