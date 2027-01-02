/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Projectivization.Collinear
public import TauCeti.LinearAlgebra.Projectivization.Independence
import Mathlib.GroupTheory.CosetCover
import TauCeti.LinearAlgebra.Dimension.ProperSubspace
import TauCeti.LinearAlgebra.LinearIndependent.Basic
import TauCeti.LinearAlgebra.Projectivization.Collinear

/-!
# Points of a projective space in general position

A family of points of the projective space `ℙ K V` of a vector space `V` of dimension `d` is in
**general position** if any finite number `r ≤ d` of its points, for distinct indices, are
independent (`Projectivization.IsGeneralPosition`). If `d ≥ 2`, such a family is injective, and on
the projective line this is the whole condition. In the projective plane the condition is that the
points are pairwise distinct and that no three of them are collinear
(`Projectivization.isGeneralPosition_iff_of_rank_eq_three`).

If `V` has finite dimension `d`, then `d` points in general position span it, so a linear map that
vanishes at them is zero (`Projectivization.IsGeneralPosition.eq_zero_of_apply_rep_eq_zero`).

A point `p` extends a tuple in general position exactly when `p` avoids the spans of the points of
the tuple, taken in numbers less than `d` (`Projectivization.isGeneralPosition_cons_iff`).
If `K` is infinite and `V` is nonzero, finitely many `n`-tuples in general position can be extended
by one common point (`Projectivization.exists_forall_isGeneralPosition_cons`), since `V` is not the
union of finitely many proper subspaces.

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

/-- If `V` has finite dimension `d`, a linear map that vanishes at `d` or more points in general
position, for distinct indices, is zero. -/
theorem IsGeneralPosition.eq_zero_of_apply_rep_eq_zero [FiniteDimensional K V] {W : Type*}
    [AddCommMonoid W] [Module K W] [Fintype κ] {x : ι → ℙ K V} (hx : IsGeneralPosition x)
    (h : Module.finrank K V ≤ Fintype.card κ) {e : κ → ι} (he : Function.Injective e)
    {f : V →ₗ[K] W} (hf : ∀ k, f (x (e k)).rep = 0) : f = 0 := by
  obtain ⟨g⟩ : Nonempty (Fin (Module.finrank K V) ↪ κ) :=
    Function.Embedding.nonempty_of_card_le (by simpa using h)
  have hli := independent_iff.1 <| hx.independent_comp (by simp [Module.finrank_eq_rank])
    (he.comp g.injective)
  refine LinearMap.ext_on (hli.span_eq_top_of_card_eq_finrank' (by simp)) ?_
  rintro _ ⟨k, rfl⟩
  exact hf (g k)

/-- If `V` has dimension at least two, points in general position are pairwise distinct. -/
theorem IsGeneralPosition.injective {x : ι → ℙ K V} (hx : IsGeneralPosition x)
    (h : 1 < Module.rank K V) : Function.Injective x := by
  intro i j hij
  by_contra hne
  have := (hx.independent_comp (by simpa using Cardinal.two_le_iff_one_lt.2 h)
    (Matrix.injective_pair_iff_ne.2 hne)).injective (a₁ := 0) (a₂ := 1) hij
  exact zero_ne_one this

/-- If `V` has dimension two, points of the projective line `ℙ K V` are in general position exactly
when they are pairwise distinct. -/
theorem isGeneralPosition_iff_injective_of_rank_eq_two (h : Module.rank K V = 2)
    {x : ι → ℙ K V} : IsGeneralPosition x ↔ Function.Injective x :=
  ⟨fun hx ↦ hx.injective (h ▸ Cardinal.one_lt_two),
    fun hx ↦ isGeneralPosition_iff.2 fun s hs ↦ (independent_iff_injective_of_card_le_two
      (by rw [Fintype.card_coe]; exact_mod_cast h ▸ hs)).2 (hx.comp Subtype.val_injective)⟩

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
  · exact independent_iff.1 ((independent_iff_injective_of_card_le_two
      (by simpa using hs)).2 (hx.comp Subtype.val_injective))
  · obtain ⟨i, j, k, hij, hik, hjk, rfl⟩ := Finset.card_eq_three.1 hs
    have := (linearIndepOn_univ_iff.2 ((key i j k).1 (hc i j k hij hik hjk))).image_of_comp
    convert this using 1
    ext a
    simp [or_comm, or_left_comm]

/-- A tuple `Fin.cons p x` of points is in general position exactly when `x` is, and the
representative of `p` avoids the span of any finite number, less than the dimension of `V`, of the
representatives of the points of `x`. -/
theorem isGeneralPosition_cons_iff {n : ℕ} {p : ℙ K V} {x : Fin n → ℙ K V} :
    IsGeneralPosition (Fin.cons p x : Fin (n + 1) → ℙ K V) ↔
      IsGeneralPosition x ∧ ∀ s : Finset (Fin n), (s.card : Cardinal) < Module.rank K V →
        p.rep ∉ span K ((fun i ↦ (x i).rep) '' (s : Set (Fin n))) := by
  classical
  let y : Fin (n + 1) → ℙ K V := Fin.cons p x
  -- a choice of points of `y` is a choice `t` of points of `x`, with or without the point `p`
  have hx (t : Finset (Fin n)) : LinearIndepOn K (fun i ↦ (y i).rep) (Fin.succ '' (t : Set _)) ↔
      LinearIndepOn K (fun i ↦ (x i).rep) (t : Set (Fin n)) := by
    have hy : (fun i ↦ (x i).rep) = (fun i ↦ (y i).rep) ∘ Fin.succ := by ext; simp [y]
    rw [hy]
    exact TauCeti.linearIndepOn_image_iff _ (Fin.succ_injective n).injOn
  have hp (t : Finset (Fin n)) :
      LinearIndepOn K (fun i ↦ (y i).rep) (insert 0 (Fin.succ '' (t : Set _))) ↔
        LinearIndepOn K (fun i ↦ (x i).rep) (t : Set (Fin n)) ∧
          p.rep ∉ span K ((fun i ↦ (x i).rep) '' (t : Set (Fin n))) := by
    rw [linearIndepOn_insert (by simp), hx, Set.image_image]
    simp only [y, Fin.cons_zero, Fin.cons_succ]
  have hcard (t : Finset (Fin n)) : (t.image Fin.succ).card = t.card :=
    Finset.card_image_of_injective t (Fin.succ_injective n)
  have hcard' (t : Finset (Fin n)) : ((insert 0 (t.image Fin.succ)).card : Cardinal) ≤
      Module.rank K V ↔ (t.card : Cardinal) < Module.rank K V := by
    rw [Finset.card_insert_of_notMem (by simp), hcard, Nat.cast_succ,
      Cardinal.natCast_add_one_le_iff]
  simp only [isGeneralPosition_iff_linearIndepOn]
  refine ⟨fun h ↦ ⟨fun t ht ↦ (hx t).1 ?_, fun t ht ↦ ((hp t).1 ?_).2⟩, fun ⟨h, h'⟩ s hs ↦ ?_⟩
  · simpa only [Finset.coe_image] using h (t.image Fin.succ) (by rwa [hcard])
  · simpa only [Finset.coe_insert, Finset.coe_image] using h _ ((hcard' t).2 ht)
  · obtain ⟨t, rfl | rfl⟩ : ∃ t : Finset (Fin n),
        s = t.image Fin.succ ∨ s = insert 0 (t.image Fin.succ) := by
      refine ⟨Finset.univ.filter fun i ↦ i.succ ∈ s, ?_⟩
      by_cases h0 : 0 ∈ s
      · exact .inr (by ext i; cases i using Fin.cases <;> simp [h0])
      · exact .inl (by ext i; cases i using Fin.cases <;> simp [h0])
    · rw [Finset.coe_image]
      exact (hx t).2 (h t (by rwa [hcard] at hs))
    · rw [Finset.coe_insert, Finset.coe_image]
      have ht := (hcard' t).1 hs
      exact (hp t).2 ⟨h t ht.le, h' t ht⟩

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
      simp only [W, Option.elim_some]
      intro htop
      obtain ⟨v, hv⟩ := exists_notMem_span_finset_of_card_lt_rank
        (s := a.2.val.image fun i ↦ (a.1.val i).rep)
        ((Nat.cast_le.2 Finset.card_image_le).trans_lt a.2.property)
      rw [Finset.coe_image, htop] at hv
      exact hv mem_top
  obtain ⟨v, hv⟩ : ∃ v, ∀ o, v ∉ W o := by
    by_contra! hcov
    obtain ⟨o, ho⟩ := Subspace.exists_eq_top_of_iUnion_eq_univ (p := W)
      (Set.eq_univ_of_forall fun v ↦ Set.mem_iUnion.2 (hcov v))
    exact hW o ho
  have hv0 : v ≠ 0 := fun h0 ↦ hv none (h0 ▸ zero_mem _)
  refine ⟨mk K v hv0, fun x hxS ↦ isGeneralPosition_cons_iff.2
    ⟨hx x hxS, fun s hs hmem ↦ hv (some ⟨⟨x, hxS⟩, s, hs⟩) ?_⟩⟩
  exact (mk_mem_projectivization_iff _ hv0).1 ((mem_projectivization_iff_rep_mem _ _).2 hmem)

end Projectivization
