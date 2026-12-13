/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.Finsupp.Prod
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Margins of arrays whose rows are symmetric about the diagonal

Let `a : ℤ × ℤ →₀ ℕ` be a finitely supported array of natural numbers whose rows are symmetric
about the diagonal: `a (i, i + j) = a (i, i - j)` for all `i j`. Its row margin is the push-forward
`a.mapDomain Prod.fst`, with value `∑ k, a (i, k)` at `i`, and its column margin is
`a.mapDomain Prod.snd`, with value `∑ k, a (k, i)` at `i`. This file proves Property A of
Ciubotaru and Harris: either `a` is supported on the diagonal and the two margins agree, or the
column margin exceeds the row margin at the largest index where the margins differ.

Such arrays arise from the weight-monodromy filtration of a lisse sheaf `L` on a curve at a point
`u` where it ramifies: `a (i, k)` is the multiplicity of Frobenius weight `k` at `u` in the
graded piece of weight `i` of `L`. Each graded piece is pure at `u`, so powers of the monodromy
operator identify its weights `i + j` and `i - j`, which is the row symmetry. The row margin is
then the global weight pattern and the column margin the weights at `u`. Property A is the
combinatorial step in the elimination of extraneous Satake parameters over function fields.

## Main results

* `Finsupp.mapDomain_fst_le_mapDomain_snd_of_forall_lt`: if the margins of a row-symmetric array
  agree above `i₀`, then at `i₀` the row margin is at most the column margin.
* `Finsupp.mapDomain_fst_lt_mapDomain_snd_of_isGreatest`: at the largest index where the margins
  of a row-symmetric array differ, the row margin is smaller than the column margin.
* `Finsupp.mapDomain_fst_eq_mapDomain_snd_iff_support_subset_diagonal`: a row-symmetric array has
  equal margins if and only if it is supported on the diagonal.

## References

* D. Ciubotaru and M. Harris, *On the generalized Ramanujan and Arthur conjectures over function
  fields*, arXiv:2311.15300, §10.2, Property A and its proof, and Remark 10.8. The proof here is a
  direct form of their downward induction: it locates the largest coordinate `m` of an
  off-diagonal point of the support and shows that the margins agree above `m` and that the
  column margin is larger at `m`.
-/

public section

namespace Finsupp

variable {a : ℤ × ℤ →₀ ℕ}

/-- Row symmetry about the diagonal, written as a reflection: `a (i, k) = a (i, 2 * i - k)`. -/
private lemma apply_eq_apply_two_mul_sub (h : ∀ i j, a (i, i + j) = a (i, i - j)) (i k : ℤ) :
    a (i, k) = a (i, 2 * i - k) := by
  have := h i (k - i)
  rwa [add_sub_cancel, show i - (k - i) = 2 * i - k by omega] at this

/-- If every off-diagonal point of the support of a row-symmetric array has both coordinates at
most `m`, then every off-diagonal point of the support has first coordinate below `m`: a point
`(m, k)` with `k ≠ m` would reflect in its row to the off-diagonal point `(m, 2 * m - k)`, and one
of `k` and `2 * m - k` exceeds `m`. -/
private lemma fst_lt_of_forall_max_le (h : ∀ i j, a (i, i + j) = a (i, i - j)) {m : ℤ}
    (hm : ∀ p ∈ a.support, p.1 ≠ p.2 → max p.1 p.2 ≤ m) {p : ℤ × ℤ} (hp : p ∈ a.support)
    (hpd : p.1 ≠ p.2) : p.1 < m := by
  obtain ⟨i, k⟩ := p
  have hik := hm _ hp hpd
  have hq : (i, 2 * i - k) ∈ a.support := by
    rw [mem_support_iff, ← apply_eq_apply_two_mul_sub h]
    exact mem_support_iff.mp hp
  have hq' := hm _ hq (by dsimp only at hpd ⊢; omega)
  simp only [max_le_iff] at hik hq'
  dsimp only at hpd ⊢
  omega

/-- If a row-symmetric array is not supported on the diagonal, there is an index `m` at which its
row margin is smaller than its column margin, and above which the two margins agree. The index
`m` is the largest coordinate of an off-diagonal point of the support. -/
private lemma exists_mapDomain_fst_lt_mapDomain_snd (h : ∀ i j, a (i, i + j) = a (i, i - j))
    (hd : ¬ ↑a.support ⊆ Set.diagonal ℤ) :
    ∃ m, a.mapDomain Prod.fst m < a.mapDomain Prod.snd m ∧
      ∀ i, m < i → a.mapDomain Prod.fst i = a.mapDomain Prod.snd i := by
  classical
  -- The off-diagonal part `D` of the support, and the largest coordinate `m` of its points.
  set D := {p ∈ a.support | p.1 ≠ p.2}
  have hD : D.Nonempty := by
    obtain ⟨p, hp, hpd⟩ := Set.not_subset.mp hd
    exact ⟨p, Finset.mem_filter.mpr ⟨hp, hpd⟩⟩
  set m := (D.image fun p ↦ max p.1 p.2).max' (hD.image _)
  have hle {p : ℤ × ℤ} (hp : p ∈ a.support) (hpd : p.1 ≠ p.2) : max p.1 p.2 ≤ m :=
    Finset.le_max' _ _
      (Finset.mem_image_of_mem (fun p : ℤ × ℤ ↦ max p.1 p.2) (Finset.mem_filter.mpr ⟨hp, hpd⟩))
  have hlt {p : ℤ × ℤ} (hp : p ∈ a.support) (hpd : p.1 ≠ p.2) : p.1 < m :=
    fst_lt_of_forall_max_le h (fun _ ↦ hle) hp hpd
  -- The margins at `i`, as sums over the row and the column of the support through `i`.
  -- `mapDomain_apply_eq_sum` evaluates a push-forward at an image point `f (i, i)`; the point
  -- `(i, i)` is a preimage of `i` under both projections, and `Prod.fst (i, i)` and
  -- `Prod.snd (i, i)` reduce to `i` by definition, so its statement is the one below.
  have hr (i : ℤ) : a.mapDomain Prod.fst i = ∑ p ∈ a.support with p.1 = i, a p :=
    mapDomain_apply_eq_sum Prod.fst a (a := (i, i))
  have hc (i : ℤ) : a.mapDomain Prod.snd i = ∑ p ∈ a.support with p.2 = i, a p :=
    mapDomain_apply_eq_sum Prod.snd a (a := (i, i))
  -- A point of `D` with largest coordinate `m` lies in column `m`, strictly below the diagonal.
  obtain ⟨p, hpD, hpm⟩ := Finset.mem_image.mp ((D.image fun p ↦ max p.1 p.2).max'_mem
    (hD.image _))
  obtain ⟨hp, hpd⟩ := Finset.mem_filter.mp hpD
  have hp1 := hlt hp hpd
  refine ⟨m, ?_, fun i hi ↦ ?_⟩
  · rw [hr, hc]
    refine Finset.sum_lt_sum_of_subset (i := p) (fun q hq ↦ ?_) ?_ ?_ ?_ fun _ _ _ ↦ Nat.zero_le _
    · obtain ⟨hq, hqm⟩ := Finset.mem_filter.mp hq
      refine Finset.mem_filter.mpr ⟨hq, ?_⟩
      by_contra hqd
      exact (hlt hq (by omega)).ne hqm
    · refine Finset.mem_filter.mpr ⟨hp, ?_⟩
      omega
    · simp only [Finset.mem_filter, not_and]
      exact fun _ ↦ hp1.ne
    · exact Nat.pos_of_ne_zero (mem_support_iff.mp hp)
  · rw [hr, hc]
    refine Finset.sum_congr (Finset.filter_congr fun q hq ↦ ?_) fun _ _ ↦ rfl
    by_cases hqd : q.1 = q.2
    · rw [hqd]
    · have hq₁ := hle hq hqd
      have hq₂ := hlt hq hqd
      simp only [max_le_iff] at hq₁
      omega

/-- **Property A**, inductive form. If the row margin and the column margin of an array with rows
symmetric about the diagonal agree at every index above `i₀`, then at `i₀` the row margin is at
most the column margin. -/
theorem mapDomain_fst_le_mapDomain_snd_of_forall_lt (h : ∀ i j, a (i, i + j) = a (i, i - j))
    {i₀ : ℤ} (hi₀ : ∀ i, i₀ < i → a.mapDomain Prod.fst i = a.mapDomain Prod.snd i) :
    a.mapDomain Prod.fst i₀ ≤ a.mapDomain Prod.snd i₀ := by
  by_cases hd : ↑a.support ⊆ Set.diagonal ℤ
  · exact (mapDomain_fst_eq_mapDomain_snd_of_support_subset_diagonal hd ▸ le_rfl)
  obtain ⟨m, hm, hmi⟩ := exists_mapDomain_fst_lt_mapDomain_snd h hd
  rcases lt_trichotomy i₀ m with him | rfl | hmi₀
  · exact absurd (hi₀ m him) hm.ne
  · exact hm.le
  · exact (hmi i₀ hmi₀).le

/-- **Property A** (Ciubotaru–Harris). At the largest index `i₀` where the row margin and the
column margin of an array with rows symmetric about the diagonal differ, the column margin is
larger. -/
theorem mapDomain_fst_lt_mapDomain_snd_of_isGreatest (h : ∀ i j, a (i, i + j) = a (i, i - j))
    {i₀ : ℤ} (hi₀ : IsGreatest {i | a.mapDomain Prod.fst i ≠ a.mapDomain Prod.snd i} i₀) :
    a.mapDomain Prod.fst i₀ < a.mapDomain Prod.snd i₀ :=
  (mapDomain_fst_le_mapDomain_snd_of_forall_lt h fun _ hi ↦
    not_not.mp fun hne ↦ (hi₀.2 hne).not_gt hi).lt_of_ne hi₀.1

/-- An array with rows symmetric about the diagonal has equal row and column margins if and only
if it is supported on the diagonal. -/
theorem mapDomain_fst_eq_mapDomain_snd_iff_support_subset_diagonal
    (h : ∀ i j, a (i, i + j) = a (i, i - j)) :
    a.mapDomain Prod.fst = a.mapDomain Prod.snd ↔ ↑a.support ⊆ Set.diagonal ℤ := by
  refine ⟨fun he ↦ by_contra fun hd ↦ ?_,
    mapDomain_fst_eq_mapDomain_snd_of_support_subset_diagonal⟩
  obtain ⟨m, hm, -⟩ := exists_mapDomain_fst_lt_mapDomain_snd h hd
  exact hm.ne (DFunLike.congr_fun he m)

end Finsupp
