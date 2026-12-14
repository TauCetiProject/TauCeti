/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Claude
-/
module

public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Pi.Interval
public import Mathlib.LinearAlgebra.LinearIndependent.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Data.Pi.Interval

/-!
# Symmetric generalized arithmetic progressions

Given generators `v : ι → G` in an additive commutative group and dimensions `N : ι → ℕ`, the
*symmetric generalized arithmetic progression* `TauCeti.symmetricGAP v N` is the finite set of
sums `∑ i, nᵢ • vᵢ` over integer vectors `n` with `|nᵢ| ≤ Nᵢ` for every `i`. Its *rank* is the
number of generators and its *volume* is `∏ i, (2 Nᵢ + 1)`, the number of coefficient vectors.
The progression is *proper* (`TauCeti.IsProperGAP v N`) when distinct coefficient vectors give
distinct sums, that is, when its cardinality equals its volume.

These progressions are the structured sets of the inverse Littlewood–Offord theory: if a random
walk `∑ i, εᵢ vᵢ` with independent signs is too concentrated, then most of the steps `vᵢ` lie in
a proper symmetric progression of bounded rank and polynomially bounded volume. That conclusion
drives the polynomial lower bound for the least singular value of a random matrix.

## Main definitions

* `TauCeti.symmetricGAP v N`: the symmetric generalized arithmetic progression with generators
  `v` and dimensions `N`.
* `TauCeti.IsProperGAP v N`: distinct coefficient vectors give distinct elements.

## Main results

* `TauCeti.mem_symmetricGAP`: membership in terms of coefficient vectors.
* `TauCeti.neg_mem_symmetricGAP`: the progression is symmetric.
* `TauCeti.symmetricGAP_subsingleton`: a progression with a single generator `z` and dimension `k`
  is the set of multiples `j • z` with `|j| ≤ k`.
* `TauCeti.add_mem_symmetricGAP_add` and `TauCeti.symmetricGAP_add`: the sumset of two
  progressions with the same generators is the progression with the summed dimensions.
* `TauCeti.neg_symmetricGAP` and `TauCeti.symmetricGAP_sub`: the progression is invariant under
  negation, so the difference set of two progressions with the same generators is the progression
  with the summed dimensions.
* `TauCeti.symmetricGAP_sumElim`: the progression with the generators of two progressions placed
  side by side is their sumset.
* `TauCeti.symmetricGAP_snoc`: adjoining a generator `z` with dimension `k` after the generators
  of `Q` gives `Q + {-k z, …, k z}`.
* `TauCeti.sum_zsmul_mem_symmetricGAP`: an integer combination `∑ₖ nₖ • xₖ` of elements of
  progressions with dimensions `Mₖ` lies in the progression with dimensions `∑ₖ |nₖ| • Mₖ`.
* `AddMonoidHom.image_symmetricGAP`: an additive homomorphism maps a progression to the
  progression with the image generators.
* `TauCeti.card_symmetricGAP_le` and `TauCeti.card_symmetricGAP_eq_iff`: the cardinality is at
  most the volume, with equality exactly for proper progressions.
* `TauCeti.card_symmetricGAP_smul_le`: dilating the dimensions by `k ≥ 1` multiplies the volume
  bound by at most `k ^ r`, where `r` is the rank.
* `TauCeti.card_symmetricGAP_smul_le_pow_mul_card`: the doubling property (Tao–Vu, Lemma 6.3).
  Dilating the dimensions by `k ≥ 1` multiplies the cardinality itself by at most `k ^ r`. The
  bound is relative to the cardinality rather than the volume, so it stays informative for
  improper progressions, whose volume can far exceed their cardinality.
* `TauCeti.card_symmetricGAP_add_self_le`: the doubling property in sumset form. The sumset of a
  progression with itself has at most `2 ^ r` times as many elements as the progression.
* `TauCeti.card_symmetricGAP_le_pow_mul_card_div`: shrinking the dimensions by a factor `k ≥ 1`,
  rounding down, divides the cardinality by at most `(3 k) ^ r`.
* `LinearIndependent.isProperGAP`: progressions with `ℤ`-linearly independent generators are
  proper.

## Implementation notes

The proofs of `TauCeti.symmetricGAP_add` and `TauCeti.card_symmetricGAP_smul_le_pow_mul_card`
follow the ones posted by the GitHub user witeg4 in a review comment on Tau Ceti pull request
52943. The doubling bound covers each coefficient interval `[-k Nᵢ, k Nᵢ]` by the `k` translates
of `[-Nᵢ, Nᵢ]` centred at `(2 j - (k - 1)) Nᵢ` for `j < k`, and maps the resulting product
cover by the generator sum, so the dilate is covered by `k ^ r` translates of the progression.

## References

* T. Tao and V. Vu, *Random matrices: the circular law*, Commun. Contemp. Math. 10 (2008),
  261–307, https://arxiv.org/abs/0708.2895.
* T. Tao and V. Vu, *Additive Combinatorics*, Cambridge Stud. Adv. Math. 105 (2006).
-/

public section

open Finset

namespace TauCeti

variable {ι G H : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup G] [DecidableEq G]
  [AddCommGroup H] [DecidableEq H]

/-- The **symmetric generalized arithmetic progression** with generators `v` and dimensions `N`:
the finite set of sums `∑ i, nᵢ • vᵢ` over integer vectors `n` with `|nᵢ| ≤ Nᵢ` for every `i`. -/
def symmetricGAP (v : ι → G) (N : ι → ℕ) : Finset G :=
  (Icc (fun i ↦ -(N i : ℤ)) fun i ↦ (N i : ℤ)).image fun n ↦ ∑ i, n i • v i

/-- The symmetric generalized arithmetic progression with generators `v` and dimensions `N` is
**proper** if distinct integer coefficient vectors `n` with `|nᵢ| ≤ Nᵢ` give distinct sums
`∑ i, nᵢ • vᵢ`. -/
def IsProperGAP (v : ι → G) (N : ι → ℕ) : Prop :=
  Set.InjOn (fun n : ι → ℤ ↦ ∑ i, n i • v i) {n | ∀ i, |n i| ≤ (N i : ℤ)}

omit [DecidableEq ι] [DecidableEq G] in
/-- The defining condition of a proper symmetric progression. -/
theorem isProperGAP_iff (v : ι → G) (N : ι → ℕ) :
    IsProperGAP v N ↔ Set.InjOn (fun n : ι → ℤ ↦ ∑ i, n i • v i) {n | ∀ i, |n i| ≤ (N i : ℤ)} :=
  Iff.rfl

/-- An element lies in a symmetric progression if and only if it is the sum `∑ i, nᵢ • vᵢ` for an
integer coefficient vector `n` with `|nᵢ| ≤ Nᵢ` for every `i`. -/
theorem mem_symmetricGAP {v : ι → G} {N : ι → ℕ} {x : G} :
    x ∈ symmetricGAP v N ↔ ∃ n : ι → ℤ, (∀ i, |n i| ≤ (N i : ℤ)) ∧ ∑ i, n i • v i = x := by
  simp only [symmetricGAP, mem_image]
  exact exists_congr fun _ ↦ and_congr_left' mem_Icc_neg_iff_forall_abs_le

/-- A symmetric progression contains `0`. -/
@[simp]
theorem zero_mem_symmetricGAP (v : ι → G) (N : ι → ℕ) : 0 ∈ symmetricGAP v N :=
  mem_symmetricGAP.2 ⟨0, fun i ↦ by simp, by simp⟩

/-- The symmetric progression with all dimensions zero is `{0}`. -/
@[simp]
theorem symmetricGAP_zero (v : ι → G) : symmetricGAP v 0 = {0} := by
  simp [symmetricGAP]

/-- A symmetric progression contains every multiple `k • vᵢ` of a generator with `|k| ≤ Nᵢ`. -/
theorem zsmul_mem_symmetricGAP (v : ι → G) {N : ι → ℕ} {i : ι} {k : ℤ} (hk : |k| ≤ N i) :
    k • v i ∈ symmetricGAP v N := by
  refine mem_symmetricGAP.2 ⟨Pi.single i k, fun j ↦ ?_, ?_⟩
  · rcases eq_or_ne j i with rfl | hj
    · simpa using hk
    · simp [Pi.single_eq_of_ne hj]
  · rw [Fintype.sum_eq_single i fun j hj ↦ by simp [Pi.single_eq_of_ne hj], Pi.single_eq_same]

/-- A symmetric progression with a single generator `z = u i` and dimension `k = M i`, indexed by a
subsingleton type containing `i`, is the set of multiples `j • z` with `|j| ≤ k`. -/
theorem symmetricGAP_subsingleton {κ : Type*} [Fintype κ] [DecidableEq κ] [Subsingleton κ]
    (u : κ → G) (M : κ → ℕ) (i : κ) :
    symmetricGAP u M = (Icc (-(M i : ℤ)) (M i)).image fun j ↦ j • u i := by
  ext x
  simp only [mem_symmetricGAP, mem_image, mem_Icc, Fintype.sum_subsingleton _ i, ← abs_le]
  constructor
  · rintro ⟨n, hn, rfl⟩
    exact ⟨n i, hn i, rfl⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨fun _ ↦ j, fun i' ↦ by rwa [Subsingleton.elim i' i], rfl⟩

/-- A symmetric progression is invariant under negation. -/
@[simp]
theorem neg_mem_symmetricGAP {v : ι → G} {N : ι → ℕ} {x : G} :
    -x ∈ symmetricGAP v N ↔ x ∈ symmetricGAP v N := by
  suffices h : ∀ y, y ∈ symmetricGAP v N → -y ∈ symmetricGAP v N from
    ⟨fun hx ↦ by simpa using h _ hx, h x⟩
  intro y hy
  obtain ⟨n, hn, rfl⟩ := mem_symmetricGAP.1 hy
  exact mem_symmetricGAP.2 ⟨-n, fun i ↦ by simpa using hn i, by simp [neg_smul]⟩

/-- Enlarging the dimensions enlarges the progression. -/
@[gcongr]
theorem symmetricGAP_mono (v : ι → G) {N M : ι → ℕ} (h : N ≤ M) :
    symmetricGAP v N ⊆ symmetricGAP v M := by
  intro x hx
  obtain ⟨n, hn, rfl⟩ := mem_symmetricGAP.1 hx
  exact mem_symmetricGAP.2 ⟨n, fun i ↦ (hn i).trans (by exact_mod_cast h i), rfl⟩

/-- The sum of an element of the progression with dimensions `N` and one of the progression with
dimensions `M` lies in the progression with dimensions `N + M`. -/
theorem add_mem_symmetricGAP_add {v : ι → G} {N M : ι → ℕ} {x y : G}
    (hx : x ∈ symmetricGAP v N) (hy : y ∈ symmetricGAP v M) :
    x + y ∈ symmetricGAP v (N + M) := by
  obtain ⟨n, hn, rfl⟩ := mem_symmetricGAP.1 hx
  obtain ⟨m, hm, rfl⟩ := mem_symmetricGAP.1 hy
  refine mem_symmetricGAP.2 ⟨n + m, fun i ↦ ?_, by simp [add_smul, sum_add_distrib]⟩
  calc |(n + m) i| ≤ |n i| + |m i| := abs_add_le _ _
    _ ≤ N i + M i := add_le_add (hn i) (hm i)
    _ = ((N + M) i : ℕ) := by simp

open scoped Pointwise in
/-- The sumset of two progressions with the same generators is the progression with the summed
dimensions. -/
theorem symmetricGAP_add (v : ι → G) (N M : ι → ℕ) :
    symmetricGAP v N + symmetricGAP v M = symmetricGAP v (N + M) := by
  refine Subset.antisymm (add_subset_iff.2 fun _ hx _ hy ↦ add_mem_symmetricGAP_add hx hy)
    fun x hx ↦ ?_
  obtain ⟨z, hz, rfl⟩ := mem_symmetricGAP.1 hx
  -- Split each coefficient `zᵢ` as `aᵢ + (zᵢ - aᵢ)` with `aᵢ = max (-Nᵢ) (zᵢ - Mᵢ)`.
  let a i := max (-(N i : ℤ)) (z i - M i)
  have bounds (i : ι) : |a i| ≤ N i ∧ |z i - a i| ≤ M i := by
    have h := abs_le.1 (hz i)
    simp only [Pi.add_apply, Nat.cast_add] at h
    simp only [a, abs_le]
    omega
  refine mem_add.2 ⟨_, mem_symmetricGAP.2 ⟨a, fun i ↦ (bounds i).1, rfl⟩, _,
    mem_symmetricGAP.2 ⟨fun i ↦ z i - a i, fun i ↦ (bounds i).2, rfl⟩, ?_⟩
  simp [sub_smul, sum_sub_distrib]

open scoped Pointwise in
/-- Placing two families of generators side by side, over the disjoint union of their index
types, gives the sumset of the two progressions. In particular, adjoining a new generator `z`
with dimension `k` to a progression `Q` gives `Q + {-k z, …, k z}`. -/
theorem symmetricGAP_sumElim {κ : Type*} [Fintype κ] [DecidableEq κ] (v : ι → G) (u : κ → G)
    (N : ι → ℕ) (M : κ → ℕ) :
    symmetricGAP (Sum.elim v u) (Sum.elim N M) = symmetricGAP v N + symmetricGAP u M := by
  ext x
  simp only [mem_add, mem_symmetricGAP]
  constructor
  · rintro ⟨n, hn, rfl⟩
    exact ⟨_, ⟨n ∘ Sum.inl, fun i ↦ hn (.inl i), rfl⟩, _, ⟨n ∘ Sum.inr, fun i ↦ hn (.inr i), rfl⟩,
      by simp [Fintype.sum_sum_type]⟩
  · rintro ⟨_, ⟨n, hn, rfl⟩, _, ⟨m, hm, rfl⟩, rfl⟩
    exact ⟨Sum.elim n m, Sum.rec hn hm, by simp [Fintype.sum_sum_type]⟩

open scoped Pointwise in
/-- Adjoining a generator `z` with dimension `k` after a family of generators indexed by `Fin r`
gives the sumset `Q + {-k z, …, k z}`. -/
theorem symmetricGAP_snoc {r : ℕ} (v : Fin r → G) (z : G) (N : Fin r → ℕ) (k : ℕ) :
    symmetricGAP (Fin.snoc v z : Fin (r + 1) → G) (Fin.snoc N k : Fin (r + 1) → ℕ) =
      symmetricGAP v N + symmetricGAP (fun _ : Unit ↦ z) fun _ ↦ k := by
  ext x
  simp only [mem_add, mem_symmetricGAP, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
    Fintype.sum_unique]
  constructor
  · rintro ⟨n, hn, rfl⟩
    exact ⟨_, ⟨fun i ↦ n i.castSucc, fun i ↦ by simpa using hn i.castSucc, rfl⟩, _,
      ⟨fun _ ↦ n (Fin.last r), fun _ ↦ by simpa using hn (Fin.last r), rfl⟩, rfl⟩
  · rintro ⟨_, ⟨n, hn, rfl⟩, _, ⟨m, hm, rfl⟩, rfl⟩
    refine ⟨Fin.snoc n (m ()), fun i ↦ ?_, by simp⟩
    induction i using Fin.lastCases with
    | last => simpa using hm ()
    | cast i => simpa using hn i

open scoped Pointwise in
/-- A symmetric progression is invariant under negation. -/
@[simp]
theorem neg_symmetricGAP (v : ι → G) (N : ι → ℕ) : -symmetricGAP v N = symmetricGAP v N := by
  ext x
  simp

open scoped Pointwise in
/-- The difference set of two progressions with the same generators is the progression with the
summed dimensions. -/
theorem symmetricGAP_sub (v : ι → G) (N M : ι → ℕ) :
    symmetricGAP v N - symmetricGAP v M = symmetricGAP v (N + M) := by
  rw [sub_eq_add_neg, neg_symmetricGAP, symmetricGAP_add]

/-- If `x` lies in the progression with dimensions `M`, then `k • x` lies in the progression with
dimensions `|k| • M`. -/
theorem zsmul_mem_symmetricGAP_natAbs_smul {v : ι → G} {M : ι → ℕ} {x : G}
    (hx : x ∈ symmetricGAP v M) (k : ℤ) : k • x ∈ symmetricGAP v (k.natAbs • M) := by
  obtain ⟨n, hn, rfl⟩ := mem_symmetricGAP.1 hx
  refine mem_symmetricGAP.2 ⟨k • n, fun i ↦ ?_, by simp [smul_sum, mul_smul]⟩
  simp only [Pi.smul_apply, smul_eq_mul, abs_mul, Nat.cast_mul, Int.natCast_natAbs]
  exact mul_le_mul_of_nonneg_left (hn i) (abs_nonneg k)

/-- An integer combination `∑ₖ nₖ • xₖ` of elements `xₖ` of the progressions with dimensions `Mₖ`
lies in the progression with dimensions `∑ₖ |nₖ| • Mₖ`. -/
theorem sum_zsmul_mem_symmetricGAP {κ : Type*} (s : Finset κ) {v : ι → G} {x : κ → G}
    {M : κ → ι → ℕ} (hx : ∀ k ∈ s, x k ∈ symmetricGAP v (M k)) (n : κ → ℤ) :
    ∑ k ∈ s, n k • x k ∈ symmetricGAP v (∑ k ∈ s, (n k).natAbs • M k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact add_mem_symmetricGAP_add
      (zsmul_mem_symmetricGAP_natAbs_smul (hx a (mem_insert_self a s)) _)
      (ih fun k hk ↦ hx k (mem_insert_of_mem hk))

/-- An additive homomorphism maps the progression with generators `v` onto the progression with
generators `f ∘ v` and the same dimensions. -/
theorem _root_.AddMonoidHom.image_symmetricGAP (f : G →+ H) (v : ι → G) (N : ι → ℕ) :
    (symmetricGAP v N).image f = symmetricGAP (f ∘ v) N := by
  simp only [symmetricGAP, image_image]
  congr 1
  ext n
  simp [map_sum, map_zsmul]

/-- A symmetric progression has at most as many elements as its volume `∏ i, (2 Nᵢ + 1)`. -/
theorem card_symmetricGAP_le (v : ι → G) (N : ι → ℕ) :
    #(symmetricGAP v N) ≤ ∏ i, (2 * N i + 1) :=
  card_image_le.trans_eq (Pi.card_Icc_neg_natCast N)

/-- A symmetric progression has exactly as many elements as its volume `∏ i, (2 Nᵢ + 1)` if and
only if it is proper. -/
theorem card_symmetricGAP_eq_iff {v : ι → G} {N : ι → ℕ} :
    #(symmetricGAP v N) = ∏ i, (2 * N i + 1) ↔ IsProperGAP v N := by
  have hbox : ((Icc (fun i ↦ -(N i : ℤ)) fun i ↦ (N i : ℤ) : Finset (ι → ℤ)) : Set (ι → ℤ)) =
      {n | ∀ i, |n i| ≤ (N i : ℤ)} := Set.ext fun _ ↦ mem_Icc_neg_iff_forall_abs_le
  rw [symmetricGAP, ← Pi.card_Icc_neg_natCast N, card_image_iff, hbox, isProperGAP_iff]

/-- Every integer `z` with `|z| ≤ (q + 1) n` lies within `n` of one of the `q + 1` centres
`(2 j - q) n` with `j < q + 1`: the interval `[-(q + 1) n, (q + 1) n]` is covered by the `q + 1`
translates of `[-n, n]` by these centres. -/
private theorem exists_abs_sub_two_mul_sub_mul_le (n q : ℕ) (z : ℤ)
    (hz : |z| ≤ ((q : ℤ) + 1) * n) : ∃ j : Fin (q + 1), |z - (2 * (j : ℕ) - q : ℤ) * n| ≤ n := by
  induction q generalizing z with
  | zero => exact ⟨0, by simpa using hz⟩
  | succ q ih =>
    rw [abs_le] at hz
    push_cast at hz
    by_cases h : z ≤ (q : ℤ) * n
    · obtain ⟨j, hj⟩ := ih (z + n) (abs_le.2 ⟨by nlinarith, by nlinarith⟩)
      refine ⟨j.castSucc, ?_⟩
      rw [Fin.val_castSucc]
      convert hj using 2
      push_cast
      ring
    · refine ⟨Fin.last (q + 1), abs_le.2 ?_⟩
      simp only [Fin.val_last]
      push_cast
      constructor <;> nlinarith

/-- **Doubling property** of symmetric progressions (Tao–Vu, Lemma 6.3): dilating the dimensions
of a progression of rank `r` by a factor `k ≥ 1` multiplies its cardinality by at most `k ^ r`.
Unlike `TauCeti.card_symmetricGAP_smul_le`, which bounds the dilate by `k ^ r` times the volume,
this bound is relative to the cardinality of the progression itself, so it stays informative for
improper progressions, whose volume can far exceed their cardinality. -/
theorem card_symmetricGAP_smul_le_pow_mul_card (v : ι → G) (N : ι → ℕ) {k : ℕ} (hk : 1 ≤ k) :
    #(symmetricGAP v (k • N)) ≤ k ^ Fintype.card ι * #(symmetricGAP v N) := by
  obtain ⟨p, rfl⟩ : ∃ p, k = p + 1 := ⟨k - 1, by omega⟩
  -- The dilate is covered by the `(p + 1) ^ r` translates of the progression by the sums
  -- `∑ i, (2 jᵢ - p) Nᵢ • vᵢ` with `j : ι → Fin (p + 1)`.
  let shift (j : ι → Fin (p + 1)) (i : ι) : ℤ := (2 * (j i : ℕ) - p : ℤ) * N i
  have cover : symmetricGAP v ((p + 1) • N) ⊆
      (univ ×ˢ symmetricGAP v N).image fun t ↦ ∑ i, shift t.1 i • v i + t.2 := by
    intro x hx
    obtain ⟨z, hz, rfl⟩ := mem_symmetricGAP.1 hx
    choose j hj using fun i ↦ exists_abs_sub_two_mul_sub_mul_le (N i) p (z i) (by simpa using hz i)
    refine mem_image.2 ⟨(j, ∑ i, (z i - shift j i) • v i),
      mem_product.2 ⟨mem_univ _, mem_symmetricGAP.2 ⟨_, hj, rfl⟩⟩, ?_⟩
    simp [sub_smul, sum_sub_distrib]
  refine (card_le_card cover).trans (card_image_le.trans_eq ?_)
  simp [card_product]

open scoped Pointwise in
/-- **Doubling property** of symmetric progressions, in sumset form: the sumset of a progression
of rank `r` with itself has at most `2 ^ r` times as many elements as the progression. -/
theorem card_symmetricGAP_add_self_le (v : ι → G) (N : ι → ℕ) :
    #(symmetricGAP v N + symmetricGAP v N) ≤ 2 ^ Fintype.card ι * #(symmetricGAP v N) := by
  simpa only [two_nsmul, symmetricGAP_add] using
    card_symmetricGAP_smul_le_pow_mul_card v N one_le_two

/-- Dilating the dimensions of a progression of rank `r` by a factor `k ≥ 1` gives a progression
with at most `k ^ r` times the volume of the original one. This follows from the doubling property
`TauCeti.card_symmetricGAP_smul_le_pow_mul_card` and the volume bound
`TauCeti.card_symmetricGAP_le`. -/
theorem card_symmetricGAP_smul_le (v : ι → G) (N : ι → ℕ) {k : ℕ} (hk : 1 ≤ k) :
    #(symmetricGAP v (k • N)) ≤ k ^ Fintype.card ι * ∏ i, (2 * N i + 1) :=
  (card_symmetricGAP_smul_le_pow_mul_card v N hk).trans
    (Nat.mul_le_mul_left _ (card_symmetricGAP_le v N))

open scoped Pointwise in
/-- Shrinking the dimensions of a progression of rank `r` by a factor `k ≥ 1`, rounding down,
divides its cardinality by at most `(3 k) ^ r`: the progression is covered by `(3 k) ^ r`
translates of the shrunk one. -/
theorem card_symmetricGAP_le_pow_mul_card_div (v : ι → G) (N : ι → ℕ) {k : ℕ} (hk : 1 ≤ k) :
    #(symmetricGAP v N) ≤ (3 * k) ^ Fintype.card ι * #(symmetricGAP v fun i ↦ N i / k) := by
  have hN : N ≤ k • ((fun i ↦ N i / k) + 1) := fun i ↦ by
    simpa [mul_add] using (Nat.lt_mul_div_succ (N i) hk).le
  have h₁ : #(symmetricGAP v (1 : ι → ℕ)) ≤ 3 ^ Fintype.card ι :=
    (card_symmetricGAP_le v 1).trans_eq (by simp)
  calc #(symmetricGAP v N) ≤ #(symmetricGAP v (k • ((fun i ↦ N i / k) + 1))) :=
        card_le_card (symmetricGAP_mono v hN)
    _ ≤ k ^ Fintype.card ι * #(symmetricGAP v ((fun i ↦ N i / k) + 1)) :=
        card_symmetricGAP_smul_le_pow_mul_card v _ hk
    _ ≤ k ^ Fintype.card ι * (#(symmetricGAP v fun i ↦ N i / k) * 3 ^ Fintype.card ι) := by
        rw [← symmetricGAP_add]
        exact Nat.mul_le_mul_left _ (card_add_le.trans (Nat.mul_le_mul_left _ h₁))
    _ = (3 * k) ^ Fintype.card ι * #(symmetricGAP v fun i ↦ N i / k) := by ring

omit [DecidableEq ι] [DecidableEq G] in
/-- A progression stays proper when its dimensions shrink. -/
theorem IsProperGAP.mono {v : ι → G} {N M : ι → ℕ} (h : IsProperGAP v M) (hNM : N ≤ M) :
    IsProperGAP v N := by
  rw [isProperGAP_iff] at h ⊢
  refine h.mono ?_
  intro n hn i
  exact (hn i).trans (by exact_mod_cast hNM i)

omit [DecidableEq ι] [DecidableEq G] in
/-- A progression whose generators are linearly independent over `ℤ` is proper. -/
theorem _root_.LinearIndependent.isProperGAP {v : ι → G} (hv : LinearIndependent ℤ v)
    (N : ι → ℕ) : IsProperGAP v N :=
  (isProperGAP_iff v N).2 fun _ _ _ _ h ↦ funext (Fintype.linearIndependent_iffₛ.1 hv _ _ h)

end TauCeti
