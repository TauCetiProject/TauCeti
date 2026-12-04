/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Claude
-/
module

public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Pi.Interval
public import Mathlib.LinearAlgebra.LinearIndependent.Defs

import Mathlib.Tactic.Linarith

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
* `TauCeti.add_mem_symmetricGAP_add` and `TauCeti.symmetricGAP_add_subset`: the sum of two
  progressions with the same generators lies in the progression with the summed dimensions.
* `TauCeti.image_symmetricGAP`: an additive homomorphism maps a progression to the progression
  with the image generators.
* `TauCeti.card_symmetricGAP_le` and `TauCeti.card_symmetricGAP_eq_iff`: the cardinality is at
  most the volume, with equality exactly for proper progressions.
* `TauCeti.card_symmetricGAP_smul_le`: dilating the dimensions by `k ≥ 1` multiplies the volume
  bound by at most `k ^ r`, where `r` is the rank.
* `TauCeti.isProperGAP_of_linearIndependent`: progressions with `ℤ`-linearly independent
  generators are proper.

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

/-- The coefficient box of a symmetric progression is the set of integer vectors bounded
coordinatewise in absolute value by the dimensions. -/
private theorem mem_Icc_neg_iff (N : ι → ℕ) (n : ι → ℤ) :
    n ∈ Icc (fun i ↦ -(N i : ℤ)) (fun i ↦ (N i : ℤ)) ↔ ∀ i, |n i| ≤ (N i : ℤ) := by
  simp only [mem_Icc, Pi.le_def, abs_le, forall_and]

private theorem coe_Icc_neg (N : ι → ℕ) :
    (Icc (fun i ↦ -(N i : ℤ)) (fun i ↦ (N i : ℤ)) : Set (ι → ℤ)) =
      {n | ∀ i, |n i| ≤ (N i : ℤ)} := by
  ext n
  exact mem_Icc_neg_iff N n

private theorem card_Icc_neg (N : ι → ℕ) :
    #(Icc (fun i ↦ -(N i : ℤ)) (fun i ↦ (N i : ℤ))) = ∏ i, (2 * N i + 1) := by
  rw [Pi.card_Icc]
  refine prod_congr rfl fun i _ ↦ ?_
  rw [Int.card_Icc]
  omega

/-- An element lies in a symmetric progression if and only if it is the sum `∑ i, nᵢ • vᵢ` for an
integer coefficient vector `n` with `|nᵢ| ≤ Nᵢ` for every `i`. -/
theorem mem_symmetricGAP {v : ι → G} {N : ι → ℕ} {x : G} :
    x ∈ symmetricGAP v N ↔ ∃ n : ι → ℤ, (∀ i, |n i| ≤ (N i : ℤ)) ∧ ∑ i, n i • v i = x := by
  simp only [symmetricGAP, mem_image, mem_Icc_neg_iff]

/-- A symmetric progression contains `0`. -/
@[simp]
theorem zero_mem_symmetricGAP (v : ι → G) (N : ι → ℕ) : 0 ∈ symmetricGAP v N :=
  mem_symmetricGAP.2 ⟨0, fun i ↦ by simp, by simp⟩

/-- The symmetric progression with all dimensions zero is `{0}`. -/
@[simp]
theorem symmetricGAP_zero (v : ι → G) : symmetricGAP v 0 = {0} := by
  ext x
  simp only [mem_symmetricGAP, Pi.zero_apply, Nat.cast_zero, abs_nonpos_iff, mem_singleton]
  constructor
  · rintro ⟨n, hn, rfl⟩
    simp [hn]
  · rintro rfl
    exact ⟨0, fun i ↦ rfl, by simp⟩

/-- A symmetric progression contains every multiple `k • vᵢ` of a generator with `|k| ≤ Nᵢ`. -/
theorem zsmul_mem_symmetricGAP (v : ι → G) {N : ι → ℕ} {i : ι} {k : ℤ} (hk : |k| ≤ N i) :
    k • v i ∈ symmetricGAP v N := by
  refine mem_symmetricGAP.2 ⟨Pi.single i k, fun j ↦ ?_, ?_⟩
  · rcases eq_or_ne j i with rfl | hj
    · simpa using hk
    · simp [Pi.single_eq_of_ne hj]
  · rw [Fintype.sum_eq_single i fun j hj ↦ by simp [Pi.single_eq_of_ne hj], Pi.single_eq_same]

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
/-- The sumset of two progressions with the same generators lies in the progression with the
summed dimensions. -/
theorem symmetricGAP_add_subset (v : ι → G) (N M : ι → ℕ) :
    symmetricGAP v N + symmetricGAP v M ⊆ symmetricGAP v (N + M) :=
  add_subset_iff.2 fun _ hx _ hy ↦ add_mem_symmetricGAP_add hx hy

/-- An additive homomorphism maps the progression with generators `v` onto the progression with
generators `f ∘ v` and the same dimensions. -/
theorem image_symmetricGAP (f : G →+ H) (v : ι → G) (N : ι → ℕ) :
    (symmetricGAP v N).image f = symmetricGAP (f ∘ v) N := by
  simp only [symmetricGAP, image_image]
  congr 1
  ext n
  simp [map_sum, map_zsmul]

/-- A symmetric progression has at most as many elements as its volume `∏ i, (2 Nᵢ + 1)`. -/
theorem card_symmetricGAP_le (v : ι → G) (N : ι → ℕ) :
    #(symmetricGAP v N) ≤ ∏ i, (2 * N i + 1) :=
  card_image_le.trans_eq (card_Icc_neg N)

/-- A symmetric progression has exactly as many elements as its volume `∏ i, (2 Nᵢ + 1)` if and
only if it is proper. -/
theorem card_symmetricGAP_eq_iff {v : ι → G} {N : ι → ℕ} :
    #(symmetricGAP v N) = ∏ i, (2 * N i + 1) ↔ IsProperGAP v N := by
  rw [symmetricGAP, ← card_Icc_neg N, card_image_iff, coe_Icc_neg, isProperGAP_iff]

/-- Dilating the dimensions of a progression of rank `r` by a factor `k ≥ 1` gives a progression
with at most `k ^ r` times the volume of the original one. -/
theorem card_symmetricGAP_smul_le (v : ι → G) (N : ι → ℕ) {k : ℕ} (hk : 1 ≤ k) :
    #(symmetricGAP v (k • N)) ≤ k ^ Fintype.card ι * ∏ i, (2 * N i + 1) := by
  refine (card_symmetricGAP_le v (k • N)).trans ?_
  rw [← card_univ, ← prod_const, ← prod_mul_distrib]
  refine prod_le_prod fun i _ ↦ ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  nlinarith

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
theorem isProperGAP_of_linearIndependent {v : ι → G} (hv : LinearIndependent ℤ v)
    (N : ι → ℕ) : IsProperGAP v N :=
  (isProperGAP_iff v N).2 fun _ _ _ _ h ↦ funext (Fintype.linearIndependent_iffₛ.1 hv _ _ h)

end TauCeti
