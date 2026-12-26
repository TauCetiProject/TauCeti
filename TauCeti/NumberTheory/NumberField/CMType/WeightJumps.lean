/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.AlgebraicWeight.Embedding
public import TauCeti.NumberTheory.NumberField.CMType.Basic

/-!
# Hodge–Tate jumps of unitary weights relative to a CM type

Let `E` be a field equipped with a CM type `Φ` (`TauCeti.CMType E`) and let
`κ : TauCeti.EmbeddingWeight (NumberField.InfinitePlace E) N` assign a dominant weight of `GL N`
(`TauCeti.DominantWeight N`) to each infinite place of `E`. At a complex embedding `σ : E →+* ℂ`
lying over the infinite place `v = InfinitePlace.mk σ` with dominant weight `λ = κ v`, the
**Hodge–Tate jumps** of `κ` relative to `Φ` (`TauCeti.CMType.weightJumps`) are defined in terms of
`TauCeti.DominantWeight.hodgeMultiset`:

* `λ.dual.hodgeMultiset` (`= {j - λ j : j : Fin N}`) when `σ ∈ Φ`,
* `λ.hodgeMultiset` (`= {λ j + (N - 1 - j) : j : Fin N}`) when `σ ∉ Φ`.

Because `DominantWeight.hodgeMultiset` consists of `N` pairwise distinct integers, the `N` jumps
at every embedding are pairwise distinct (`TauCeti.CMType.nodup_weightJumps`). Replacing `σ` by
its complex conjugate `star σ` — or equivalently passing to the complementary CM type `star Φ` or
the contragredient weight `κ.dual` — sends each jump `u` to `N - 1 - u`
(`TauCeti.CMType.weightJumps_star`, `TauCeti.CMType.weightJumps_dual`,
`TauCeti.CMType.weightJumps_apply_star`), reflecting conjugate self-duality of the Galois
representations attached to algebraic modular forms on definite unitary groups. Determinant twists
`κ.twist e` shift the jumps by `-e` on `Φ` and `+e` on `star Φ`
(`TauCeti.CMType.weightJumps_twist_of_mem`, `TauCeti.CMType.weightJumps_twist_of_notMem`), and
pulling back along a field embedding `f : E₀ →+* E` with the induced CM type `Φ₀.induced f` simply
precomposes with `· ∘ f` (`TauCeti.CMType.weightJumps_induced`).

## Main definitions

* `TauCeti.CMType.weightJumps Φ κ σ`: the multiset of `N` Hodge–Tate jumps of the weight family
  `κ : EmbeddingWeight (InfinitePlace E) N` at `σ : E →+* ℂ` relative to the CM type `Φ`.
* `TauCeti.CMType.weightExponent Φ κ σ`: the same jumps as a vector indexed by `Fin N`.

## Main results

* `TauCeti.CMType.weightJumps_of_mem`, `TauCeti.CMType.weightJumps_of_notMem`, and
  `TauCeti.CMType.mem_weightJumps_of_mem`: unfolding and membership criteria according to whether
  `σ ∈ Φ`.
* `TauCeti.CMType.weightExponent_of_mem`, `TauCeti.CMType.weightExponent_of_notMem`,
  `TauCeti.CMType.map_weightExponent`, and
  `TauCeti.CMType.mem_weightJumps_iff_exists_weightExponent_eq`: the values of `weightExponent`,
  and the jumps as the multiset of its entries.
* `TauCeti.CMType.card_weightJumps`: there are `N` jumps at every embedding.
* `TauCeti.CMType.nodup_weightJumps`: the jumps of a dominant weight at every embedding are
  pairwise distinct.
* `TauCeti.CMType.weightJumps_star`, `TauCeti.CMType.weightJumps_dual`, and
  `TauCeti.CMType.weightJumps_apply_star`: conjugate self-duality under passing to `star Φ`,
  contragredient duality `κ.dual`, and `σ ↦ star σ`.
* `TauCeti.CMType.weightJumps_twist_of_mem` and `TauCeti.CMType.weightJumps_twist_of_notMem`:
  effect of a determinant twist `EmbeddingWeight.twist`.
* `TauCeti.CMType.weightJumps_induced`: compatibility with base change along `f : E₀ →+* E` and
  the induced CM type `Φ₀.induced f`.
* `TauCeti.CMType.weightJumps_zero`, `TauCeti.CMType.weightJumps_of_rank_one_of_mem`, and
  `TauCeti.CMType.weightJumps_of_rank_one_of_notMem`: explicit values for the trivial weight and
  in rank `1`.

## Provenance

Adapted from `grh-lean` (https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/Lib/GaloisRep/Main/Defs.lean` (`New.jumps`, `New.Weight.nodup_jumps`), reformulated in terms
of `TauCeti.CMType`, `TauCeti.EmbeddingWeight`, and `TauCeti.DominantWeight.hodgeMultiset` and
extended with duality, determinant-twist, and base-change identities.

`weightExponent` and `mem_weightJumps_iff_exists_weightExponent_eq` are adapted from
`New.Variety.weylFormulaExponents`, `New.Variety.weylEigenExponents` and
`New.Variety.exists_jump_add_eq_shifted_exponent` in `src/Lib/Shimura/Transfer/WeightOccurs.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
Copyright 2026 Anthropic, PBC), which descends from `grh-lean`.
-/

public section

open NumberField

namespace TauCeti.CMType

variable {E : Type*} [Field E]

open scoped Classical in
/-- The multiset of Hodge–Tate jumps of a dominant unitary weight `κ` of rank `N` at a complex
embedding `σ : E →+* ℂ` relative to a CM type `Φ`. For `v = InfinitePlace.mk σ` and
`λ = κ v`, the jumps are `λ.dual.hodgeMultiset = {j - λ j : j : Fin N}` when `σ ∈ Φ` and
`λ.hodgeMultiset = {λ j + (N - 1 - j) : j : Fin N}` when `σ ∉ Φ`. -/
noncomputable def weightJumps (Φ : CMType E) {N : ℕ}
    (κ : EmbeddingWeight (InfinitePlace E) N) (σ : E →+* ℂ) : Multiset ℤ :=
  if σ ∈ Φ then (κ (InfinitePlace.mk σ)).dual.hodgeMultiset
  else (κ (InfinitePlace.mk σ)).hodgeMultiset

/-- At an embedding `σ ∈ Φ`, the jumps are `(κ (InfinitePlace.mk σ)).dual.hodgeMultiset`. -/
theorem weightJumps_of_mem (Φ : CMType E) {N : ℕ} (κ : EmbeddingWeight (InfinitePlace E) N)
    {σ : E →+* ℂ} (hσ : σ ∈ Φ) :
    Φ.weightJumps κ σ = (κ (InfinitePlace.mk σ)).dual.hodgeMultiset := by
  simp [weightJumps, hσ]

/-- At an embedding `σ ∉ Φ`, the jumps are `(κ (InfinitePlace.mk σ)).hodgeMultiset`. -/
theorem weightJumps_of_notMem (Φ : CMType E) {N : ℕ} (κ : EmbeddingWeight (InfinitePlace E) N)
    {σ : E →+* ℂ} (hσ : σ ∉ Φ) :
    Φ.weightJumps κ σ = (κ (InfinitePlace.mk σ)).hodgeMultiset := by
  simp [weightJumps, hσ]

/-- There are `N` Hodge–Tate jumps (counted with multiplicity) at every embedding. -/
@[simp]
theorem card_weightJumps (Φ : CMType E) {N : ℕ} (κ : EmbeddingWeight (InfinitePlace E) N)
    (σ : E →+* ℂ) : (Φ.weightJumps κ σ).card = N := by
  unfold weightJumps
  split_ifs <;> simp

/-- **Distinctness of Hodge–Tate jumps.** The `N` jumps of any dominant weight `κ` at any complex
embedding `σ` are pairwise distinct. -/
theorem nodup_weightJumps (Φ : CMType E) {N : ℕ} (κ : EmbeddingWeight (InfinitePlace E) N)
    (σ : E →+* ℂ) : (Φ.weightJumps κ σ).Nodup := by
  unfold weightJumps
  split_ifs <;> exact DominantWeight.nodup_hodgeMultiset _

/-- Explicit membership criterion for `Φ.weightJumps κ σ` when `σ ∈ Φ`. -/
theorem mem_weightJumps_of_mem (Φ : CMType E) {N : ℕ} (κ : EmbeddingWeight (InfinitePlace E) N)
    {σ : E →+* ℂ} (hσ : σ ∈ Φ) {u : ℤ} :
    u ∈ Φ.weightJumps κ σ ↔ ∃ j : Fin N, (j : ℤ) - (κ (InfinitePlace.mk σ)).val j = u := by
  rw [Φ.weightJumps_of_mem κ hσ, DominantWeight.mem_hodgeMultiset]
  refine Fin.revPerm.exists_congr fun j ↦ ?_
  rw [Fin.revPerm_apply, DominantWeight.hodgeShift_dual_apply, DominantWeight.hodgeShift_apply]
  omega

open scoped Classical in
/-- The **jumps of `κ` at `σ`** as a vector: `j - λ_j` if `σ ∈ Φ`, and `λ_{N-1-j} + j` otherwise,
with `λ = κ_v` the dominant weight at the place `v` of `σ`. Its entries are the jumps
`TauCeti.CMType.weightJumps Φ κ σ`, with multiplicity (`TauCeti.CMType.map_weightExponent`). -/
noncomputable def weightExponent (Φ : CMType E) {N : ℕ} (κ : EmbeddingWeight (InfinitePlace E) N)
    (σ : E →+* ℂ) (j : Fin N) : ℤ :=
  if σ ∈ Φ then (j : ℤ) - (κ (InfinitePlace.mk σ)).val j
  else (κ (InfinitePlace.mk σ)).val j.rev + j

/-- At an embedding `σ ∈ Φ`, the `j`-th exponent is `j - λ_j`. -/
theorem weightExponent_of_mem (Φ : CMType E) {N : ℕ} (κ : EmbeddingWeight (InfinitePlace E) N)
    {σ : E →+* ℂ} (hσ : σ ∈ Φ) (j : Fin N) :
    Φ.weightExponent κ σ j = j - (κ (InfinitePlace.mk σ)).val j :=
  ite_eq_left hσ

/-- At an embedding `σ ∉ Φ`, the `j`-th exponent is `λ_{N-1-j} + j`. -/
theorem weightExponent_of_notMem (Φ : CMType E) {N : ℕ} (κ : EmbeddingWeight (InfinitePlace E) N)
    {σ : E →+* ℂ} (hσ : σ ∉ Φ) (j : Fin N) :
    Φ.weightExponent κ σ j = (κ (InfinitePlace.mk σ)).val j.rev + j :=
  ite_eq_right hσ

/-- The multiset of entries of `weightExponent Φ κ σ` is the multiset of jumps of `κ` at `σ`. -/
theorem map_weightExponent (Φ : CMType E) {N : ℕ} (κ : EmbeddingWeight (InfinitePlace E) N)
    (σ : E →+* ℂ) :
    (Finset.univ : Finset (Fin N)).val.map (Φ.weightExponent κ σ) = Φ.weightJumps κ σ := by
  by_cases hσ : σ ∈ Φ
  · rw [Φ.weightJumps_of_mem κ hσ, DominantWeight.hodgeMultiset_eq_map_rev]
    refine Multiset.map_congr rfl fun j _ ↦ ?_
    rw [Φ.weightExponent_of_mem κ hσ, DominantWeight.hodgeShift_dual_apply, Fin.rev_rev,
      DominantWeight.hodgeShift_apply]
    ring
  · rw [Φ.weightJumps_of_notMem κ hσ, DominantWeight.hodgeMultiset_eq_map_rev]
    refine Multiset.map_congr rfl fun j _ ↦ ?_
    rw [Φ.weightExponent_of_notMem κ hσ, DominantWeight.hodgeShift_apply, Fin.val_rev]
    omega

/-- The jumps of `κ` at `σ` are the entries of `weightExponent Φ κ σ`. -/
theorem mem_weightJumps_iff_exists_weightExponent_eq (Φ : CMType E) {N : ℕ}
    (κ : EmbeddingWeight (InfinitePlace E) N) {σ : E →+* ℂ} {z : ℤ} :
    z ∈ Φ.weightJumps κ σ ↔ ∃ j, Φ.weightExponent κ σ j = z := by
  simp [← Φ.map_weightExponent κ σ]

/-- Passing to the complementary CM type `star Φ` has the same effect as conjugating `σ`. -/
@[simp]
theorem weightJumps_star (Φ : CMType E) {N : ℕ} (κ : EmbeddingWeight (InfinitePlace E) N)
    (σ : E →+* ℂ) : (star Φ).weightJumps κ σ = Φ.weightJumps κ (star σ) := by
  classical
  simp [weightJumps, mem_star, star_mem_iff, InfinitePlace.mk_conjugate_eq]

/-- Passing to the contragredient weight `κ.dual` swaps the jumps at `σ` and `star σ`. -/
@[simp]
theorem weightJumps_dual (Φ : CMType E) {N : ℕ} (κ : EmbeddingWeight (InfinitePlace E) N)
    (σ : E →+* ℂ) :
    Φ.weightJumps κ.dual σ = Φ.weightJumps κ (star σ) := by
  rw [← Φ.weightJumps_star]
  unfold weightJumps
  by_cases hσ : σ ∈ Φ <;> simp [mem_star, hσ]

/-- Conjugate self-duality of jumps: replacing `σ` by `star σ` sends every jump `u` to
`N - 1 - u`. -/
theorem weightJumps_apply_star (Φ : CMType E) {N : ℕ} (κ : EmbeddingWeight (InfinitePlace E) N)
    (σ : E →+* ℂ) :
    Φ.weightJumps κ (star σ) = (Φ.weightJumps κ σ).map fun u ↦ (N : ℤ) - 1 - u := by
  rw [← Φ.weightJumps_dual]
  unfold weightJumps
  split_ifs <;> simp [DominantWeight.hodgeMultiset_dual]

/-- Determinant twist at an embedding `σ ∈ Φ`: twisting `κ` by `e` translates every jump at `σ`
by `-e (InfinitePlace.mk σ)`. -/
theorem weightJumps_twist_of_mem (Φ : CMType E) {N : ℕ} (κ : EmbeddingWeight (InfinitePlace E) N)
    (e : InfinitePlace E → ℤ) {σ : E →+* ℂ} (hσ : σ ∈ Φ) :
    Φ.weightJumps (κ.twist e) σ =
      (Φ.weightJumps κ σ).map (· - e (InfinitePlace.mk σ)) := by
  simp [weightJumps_of_mem, hσ, sub_eq_add_neg]

/-- Determinant twist at an embedding `σ ∉ Φ`: twisting `κ` by `e` translates every jump at `σ`
by `+e (InfinitePlace.mk σ)`. -/
theorem weightJumps_twist_of_notMem (Φ : CMType E) {N : ℕ}
    (κ : EmbeddingWeight (InfinitePlace E) N) (e : InfinitePlace E → ℤ) {σ : E →+* ℂ}
    (hσ : σ ∉ Φ) :
    Φ.weightJumps (κ.twist e) σ =
      (Φ.weightJumps κ σ).map (· + e (InfinitePlace.mk σ)) := by
  simp [weightJumps_of_notMem, hσ]

/-- Base change along a field embedding `f : E₀ →+* E`: the jumps of the pulled-back weight
relative to the induced CM type `Φ₀.induced f` at `σ` are the jumps of `κ` relative to `Φ₀` at
`σ.comp f`. -/
@[simp]
theorem weightJumps_induced {E₀ : Type*} [Field E₀] (Φ₀ : CMType E₀) (f : E₀ →+* E) {N : ℕ}
    (κ : EmbeddingWeight (InfinitePlace E₀) N) (σ : E →+* ℂ) :
    (Φ₀.induced f).weightJumps (fun w ↦ κ (w.comap f)) σ = Φ₀.weightJumps κ (σ.comp f) := by
  classical
  simp [weightJumps, mem_induced, InfinitePlace.comap_mk]

/-- The trivial weight `0` of rank `N` has jumps `{0, 1, …, N - 1}` at every embedding. -/
@[simp]
theorem weightJumps_zero (Φ : CMType E) (N : ℕ) (σ : E →+* ℂ) :
    Φ.weightJumps (0 : EmbeddingWeight (InfinitePlace E) N) σ =
      (Multiset.range N).map (Nat.cast : ℕ → ℤ) := by
  simp [weightJumps]

/-- In rank `1`, at an embedding `σ ∈ Φ` the jumps form the singleton `{-(κ v) 0}`. -/
theorem weightJumps_of_rank_one_of_mem (Φ : CMType E) (κ : EmbeddingWeight (InfinitePlace E) 1)
    {σ : E →+* ℂ} (hσ : σ ∈ Φ) :
    Φ.weightJumps κ σ = {-(κ (InfinitePlace.mk σ)).val 0} := by
  simp [Φ.weightJumps_of_mem _ hσ, DominantWeight.hodgeMultiset_fin_one]

/-- In rank `1`, at an embedding `σ ∉ Φ` the jumps form the singleton `{(κ v) 0}`. -/
theorem weightJumps_of_rank_one_of_notMem (Φ : CMType E) (κ : EmbeddingWeight (InfinitePlace E) 1)
    {σ : E →+* ℂ} (hσ : σ ∉ Φ) :
    Φ.weightJumps κ σ = {(κ (InfinitePlace.mk σ)).val 0} := by
  rw [Φ.weightJumps_of_notMem _ hσ, DominantWeight.hodgeMultiset_fin_one]

end TauCeti.CMType
