/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.AlgebraicWeight.Hodge
public import TauCeti.NumberTheory.NumberField.CMType.Basic

/-!
# Hodge–Tate jumps of unitary weights relative to a CM type

Let `E` be a field equipped with a CM type `Φ` (`TauCeti.CMType E`) and let `κ` assign a dominant
weight of `GL N` (`TauCeti.DominantWeight N`) to each infinite place of `E`. At a complex
embedding `σ : E →+* ℂ` lying over the infinite place `v = InfinitePlace.mk σ` with dominant
weight `λ = κ v`, the **Hodge–Tate jumps** of `κ` relative to `Φ` (`TauCeti.CMType.weightJumps`)
are defined in terms of `TauCeti.DominantWeight.hodgeMultiset`:

* `λ.dual.hodgeMultiset` (`= {j - λ j : j : Fin N}`) when `σ ∈ Φ`,
* `λ.hodgeMultiset` (`= {λ j + (N - 1 - j) : j : Fin N}`) when `σ ∉ Φ`.

Because `DominantWeight.hodgeMultiset` consists of `N` pairwise distinct integers, the `N` jumps
at every embedding are pairwise distinct (`TauCeti.CMType.nodup_weightJumps`). Replacing `σ` by
its complex conjugate `star σ` — or equivalently passing to the complementary CM type `star Φ` or
the contragredient weight `κ v ↦ (κ v).dual` — sends each jump `u` to `N - 1 - u`
(`TauCeti.CMType.weightJumps_apply_star`, `TauCeti.CMType.weightJumps_star`,
`TauCeti.CMType.weightJumps_dual`), reflecting conjugate self-duality of the Galois
representations attached to algebraic modular forms on definite unitary groups. Determinant twists
shift the jumps by `-e` on `Φ` and `+e` on `star Φ` (`TauCeti.CMType.weightJumps_shift_of_mem`,
`TauCeti.CMType.weightJumps_shift_of_notMem`), and pulling back along a field embedding
`f : E₀ →+* E` with the induced CM type `Φ₀.induced f` simply precomposes with `· ∘ f`
(`TauCeti.CMType.weightJumps_induced`).

## Main definitions

* `TauCeti.CMType.weightJumps Φ κ σ`: the multiset of `N` Hodge–Tate jumps of the weight family
  `κ : InfinitePlace E → DominantWeight N` at `σ : E →+* ℂ` relative to the CM type `Φ`.

## Main results

* `TauCeti.CMType.weightJumps_of_mem`, `TauCeti.CMType.weightJumps_of_notMem`,
  `TauCeti.CMType.mem_weightJumps_of_mem`, and `TauCeti.CMType.mem_weightJumps_of_notMem`:
  unfolding and membership criteria according to whether `σ ∈ Φ`.
* `TauCeti.CMType.card_weightJumps`: there are `N` jumps at every embedding.
* `TauCeti.CMType.nodup_weightJumps` and `TauCeti.CMType.count_weightJumps_le_one`: the jumps of
  a dominant weight at every embedding are pairwise distinct.
* `TauCeti.CMType.weightJumps_apply_star`, `TauCeti.CMType.weightJumps_star`, and
  `TauCeti.CMType.weightJumps_dual`: conjugate self-duality under `σ ↦ star σ`, passing to
  `star Φ`, and contragredient duality `κ ↦ dual ∘ κ`.
* `TauCeti.CMType.weightJumps_shift_of_mem` and `TauCeti.CMType.weightJumps_shift_of_notMem`:
  effect of a determinant twist `DominantWeight.shift`.
* `TauCeti.CMType.weightJumps_induced`: compatibility with base change along `f : E₀ →+* E` and
  the induced CM type `Φ₀.induced f`.
* `TauCeti.CMType.weightJumps_zero`, `TauCeti.CMType.weightJumps_of_rank_one_of_mem`, and
  `TauCeti.CMType.weightJumps_of_rank_one_of_notMem`: explicit values for the trivial weight and
  in rank `1`.

## Provenance

Adapted from `grh-lean` (https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/Lib/GaloisRep/Main/Defs.lean` (`New.jumps`, `New.Weight.nodup_jumps`), reformulated in terms
of `TauCeti.CMType` and `TauCeti.DominantWeight.hodgeMultiset` and extended with duality,
determinant-twist, and base-change identities.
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
    (κ : InfinitePlace E → DominantWeight N) (σ : E →+* ℂ) : Multiset ℤ :=
  if σ ∈ Φ then (κ (InfinitePlace.mk σ)).dual.hodgeMultiset
  else (κ (InfinitePlace.mk σ)).hodgeMultiset

/-- At an embedding `σ ∈ Φ`, the jumps are `(κ (InfinitePlace.mk σ)).dual.hodgeMultiset`. -/
theorem weightJumps_of_mem (Φ : CMType E) {N : ℕ} (κ : InfinitePlace E → DominantWeight N)
    {σ : E →+* ℂ} (hσ : σ ∈ Φ) :
    Φ.weightJumps κ σ = (κ (InfinitePlace.mk σ)).dual.hodgeMultiset := by
  simp [weightJumps, hσ]

/-- At an embedding `σ ∉ Φ`, the jumps are `(κ (InfinitePlace.mk σ)).hodgeMultiset`. -/
theorem weightJumps_of_notMem (Φ : CMType E) {N : ℕ} (κ : InfinitePlace E → DominantWeight N)
    {σ : E →+* ℂ} (hσ : σ ∉ Φ) :
    Φ.weightJumps κ σ = (κ (InfinitePlace.mk σ)).hodgeMultiset := by
  simp [weightJumps, hσ]

/-- There are `N` Hodge–Tate jumps (counted with multiplicity) at every embedding. -/
@[simp]
theorem card_weightJumps (Φ : CMType E) {N : ℕ} (κ : InfinitePlace E → DominantWeight N)
    (σ : E →+* ℂ) : (Φ.weightJumps κ σ).card = N := by
  unfold weightJumps
  split_ifs <;> simp

/-- **Distinctness of Hodge–Tate jumps.** The `N` jumps of any dominant weight `κ` at any complex
embedding `σ` are pairwise distinct. -/
theorem nodup_weightJumps (Φ : CMType E) {N : ℕ} (κ : InfinitePlace E → DominantWeight N)
    (σ : E →+* ℂ) : (Φ.weightJumps κ σ).Nodup := by
  unfold weightJumps
  split_ifs <;> exact DominantWeight.nodup_hodgeMultiset _

/-- Every integer occurs with multiplicity at most `1` among the jumps at `σ`. -/
theorem count_weightJumps_le_one (Φ : CMType E) {N : ℕ} (κ : InfinitePlace E → DominantWeight N)
    (σ : E →+* ℂ) (u : ℤ) : (Φ.weightJumps κ σ).count u ≤ 1 :=
  Multiset.nodup_iff_count_le_one.mp (Φ.nodup_weightJumps κ σ) u

/-- Explicit membership criterion for `Φ.weightJumps κ σ` when `σ ∈ Φ`. -/
theorem mem_weightJumps_of_mem (Φ : CMType E) {N : ℕ} (κ : InfinitePlace E → DominantWeight N)
    {σ : E →+* ℂ} (hσ : σ ∈ Φ) {u : ℤ} :
    u ∈ Φ.weightJumps κ σ ↔ ∃ j : Fin N, (j : ℤ) - (κ (InfinitePlace.mk σ)).val j = u := by
  rw [Φ.weightJumps_of_mem κ hσ, DominantWeight.hodgeMultiset_dual, Multiset.mem_map]
  simp only [DominantWeight.mem_hodgeMultiset, DominantWeight.hodgeShift_apply]
  constructor
  · rintro ⟨_, ⟨j, rfl⟩, rfl⟩
    exact ⟨j, by omega⟩
  · rintro ⟨j, rfl⟩
    exact ⟨_, ⟨j, rfl⟩, by omega⟩

/-- Explicit membership criterion for `Φ.weightJumps κ σ` when `σ ∉ Φ`. -/
theorem mem_weightJumps_of_notMem (Φ : CMType E) {N : ℕ} (κ : InfinitePlace E → DominantWeight N)
    {σ : E →+* ℂ} (hσ : σ ∉ Φ) {u : ℤ} :
    u ∈ Φ.weightJumps κ σ ↔
      ∃ j : Fin N, (κ (InfinitePlace.mk σ)).val j + ((N : ℤ) - 1 - j) = u := by
  rw [Φ.weightJumps_of_notMem κ hσ, DominantWeight.mem_hodgeMultiset]
  simp only [DominantWeight.hodgeShift_apply]

/-- Conjugate self-duality of jumps: replacing `σ` by `star σ` sends every jump `u` to
`N - 1 - u`. -/
theorem weightJumps_apply_star (Φ : CMType E) {N : ℕ} (κ : InfinitePlace E → DominantWeight N)
    (σ : E →+* ℂ) :
    Φ.weightJumps κ (star σ) = (Φ.weightJumps κ σ).map fun u ↦ (N : ℤ) - 1 - u := by
  by_cases hσ : σ ∈ Φ
  · have hstar : star σ ∉ Φ := by rwa [Φ.star_mem_iff, not_not]
    rw [Φ.weightJumps_of_notMem κ hstar, Φ.weightJumps_of_mem κ hσ,
      InfinitePlace.mk_conjugate_eq σ, DominantWeight.hodgeMultiset_dual, Multiset.map_map]
    simp
  · have hstar : star σ ∈ Φ := (Φ.star_mem_iff σ).mpr hσ
    rw [Φ.weightJumps_of_mem κ hstar, Φ.weightJumps_of_notMem κ hσ,
      InfinitePlace.mk_conjugate_eq σ, DominantWeight.hodgeMultiset_dual]

/-- Passing to the complementary CM type `star Φ` has the same effect as conjugating `σ`. -/
@[simp]
theorem weightJumps_star (Φ : CMType E) {N : ℕ} (κ : InfinitePlace E → DominantWeight N)
    (σ : E →+* ℂ) : (star Φ).weightJumps κ σ = Φ.weightJumps κ (star σ) := by
  by_cases hσ : σ ∈ Φ
  · rw [(star Φ).weightJumps_of_notMem κ (by simpa [mem_star] using hσ),
      Φ.weightJumps_of_notMem κ (by rwa [Φ.star_mem_iff, not_not]),
      InfinitePlace.mk_conjugate_eq σ]
  · rw [(star Φ).weightJumps_of_mem κ (by simpa [mem_star] using hσ),
      Φ.weightJumps_of_mem κ ((Φ.star_mem_iff σ).mpr hσ),
      InfinitePlace.mk_conjugate_eq σ]

/-- Passing to the contragredient weight `κ v ↦ (κ v).dual` swaps the jumps at `σ` and
`star σ`. -/
@[simp]
theorem weightJumps_dual (Φ : CMType E) {N : ℕ} (κ : InfinitePlace E → DominantWeight N)
    (σ : E →+* ℂ) :
    Φ.weightJumps (fun v ↦ (κ v).dual) σ = Φ.weightJumps κ (star σ) := by
  by_cases hσ : σ ∈ Φ
  · rw [Φ.weightJumps_of_mem _ hσ, Φ.weightJumps_of_notMem _ (by rwa [Φ.star_mem_iff, not_not]),
      InfinitePlace.mk_conjugate_eq σ, DominantWeight.dual_dual]
  · rw [Φ.weightJumps_of_notMem _ hσ, Φ.weightJumps_of_mem _ ((Φ.star_mem_iff σ).mpr hσ),
      InfinitePlace.mk_conjugate_eq σ]

/-- Determinant twist at an embedding `σ ∈ Φ`: shifting `κ v` by `e v` translates every jump at `σ`
by `-e (InfinitePlace.mk σ)`. -/
theorem weightJumps_shift_of_mem (Φ : CMType E) {N : ℕ} (κ : InfinitePlace E → DominantWeight N)
    (e : InfinitePlace E → ℤ) {σ : E →+* ℂ} (hσ : σ ∈ Φ) :
    Φ.weightJumps (fun v ↦ (κ v).shift (e v)) σ =
      (Φ.weightJumps κ σ).map (· - e (InfinitePlace.mk σ)) := by
  rw [Φ.weightJumps_of_mem _ hσ, Φ.weightJumps_of_mem _ hσ, DominantWeight.hodgeMultiset_dual,
    DominantWeight.hodgeMultiset_dual, DominantWeight.hodgeMultiset_shift, Multiset.map_map,
    Multiset.map_map]
  congr 1
  funext u
  simp only [Function.comp_apply]
  omega

/-- Determinant twist at an embedding `σ ∉ Φ`: shifting `κ v` by `e v` translates every jump at `σ`
by `+e (InfinitePlace.mk σ)`. -/
theorem weightJumps_shift_of_notMem (Φ : CMType E) {N : ℕ} (κ : InfinitePlace E → DominantWeight N)
    (e : InfinitePlace E → ℤ) {σ : E →+* ℂ} (hσ : σ ∉ Φ) :
    Φ.weightJumps (fun v ↦ (κ v).shift (e v)) σ =
      (Φ.weightJumps κ σ).map (· + e (InfinitePlace.mk σ)) := by
  rw [Φ.weightJumps_of_notMem _ hσ, Φ.weightJumps_of_notMem _ hσ,
    DominantWeight.hodgeMultiset_shift]

/-- Base change along a field embedding `f : E₀ →+* E`: the jumps of the pulled-back weight
relative to the induced CM type `Φ₀.induced f` at `σ` are the jumps of `κ` relative to `Φ₀` at
`σ.comp f`. -/
@[simp]
theorem weightJumps_induced {E₀ : Type*} [Field E₀] (Φ₀ : CMType E₀) (f : E₀ →+* E) {N : ℕ}
    (κ : InfinitePlace E₀ → DominantWeight N) (σ : E →+* ℂ) :
    (Φ₀.induced f).weightJumps (fun w ↦ κ (w.comap f)) σ = Φ₀.weightJumps κ (σ.comp f) := by
  by_cases hσ : σ.comp f ∈ Φ₀
  · rw [(Φ₀.induced f).weightJumps_of_mem _ (mem_induced.mpr hσ), Φ₀.weightJumps_of_mem _ hσ,
      InfinitePlace.comap_mk]
  · rw [(Φ₀.induced f).weightJumps_of_notMem _ (by rwa [mem_induced]),
      Φ₀.weightJumps_of_notMem _ hσ, InfinitePlace.comap_mk]

/-- The trivial weight `0` of rank `N` has jumps `{0, 1, …, N - 1}` at every embedding. -/
theorem weightJumps_zero (Φ : CMType E) (N : ℕ) (σ : E →+* ℂ) :
    Φ.weightJumps (0 : InfinitePlace E → DominantWeight N) σ =
      (Multiset.range N).map (Nat.cast : ℕ → ℤ) := by
  by_cases hσ : σ ∈ Φ
  · rw [Φ.weightJumps_of_mem _ hσ, Pi.zero_apply, DominantWeight.dual_zero,
      DominantWeight.hodgeMultiset_zero]
  · rw [Φ.weightJumps_of_notMem _ hσ, Pi.zero_apply, DominantWeight.hodgeMultiset_zero]

/-- In rank `1`, at an embedding `σ ∈ Φ` the jumps form the singleton `{-(κ v) 0}`. -/
theorem weightJumps_of_rank_one_of_mem (Φ : CMType E) (κ : InfinitePlace E → DominantWeight 1)
    {σ : E →+* ℂ} (hσ : σ ∈ Φ) :
    Φ.weightJumps κ σ = {-(κ (InfinitePlace.mk σ)).val 0} := by
  rw [Φ.weightJumps_of_mem _ hσ, DominantWeight.hodgeMultiset_dual,
    DominantWeight.hodgeMultiset_eq_image_val]
  simp [Finset.univ_unique, DominantWeight.hodgeShift_apply]

/-- In rank `1`, at an embedding `σ ∉ Φ` the jumps form the singleton `{(κ v) 0}`. -/
theorem weightJumps_of_rank_one_of_notMem (Φ : CMType E) (κ : InfinitePlace E → DominantWeight 1)
    {σ : E →+* ℂ} (hσ : σ ∉ Φ) :
    Φ.weightJumps κ σ = {(κ (InfinitePlace.mk σ)).val 0} := by
  rw [Φ.weightJumps_of_notMem _ hσ, DominantWeight.hodgeMultiset_eq_image_val]
  simp [Finset.univ_unique, DominantWeight.hodgeShift_apply]

end TauCeti.CMType
