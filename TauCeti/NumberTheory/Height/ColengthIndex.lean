/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Submodule.ColengthDvd
public import TauCeti.NumberTheory.Height.IndexOverPairs

/-!
# Index bounds from local colengths

At each prime-adic embedding, a colength witness supplies a change of generators with
integral entries. If its determinant divides a power of the prime, its norm is at least
the norm of that power: the complementary factor is a local integer. A bound on all
finite subtotals of the logarithmic losses therefore bounds the index of the family.
For a union of linear images, the local witnesses pass through the maps and the index
bound adds one charge per element of the indexing finset, not per chosen vector.

The basic comparison is `New.TwistedLattice.indexLe_of_colengthDvd`
in `New/Reduction/Lattices/TwistedLattice.lean` of [grh-lean](https://github.com/lsernau/grh-lean)
at `72fead102f663d5c7a407964a13dc0cf9d977207`. The finite-image bound follows the single-translate
and union arguments `New.Data.indexLe_of_mem_image_normalizedPoincare` and
`New.Data.indexLe_normalizedPoincare` in [the same revision of `ShortAndEnough.lean`][short-proof].

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/ShortAndEnough.lean
-/

public section

open Finset
open scoped NNReal

namespace TauCeti.PrimePadicIso

/-- If at every prime-adic embedding the family belongs to a submodule in which the
colength of the integral condition divides `p ^ j`, then its determinant index is bounded
by any common logarithmic budget charging at least `j * log p` for that prime.
The containing submodule and the natural exponent `j` may depend on the embedding. -/
theorem indexLe_of_colengthDvd {V I : Type*} [AddCommMonoid V] [Module ℂ V]
    [Fintype I] [DecidableEq I] {L : (ι : PrimePadicIso) → Submodule ι.integers V}
    {y : I → V} {δ : ℝ} (e : ℕ → ℝ≥0)
    (hbudget : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) → ∑ p ∈ S, (e p : ℝ) * Real.log p ≤ δ)
    (hlocal : ∀ ι : PrimePadicIso, ∃ M : Submodule ι.integers V, (∀ i, y i ∈ M) ∧
      ∃ j : ℕ, (j : ℝ) ≤ e ι.prime ∧ M.ColengthDvd (L ι) ((ι.prime : ι.integers) ^ j)) :
    IndexLe L y δ := by
  refine indexLe_iff.mpr ⟨fun p ↦ e p, fun p _ ↦ (e p).coe_nonneg, hbudget, fun ι ↦ ?_⟩
  obtain ⟨M, hy, j, hj, hcolength⟩ := hlocal ι
  obtain ⟨A, ⟨a, ha⟩, hrows⟩ := hcolength.exists_matrix y hy
  have hp : (1 : ℝ) ≤ ι.prime := by exact_mod_cast ι.fact_prime.out.one_le
  have hpNorm : ‖ι.iso (((ι.prime : ι.integers) ^ j : ι.integers) : ℂ)‖ =
      (ι.prime : ℝ) ^ (-(j : ℝ)) := by
    simpa only [Subring.coe_pow, Subring.coe_natCast, map_pow, map_natCast,
      ← Real.rpow_intCast, Int.cast_neg, Int.cast_natCast] using
      (PadicAlgCl.norm_extends ι.prime ((ι.prime : ℚ_[ι.prime]) ^ j)).trans (Padic.norm_p_pow j)
  refine ⟨A, ?_, hrows⟩
  calc
    (ι.prime : ℝ) ^ (-(e ι.prime : ℝ)) ≤ (ι.prime : ℝ) ^ (-(j : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hp (neg_le_neg hj)
    _ = ‖ι.iso ((A.det * a : ι.integers) : ℂ)‖ := by rw [← ha, hpNorm]
    _ ≤ ‖ι.iso (A.det : ℂ)‖ := by
      rw [Subring.coe_mul, map_mul, norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (mem_integers.mp a.property)

/-- For each `k ∈ S` and each prime-adic embedding, suppose a submodule containing `A k`
has colength dividing `p ^ j` for the pullback of the target integral submodule along `f k`,
with `j ≤ e k p`. If every finite prime subtotal of `(e k p) * log p` is at most `d k`,
then any finite family from the union of the images `f k '' A k` has index at most the sum
of `d k` over `S`. Each index `k ∈ S` is charged once, even if some images coincide. -/
theorem indexLe_of_mem_biUnion_image_of_colengthDvd
    {U V I κ : Type*} [AddCommMonoid U] [Module ℂ U] [AddCommMonoid V] [Module ℂ V]
    [Fintype I] [DecidableEq I] {L : (ι : PrimePadicIso) → Submodule ι.integers V}
    {A : κ → Set U} {y : I → V} (S : Finset κ) (f : κ → U →ₗ[ℂ] V)
    (e : κ → ℕ → ℝ≥0) {d : κ → ℝ}
    (hbudget : ∀ k ∈ S, ∀ T : Finset ℕ, (∀ p ∈ T, p.Prime) →
      ∑ p ∈ T, (e k p : ℝ) * Real.log p ≤ d k)
    (hlocal : ∀ k ∈ S, ∀ ι : PrimePadicIso, ∃ M : Submodule ι.integers U, A k ⊆ M ∧
      ∃ j : ℕ, (j : ℝ) ≤ e k ι.prime ∧
        M.ColengthDvd ((L ι).comap ((f k).restrictScalars ι.integers)) ((ι.prime : ι.integers) ^ j))
    (hy : ∀ i, y i ∈ ⋃ k ∈ S, f k '' A k) : IndexLe L y (∑ k ∈ S, d k) := by
  refine indexLe_of_mem_biUnion S (A := fun k ↦ f k '' A k) ?_ hy
  intro k hk J _ _ z hz
  refine indexLe_of_colengthDvd (e k) (hbudget k hk) fun ι ↦ ?_
  obtain ⟨M, hA, j, hj, hcol⟩ := hlocal k hk ι
  let F := (f k).restrictScalars ι.integers
  refine ⟨M.map F, fun i ↦ ?_, j, hj, hcol.map F le_sup_left (Submodule.map_comap_le _ _)⟩
  rw [← SetLike.mem_coe, Submodule.map_coe]
  simpa only [F, LinearMap.coe_restrictScalars] using Set.image_mono hA (hz i)

/-- For a common source set `X` and uniform logarithmic budget `B`, if at each `k ∈ s` and each
prime-adic embedding `ι` there are submodules `M` containing `X` and `N` of colength dividing
`ι.prime ^ n` in `M` with `n ≤ e ι.prime` and `f k x ∈ L ι` for all `x ∈ N`, then any finite
family from `⋃ k ∈ s, f k '' X` has index at most `s.card * B`. -/
theorem indexLe_of_mem_biUnion_image_of_colengthDvd_uniform
    {U V I κ : Type*} [AddCommMonoid U] [Module ℂ U] [AddCommMonoid V] [Module ℂ V]
    [Fintype I] [DecidableEq I] {L : (ι : PrimePadicIso) → Submodule ι.integers V}
    {X : Set U} {y : I → V} (s : Finset κ) (f : κ → U →ₗ[ℂ] V)
    (e : ℕ → ℝ≥0) {B : ℝ}
    (hbudget : ∀ A : Finset ℕ, (∀ p ∈ A, p.Prime) → ∑ p ∈ A, (e p : ℝ) * Real.log p ≤ B)
    (hlocal : ∀ k ∈ s, ∀ ι : PrimePadicIso, ∃ M N : Submodule ι.integers U,
      X ⊆ M ∧ ∃ n : ℕ, (n : ℝ) ≤ e ι.prime ∧
        M.ColengthDvd N ((ι.prime : ι.integers) ^ n) ∧ ∀ x ∈ N, f k x ∈ L ι)
    (hy : ∀ i, y i ∈ ⋃ k ∈ s, f k '' X) : IndexLe L y ((s.card : ℝ) * B) := by
  have hsum : ∑ _ ∈ s, B = (s.card : ℝ) * B := by rw [Finset.sum_const, nsmul_eq_mul]
  rw [← hsum]
  refine indexLe_of_mem_biUnion_image_of_colengthDvd s f (fun _ ↦ e) (fun _ _ ↦ hbudget) ?_ hy
  intro k hk ι
  obtain ⟨M, N, hX, n, hn, hcol, hmem⟩ := hlocal k hk ι
  exact ⟨M, hX, n, hn, hcol.mono le_rfl fun x hx ↦ hmem x hx⟩

end TauCeti.PrimePadicIso
