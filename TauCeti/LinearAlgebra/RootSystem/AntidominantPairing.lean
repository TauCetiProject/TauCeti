/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.LongestElement

/-!
# Antidominant weights against positive combinations of simple coroots

An antidominant weight `χ`, one on which every simple coroot is nonpositive, pairs nonpositively
with every combination `∑ cᵢ αᵢ^∨` of the simple coroots with nonnegative coefficients. When every
coefficient is strictly positive the pairing vanishes only if every simple coroot kills `χ`: a sum
of nonpositive terms is zero only when each term is.

Applied to the antidominant weight `w₀ λ` of a dominant weight `λ`, this is the root-datum step of
the Hodge–Newton positivity argument of Gleason, Lim and Xu. If `μ - ν = ∑ cᵢ αᵢ^∨` with every
`cᵢ > 0`, then `⟨w₀ λ, ν⟩ ≤ ⟨w₀ λ, μ⟩` holds only for weights `λ` killed by every simple coroot;
such a weight is fixed by the whole Weyl group (`TauCeti.smul_eq_self_of_forall_coroot'_eq_zero`).
In the arithmetic application `ν` is a Newton point and `μ` a Galois average of a Hodge
cocharacter, the two inequalities `⟨w₀ λ, ν⟩ ≤ q ≤ ⟨w₀ λ, μ⟩` come from the Newton and Hodge
equations of a vector of highest weight `λ`, and the conclusion says that the derived group acts
trivially on that vector. The strict positivity cannot be weakened to `cᵢ ≥ 0`: for `GL₂` with
`ν = μ = (1, 0)` and `λ = (1, 0)` both pairings are `0` while `⟨λ, α^∨⟩ = 1`.

## Main results

* `TauCeti.toLinearMap_sum_smul_coroot_nonpos`: an antidominant weight is nonpositive on a
  nonnegative combination of simple coroots.
* `TauCeti.toLinearMap_sum_smul_coroot_nonneg_iff`: against a strictly positive combination it is
  nonnegative exactly when every simple coroot kills it.
* `TauCeti.toLinearMap_longestElement_smul_le_iff`: if `μ - ν` is a strictly positive combination
  of simple coroots and `λ` is dominant, then `⟨w₀ λ, ν⟩ ≤ ⟨w₀ λ, μ⟩` exactly when every simple
  coroot kills `λ`.

## References

* I. Gleason, D. G. Lim and Y. Xu, *The connected components of affine Deligne–Lusztig
  varieties*, arXiv:2208.07195v3, end of the proof of Theorem 5.8(2).
-/

public section

namespace TauCeti

open RootPairing

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {P : RootPairing ι R M N} {b : P.Base}

section PartialOrder

variable [PartialOrder R]

/-- **An antidominant weight is nonpositive on a nonnegative combination of simple coroots.** -/
theorem toLinearMap_sum_smul_coroot_nonpos [IsOrderedRing R] {χ : M}
    (hχ : -χ ∈ dominantChamber P b) {c : ι → R} (hc : ∀ i ∈ b.support, 0 ≤ c i) :
    P.toLinearMap χ (∑ i ∈ b.support, c i • P.coroot i) ≤ 0 := by
  rw [map_sum]
  refine Finset.sum_nonpos fun i hi ↦ ?_
  have hχi : P.coroot' i χ ≤ 0 := by simpa using (mem_dominantChamber P b _).mp hχ i hi
  rw [map_smul, smul_eq_mul]
  exact mul_nonpos_of_nonneg_of_nonpos (hc i hi) hχi

/-- **An antidominant weight is nonnegative on a strictly positive combination of simple coroots
only when every simple coroot kills it.** The pairing is a sum of nonpositive terms, so it is
nonnegative only when each term vanishes, and a strictly positive coefficient forces the
corresponding coroot value to vanish. -/
theorem toLinearMap_sum_smul_coroot_nonneg_iff [IsStrictOrderedRing R] {χ : M}
    (hχ : -χ ∈ dominantChamber P b) {c : ι → R} (hc : ∀ i ∈ b.support, 0 < c i) :
    0 ≤ P.toLinearMap χ (∑ i ∈ b.support, c i • P.coroot i) ↔
      ∀ i ∈ b.support, P.coroot' i χ = 0 := by
  have hχ' (i : ι) (hi : i ∈ b.support) : P.coroot' i χ ≤ 0 := by
    simpa using (mem_dominantChamber P b _).mp hχ i hi
  have hterm (i : ι) (hi : i ∈ b.support) : c i * P.coroot' i χ ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (hc i hi).le (hχ' i hi)
  have hsum : P.toLinearMap χ (∑ i ∈ b.support, c i • P.coroot i) =
      ∑ i ∈ b.support, c i * P.coroot' i χ := by
    simp
  rw [hsum]
  refine ⟨fun h i hi ↦ ?_, fun h ↦ (Finset.sum_eq_zero fun i hi ↦ by rw [h i hi, mul_zero]).ge⟩
  have hzero :=
    (Finset.sum_eq_zero_iff_of_nonpos hterm).mp (le_antisymm (Finset.sum_nonpos hterm) h)
  by_contra hne
  exact (mul_neg_of_pos_of_neg (hc i hi) ((hχ' i hi).lt_of_ne hne)).ne (hzero i hi)

end PartialOrder

variable [LinearOrder R] [IsStrictOrderedRing R] [Finite ι] [P.IsCrystallographic] [P.IsReduced]
  [P.flip.IsReduced]

/-- **Strict Hodge–Newton positivity kills the simple coroot values of a dominant weight.** Let
`λ` be dominant and let `μ - ν` be a combination of the simple coroots with strictly positive
coefficients. Then `⟨w₀ λ, ν⟩ ≤ ⟨w₀ λ, μ⟩` exactly when every simple coroot kills `λ`, that is,
when `λ` is fixed by the Weyl group (`TauCeti.smul_eq_self_of_forall_coroot'_eq_zero`). -/
theorem toLinearMap_longestElement_smul_le_iff {lam : M} (hlam : lam ∈ dominantChamber P b)
    {μ ν : N} {c : ι → R} (hc : ∀ i ∈ b.support, 0 < c i)
    (hμν : μ - ν = ∑ i ∈ b.support, c i • P.coroot i) :
    P.toLinearMap (longestElement P b • lam) ν ≤ P.toLinearMap (longestElement P b • lam) μ ↔
      ∀ i ∈ b.support, P.coroot' i lam = 0 := by
  rw [← sub_nonneg, ← map_sub, hμν,
    toLinearMap_sum_smul_coroot_nonneg_iff (neg_smul_mem_dominantChamber_longestElement hlam) hc]
  refine ⟨fun h i hi ↦ ?_, fun h ↦ ?_⟩
  · have hfix := smul_eq_self_of_forall_coroot'_eq_zero b h (longestElement P b)
    rw [smul_smul_longestElement] at hfix
    rw [hfix]
    exact h i hi
  · rwa [smul_eq_self_of_forall_coroot'_eq_zero b h]

end TauCeti
