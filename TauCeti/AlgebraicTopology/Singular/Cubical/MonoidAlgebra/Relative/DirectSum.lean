/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Cubical.Comparison.Relative.Additivity
public import TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.Support

/-!
# Direct-sum descriptions of relative homology, on the graded chains of a space

Let `S` be a subset of a space `X`, `K` a chain complex and `m : ℕ`. Suppose the relative homology
of the pair `(X, S)` vanishes below degree `m + 1`, and that for every `q` an identification
`e q : ⨁ᵢ H_q(K) ≃ₗ[R] H_{q+m+1}(X, S)` sends the class of a `q`-cycle `z` in the summand of `i` to
the class represented by a given chain `c q i z`. The lemmas
`TopPair.exists_d_eq_of_sum_sub_d_mem_range` and `TopPair.exists_sub_sum_sub_d_mem_range` read this
identification on the chains of `X` of one dimension. This file reads it on the graded module
`TauCeti.cubicalChainModule X H R` of all chains, with the relative boundaries and cycles taken
modulo the chains supported in `S` (`TauCeti.cubicalChainModuleSupportedIn`).

This is the form used for the pullbacks over the cells of a CW complex, where `K` is the chain
complex of the fibre and the shift `m + 1` is the dimension of the cells.

## Main results

* `TauCeti.exists_d_eq_of_cubicalChainModuleLof_sum_sub_differential_mem`: injectivity on chains;
  if `∑ᵢ c q i aᵢ` is a relative boundary, for `q`-cycles `aᵢ` of `K`, then every `aᵢ` is a
  boundary.
* `TauCeti.exists_sub_cubicalChainModuleLof_sum_sub_differential_mem`: surjectivity on chains; every
  homogeneous relative cycle is, up to a relative boundary, `∑ᵢ c q i aᵢ` for finitely many
  `q`-cycles `aᵢ` of `K`.
-/

public section

noncomputable section

open CategoryTheory Limits
open scoped DirectSum

universe u

namespace TauCeti

variable {R : Type u} [CommRing R] {X : Type u} [TopologicalSpace X] {S : Set X} {H : Type*}
  {κ : Type*} [DecidableEq κ] {K : ChainComplex (ModuleCat.{u} R) ℕ} {m : ℕ}

/-- **Injectivity of a direct-sum description of relative homology, on graded chains.** Let
`e : ⨁ᵢ H_q(K) ≃ H_{q+m+1}(X, S)` send the class of a `q`-cycle `z` of `K` in the summand of `i` to
the class represented by the chain `c i z`. If `∑ᵢ c i aᵢ` is, modulo the chains supported in `S`,
the differential of a chain `u` of `X`, for `q`-cycles `aᵢ` of `K`, then every `aᵢ` is a
boundary. -/
theorem exists_d_eq_of_cubicalChainModuleLof_sum_sub_differential_mem {q : ℕ}
    (e : (⨁ _ : κ, K.homology q) ≃ₗ[R]
      ((TopPair.ofSubset (X := TopCat.of X) S).cubicalChainComplex R).homology (q + (m + 1)))
    (c : κ → K.X q → NormalizedCubicalChain X R (q + (m + 1)))
    (hc : ∀ i (z : K.cycles q), (TopPair.ofSubset (X := TopCat.of X) S).IsCubicalRepresentative R
      (c i (K.iCycles q z)) (e (DirectSum.lof R κ _ i (K.homologyπ q z))))
    (s : Finset κ) (a : κ → K.X q) (ha : ∀ i, K.d q (q - 1) (a i) = 0) {i : ℤ}
    {u : cubicalChainModule X H R} (hu : u ∈ cubicalChainModuleGrading X H R i)
    (hi : ((q + (m + 1) + 1 : ℕ) : ℤ) = -i)
    (hsu : cubicalChainModuleLof X H R (q + (m + 1)) (∑ j ∈ s, c j (a j)) -
        cubicalChainModuleDifferential X H R u ∈ cubicalChainModuleSupportedIn H R S) :
    ∀ j ∈ s, ∃ a' : K.X (q + 1), K.d (q + 1) q a' = a j := by
  obtain ⟨u, rfl⟩ := exists_cubicalChainModuleLof_eq hu _ hi
  rw [cubicalChainModuleDifferential_lof_succ, ← map_sub,
    cubicalChainModuleLof_mem_cubicalChainModuleSupportedIn_iff] at hsu
  exact TopPair.exists_d_eq_of_sum_sub_d_mem_range e c hc s a ha u
    ((TopPair.sub_d_mem_range_ofSubset_map_f_iff _ u).2 hsu)

/-- **Surjectivity of a direct-sum description of relative homology, on graded chains.** Suppose
`H_n(X, S) = 0` for `n < m + 1`, and that for every `q` the identification
`e q : ⨁ᵢ H_q(K) ≃ H_{q+m+1}(X, S)` sends the class of a `q`-cycle `z` of `K` in the summand of
`i` to the class represented by the chain `c q i z`. Every homogeneous chain `r` of `X` whose
differential is supported in `S` is, up to the differential of a chain and modulo the chains
supported in `S`, `∑ᵢ c q i aᵢ` for some `q` and finitely many `q`-cycles `aᵢ` of `K`. -/
theorem exists_sub_cubicalChainModuleLof_sum_sub_differential_mem
    (hzero : ∀ n < m + 1,
      IsZero (((TopPair.ofSubset (X := TopCat.of X) S).cubicalChainComplex R).homology n))
    (e : ∀ q, (⨁ _ : κ, K.homology q) ≃ₗ[R]
      ((TopPair.ofSubset (X := TopCat.of X) S).cubicalChainComplex R).homology (q + (m + 1)))
    (c : ∀ q, κ → K.X q → NormalizedCubicalChain X R (q + (m + 1)))
    (hc : ∀ q i (z : K.cycles q), (TopPair.ofSubset (X := TopCat.of X) S).IsCubicalRepresentative R
      (c q i (K.iCycles q z)) (e q (DirectSum.lof R κ _ i (K.homologyπ q z))))
    {i : ℤ} {r : cubicalChainModule X H R} (hr : r ∈ cubicalChainModuleGrading X H R i)
    (hdr : cubicalChainModuleDifferential X H R r ∈ cubicalChainModuleSupportedIn H R S) :
    ∃ (q : ℕ) (s : Finset κ) (a : κ → K.X q), (∀ j, K.d q (q - 1) (a j) = 0) ∧
      ∃ v : cubicalChainModule X H R,
        r - cubicalChainModuleLof X H R (q + (m + 1)) (∑ j ∈ s, c q j (a j)) -
          cubicalChainModuleDifferential X H R v ∈ cubicalChainModuleSupportedIn H R S := by
  rcases lt_or_ge 0 i with hi | hi
  · refine ⟨0, ∅, 0, fun _ ↦ map_zero _, 0, ?_⟩
    rw [eq_zero_of_mem_cubicalChainModuleGrading hr hi, Finset.sum_empty, map_zero, map_zero,
      sub_zero, sub_zero]
    exact zero_mem _
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (n : ℤ) = -i := ⟨(-i).toNat, Int.toNat_of_nonneg (by omega)⟩
  rcases lt_or_ge n (m + 1) with hnm | hnm
  · obtain ⟨r, rfl⟩ := exists_cubicalChainModuleLof_eq hr n hn
    -- Below the shift the relative homology vanishes, so `r` is a relative boundary.
    obtain ⟨v, hv⟩ : ∃ v : NormalizedCubicalChain X R (n + 1), _ :=
      TopPair.exists_d_sub_mem_range_of_isZero (hzero n hnm) r (by
        rcases n with _ | n
        · rw [HomologicalComplex.shape _ 0 (0 - 1) (by simp)]
          exact zero_mem _
        · rw [cubicalChainModuleDifferential_lof_succ,
            cubicalChainModuleLof_mem_cubicalChainModuleSupportedIn_iff] at hdr
          rw [Nat.add_sub_cancel]
          exact (TopPair.d_mem_range_ofSubset_map_f_iff r).2 hdr)
    refine ⟨0, ∅, 0, fun _ ↦ map_zero _, cubicalChainModuleLof X H R (n + 1) v, ?_⟩
    rw [Finset.sum_empty, map_zero, sub_zero, cubicalChainModuleDifferential_lof_succ, ← map_sub]
    exact cubicalChainModuleLof_mem_cubicalChainModuleSupportedIn
      ((TopPair.sub_d_mem_range_ofSubset_map_f_iff r v).1 hv)
  · obtain ⟨q, rfl⟩ : ∃ q, n = q + (m + 1) := ⟨n - (m + 1), by omega⟩
    obtain ⟨r, rfl⟩ := exists_cubicalChainModuleLof_eq hr (q + (m + 1)) hn
    -- `q + (m + 1)` is `q + m + 1` by the definition of `Nat.add`; the latter is the dimension of
    -- `r` as a successor, which the differential needs.
    change cubicalChainModuleDifferential X H R (cubicalChainModuleLof X H R (q + m + 1) r) ∈ _
      at hdr
    rw [cubicalChainModuleDifferential_lof_succ,
      cubicalChainModuleLof_mem_cubicalChainModuleSupportedIn_iff] at hdr
    -- Above it, `r` is `∑ᵢ c q i aᵢ` up to a relative boundary.
    obtain ⟨s, a, ha, v, hv⟩ : ∃ (s : Finset κ) (a : κ → K.X q), _ ∧
        ∃ v : NormalizedCubicalChain X R (q + (m + 1) + 1), _ :=
      TopPair.exists_sub_sum_sub_d_mem_range (e q) (c q) (hc q) r
        ((TopPair.d_mem_range_ofSubset_map_f_iff (n := q + m) r).2 hdr)
    refine ⟨q, s, a, ha, cubicalChainModuleLof X H R (q + (m + 1) + 1) v, ?_⟩
    rw [cubicalChainModuleDifferential_lof_succ, ← map_sub, ← map_sub]
    exact cubicalChainModuleLof_mem_cubicalChainModuleSupportedIn
      ((TopPair.sub_d_mem_range_ofSubset_map_f_iff _ v).1 hv)

end TauCeti
