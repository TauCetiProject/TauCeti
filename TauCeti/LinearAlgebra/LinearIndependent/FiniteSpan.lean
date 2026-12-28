/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import TauCeti.Algebra.Module.Torsion.Basic
import TauCeti.Data.Fin.LastNeZero

/-!
# Linear dependence of infinite families

Over an integral domain `R`, an infinite family of vectors each of which has a nonzero multiple
in the span of one finite set `s` is linearly dependent: a single nonzero scalar `r` carries
`s.card + 1` of the vectors into that span, and multiplying by `r` keeps them independent if
they were, which the rank bound for the span of `s` forbids. This is the linear algebra behind
finite-rank characterizations of power series, such as D-finite and Mahler series, whose
derivatives or iterated expansions span a finite-dimensional space over the rational functions.

The definitions of D-finite and Mahler series ask instead for a single relation
`∑ i ≤ n, pᵢ • vᵢ = 0` with nonzero last coefficient `pₙ`. A sequence `v` satisfies such a relation
exactly when it is linearly dependent, since a nontrivial relation can be truncated after its last
nonzero coefficient.

## Main results

* `TauCeti.exists_sum_smul_eq_zero_of_smul_mem_span`: a common nonzero multiplier for the first
  `s.card + 1` terms gives a relation of order at most `s.card` when the multiples lie in the
  span of `s`.
* `TauCeti.not_linearIndependent_iff_exists_last_ne_zero`: a sequence is linearly dependent iff it
  satisfies a relation with nonzero last coefficient.
* `TauCeti.exists_sum_smul_eq_zero_and_linearIndependent`: a dependent sequence satisfies a relation
  with nonzero last coefficient whose other members are linearly independent.
* `TauCeti.not_linearIndependent_of_forall_exists_smul_mem_span`: an infinite family whose members
  have nonzero multiples in the span of a finite set is not linearly independent.
-/

public section

namespace TauCeti

/-- Over an integral domain, an infinite family each of whose members has a nonzero multiple in
the span of one finite set is linearly dependent. -/
theorem not_linearIndependent_of_forall_exists_smul_mem_span {ι R M : Type*} [Infinite ι]
    [CommRing R] [IsDomain R] [AddCommGroup M] [Module R M] (s : Finset M) {v : ι → M}
    (h : ∀ i, ∃ r : R, r ≠ 0 ∧ r • v i ∈ Submodule.span R (s : Set M)) :
    ¬LinearIndependent R v := by
  classical
  intro hli
  let e : Fin (s.card + 1) ↪ ι := Fin.valEmbedding.trans (Infinite.natEmbedding ι)
  obtain ⟨r, hr0, hr⟩ := Submodule.exists_smul_mem_of_forall_exists_smul_mem _
    (Finset.univ.map e) fun i _ ↦ h i
  -- The `s.card + 1` vectors `r • v (e j)` are independent and lie in the span of `s`.
  have hli' : LinearIndependent R fun j ↦ r • v (e j) :=
    (hli.comp _ e.injective).smul_of_isRightRegular
      (w := fun _ ↦ r) fun _ ↦ (isRegular_iff_ne_zero.mpr hr0).right
  have := linearIndependent_le_span' _ hli' (s : Set M) (by
    rintro _ ⟨j, rfl⟩
    exact hr _ (Finset.mem_map_of_mem e (Finset.mem_univ j)))
  -- This reads `s.card + 1 ≤ s.card`.
  simp at this

/-- A sequence is linearly dependent exactly when it satisfies a relation `∑ i ≤ n, pᵢ • vᵢ = 0`
with nonzero last coefficient `pₙ`. -/
theorem not_linearIndependent_iff_exists_last_ne_zero {R M : Type*} [Ring R] [AddCommGroup M]
    [Module R M] {v : ℕ → M} :
    ¬LinearIndependent R v ↔
      ∃ (n : ℕ) (p : Fin (n + 1) → R), p (Fin.last n) ≠ 0 ∧ ∑ i, p i • v i = 0 := by
  classical
  constructor
  · intro hli
    obtain ⟨s, g, hg, i, his, hi⟩ := not_linearIndependent_iff.mp hli
    obtain ⟨N, hN⟩ : ∃ N, ∀ j ∈ s, j < N + 1 :=
      ⟨s.sup id, fun j hj ↦ Nat.lt_succ_of_le (Finset.le_sup (f := id) hj)⟩
    refine exists_last_ne_zero_of_ne_zero (P := fun N (c : Fin (N + 1) → R) ↦ ∑ i, c i • v i = 0)
      (fun _ _ hlast h ↦ by simpa [Fin.sum_univ_castSucc, hlast] using h)
      (N := N) (c := fun j ↦ if (j : ℕ) ∈ s then g j else 0) (fun h0 ↦ hi ?_) ?_
    · simpa [his] using congrFun h0 ⟨i, hN i his⟩
    · rw [← hg, Fin.sum_univ_eq_sum_range (fun j ↦ (if j ∈ s then g j else 0) • v j),
        ← Finset.sum_subset (fun j hj ↦ Finset.mem_range.mpr (hN j hj))]
      · exact Finset.sum_congr rfl fun j hj ↦ by simp [hj]
      · intro j _ hj
        simp [hj]
  · rintro ⟨n, p, hp, h⟩ hli
    exact hp (Fintype.linearIndependent_iff.mp (hli.comp _ Fin.val_injective) p h (Fin.last n))

/-- A linearly dependent sequence satisfies a relation `∑ i ≤ n, pᵢ • vᵢ = 0` with nonzero last
coefficient `pₙ`, in which the vectors before the last are linearly independent. -/
theorem exists_sum_smul_eq_zero_and_linearIndependent {R M : Type*} [Ring R] [AddCommGroup M]
    [Module R M] {v : ℕ → M} (hv : ¬LinearIndependent R v) :
    ∃ (n : ℕ) (p : Fin (n + 1) → R), p (Fin.last n) ≠ 0 ∧ ∑ i, p i • v i = 0 ∧
      LinearIndependent R fun i : Fin n ↦ v i := by
  classical
  -- Take the shortest relation: a relation among the vectors before the last would be shorter.
  have hex := not_linearIndependent_iff_exists_last_ne_zero.1 hv
  obtain ⟨p, hp, hsum⟩ := Nat.find_spec hex
  refine ⟨Nat.find hex, p, hp, hsum, ?_⟩
  have hmin (m : ℕ) (hm : m < Nat.find hex) := Nat.find_min hex hm
  generalize Nat.find hex = n at hmin
  obtain _ | n := n
  · exact linearIndependent_empty_type
  · by_contra hli
    obtain ⟨g, hg, i, hi⟩ := Fintype.not_linearIndependent_iff.1 hli
    obtain ⟨m, q, hq, hm, hqsum⟩ := exists_last_ne_zero_of_ne_zero
      (P := fun N (c : Fin (N + 1) → R) ↦ N ≤ n ∧ ∑ i, c i • v i = 0)
      (fun N c hlast ⟨_, h⟩ ↦ ⟨by omega, by simpa [Fin.sum_univ_castSucc, hlast] using h⟩)
      (fun h0 ↦ hi (congrFun h0 i)) ⟨le_rfl, hg⟩
    exact hmin m (by omega) ⟨q, hq, hqsum⟩

/-- Over an integral domain, if a nonzero scalar carries the first `#s + 1` vectors of a sequence
into the span of a finite set `s`, then the sequence satisfies a relation
`∑ i ≤ n, pᵢ • vᵢ = 0` with `n ≤ #s` and nonzero last coefficient. -/
theorem exists_sum_smul_eq_zero_of_smul_mem_span {R M : Type*} [CommRing R] [IsDomain R]
    [AddCommGroup M] [Module R M] (s : Finset M) {v : ℕ → M} {c : R} (hc : c ≠ 0)
    (h : ∀ i ≤ s.card, c • v i ∈ Submodule.span R (s : Set M)) :
    ∃ n ≤ s.card, ∃ p : Fin (n + 1) → R, p (Fin.last n) ≠ 0 ∧ ∑ i, p i • v i = 0 := by
  classical
  -- The `#s + 1` vectors `c • vᵢ` in the span of `s` are linearly dependent.
  have hdep : ¬LinearIndependent R fun i : Fin (s.card + 1) ↦ c • v i := fun hli ↦ by
    have := linearIndependent_le_span' _ hli (s : Set M) (by
      rintro _ ⟨i, rfl⟩
      exact h i (Nat.lt_succ_iff.1 i.isLt))
    simp at this
  obtain ⟨g, hg, i, hi⟩ := Fintype.not_linearIndependent_iff.1 hdep
  have hne : (fun i ↦ g i * c) ≠ 0 := fun h0 ↦ hi (by simpa [hc] using congrFun h0 i)
  have hrel : ∑ i : Fin (s.card + 1), (g i * c) • v i = 0 := by simpa [mul_smul] using hg
  obtain ⟨n, p, hp, hn, hsum⟩ := exists_last_ne_zero_of_ne_zero
    (P := fun N (q : Fin (N + 1) → R) ↦ N ≤ s.card ∧ ∑ i, q i • v i = 0)
    (fun N q hlast ⟨_hN, hq⟩ ↦ ⟨by omega, by simpa [Fin.sum_univ_castSucc, hlast] using hq⟩)
    hne ⟨le_rfl, hrel⟩
  exact ⟨n, hn, p, hp, hsum⟩

end TauCeti
