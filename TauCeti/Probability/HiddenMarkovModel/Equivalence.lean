/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.HiddenMarkovModel.WordProb
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Equivalence of hidden Markov models is decided by short words

Two hidden Markov models `M : HMM S Y` and `M' : HMM S' Y` on finite state spaces with `r` and
`r'` states have the same law of observations, that is, the same likelihood at every horizon
along every observation sequence, as soon as their likelihoods agree at all horizons up to
`r + r' - 2` (`likelihood_eq_of_forall_le`). In terms of word probabilities: they have the same
word probabilities as soon as these agree on the words of length at most `r + r' - 1`
(`wordProb_eq_of_forall_length_le`).

The proof is linear algebra on the pairs `Γ u` of real prefix densities of a word `u` under the two
models, in `(S → ℝ) × (S' → ℝ)`. Appending a letter acts on these pairs by a linear map, and the
linear form `φ (g, g') = ∑ g - ∑ g'` sends `Γ u` to the difference of the word probabilities of
`u`. The spans `U k` of the `Γ u` with `u.length ≤ k` increase with `k`; once two consecutive spans
agree, all later spans agree. Under the hypothesis the spans up to `U (r + r' - 1)` lie in the
kernel of `φ`, of dimension `r + r' - 1`, while `U 0` is a line, so two consecutive spans among
them agree, and all `Γ u` lie in the kernel.

## Main statements

* `TauCeti.HMM.wordProb_eq_of_forall_length_le`: two models on `r` and `r'` states with the same
  word probabilities on the words of length at most `r + r' - 1` have the same word
  probabilities.
* `TauCeti.HMM.likelihood_eq_of_forall_le`: two models on `r` and `r'` states whose likelihoods
  agree at all horizons up to `r + r' - 2` agree at all horizons.

## References

* A. Paz, *Introduction to probabilistic automata*, Academic Press, 1971, Chapter 1.
* E. S. Allman, C. Matias and J. A. Rhodes, *Identifiability of parameters in latent structure
  models with many observed variables*, Ann. Statist. **37** (2009), Section 6.1.
* U. Faigle and A. Schönhuth, *Efficient tests for equivalence of hidden Markov processes and
  quantum random walks*, IEEE Trans. Inform. Theory **57** (2011), Section 2.
* M. Zubia and N. Jansen, *On the computational complexity of hidden Markov model
  identification*, arXiv:2610.09104 (2026), Section 4.
-/

public section

noncomputable section

open Module
open scoped ENNReal NNReal Matrix

namespace TauCeti

namespace HMM

variable {S S' Y : Type*} [MeasurableSpace Y]

/-! ### Real prefix vectors -/

section PrefixVec

variable [Fintype S] (M : HMM S Y)

/-- The real prefix density of the word `u`. -/
private def prefixVec (u : List Y) : S → ℝ :=
  fun s ↦ (M.prefixDensity u s).toReal

/-- The real matrix of the letter `a`: `(s, s') ↦ dens s a * trans s s'`. -/
private def letterMatrix (a : Y) : Matrix S S ℝ :=
  Matrix.of fun s s' ↦ (M.dens s a : ℝ) * (M.trans s s').toReal

/-- Appending a letter multiplies the real prefix vector by the matrix of the letter. -/
private theorem prefixVec_concat (u : List Y) (a : Y) :
    M.prefixVec (u ++ [a]) = M.prefixVec u ᵥ* M.letterMatrix a := by
  ext s'
  simp only [prefixVec, prefixDensity_concat, tsum_fintype, Matrix.vecMul, dotProduct,
    letterMatrix, Matrix.of_apply]
  rw [ENNReal.toReal_sum fun s _ ↦ ENNReal.mul_ne_top
    (ENNReal.mul_ne_top (M.prefixDensity_ne_top u s) ENNReal.coe_ne_top) (PMF.apply_ne_top _ _)]
  simp [mul_assoc]

/-- The total mass of the real prefix vector of a word is the probability of the word. -/
private theorem sum_prefixVec (u : List Y) : ∑ s, M.prefixVec u s = (M.wordProb u).toReal := by
  simp only [prefixVec]
  rw [wordProb_eq_tsum_prefixDensity, tsum_fintype,
    ENNReal.toReal_sum fun s _ ↦ M.prefixDensity_ne_top u s]

end PrefixVec

/-! ### Equivalence from short words -/

variable [Fintype S] [Fintype S'] (M : HMM S Y) (M' : HMM S' Y)

/-- The pair of real prefix vectors of a word under the two models. -/
private def prefixPair (u : List Y) : (S → ℝ) × (S' → ℝ) :=
  (M.prefixVec u, M'.prefixVec u)

/-- The linear map by which a letter acts on pairs of prefix vectors. -/
private def letterMap (a : Y) : ((S → ℝ) × (S' → ℝ)) →ₗ[ℝ] (S → ℝ) × (S' → ℝ) :=
  (M.letterMatrix a).vecMulLinear.prodMap (M'.letterMatrix a).vecMulLinear

/-- The letter `a` maps the pair of prefix vectors of `u` to that of `u ++ [a]`. -/
private theorem letterMap_prefixPair (u : List Y) (a : Y) :
    letterMap M M' a (prefixPair M M' u) = prefixPair M M' (u ++ [a]) := by
  simp [letterMap, prefixPair, prefixVec_concat]

/-- The difference of the total masses of the two components. -/
private def massDiff : ((S → ℝ) × (S' → ℝ)) →ₗ[ℝ] ℝ where
  toFun g := ∑ s, g.1 s - ∑ s', g.2 s'
  map_add' g h := by simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply,
    Finset.sum_add_distrib]; ring
  map_smul' c g := by simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
    ← Finset.mul_sum, RingHom.id_apply]; ring

/-- `massDiff` sends the pair of prefix vectors of a word to the difference of its two word
probabilities. -/
private theorem massDiff_prefixPair (u : List Y) :
    massDiff (prefixPair M M' u) = (M.wordProb u).toReal - (M'.wordProb u).toReal := by
  simp [massDiff, prefixPair, sum_prefixVec]

/-- The span of the pairs of prefix vectors of the words of length at most `k`. -/
private def prefixSpan (k : ℕ) : Submodule ℝ ((S → ℝ) × (S' → ℝ)) :=
  Submodule.span ℝ (prefixPair M M' '' {u | u.length ≤ k})

omit [Fintype S] [Fintype S'] in
/-- The pair of prefix vectors of a word of length at most `k` lies in `U k`. -/
private theorem prefixPair_mem_prefixSpan {k : ℕ} {u : List Y} (hu : u.length ≤ k) :
    prefixPair M M' u ∈ prefixSpan M M' k :=
  Submodule.subset_span ⟨u, hu, rfl⟩

omit [Fintype S] [Fintype S'] in
/-- `U k` lies in a subspace exactly when the pairs of prefix vectors of the words of length at
most `k` do. -/
private theorem prefixSpan_le_iff {k : ℕ} {p : Submodule ℝ ((S → ℝ) × (S' → ℝ))} :
    prefixSpan M M' k ≤ p ↔ ∀ u : List Y, u.length ≤ k → prefixPair M M' u ∈ p := by
  simp [prefixSpan, Submodule.span_le, Set.subset_def]

omit [Fintype S] [Fintype S'] in
/-- The spans `U k` increase with `k`. -/
private theorem prefixSpan_mono : Monotone (prefixSpan M M') := fun _ _ hkl ↦
  (prefixSpan_le_iff M M').2 fun _ hu ↦ prefixPair_mem_prefixSpan M M' (hu.trans hkl)

/-- A letter maps the span of the words of length at most `k` into that of the words of length
at most `k + 1`. -/
private theorem map_letterMap_prefixSpan_le (a : Y) (k : ℕ) :
    (prefixSpan M M' k).map (letterMap M M' a) ≤ prefixSpan M M' (k + 1) := by
  rw [prefixSpan, Submodule.map_span, Submodule.span_le]
  rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
  rw [letterMap_prefixPair]
  exact prefixPair_mem_prefixSpan M M' (by simpa using hu)

omit [Fintype S] [Fintype S'] in
/-- Once two consecutive spans agree, the next one agrees with them. -/
private theorem prefixSpan_succ_succ_le [Finite S] [Finite S'] (k : ℕ)
    (h : prefixSpan M M' (k + 1) ≤ prefixSpan M M' k) :
    prefixSpan M M' (k + 2) ≤ prefixSpan M M' (k + 1) := by
  have := Fintype.ofFinite S
  have := Fintype.ofFinite S'
  refine (prefixSpan_le_iff M M').2 fun u hu ↦ ?_
  induction u using List.reverseRecOn with
  | nil => exact prefixPair_mem_prefixSpan M M' (by simp)
  | append_singleton u a _ =>
    rw [← letterMap_prefixPair]
    exact map_letterMap_prefixSpan_le M M' a k
      ⟨_, h (prefixPair_mem_prefixSpan M M' (by simpa using hu)), rfl⟩

omit [Fintype S] [Fintype S'] in
/-- Once two consecutive spans agree, all later spans are contained in them. -/
private theorem prefixSpan_le_of_succ_le [Finite S] [Finite S'] {k : ℕ}
    (h : prefixSpan M M' (k + 1) ≤ prefixSpan M M' k) (j : ℕ) :
    prefixSpan M M' j ≤ prefixSpan M M' k := by
  have hstep : ∀ i, prefixSpan M M' (k + i + 1) ≤ prefixSpan M M' (k + i) := by
    intro i
    induction i with
    | zero => simpa using h
    | succ i ih => exact prefixSpan_succ_succ_le M M' (k + i) ih
  have hle : ∀ i, prefixSpan M M' (k + i) ≤ prefixSpan M M' k := by
    intro i
    induction i with
    | zero => simp
    | succ i ih => exact (hstep i).trans ih
  rcases le_total j k with hjk | hkj
  · exact prefixSpan_mono M M' hjk
  · simpa [Nat.add_sub_cancel' hkj] using hle (j - k)

omit [Fintype S] [Fintype S'] in
/-- The span `U 0` is a line: it contains the pair of initial laws, which is not `0`. -/
private theorem one_le_finrank_prefixSpan_zero [Finite S] [Finite S'] :
    1 ≤ finrank ℝ (prefixSpan M M' 0) := by
  obtain ⟨s, hs⟩ := M.init.support_nonempty
  refine Submodule.one_le_finrank_iff.2 fun h0 ↦ ?_
  have hmem := prefixPair_mem_prefixSpan M M' (k := 0) (u := []) le_rfl
  rw [h0, Submodule.mem_bot] at hmem
  have := congr_fun (congr_arg Prod.fst hmem) s
  simp only [prefixPair, prefixVec, prefixDensity_nil, Prod.fst_zero, Pi.zero_apply,
    ENNReal.toReal_eq_zero_iff] at this
  exact this.elim ((M.init.mem_support_iff s).1 hs) (M.init.apply_ne_top s)

/-- On a nonempty first state space, the kernel of `massDiff` is a proper subspace, of dimension
at most `r + r' - 1`. -/
private theorem finrank_ker_massDiff_le [Nonempty S] :
    finrank ℝ (LinearMap.ker (massDiff (S := S) (S' := S'))) ≤
      Fintype.card S + Fintype.card S' - 1 := by
  classical
  have hne : LinearMap.ker (massDiff (S := S) (S' := S')) ≠ ⊤ := by
    intro htop
    obtain ⟨s⟩ := ‹Nonempty S›
    have h1 := LinearMap.congr_fun (LinearMap.ker_eq_top.1 htop) (Pi.single s 1, 0)
    simp [massDiff] at h1
  have := Submodule.finrank_lt hne
  simp only [Module.finrank_prod, Module.finrank_fintype_fun_eq_card] at this
  omega

omit [Fintype S] [Fintype S'] in
/-- If `U N` lies in a subspace of dimension at most `N`, two consecutive spans among
`U 0, …, U N` agree, since `U 0` is a line. -/
private theorem exists_prefixSpan_succ_le [Finite S] [Finite S'] {N : ℕ}
    {p : Submodule ℝ ((S → ℝ) × (S' → ℝ))} (hN : prefixSpan M M' N ≤ p) (hp : finrank ℝ p ≤ N) :
    ∃ k, prefixSpan M M' (k + 1) ≤ prefixSpan M M' k ∧ k + 1 ≤ N := by
  have := Fintype.ofFinite S
  have := Fintype.ofFinite S'
  by_contra! hstrict
  -- Otherwise the dimension of `U k` grows at each step, so it is at least `k + 1`.
  have hgrow : ∀ k ≤ N, k + 1 ≤ finrank ℝ (prefixSpan M M' k) := by
    intro k hk
    induction k with
    | zero => simpa using one_le_finrank_prefixSpan_zero M M'
    | succ k ih =>
      have hlt : prefixSpan M M' k < prefixSpan M M' (k + 1) :=
        (prefixSpan_mono M M' k.le_succ).lt_of_not_ge fun hle ↦ by
          have := hstrict k hle
          omega
      have := Submodule.finrank_lt_finrank_of_lt hlt
      have := ih (by omega)
      omega
  have := (Submodule.finrank_mono hN).trans hp
  have := hgrow N le_rfl
  omega

/-- **Equivalence is decided by short words.** Two hidden Markov models on finite state spaces
with `r` and `r'` states whose word probabilities agree on the words of length at most
`r + r' - 1` have the same word probabilities. -/
theorem wordProb_eq_of_forall_length_le
    (h : ∀ u : List Y, u.length ≤ Fintype.card S + Fintype.card S' - 1 →
      M.wordProb u = M'.wordProb u)
    (u : List Y) : M.wordProb u = M'.wordProb u := by
  have : Nonempty S := M.init.support_nonempty.to_subtype.map Subtype.val
  -- The spans `U k` with `k ≤ r + r' - 1` lie in the kernel of `massDiff`.
  have hker : prefixSpan M M' (Fintype.card S + Fintype.card S' - 1) ≤ LinearMap.ker massDiff :=
    (prefixSpan_le_iff M M').2 fun v hv ↦ by simp [massDiff_prefixPair, h v hv]
  -- Two consecutive spans agree, so every `U j` lies in that kernel.
  obtain ⟨k, hk, hkN⟩ := exists_prefixSpan_succ_le M M' hker (finrank_ker_massDiff_le (S' := S'))
  have hu := prefixSpan_le_of_succ_le M M' hk u.length (prefixPair_mem_prefixSpan M M' le_rfl)
  have := hker (prefixSpan_mono M M' (by omega) hu)
  rw [LinearMap.mem_ker, massDiff_prefixPair, sub_eq_zero] at this
  exact (ENNReal.toReal_eq_toReal_iff' (M.wordProb_ne_top u) (M'.wordProb_ne_top u)).1 this

/-- **Equivalence is decided by short horizons.** Two hidden Markov models on finite state spaces
with `r` and `r'` states whose likelihoods agree along every observation sequence at all horizons
up to `r + r' - 2` agree along every observation sequence at all horizons. -/
theorem likelihood_eq_of_forall_le
    (h : ∀ n ≤ Fintype.card S + Fintype.card S' - 2, ∀ y, M.likelihood y n = M'.likelihood y n)
    (n : ℕ) (y : ℕ → Y) : M.likelihood y n = M'.likelihood y n := by
  rw [← wordProb_ofFn, ← wordProb_ofFn]
  refine wordProb_eq_of_forall_length_le M M' (fun u hu ↦ ?_) _
  cases u with
  | nil => simp
  | cons a w =>
    rw [wordProb_cons, wordProb_cons]
    exact h _ (by simp at hu; omega) _

end HMM

end TauCeti
