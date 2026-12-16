/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.TreeWalk.Pairing
public import TauCeti.Probability.FreeProbability.Semicircular.System
public import TauCeti.Probability.RandomMatrix.MomentBounds
import TauCeti.Data.Nat.Factorial.Asymptotics

/-!
# Asymptotic freeness of independent Wigner matrices in expectation

Let `Hₙ⁽ᵃ⁾ = wignerMatrix (ξ a) (η a) n`, for `a : κ`, be Wigner matrices whose corner entries are
jointly independent across all indices `a`, with centred upper entries of second absolute moment
`s a` and uniformly bounded absolute moments. For every word `c : Fin k → κ`, the expected
normalized trace of the product `Hₙ⁽ᶜ⁰⁾ ⋯ Hₙ⁽ᶜ⁽ᵏ⁻¹⁾⁾` converges to

`∑_{P ∈ NC₂(k)} ∏_{(x, y) ∈ P} diagonal s (c x) (c y)`,

the number of noncrossing pairings of the `k` factors that pair only equal indices, each weighted
by the variances. By the free Wick formula these are the joint moments of a free family of
semicircular elements of variances `s a`, so the family `(Hₙ⁽ᵃ⁾)ₐ` is asymptotically free in
expectation (Anderson–Guionnet–Zeitouni, Theorem 5.4.2, in expectation and without the
deterministic matrices).

The proof is the moment method of the single-matrix case. The expected trace expands into closed
walks reading each pair of a matrix index and an unordered edge at least twice
(`TauCeti.integral_trace_list_ofFn_wignerMatrix_eq_sum`). Words visiting few vertices are
negligible by Hölder's inequality. A leading word of length `2 * m`, visiting `m + 1` vertices,
traverses a tree; its steps are paired by their edges into a noncrossing pairing, and its expected
entry product factors over the pairs, a pair contributing `n⁻¹ s a` when both of its steps read
the matrix of index `a` and `0` otherwise. Each noncrossing pairing arises from
`n.descFactorial (m + 1)` leading words
(`TauCeti.TreeWalk.sum_leading_cyclic_word_eq_descFactorial_smul_sum`).

## Main results

* `TauCeti.integral_wignerMatrix_apply_mul_wignerMatrix_apply`: the covariance of two entries
  read in opposite directions at one off-diagonal position.
* `TauCeti.integral_prod_wignerMatrix_family_apply_of_leading`: the expected entry product of a
  leading word, as a product over its step pairing.
* `TauCeti.norm_inv_mul_integral_trace_list_ofFn_wignerMatrix_sub_le` and
  `TauCeti.norm_inv_mul_integral_trace_list_ofFn_wignerMatrix_le_of_odd`: the quantitative
  `O(n⁻¹)` bound for words of even length and `O(n^(-1/2))` bound for words of odd length.
* `TauCeti.tendsto_inv_mul_integral_trace_list_ofFn_wignerMatrix`: the limit of the expected
  normalized traces of words.
* `TauCeti.tendsto_inv_mul_integral_trace_list_ofFn_wignerMatrix_of_isSemicircularSystem`: the
  limit is the corresponding moment of any semicircular system with covariance `diagonal s`.

## References

* G. W. Anderson, A. Guionnet, O. Zeitouni, *An Introduction to Random Matrices*, Cambridge
  University Press (2010), §2.1.3 and Theorem 5.4.2.
-/

public section

open MeasureTheory ProbabilityTheory Matrix Finset Filter
open scoped Topology

namespace TauCeti

variable {Ω κ : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {ξ : κ → StrictUpper → Ω → ℂ} {η : κ → ℕ → Ω → ℝ}

/-- **Covariance of entries of a family.** Let the corner entries of size `n` of a family of
Wigner arrays be jointly independent, with centred strictly upper coordinates of second absolute
moments `s a`. Reading the off-diagonal position `s(i, j)` in the two opposite directions, in the
matrices of indices `a` and `b`, gives an expected product `n⁻¹ s a` when `a = b` and `0`
otherwise. -/
theorem integral_wignerMatrix_apply_mul_wignerMatrix_apply [DecidableEq κ] {n : ℕ} {s : κ → ℝ}
    (hξm : ∀ a, ∀ ij : StrictUpper, ij.val.2 < n → AEMeasurable (ξ a ij) P)
    (hηm : ∀ a, ∀ i < n, AEMeasurable (η a i) P)
    (hindep : iIndepFun
      (fun r : κ × ({ij : StrictUpper // ij.val.2 < n} ⊕ {i : ℕ // i < n}) ↦
        Sum.elim (fun ij ↦ ξ r.1 ij.val) (fun i ω ↦ (η r.1 i.val ω : ℂ)) r.2) P)
    (hξ : ∀ a, ∀ ij : StrictUpper, ij.val.2 < n → ∫ ω, ξ a ij ω ∂P = 0)
    (hξsq : ∀ a, ∀ ij : StrictUpper, ij.val.2 < n → ∫ ω, ‖ξ a ij ω‖ ^ 2 ∂P = s a)
    (a b : κ) {i j : Fin n} (hij : i ≠ j) :
    ∫ ω, wignerMatrix (ξ a) (η a) n ω i j * wignerMatrix (ξ b) (η b) n ω j i ∂P =
      if a = b then (n : ℂ)⁻¹ * s a else 0 := by
  split_ifs with hab
  · subst hab
    have hsq (ω : Ω) : wignerMatrix (ξ a) (η a) n ω i j * wignerMatrix (ξ a) (η a) n ω j i =
        ((‖wignerMatrix (ξ a) (η a) n ω i j‖ ^ 2 : ℝ) : ℂ) := by
      rw [← (wignerMatrix_isHermitian (ξ a) (η a) ω n).apply j i, Complex.ofReal_pow]
      exact Complex.mul_conj' _
    rw [integral_congr_ae (.of_forall hsq), integral_complex_ofReal,
      integral_norm_wignerMatrix_apply_sq_of_ne (hξsq a) hij]
    push_cast
    rfl
  · have h := integral_prod_wignerMatrix_family_apply_eq_zero_of_ne hξm hηm hindep hξ ![a, b]
      ![i, j] ![j, i] (t := 0) hij fun t ht _ ↦ by
        fin_cases t
        · rfl
        · exact absurd ht.symm (by simpa using hab)
    simpa [Fin.prod_univ_two] using h

/-- **Leading words of a family.** Let the corner entries of size `n` of a family of Wigner arrays
be jointly independent, with centred strictly upper coordinates of second absolute moments `s a`.
Let `w` be a leading cyclic word of length `2 * m`, with no singleton unordered edge and `m + 1`
vertices, and let `P` be the noncrossing pairing of its steps by their edges. Then the expected
product of the entries read along `w`, the step `t` reading the matrix of index `c t`, is the
product over the pairs `(x, y)` of `P` of `n⁻¹ s (c x)` when `c x = c y` and `0` otherwise. The
diagonal entries need not be centred, because leading words have no loops. -/
theorem integral_prod_wignerMatrix_family_apply_of_leading [DecidableEq κ] {m n : ℕ}
    {s : κ → ℝ}
    (hξm : ∀ a, ∀ ij : StrictUpper, ij.val.2 < n → AEMeasurable (ξ a ij) P)
    (hηm : ∀ a, ∀ i < n, AEMeasurable (η a i) P)
    (hindep : iIndepFun
      (fun r : κ × ({ij : StrictUpper // ij.val.2 < n} ⊕ {i : ℕ // i < n}) ↦
        Sum.elim (fun ij ↦ ξ r.1 ij.val) (fun i ω ↦ (η r.1 i.val ω : ℂ)) r.2) P)
    (hξ : ∀ a, ∀ ij : StrictUpper, ij.val.2 < n → ∫ ω, ξ a ij ω ∂P = 0)
    (hξsq : ∀ a, ∀ ij : StrictUpper, ij.val.2 < n → ∫ ω, ‖ξ a ij ω‖ ^ 2 ∂P = s a)
    (c : Fin (2 * m) → κ) (w : Fin (2 * m) → Fin n)
    (h : ∀ t, ∃ r ≠ t, s(w r, w (finRotate (2 * m) r)) = s(w t, w (finRotate (2 * m) t)))
    (hv : #(univ.image w) = m + 1)
    (Q : {Q : NoncrossingPartition (univ : Finset (Fin (2 * m))) // Q.val.IsPairing})
    (hQ : ∀ x y, y ∈ Q.val.val.part x ↔
      s(w y, w (finRotate (2 * m) y)) = s(w x, w (finRotate (2 * m) x))) :
    ∫ ω, ∏ t, wignerMatrix (ξ (c t)) (η (c t)) n ω (w t) (w (finRotate (2 * m) t)) ∂P =
      ∏ p ∈ Q.val.val.orderedPairs,
        ((n : ℂ)⁻¹ * diagonal (fun a ↦ (s a : ℂ)) (c p.1) (c p.2)) := by
  classical
  rw [integral_prod_wignerMatrix_family_apply_eq_prod_parts hξm hηm hindep c w
      (fun t ↦ w (finRotate (2 * m) t)) Q.val.val fun x y _ hxy ↦ (hQ x y).2 hxy.symm,
    ← Q.property.prod_orderedPairs]
  refine prod_congr rfl fun p hp ↦ ?_
  have hlt := Finpartition.lt_of_mem_orderedPairs hp
  -- The two steps of a pair traverse the same edge in opposite directions.
  have hmem : p.2 ∈ Q.val.val.part p.1 := by
    rw [Q.val.val.part_eq_of_mem (Finpartition.pair_mem_parts_of_mem_orderedPairs hp)
      (mem_insert_self _ _)]
    exact mem_insert_of_mem (mem_singleton_self _)
  obtain ⟨h₁, h₂⟩ := TreeWalk.eq_and_eq_of_no_singleton_edge_of_card_image_eq_of_ne_of_sym2_eq h
    hv hlt.ne' ((hQ p.1 p.2).1 hmem)
  have hne := (ne_and_card_edge_fiber_eq_two_of_no_singleton_nonloop_edge_of_card_image_eq w
    (fun t _ ↦ h t) hv).1 p.1
  simp only [prod_pair hlt.ne, h₁, h₂]
  rw [integral_wignerMatrix_apply_mul_wignerMatrix_apply hξm hηm hindep hξ hξsq _ _ hne,
    diagonal_apply]
  split_ifs <;> simp

/-- **Sum over the leading words of a family.** Under the hypotheses of
`TauCeti.integral_prod_wignerMatrix_family_apply_of_leading`, for `m ≠ 0` the expected entry
products summed over the leading cyclic words of length `2 * m` give
`n.descFactorial (m + 1) n⁻ᵐ ∑_{P ∈ NC₂(2m)} ∏_{(x, y) ∈ P} diagonal s (c x) (c y)`. -/
theorem sum_integral_prod_wignerMatrix_family_leading [DecidableEq κ] {m n : ℕ} [NeZero m]
    {s : κ → ℝ}
    (hξm : ∀ a, ∀ ij : StrictUpper, ij.val.2 < n → AEMeasurable (ξ a ij) P)
    (hηm : ∀ a, ∀ i < n, AEMeasurable (η a i) P)
    (hindep : iIndepFun
      (fun r : κ × ({ij : StrictUpper // ij.val.2 < n} ⊕ {i : ℕ // i < n}) ↦
        Sum.elim (fun ij ↦ ξ r.1 ij.val) (fun i ω ↦ (η r.1 i.val ω : ℂ)) r.2) P)
    (hξ : ∀ a, ∀ ij : StrictUpper, ij.val.2 < n → ∫ ω, ξ a ij ω ∂P = 0)
    (hξsq : ∀ a, ∀ ij : StrictUpper, ij.val.2 < n → ∫ ω, ‖ξ a ij ω‖ ^ 2 ∂P = s a)
    (c : Fin (2 * m) → κ) :
    ∑ w : Fin (2 * m) → Fin n with
        (∀ t, ∃ r ≠ t, s(w r, w (finRotate (2 * m) r)) = s(w t, w (finRotate (2 * m) t))) ∧
          #(univ.image w) = m + 1,
        ∫ ω, ∏ t, wignerMatrix (ξ (c t)) (η (c t)) n ω (w t) (w (finRotate (2 * m) t)) ∂P =
      (n.descFactorial (m + 1) : ℂ) * (n : ℂ)⁻¹ ^ m *
        ∑ Q : {Q : NoncrossingPartition (univ : Finset (Fin (2 * m))) // Q.val.IsPairing},
          ∏ p ∈ Q.val.val.orderedPairs, diagonal (fun a ↦ (s a : ℂ)) (c p.1) (c p.2) := by
  classical
  have key := TreeWalk.sum_leading_cyclic_word_eq_descFactorial_smul_sum
      (fun w ↦ ∫ ω, ∏ t, wignerMatrix (ξ (c t)) (η (c t)) n ω (w t) (w (finRotate (2 * m) t)) ∂P)
      (fun Q ↦ ∏ p ∈ Q.val.val.orderedPairs,
        ((n : ℂ)⁻¹ * diagonal (fun a ↦ (s a : ℂ)) (c p.1) (c p.2)))
      fun w h hv Q hQ ↦ integral_prod_wignerMatrix_family_apply_of_leading hξm hηm hindep hξ
        hξsq c w h hv Q hQ
  rw [key, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
  congr 1
  rw [mul_sum]
  refine sum_congr rfl fun Q _ ↦ ?_
  have hcard : #Q.val.val.orderedPairs = m := by
    have h := Q.property.card_eq_two_mul
    rw [card_univ, Fintype.card_fin] at h
    rw [Q.property.card_orderedPairs]
    omega
  rw [prod_mul_distrib, prod_const, hcard]

/-- A word of length `2 * m` in which every nonloop step shares its matrix index and its unordered
edge with another step visits at most `m + 1` vertices, and when it visits `m + 1` vertices every
step shares its unordered edge with another step. -/
private theorem card_image_le_and_leading_of_no_singleton_nonloop_edge {m n : ℕ}
    {c : Fin (2 * m) → κ} {w : Fin (2 * m) → Fin n}
    (hw : ∀ t, w t ≠ w (finRotate (2 * m) t) →
      ∃ r ≠ t, c r = c t ∧ s(w r, w (finRotate (2 * m) r)) = s(w t, w (finRotate (2 * m) t))) :
    #(univ.image w) ≤ m + 1 ∧ (#(univ.image w) = m + 1 →
      ∀ t, ∃ r ≠ t, s(w r, w (finRotate (2 * m) r)) = s(w t, w (finRotate (2 * m) t))) := by
  have hnl : ∀ t, w t ≠ w (finRotate (2 * m) t) →
      ∃ r ≠ t, s(w r, w (finRotate (2 * m) r)) = s(w t, w (finRotate (2 * m) t)) :=
    fun t ht ↦ (hw t ht).imp fun _ ⟨hr, _, he⟩ ↦ ⟨hr, he⟩
  have hle := card_image_le_div_two_add_one_of_no_singleton_nonloop_edge w hnl
  exact ⟨by omega, fun hv ↦
    (ne_and_no_singleton_edge_of_no_singleton_nonloop_edge_of_card_image_eq w hnl hv).2⟩

/-- **Even words of a family, up to the leading words.** Let the corner entries of size `n` of a
family of Wigner arrays be jointly independent and in `L^(2m)`, with centred strictly upper
coordinates and `2m`th absolute moments at most `B`. For a word `c` of length `2 * m`, `m ≠ 0`,
subtracting the sum over the leading cyclic words from the expected trace of the product of the
matrices of indices `c 0, …, c (2m - 1)` and normalizing by `n⁻¹` leaves a remainder of norm at
most `m^(2m) B / n`. Diagonal entries need not be centred. -/
theorem norm_inv_mul_integral_trace_list_ofFn_wignerMatrix_sub_sum_le {m n : ℕ} [NeZero m]
    {B : ℝ}
    (hindep : iIndepFun
      (fun r : κ × ({ij : StrictUpper // ij.val.2 < n} ⊕ {i : ℕ // i < n}) ↦
        Sum.elim (fun ij ↦ ξ r.1 ij.val) (fun i ω ↦ (η r.1 i.val ω : ℂ)) r.2) P)
    (hξzero : ∀ a, ∀ ij : StrictUpper, ij.val.2 < n → ∫ ω, ξ a ij ω ∂P = 0)
    (hξp : ∀ a, ∀ ij : StrictUpper, ij.val.2 < n → MemLp (ξ a ij) (2 * m : ℕ) P)
    (hηp : ∀ a, ∀ i < n, MemLp (η a i) (2 * m : ℕ) P)
    (hξ : ∀ a, ∀ ij : StrictUpper, ij.val.2 < n → ∫ ω, ‖ξ a ij ω‖ ^ (2 * m) ∂P ≤ B)
    (hη : ∀ a, ∀ i < n, ∫ ω, ‖η a i ω‖ ^ (2 * m) ∂P ≤ B) (c : Fin (2 * m) → κ) :
    ‖(n : ℂ)⁻¹ *
      ((∫ ω, (List.ofFn fun t ↦ wignerMatrix (ξ (c t)) (η (c t)) n ω).prod.trace ∂P) -
        ∑ w : Fin (2 * m) → Fin n with
          (∀ t, ∃ r ≠ t, s(w r, w (finRotate (2 * m) r)) = s(w t, w (finRotate (2 * m) t))) ∧
            #(univ.image w) = m + 1,
          ∫ ω, ∏ t, wignerMatrix (ξ (c t)) (η (c t)) n ω (w t) (w (finRotate (2 * m) t)) ∂P)‖ ≤
      (m : ℝ) ^ (2 * m) * B / n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  classical
  let S : Finset (Fin (2 * m) → Fin n) := {w | ∀ t, w t ≠ w (finRotate (2 * m) t) →
    ∃ r ≠ t, c r = c t ∧ s(w r, w (finRotate (2 * m) r)) = s(w t, w (finRotate (2 * m) t))}
  let L : Finset (Fin (2 * m) → Fin n) := {w |
    (∀ t, ∃ r ≠ t, s(w r, w (finRotate (2 * m) r)) = s(w t, w (finRotate (2 * m) t))) ∧
      #(univ.image w) = m + 1}
  let F (w : Fin (2 * m) → Fin n) :=
    ∫ ω, ∏ t, wignerMatrix (ξ (c t)) (η (c t)) n ω (w t) (w (finRotate (2 * m) t)) ∂P
  have hSv (w : Fin (2 * m) → Fin n) (hw : w ∈ S) :=
    card_image_le_and_leading_of_no_singleton_nonloop_edge (mem_filter.mp hw).2
  -- Leading words outside `S` read a pair of a matrix index and an edge only once.
  have hlead : ∑ w ∈ S with #(univ.image w) = m + 1, F w = ∑ w ∈ L, F w := by
    refine sum_subset (fun w hw ↦ mem_filter.mpr ⟨mem_univ _,
      (hSv w (mem_filter.mp hw).1).2 (mem_filter.mp hw).2, (mem_filter.mp hw).2⟩)
      fun w hwL hwS ↦ ?_
    simp only [S, mem_filter, mem_univ, true_and] at hwS
    by_contra hF
    refine hwS ⟨fun t hne ↦ ?_, (mem_filter.mp hwL).2.2⟩
    by_contra ht
    simp only [not_exists, not_and] at ht
    exact hF <| integral_prod_wignerMatrix_family_apply_eq_zero_of_ne
      (fun a ij hij ↦ (hξp a ij hij).aestronglyMeasurable.aemeasurable)
      (fun a i hi ↦ (hηp a i hi).aestronglyMeasurable.aemeasurable) hindep hξzero c _ _ hne
      fun r hc he ↦ by_contra fun hrt ↦ ht r hrt hc he
  have hsplit : (∫ ω, (List.ofFn fun t ↦ wignerMatrix (ξ (c t)) (η (c t)) n ω).prod.trace ∂P) -
      ∑ w ∈ L, F w = ∑ w ∈ S with #(univ.image w) ≠ m + 1, F w := by
    rw [integral_trace_list_ofFn_wignerMatrix_eq_sum hindep hξzero hξp hηp c, ← hlead]
    exact sub_eq_iff_eq_add'.mpr (sum_filter_add_sum_filter_not S _ F).symm
  have hbound := norm_sum_integral_prod_wignerMatrix_family_le (r := m) (NeZero.ne _) hξp hηp hξ
    hη c (S.filter fun w ↦ #(univ.image w) ≠ m + 1) fun w hw ↦ by
      have := (hSv w (mem_filter.mp hw).1).1
      have := (mem_filter.mp hw).2
      omega
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hs : (Real.sqrt n) ^ (2 * m) = (n : ℝ) ^ m := by
    rw [pow_mul, Real.sq_sqrt (Nat.cast_nonneg _)]
  simp only [F, L] at hsplit
  rw [hsplit, norm_mul, norm_inv, Complex.norm_natCast]
  calc
    _ ≤ (n : ℝ)⁻¹ * ((m : ℝ) ^ (2 * m) * (n : ℝ) ^ m * (Real.sqrt n)⁻¹ ^ (2 * m) * B) :=
      mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = _ := by rw [inv_pow, hs]; field_simp

/-- **Even words of a family.** Let the corner entries of size `n ≠ 0` of a family of Wigner
arrays be jointly independent and in `L^(2m)`, with centred strictly upper coordinates of second
absolute moments `s a` and `2m`th absolute moments at most `B`. For every word `c` of length
`2 * m`, `m ≠ 0`, the expected normalized trace of the product of the matrices of indices
`c 0, …, c (2m - 1)` lies within `m^(2m) B / n` of
`n⁻¹ n.descFactorial (m + 1) n⁻ᵐ ∑_{P ∈ NC₂(2m)} ∏_{(x, y) ∈ P} diagonal s (c x) (c y)`. -/
theorem norm_inv_mul_integral_trace_list_ofFn_wignerMatrix_sub_le [DecidableEq κ]
    {m n : ℕ} [NeZero m] {B : ℝ} {s : κ → ℝ}
    (hindep : iIndepFun
      (fun r : κ × ({ij : StrictUpper // ij.val.2 < n} ⊕ {i : ℕ // i < n}) ↦
        Sum.elim (fun ij ↦ ξ r.1 ij.val) (fun i ω ↦ (η r.1 i.val ω : ℂ)) r.2) P)
    (hξzero : ∀ a, ∀ ij : StrictUpper, ij.val.2 < n → ∫ ω, ξ a ij ω ∂P = 0)
    (hξsq : ∀ a, ∀ ij : StrictUpper, ij.val.2 < n → ∫ ω, ‖ξ a ij ω‖ ^ 2 ∂P = s a)
    (hξp : ∀ a, ∀ ij : StrictUpper, ij.val.2 < n → MemLp (ξ a ij) (2 * m : ℕ) P)
    (hηp : ∀ a, ∀ i < n, MemLp (η a i) (2 * m : ℕ) P)
    (hξ : ∀ a, ∀ ij : StrictUpper, ij.val.2 < n → ∫ ω, ‖ξ a ij ω‖ ^ (2 * m) ∂P ≤ B)
    (hη : ∀ a, ∀ i < n, ∫ ω, ‖η a i ω‖ ^ (2 * m) ∂P ≤ B) (c : Fin (2 * m) → κ) :
    ‖(n : ℂ)⁻¹ * ∫ ω, (List.ofFn fun t ↦ wignerMatrix (ξ (c t)) (η (c t)) n ω).prod.trace ∂P -
      (n : ℂ)⁻¹ * (n.descFactorial (m + 1) : ℂ) * (n : ℂ)⁻¹ ^ m *
        ∑ Q : {Q : NoncrossingPartition (univ : Finset (Fin (2 * m))) // Q.val.IsPairing},
          ∏ p ∈ Q.val.val.orderedPairs, diagonal (fun a ↦ (s a : ℂ)) (c p.1) (c p.2)‖ ≤
      (m : ℝ) ^ (2 * m) * B / n := by
  have hξm (a) (ij : StrictUpper) (hij : ij.val.2 < n) : AEMeasurable (ξ a ij) P :=
    (hξp a ij hij).aestronglyMeasurable.aemeasurable
  have hηm (a) (i : ℕ) (hi : i < n) : AEMeasurable (η a i) P :=
    (hηp a i hi).aestronglyMeasurable.aemeasurable
  have h := norm_inv_mul_integral_trace_list_ofFn_wignerMatrix_sub_sum_le hindep hξzero hξp hηp
    hξ hη c
  rw [sum_integral_prod_wignerMatrix_family_leading hξm hηm hindep hξzero hξsq c, mul_sub] at h
  simpa only [mul_assoc] using h

/-- **Odd words of a family.** Let the corner entries of size `n` of a family of Wigner arrays be
jointly independent and in `L^(2m+1)`, with centred strictly upper coordinates and `(2m+1)`st
absolute moments at most `B`. For every word `c` of length `2 * m + 1`, the expected normalized
trace of the product of the matrices of indices `c 0, …, c (2m)` has norm at most
`(m + 1)^(2m+1) B / √n`. -/
theorem norm_inv_mul_integral_trace_list_ofFn_wignerMatrix_le_of_odd {m n : ℕ} {B : ℝ}
    (hindep : iIndepFun
      (fun r : κ × ({ij : StrictUpper // ij.val.2 < n} ⊕ {i : ℕ // i < n}) ↦
        Sum.elim (fun ij ↦ ξ r.1 ij.val) (fun i ω ↦ (η r.1 i.val ω : ℂ)) r.2) P)
    (hξzero : ∀ a, ∀ ij : StrictUpper, ij.val.2 < n → ∫ ω, ξ a ij ω ∂P = 0)
    (hξp : ∀ a, ∀ ij : StrictUpper, ij.val.2 < n → MemLp (ξ a ij) (2 * m + 1 : ℕ) P)
    (hηp : ∀ a, ∀ i < n, MemLp (η a i) (2 * m + 1 : ℕ) P)
    (hξ : ∀ a, ∀ ij : StrictUpper, ij.val.2 < n → ∫ ω, ‖ξ a ij ω‖ ^ (2 * m + 1) ∂P ≤ B)
    (hη : ∀ a, ∀ i < n, ∫ ω, ‖η a i ω‖ ^ (2 * m + 1) ∂P ≤ B) (c : Fin (2 * m + 1) → κ) :
    ‖(n : ℂ)⁻¹ *
        ∫ ω, (List.ofFn fun t ↦ wignerMatrix (ξ (c t)) (η (c t)) n ω).prod.trace ∂P‖ ≤
      (m + 1 : ℝ) ^ (2 * m + 1) * B / Real.sqrt n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  classical
  let S : Finset (Fin (2 * m + 1) → Fin n) := {w | ∀ t, w t ≠ w (finRotate (2 * m + 1) t) →
    ∃ r ≠ t, c r = c t ∧
      s(w r, w (finRotate (2 * m + 1) r)) = s(w t, w (finRotate (2 * m + 1) t))}
  have hbound := norm_sum_integral_prod_wignerMatrix_family_le (r := m + 1) (by omega) hξp hηp hξ
    hη c S fun w hw ↦ by
      have := card_image_le_div_two_add_one_of_no_singleton_nonloop_edge w fun t ht ↦
        ((mem_filter.mp hw).2 t ht).imp fun _ ⟨hr, _, he⟩ ↦ ⟨hr, he⟩
      omega
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hs : (Real.sqrt n) ^ (2 * m + 1) = (n : ℝ) ^ m * Real.sqrt n := by
    rw [pow_succ, pow_mul, Real.sq_sqrt (Nat.cast_nonneg _)]
  rw [integral_trace_list_ofFn_wignerMatrix_eq_sum hindep hξzero hξp hηp c, norm_mul, norm_inv,
    Complex.norm_natCast]
  calc
    _ ≤ (n : ℝ)⁻¹ * (((m + 1 : ℕ) : ℝ) ^ (2 * m + 1) * (n : ℝ) ^ (m + 1) *
        (Real.sqrt n)⁻¹ ^ (2 * m + 1) * B) :=
      mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = _ := by rw [inv_pow, hs]; push_cast; field_simp; ring

/-- The normalization of the leading words: `n⁻¹ n.descFactorial (m + 1) n⁻ᵐ → 1`. -/
private theorem tendsto_inv_mul_descFactorial_mul_inv_pow (m : ℕ) :
    Tendsto (fun n : ℕ ↦ (n : ℂ)⁻¹ * (n.descFactorial (m + 1) : ℂ) * (n : ℂ)⁻¹ ^ m) atTop
      (𝓝 1) := by
  have h := (tendsto_natCast_atTop_atTop (R := ℝ)).natCast_descFactorial_add_one_div_mul_pow
    (p := fun n ↦ n) (y := 1) (eventually_ne_atTop 0) ?_ m
  · rw [one_pow] at h
    refine (Complex.continuous_ofReal.tendsto 1 |>.comp h).congr fun n ↦ ?_
    simp only [Function.comp_apply, Complex.ofReal_div, Complex.ofReal_natCast,
      Complex.ofReal_mul, Complex.ofReal_pow]
    ring
  · exact tendsto_const_nhds.congr' <| (eventually_ne_atTop 0).mono fun n hn ↦ by
      simp [div_self (Nat.cast_ne_zero.mpr hn : (n : ℝ) ≠ 0)]

/-- The corner entries of a family of infinite Wigner arrays inherit joint independence. -/
private theorem iIndepFun_family_subtype_lt {n : ℕ}
    (hindep : iIndepFun
      (fun r : κ × (StrictUpper ⊕ ℕ) ↦ Sum.elim (ξ r.1) (fun i ω ↦ (η r.1 i ω : ℂ)) r.2) P) :
    iIndepFun
      (fun r : κ × ({ij : StrictUpper // ij.val.2 < n} ⊕ {i : ℕ // i < n}) ↦
        Sum.elim (fun ij ↦ ξ r.1 ij.val) (fun i ω ↦ (η r.1 i.val ω : ℂ)) r.2) P := by
  have hinj : Function.Injective
      (Prod.map id (Sum.map Subtype.val Subtype.val) :
        κ × ({ij : StrictUpper // ij.val.2 < n} ⊕ {i : ℕ // i < n}) → κ × (StrictUpper ⊕ ℕ)) :=
    Function.injective_id.prodMap (Subtype.val_injective.sumMap Subtype.val_injective)
  refine (hindep.precomp hinj).congr fun r ↦ ?_
  rcases r with ⟨a, ij | i⟩ <;> rfl

/-- **Asymptotic freeness of independent Wigner matrices in expectation.** Let the entries of a
family of infinite Wigner arrays `ξ a`, `η a`, `a : κ`, be jointly independent, with centred
strictly upper entries of second absolute moments `s a`, and with `k`th absolute moments bounded
by `B`, all entries lying in `Lᵏ`. For every word `c : Fin k → κ`, the expected normalized trace
of the product of the Wigner matrices of indices `c 0, …, c (k - 1)` converges to
`∑_{P ∈ NC₂(k)} ∏_{(x, y) ∈ P} diagonal s (c x) (c y)`. The diagonal entries need not be
centred, and the entries need not be identically distributed. -/
theorem tendsto_inv_mul_integral_trace_list_ofFn_wignerMatrix [DecidableEq κ] {k : ℕ} {B : ℝ}
    {s : κ → ℝ}
    (hindep : iIndepFun
      (fun r : κ × (StrictUpper ⊕ ℕ) ↦ Sum.elim (ξ r.1) (fun i ω ↦ (η r.1 i ω : ℂ)) r.2) P)
    (hξzero : ∀ a ij, ∫ ω, ξ a ij ω ∂P = 0)
    (hξsq : ∀ a ij, ∫ ω, ‖ξ a ij ω‖ ^ 2 ∂P = s a)
    (hξp : ∀ a ij, MemLp (ξ a ij) k P) (hηp : ∀ a i, MemLp (η a i) k P)
    (hξ : ∀ a ij, ∫ ω, ‖ξ a ij ω‖ ^ k ∂P ≤ B) (hη : ∀ a i, ∫ ω, ‖η a i ω‖ ^ k ∂P ≤ B)
    (c : Fin k → κ) :
    Tendsto (fun n : ℕ ↦ (n : ℂ)⁻¹ *
        ∫ ω, (List.ofFn fun t ↦ wignerMatrix (ξ (c t)) (η (c t)) n ω).prod.trace ∂P) atTop
      (𝓝 (∑ Q : {Q : NoncrossingPartition (univ : Finset (Fin k)) // Q.val.IsPairing},
        ∏ p ∈ Q.val.val.orderedPairs, diagonal (fun a ↦ (s a : ℂ)) (c p.1) (c p.2))) := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' k
  · rcases eq_or_ne m 0 with rfl | hm
    · -- The empty word: the trace of the identity is `n`, and `NC₂(∅)` has one element.
      have hempty (t : Finset (Fin (2 * 0))) :
          ∑ Q : {Q : NoncrossingPartition t // Q.val.IsPairing},
            ∏ p ∈ Q.val.val.orderedPairs, diagonal (fun a ↦ (s a : ℂ)) (c p.1) (c p.2) = 1 := by
        obtain rfl : t = ∅ := eq_empty_of_forall_notMem fun x ↦ x.elim0
        exact NoncrossingPartition.sum_isPairing_prod_orderedPairs_empty
          fun x y ↦ diagonal (fun a ↦ (s a : ℂ)) (c x) (c y)
      rw [hempty]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ne_atTop 0] with n hn
      simp [List.ofFn_zero, hn]
    · have : NeZero m := ⟨hm⟩
      set L := ∑ Q : {Q : NoncrossingPartition (univ : Finset (Fin (2 * m))) // Q.val.IsPairing},
        ∏ p ∈ Q.val.val.orderedPairs, diagonal (fun a ↦ (s a : ℂ)) (c p.1) (c p.2)
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hlead := ((tendsto_inv_mul_descFactorial_mul_inv_pow m).mul_const L).sub_const L
      rw [one_mul, sub_self] at hlead
      have hrem : Tendsto (fun n : ℕ ↦ (m : ℝ) ^ (2 * m) * B / n) atTop (𝓝 0) := by
        simpa using tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ (norm_sub_le_norm_sub_add_norm_sub
        _ ((n : ℂ)⁻¹ * (n.descFactorial (m + 1) : ℂ) * (n : ℂ)⁻¹ ^ m * L) L).trans
          (add_le_add (norm_inv_mul_integral_trace_list_ofFn_wignerMatrix_sub_le
            (iIndepFun_family_subtype_lt hindep) (fun a ij _ ↦ hξzero a ij)
            (fun a ij _ ↦ hξsq a ij) (fun a ij _ ↦ hξp a ij) (fun a i _ ↦ hηp a i)
            (fun a ij _ ↦ hξ a ij) (fun a i _ ↦ hη a i) c) le_rfl)) ?_
      simpa using hrem.add (tendsto_norm_zero.comp hlead)
  · -- Odd words: there are no pairings, and the expected traces are `O(n^(-1/2))`.
    rw [NoncrossingPartition.sum_isPairing_eq_zero (by simp)]
    have hlim : Tendsto (fun n : ℕ ↦ (m + 1 : ℝ) ^ (2 * m + 1) * B / Real.sqrt n)
        atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.div_atTop
        (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    exact squeeze_zero_norm (fun n ↦ norm_inv_mul_integral_trace_list_ofFn_wignerMatrix_le_of_odd
      (iIndepFun_family_subtype_lt hindep) (fun a ij _ ↦ hξzero a ij) (fun a ij _ ↦ hξp a ij)
      (fun a i _ ↦ hηp a i) (fun a ij _ ↦ hξ a ij) (fun a i _ ↦ hη a i) c) hlim

/-- **Independent Wigner matrices are asymptotically free in expectation.** Under the hypotheses
of `TauCeti.tendsto_inv_mul_integral_trace_list_ofFn_wignerMatrix`, let `σ` be a semicircular
system with covariance `diagonal s` for a functional `φ`, that is, a free family of semicircular
elements of variances `s a`. Then for every word `c : Fin k → κ` the expected normalized trace of
the product of the Wigner matrices of indices `c 0, …, c (k - 1)` converges to
`φ (σ (c 0) ⋯ σ (c (k - 1)))`. -/
theorem tendsto_inv_mul_integral_trace_list_ofFn_wignerMatrix_of_isSemicircularSystem
    [DecidableEq κ] {A : Type*} [Ring A] [Algebra ℂ A] {φ : A →ₗ[ℂ] ℂ} {σ : κ → A}
    {k : ℕ} {B : ℝ} {s : κ → ℝ}
    (hσ : IsSemicircularSystem φ σ (diagonal fun a ↦ (s a : ℂ)))
    (hindep : iIndepFun
      (fun r : κ × (StrictUpper ⊕ ℕ) ↦ Sum.elim (ξ r.1) (fun i ω ↦ (η r.1 i ω : ℂ)) r.2) P)
    (hξzero : ∀ a ij, ∫ ω, ξ a ij ω ∂P = 0)
    (hξsq : ∀ a ij, ∫ ω, ‖ξ a ij ω‖ ^ 2 ∂P = s a)
    (hξp : ∀ a ij, MemLp (ξ a ij) k P) (hηp : ∀ a i, MemLp (η a i) k P)
    (hξ : ∀ a ij, ∫ ω, ‖ξ a ij ω‖ ^ k ∂P ≤ B) (hη : ∀ a i, ∫ ω, ‖η a i ω‖ ^ k ∂P ≤ B)
    (c : Fin k → κ) :
    Tendsto (fun n : ℕ ↦ (n : ℂ)⁻¹ *
        ∫ ω, (List.ofFn fun t ↦ wignerMatrix (ξ (c t)) (η (c t)) n ω).prod.trace ∂P) atTop
      (𝓝 (φ (List.ofFn (σ ∘ c)).prod)) := by
  rw [hσ.apply_prod_ofFn]
  exact tendsto_inv_mul_integral_trace_list_ofFn_wignerMatrix hindep hξzero hξsq hξp hηp hξ hη c

end TauCeti
