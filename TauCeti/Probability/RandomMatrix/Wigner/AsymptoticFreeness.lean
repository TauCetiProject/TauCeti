/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.SpectralMeasure.Basic
public import TauCeti.Combinatorics.TreeWalk.Pairing
public import TauCeti.Probability.FreeProbability.Distribution.Convergence
public import TauCeti.Probability.FreeProbability.Law.Basic
public import TauCeti.Probability.FreeProbability.Semicircular.System
public import TauCeti.Probability.RandomMatrix.MomentBounds
import Mathlib.Analysis.PSeries
import TauCeti.Data.Nat.Factorial.Asymptotics
import TauCeti.Probability.Moments.Chebyshev
import TauCeti.Probability.Moments.WeakConvergence
import TauCeti.Probability.RandomMatrix.Covariance
import TauCeti.Probability.RandomMatrix.Wigner.Trace.Integrability

/-!
# Asymptotic freeness of independent Wigner matrices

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

The normalized traces concentrate: their mean-square fluctuations are `O(n⁻²)`
(`TauCeti.integral_norm_inv_mul_trace_list_ofFn_wignerMatrix_sub_sq_le`), which is summable, so by
the Borel–Cantelli lemma the fluctuation of every word tends to zero almost surely. When the
family is countable there are countably many words, and almost surely every word converges: the
family is asymptotically free almost surely, converging in moments to a free family of
semicircular elements. By the method of moments, the empirical spectral measure of every
self-adjoint star polynomial in the matrices then converges weakly, almost surely, to the law of
the same polynomial in the semicircular elements.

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

* `TauCeti.integral_prod_wignerMatrix_family_apply_of_leading`: the expected entry product of a
  leading word, as a product over its step pairing.
* `TauCeti.sum_integral_prod_wignerMatrix_family_leading`: the sum over leading words.
* `TauCeti.norm_inv_mul_integral_trace_list_ofFn_wignerMatrix_sub_le`: the quantitative
  `O(n⁻¹)` bound for words of even length. The corresponding `O(n^(-1/2))` bound for odd
  lengths is `TauCeti.norm_inv_mul_integral_trace_list_ofFn_wignerMatrix_le_of_odd` in
  `TauCeti.Probability.RandomMatrix.MomentBounds`.
* `TauCeti.tendsto_inv_mul_integral_trace_list_ofFn_wignerMatrix`: the limit of the expected
  normalized traces of words.
* `TauCeti.tendsto_inv_mul_integral_trace_list_ofFn_wignerMatrix_of_isSemicircularSystem`: the
  limit is the corresponding moment of any semicircular system with covariance `diagonal s`.
* `TauCeti.ae_tendsto_inv_mul_trace_list_ofFn_wignerMatrix_sub_integral`: almost surely, the
  fluctuation of the normalized trace of every word tends to zero.
* `TauCeti.ae_tendstoInMoments_wignerMatrix`: almost surely, a countable family of independent
  Wigner matrices converges in moments to any semicircular system with covariance `diagonal s`.
* `TauCeti.ae_tendsto_spectralMeasure_lift_wignerMatrix`: almost surely, the empirical spectral
  measure of a self-adjoint star polynomial in the matrices converges weakly to the law of that
  polynomial in a self-adjoint semicircular system.

## References

* G. W. Anderson, A. Guionnet, O. Zeitouni, *An Introduction to Random Matrices*, Cambridge
  University Press (2010), §2.1.3, §2.1.4 and Theorem 5.4.2.
-/

public section

open MeasureTheory ProbabilityTheory Matrix Finset Filter
open scoped Topology ComplexOrder

namespace TauCeti

variable {Ω κ : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {ξ : κ → StrictUpper → Ω → ℂ} {η : κ → ℕ → Ω → ℝ}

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

/-- **Even words of a family.** Let the corner entries of size `n` of a family of Wigner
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
      have hratio : Tendsto (fun n : ℕ ↦ (n : ℝ) / n) atTop (𝓝 1) :=
        tendsto_const_nhds.congr' <| (eventually_ne_atTop 0).mono fun n hn ↦ by simp [hn]
      have hnorm : Tendsto
          (fun n : ℕ ↦ (n : ℂ)⁻¹ * (n.descFactorial (m + 1) : ℂ) * (n : ℂ)⁻¹ ^ m)
          atTop (𝓝 1) := by
        convert Complex.continuous_ofReal.tendsto (1 ^ m) |>.comp
          ((tendsto_natCast_atTop_atTop (R := ℝ)).natCast_descFactorial_add_one_div_mul_pow
            (eventually_ne_atTop 0) hratio m) using 1
        · funext n; simp only [Function.comp_apply]; push_cast; ring
        · simp
      have hlead := (hnorm.mul_const L).sub_const L
      rw [one_mul, sub_self] at hlead
      have hrem : Tendsto (fun n : ℕ ↦ (m : ℝ) ^ (2 * m) * B / n) atTop (𝓝 0) := by
        simpa using tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ (norm_sub_le_norm_sub_add_norm_sub
        _ ((n : ℂ)⁻¹ * (n.descFactorial (m + 1) : ℂ) * (n : ℂ)⁻¹ ^ m * L) L).trans
          (add_le_add (norm_inv_mul_integral_trace_list_ofFn_wignerMatrix_sub_le
            (iIndepFun_prod_sumElim_ofReal_subtype_lt hindep) (fun a ij _ ↦ hξzero a ij)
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
      (iIndepFun_prod_sumElim_ofReal_subtype_lt hindep) (fun a ij _ ↦ hξzero a ij)
      (fun a ij _ ↦ hξp a ij)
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

/-- **Fluctuations of normalized trace words vanish almost surely.** Let the entries of a family of
infinite Wigner arrays `ξ a`, `η a`, `a : κ`, be jointly independent and in `L^(2k)`, with centred
strictly upper entries and `2k`th absolute moments bounded by `B`. For every word `c : Fin k → κ`,
almost surely the normalized trace of the product of the Wigner matrices of indices
`c 0, …, c (k - 1)` minus its expectation tends to zero. The diagonal entries need not be centred,
and the entries need not be identically distributed. -/
theorem ae_tendsto_inv_mul_trace_list_ofFn_wignerMatrix_sub_integral {k : ℕ} {B : ℝ}
    (hindep : iIndepFun
      (fun r : κ × (StrictUpper ⊕ ℕ) ↦ Sum.elim (ξ r.1) (fun i ω ↦ (η r.1 i ω : ℂ)) r.2) P)
    (hξzero : ∀ a ij, ∫ ω, ξ a ij ω ∂P = 0)
    (hξp : ∀ a ij, MemLp (ξ a ij) (2 * k : ℕ) P) (hηp : ∀ a i, MemLp (η a i) (2 * k : ℕ) P)
    (hξ : ∀ a ij, ∫ ω, ‖ξ a ij ω‖ ^ (2 * k) ∂P ≤ B)
    (hη : ∀ a i, ∫ ω, ‖η a i ω‖ ^ (2 * k) ∂P ≤ B) (c : Fin k → κ) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦
      (n : ℂ)⁻¹ * (List.ofFn fun t ↦ wignerMatrix (ξ (c t)) (η (c t)) n ω).prod.trace -
        ∫ ω', (n : ℂ)⁻¹ *
          (List.ofFn fun t ↦ wignerMatrix (ξ (c t)) (η (c t)) n ω').prod.trace ∂P)
      atTop (𝓝 0) := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  rcases eq_or_ne k 0 with rfl | hk
  · -- The empty word has the deterministic normalized trace `n⁻¹ * n`.
    exact .of_forall fun ω ↦ tendsto_const_nhds.congr fun n ↦ by simp
  have : Nonempty κ := ⟨c ⟨0, Nat.pos_of_ne_zero hk⟩⟩
  have hs : Summable fun n : ℕ ↦ 2 * (k : ℝ) ^ (2 * k) * B / (n : ℝ) ^ 2 := by
    simpa only [div_eq_mul_inv] using
      (Real.summable_nat_pow_inv.mpr one_lt_two).mul_left (2 * (k : ℝ) ^ (2 * k) * B)
  -- `X n` is the fluctuation of the normalized trace of the word in the matrices of size `n`.
  set X : ℕ → Ω → ℂ := fun n ω ↦
    (n : ℂ)⁻¹ * (List.ofFn fun t ↦ wignerMatrix (ξ (c t)) (η (c t)) n ω).prod.trace -
      ∫ ω', (n : ℂ)⁻¹ * (List.ofFn fun t ↦ wignerMatrix (ξ (c t)) (η (c t)) n ω').prod.trace ∂P
  have hX (n : ℕ) : MemLp (X n) 2 P :=
    ((memLp_trace_list_ofFn_wignerMatrix (p := 2) (n := n) (fun _ ↦ inferInstance)
      (fun a ij _ ↦ by simpa only [Nat.cast_mul, Nat.cast_ofNat] using hξp a ij)
      (fun a i _ ↦ by simpa only [Nat.cast_mul, Nat.cast_ofNat] using hηp a i) c).const_mul
      _).sub (memLp_const _)
  have hXs : Summable fun n ↦ ∫ ω, ‖X n ω‖ ^ 2 ∂P :=
    .of_nonneg_of_le (fun n ↦ integral_nonneg fun _ ↦ sq_nonneg _)
      (fun n ↦ integral_norm_inv_mul_trace_list_ofFn_wignerMatrix_sub_sq_le
        (iIndepFun_prod_sumElim_ofReal_subtype_lt hindep) (fun a ij _ ↦ hξzero a ij)
        (fun a ij _ ↦ hξp a ij) (fun a i _ ↦ hηp a i) (fun a ij _ ↦ hξ a ij)
        (fun a i _ ↦ hη a i) c) hs
  -- Chebyshev's inequality and the Borel–Cantelli lemma, applied to the norms `‖X n‖`.
  filter_upwards [ae_tendsto_div_of_summable_integral_sq_div (b := 1)
    (fun n ↦ (hX n).integrable_norm_pow two_ne_zero)
    (by simpa only [Pi.one_apply, one_pow, div_one] using hXs)] with ω hω
  exact tendsto_zero_iff_norm_tendsto_zero.2 (by simpa only [Pi.one_apply, div_one] using hω)

/-- **Independent Wigner matrices are asymptotically free, almost surely**
(Anderson–Guionnet–Zeitouni, Theorem 5.4.2, without the deterministic matrices). Let the entries
of a countable family of infinite Wigner arrays `ξ a`, `η a`, `a : κ`, be jointly independent,
with centred strictly upper entries of second absolute moments `s a`, all entries having finite
absolute moments of every order, bounded uniformly in the index and the position. Let `σ` be a
semicircular system with covariance `diagonal s` for a functional `φ`, that is, a free family of
semicircular elements of variances `s a`. Then almost surely the family of Wigner matrices
`wignerMatrix (ξ a) (η a) n ω`, under the normalized traces `n⁻¹ tr`, converges in moments to
`σ`. The diagonal entries need not be centred, and the entries need not be identically
distributed. -/
theorem ae_tendstoInMoments_wignerMatrix [Countable κ] [DecidableEq κ] {A : Type*} [Ring A]
    [Algebra ℂ A] {φ : A →ₗ[ℂ] ℂ} {σ : κ → A} {s : κ → ℝ}
    (hσ : IsSemicircularSystem φ σ (diagonal fun a ↦ (s a : ℂ)))
    (hindep : iIndepFun
      (fun r : κ × (StrictUpper ⊕ ℕ) ↦ Sum.elim (ξ r.1) (fun i ω ↦ (η r.1 i ω : ℂ)) r.2) P)
    (hξzero : ∀ a ij, ∫ ω, ξ a ij ω ∂P = 0)
    (hξsq : ∀ a ij, ∫ ω, ‖ξ a ij ω‖ ^ 2 ∂P = s a)
    (hξp : ∀ (k : ℕ) a ij, MemLp (ξ a ij) k P) (hηp : ∀ (k : ℕ) a i, MemLp (η a i) k P)
    (hbound : ∀ k : ℕ, ∃ B, (∀ a ij, ∫ ω, ‖ξ a ij ω‖ ^ k ∂P ≤ B) ∧
      ∀ a i, ∫ ω, ‖η a i ω‖ ^ k ∂P ≤ B) :
    ∀ᵐ ω ∂P, TendstoInMoments (A := fun n : ℕ ↦ Matrix (Fin n) (Fin n) ℂ)
      (fun n ↦ (n : ℂ)⁻¹ • Matrix.traceLinearMap (Fin n) ℂ ℂ)
      (fun n a ↦ wignerMatrix (ξ a) (η a) n ω) atTop φ σ := by
  -- Almost surely the normalized trace of each word converges to its free semicircular moment:
  -- its expectation does, and its fluctuation vanishes almost surely.
  have hword (w : List κ) : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (n : ℂ)⁻¹ *
      (List.ofFn fun t ↦ wignerMatrix (ξ (w.get t)) (η (w.get t)) n ω).prod.trace) atTop
      (𝓝 (φ (List.ofFn (σ ∘ w.get)).prod)) := by
    obtain ⟨B, hBξ, hBη⟩ := hbound w.length
    obtain ⟨B', hBξ', hBη'⟩ := hbound (2 * w.length)
    have hmean := tendsto_inv_mul_integral_trace_list_ofFn_wignerMatrix_of_isSemicircularSystem
      hσ hindep hξzero hξsq (hξp _) (hηp _) hBξ hBη w.get
    filter_upwards [ae_tendsto_inv_mul_trace_list_ofFn_wignerMatrix_sub_integral hindep hξzero
      (hξp _) (hηp _) hBξ' hBη' w.get] with ω hω
    simpa only [List.get_eq_getElem, integral_const_mul, sub_add_cancel, zero_add] using
      hω.add hmean
  filter_upwards [ae_all_iff.2 hword] with ω hω
  refine tendstoInMoments_iff.2 fun w ↦ ?_
  simpa only [LinearMap.smul_apply, traceLinearMap_apply, smul_eq_mul, Function.comp_def,
    List.get_eq_getElem, ← List.ofFn_getElem_eq_map] using hω w

/-- **Spectral limits of self-adjoint polynomials in independent Wigner matrices.** Under the
hypotheses of `TauCeti.ae_tendstoInMoments_wignerMatrix`, let `σ` be a self-adjoint semicircular
system with covariance `diagonal s` for a positive linear functional `φ` on a C⋆-algebra, that is,
a free family of self-adjoint semicircular elements of variances `s a`. For every self-adjoint star
polynomial `p`, almost surely the empirical spectral measure of `p` evaluated at the Wigner
matrices of size `n + 1` converges weakly to the law of `p(σ)` under `φ`. -/
theorem ae_tendsto_spectralMeasure_lift_wignerMatrix [Countable κ] [DecidableEq κ]
    {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] {φ : A →ₚ[ℂ] ℂ}
    {σ : κ → A} {s : κ → ℝ} (hσsa : ∀ a, IsSelfAdjoint (σ a))
    (hσ : IsSemicircularSystem φ.toLinearMap σ (diagonal fun a ↦ (s a : ℂ)))
    (hindep : iIndepFun
      (fun r : κ × (StrictUpper ⊕ ℕ) ↦ Sum.elim (ξ r.1) (fun i ω ↦ (η r.1 i ω : ℂ)) r.2) P)
    (hξzero : ∀ a ij, ∫ ω, ξ a ij ω ∂P = 0)
    (hξsq : ∀ a ij, ∫ ω, ‖ξ a ij ω‖ ^ 2 ∂P = s a)
    (hξp : ∀ (k : ℕ) a ij, MemLp (ξ a ij) k P) (hηp : ∀ (k : ℕ) a i, MemLp (η a i) k P)
    (hbound : ∀ k : ℕ, ∃ B, (∀ a ij, ∫ ω, ‖ξ a ij ω‖ ^ k ∂P ≤ B) ∧
      ∀ a i, ∫ ω, ‖η a i ω‖ ^ k ∂P ≤ B)
    {p : StarPolynomial ℂ κ} (hp : IsSelfAdjoint p) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦
      (StarPolynomial.lift (fun a ↦ wignerMatrix (ξ a) (η a) (n + 1) ω) p).spectralMeasure
        (hp.map (StarPolynomial.lift fun a ↦ wignerMatrix (ξ a) (η a) (n + 1) ω)).isHermitian)
      atTop (𝓝 ⟨φ.law (StarPolynomial.lift σ p),
        φ.isProbabilityMeasure_law hσ.apply_one (hp.map (StarPolynomial.lift σ))⟩) := by
  filter_upwards [ae_tendstoInMoments_wignerMatrix hσ hindep hξzero hξsq hξp hηp hbound]
    with ω hω
  -- The Wigner matrices are self-adjoint, so they also converge in star moments.
  have hstar := (tendstoInStarMoments_iff_tendstoInMoments_of_isSelfAdjoint
    (fun n a ↦ (wignerMatrix_isHermitian (ξ a) (η a) ω (n + 1)).isSelfAdjoint) hσsa).2
    (hω.comp_tendsto (tendsto_add_atTop_nat 1))
  have ha : IsSelfAdjoint (StarPolynomial.lift σ p) := hp.map _
  refine ProbabilityMeasure.tendsto_of_tendsto_integral_pow
    (ContinuousFunctionalCalculus.isCompact_spectrum (R := ℝ) (StarPolynomial.lift σ p))
    (φ.law_compl_spectrum _) (fun k ↦ .of_forall fun n ↦ integrable_spectralMeasure _ _ _)
    fun k ↦ Filter.tendsto_ofReal_iff.mp ?_
  have hk := hstar.tendsto_starDistribution (p ^ k)
  rw [starDistribution_apply, map_pow] at hk
  rw [ProbabilityMeasure.coe_mk, φ.ofReal_integral_pow_law ha]
  refine hk.congr fun n ↦ ?_
  simpa only [Nat.cast_add, Nat.cast_one, starDistribution_apply, map_pow, LinearMap.smul_apply,
    traceLinearMap_apply, smul_eq_mul, Fintype.card_fin, Complex.coe_algebraMap] using
    (ofReal_integral_pow_spectralMeasure (𝕜 := ℂ) _
      (hp.map (StarPolynomial.lift fun a ↦ wignerMatrix (ξ a) (η a) (n + 1) ω)).isHermitian k).symm

end TauCeti
