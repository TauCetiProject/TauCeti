/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.TraceWord.Connected
public import TauCeti.Probability.RandomMatrix.MomentBounds
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Function.L1Space.Integrable
import TauCeti.Probability.RandomMatrix.Wigner.Trace.Integrability

/-!
# Connected two-trace expansion and covariance bounds for Wigner words

Let `Hₙ⁽ᵃ⁾ = wignerMatrix (ξ a) (η a) n`, for `a : κ`, be Wigner matrices whose corner entries are
jointly independent across all indices `a`, with centered off-diagonal coordinates. For words
`c₁ : Fin k₁ → κ` and `c₂ : Fin k₂ → κ`, let `W₁ = Hₙ⁽ᶜ¹⁰⁾ ⋯ Hₙ⁽ᶜ¹⁽ᵏ¹⁻¹⁾⁾` and `W₂` be the
corresponding products. Expanding `E[tr W₁ tr W₂] - E[tr W₁] E[tr W₂]` into pairs of closed walks
`(w₁, w₂)` eliminates two classes of pairs:

* pairs whose unordered cyclic edge sets are disjoint decouple by independence
  (`TauCeti.integral_prod_mul_prod_wignerMatrix_family_apply_of_disjoint`), so
  `E[P₁ P₂] = E[P₁] E[P₂]`;
* pairs whose combined unordered cyclic edge multiset on `Fin k₁ ⊕ Fin k₂` contains a nonloop edge
  traversed only once satisfy `E[P₁ P₂] = 0` and either `E[P₁] = 0` or `E[P₂] = 0`
  (`TauCeti.integral_prod_wignerMatrix_family_apply_eq_zero_of_ne`).

Every surviving pair shares at least one unordered cyclic edge and has no singleton nonloop
unordered cyclic edge across `Fin k₁ ⊕ Fin k₂`; the matrix indices only remove further pairs. By
`TauCeti.card_image_union_le_add_div_two_of_shared_edge_of_no_singleton_nonloop_edge`, such a pair
visits at most `(k₁ + k₂) / 2` vertices in total, hence there are at most
`n^((k₁ + k₂) / 2) * ((k₁ + k₂) / 2)^(k₁ + k₂)` surviving pairs. Under a uniform `(k₁ + k₂)`-th
absolute moment bound `B` on the `n × n` corners, each surviving pair contributes at most
`2 * (√n)⁻¹ ^ (k₁ + k₂) * B`, yielding an `O(n⁻²)` bound for normalized two-trace covariances,
without requiring diagonal centering. The conjugate of the trace of a word in Hermitian matrices is
the trace of the reversed word, so the mean-square fluctuation of a normalized trace word is a
covariance of this kind (`Matrix.star_trace_list_ofFn_prod_of_isHermitian`), and is `O(n⁻²)` as
well.

A single Wigner matrix is the family indexed by `Unit`, whose words are its powers; the
single-matrix statements are these specializations.

## Main results

* `TauCeti.integral_trace_list_ofFn_mul_trace_list_ofFn_sub_wignerMatrix` and
  `TauCeti.integral_trace_pow_mul_trace_pow_sub_wignerMatrix`: the connected two-trace expansion
  under off-diagonal centering, for words in a family and for powers of one matrix.
* `TauCeti.norm_inv_mul_inv_mul_integral_trace_list_ofFn_mul_sub_wignerMatrix_le` and
  `TauCeti.norm_integral_inv_mul_trace_list_ofFn_wignerMatrix_sub_mul_le`, with the single-matrix
  forms `TauCeti.norm_inv_mul_inv_mul_integral_trace_pow_mul_sub_wignerMatrix_le` and
  `TauCeti.norm_integral_inv_mul_trace_pow_wignerMatrix_sub_mul_le`: quantitative `O(n⁻²)`
  bounds on normalized two-trace covariances for all `k₁, k₂, n : ℕ`.
* `TauCeti.integral_norm_inv_mul_trace_list_ofFn_wignerMatrix_sub_sq_le`,
  `TauCeti.integral_norm_inv_mul_trace_pow_wignerMatrix_sub_sq_le` and
  `TauCeti.tendsto_integral_norm_inv_mul_trace_pow_wignerMatrix_sub_sq`: `O(n⁻²)` mean-square
  concentration of normalized trace words and of normalized Wigner traces, the latter including
  on varying probability spaces.

## References

* G. W. Anderson, A. Guionnet, O. Zeitouni, *An Introduction to Random Matrices*, Cambridge
  University Press (2010), §2.1.4, Lemma 2.1.7, and §5.4.1.
* T. Tao, *Topics in Random Matrix Theory*, Graduate Studies in Mathematics 132, AMS (2012),
  §2.3.4.
-/

public section

open MeasureTheory ProbabilityTheory Matrix Finset Filter
open scoped Topology

namespace TauCeti

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

section Family

variable {κ : Type*} {ξ : κ → StrictUpper → Ω → ℂ} {η : κ → ℕ → Ω → ℝ}

section ConnectedExpansion

private theorem integral_prod_mul_prod_sub_eq_zero_of_not_connected {k₁ k₂ n : ℕ}
    (hξm : ∀ a, ∀ ij : StrictUpper, ij.val.2 < n → AEMeasurable (ξ a ij) P)
    (hηm : ∀ a, ∀ i < n, AEMeasurable (η a i) P)
    (hindep : iIndepFun
      (fun r : κ × ({ij : StrictUpper // ij.val.2 < n} ⊕ {i : ℕ // i < n}) ↦
        Sum.elim (fun ij ↦ ξ r.1 ij.val) (fun i ω ↦ (η r.1 i.val ω : ℂ)) r.2) P)
    (hξzero : ∀ a, ∀ ij : StrictUpper, ij.val.2 < n → ∫ ω, ξ a ij ω ∂P = 0)
    (c₁ : Fin k₁ → κ) (c₂ : Fin k₂ → κ) (w₁ : Fin k₁ → Fin n) (w₂ : Fin k₂ → Fin n)
    (hnot : ¬ ((∃ i j, s(w₁ i, w₁ (finRotate k₁ i)) = s(w₂ j, w₂ (finRotate k₂ j))) ∧
      ∀ t : Fin k₁ ⊕ Fin k₂,
        Sum.elim w₁ w₂ t ≠
          Sum.elim (fun i ↦ w₁ (finRotate k₁ i)) (fun j ↦ w₂ (finRotate k₂ j)) t →
          ∃ t' ≠ t,
            Sum.elim (fun i ↦ s(w₁ i, w₁ (finRotate k₁ i)))
              (fun j ↦ s(w₂ j, w₂ (finRotate k₂ j))) t' =
            Sum.elim (fun i ↦ s(w₁ i, w₁ (finRotate k₁ i)))
              (fun j ↦ s(w₂ j, w₂ (finRotate k₂ j))) t)) :
    (∫ ω, (∏ i, wignerMatrix (ξ (c₁ i)) (η (c₁ i)) n ω (w₁ i) (w₁ (finRotate k₁ i))) *
        (∏ j, wignerMatrix (ξ (c₂ j)) (η (c₂ j)) n ω (w₂ j) (w₂ (finRotate k₂ j))) ∂P) -
      (∫ ω, ∏ i, wignerMatrix (ξ (c₁ i)) (η (c₁ i)) n ω (w₁ i) (w₁ (finRotate k₁ i)) ∂P) *
        ∫ ω, ∏ j, wignerMatrix (ξ (c₂ j)) (η (c₂ j)) n ω (w₂ j) (w₂ (finRotate k₂ j)) ∂P = 0 := by
  by_cases hshare : ∃ i j, s(w₁ i, w₁ (finRotate k₁ i)) = s(w₂ j, w₂ (finRotate k₂ j))
  · let c : Fin k₁ ⊕ Fin k₂ → κ := Sum.elim c₁ c₂
    let u : Fin k₁ ⊕ Fin k₂ → Fin n := Sum.elim w₁ w₂
    let v : Fin k₁ ⊕ Fin k₂ → Fin n :=
      Sum.elim (fun i ↦ w₁ (finRotate k₁ i)) (fun j ↦ w₂ (finRotate k₂ j))
    have hsingle : ∃ t : Fin k₁ ⊕ Fin k₂, u t ≠ v t ∧ ∀ t',
        Sum.elim (fun i ↦ s(w₁ i, w₁ (finRotate k₁ i)))
          (fun j ↦ s(w₂ j, w₂ (finRotate k₂ j))) t' =
        Sum.elim (fun i ↦ s(w₁ i, w₁ (finRotate k₁ i)))
          (fun j ↦ s(w₂ j, w₂ (finRotate k₂ j))) t → t' = t := by
      by_contra! h
      exact hnot ⟨hshare, fun t hne ↦ let ⟨t', heq, htne⟩ := h t hne; ⟨t', htne, heq⟩⟩
    obtain ⟨t, hne, ht⟩ := hsingle
    have huv (s : Fin k₁ ⊕ Fin k₂) : s(u s, v s) =
        Sum.elim (fun i ↦ s(w₁ i, w₁ (finRotate k₁ i)))
          (fun j ↦ s(w₂ j, w₂ (finRotate k₂ j))) s := by cases s <;> rfl
    have hprod_zero : ∫ ω, (∏ i, wignerMatrix (ξ (c₁ i)) (η (c₁ i)) n ω (w₁ i)
        (w₁ (finRotate k₁ i))) *
        (∏ j, wignerMatrix (ξ (c₂ j)) (η (c₂ j)) n ω (w₂ j) (w₂ (finRotate k₂ j))) ∂P = 0 := by
      have hcomb (ω : Ω) : (∏ i, wignerMatrix (ξ (c₁ i)) (η (c₁ i)) n ω (w₁ i)
          (w₁ (finRotate k₁ i))) *
          (∏ j, wignerMatrix (ξ (c₂ j)) (η (c₂ j)) n ω (w₂ j) (w₂ (finRotate k₂ j))) =
          ∏ s, wignerMatrix (ξ (c s)) (η (c s)) n ω (u s) (v s) := by
        simp [Fintype.prod_sum_type, c, u, v]
      simp_rw [hcomb]
      exact integral_prod_wignerMatrix_family_apply_eq_zero_of_ne hξm hηm hindep hξzero c u v hne
        fun s _ hs ↦ ht s (by simpa only [huv] using hs)
    have hfac_zero : (∫ ω, ∏ i, wignerMatrix (ξ (c₁ i)) (η (c₁ i)) n ω (w₁ i)
        (w₁ (finRotate k₁ i)) ∂P) *
        ∫ ω, ∏ j, wignerMatrix (ξ (c₂ j)) (η (c₂ j)) n ω (w₂ j) (w₂ (finRotate k₂ j)) ∂P = 0 := by
      cases t with
      | inl i =>
        rw [integral_prod_wignerMatrix_family_apply_eq_zero_of_ne hξm hηm hindep hξzero c₁ w₁
          (fun i ↦ w₁ (finRotate k₁ i)) (t := i) (by simpa [u, v] using hne)
          fun i' _ hi' ↦ Sum.inl.inj (ht (.inl i') hi'), zero_mul]
      | inr j =>
        rw [integral_prod_wignerMatrix_family_apply_eq_zero_of_ne hξm hηm hindep hξzero c₂ w₂
          (fun j ↦ w₂ (finRotate k₂ j)) (t := j) (by simpa [u, v] using hne)
          fun j' _ hj' ↦ Sum.inr.inj (ht (.inr j') hj'), mul_zero]
    rw [hprod_zero, hfac_zero, sub_zero]
  · exact sub_eq_zero.mpr (integral_prod_mul_prod_wignerMatrix_family_apply_of_disjoint
      hξm hηm hindep c₁ w₁ (fun i ↦ w₁ (finRotate k₁ i)) c₂ w₂ (fun j ↦ w₂ (finRotate k₂ j))
      fun i j _ hij ↦ hshare ⟨i, j, hij⟩)

/-- On a finite measure space, the product of the entries read along two closed walks in words of
a family of Wigner matrices is integrable when the corner entries lie in `L^(k₁ + k₂)`. -/
private theorem integrable_prod_mul_prod_wignerMatrix_family_apply [IsFiniteMeasure P]
    {k₁ k₂ n : ℕ}
    (hξp : ∀ a, ∀ ij : StrictUpper, ij.val.2 < n → MemLp (ξ a ij) (k₁ + k₂ : ℕ) P)
    (hηp : ∀ a, ∀ i < n, MemLp (η a i) (k₁ + k₂ : ℕ) P) (c₁ : Fin k₁ → κ) (c₂ : Fin k₂ → κ)
    (w₁ : Fin k₁ → Fin n) (w₂ : Fin k₂ → Fin n) :
    Integrable (fun ω ↦ (∏ i, wignerMatrix (ξ (c₁ i)) (η (c₁ i)) n ω (w₁ i) (w₁ (finRotate k₁ i))) *
      ∏ j, wignerMatrix (ξ (c₂ j)) (η (c₂ j)) n ω (w₂ j) (w₂ (finRotate k₂ j))) P := by
  have h := integrable_fun_prod_of_memLp_card (μ := P) (s := univ)
    (f := Sum.elim (fun i ω ↦ wignerMatrix (ξ (c₁ i)) (η (c₁ i)) n ω (w₁ i) (w₁ (finRotate k₁ i)))
      (fun j ω ↦ wignerMatrix (ξ (c₂ j)) (η (c₂ j)) n ω (w₂ j) (w₂ (finRotate k₂ j))))
    fun t _ ↦ by
      rw [card_univ, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
      cases t with
      | inl i => exact memLp_wignerMatrix_apply (hξp (c₁ i)) (hηp (c₁ i)) _ _
      | inr j => exact memLp_wignerMatrix_apply (hξp (c₂ j)) (hηp (c₂ j)) _ _
  simpa only [Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr] using h

/-- **Connected two-trace expansion of Wigner words.** For a family of Wigner matrices whose
corner entries of size `n` are jointly independent and in `L^(k₁ + k₂)`, with centered strictly
upper coordinates, subtracting the product of the expected traces of two words from the expected
product of their traces restricts the double walk sum to pairs `(w₁, w₂)` that share at least one
unordered cyclic edge and have no singleton nonloop unordered cyclic edge across
`Fin k₁ ⊕ Fin k₂`. -/
theorem integral_trace_list_ofFn_mul_trace_list_ofFn_sub_wignerMatrix {k₁ k₂ n : ℕ}
    (hindep : iIndepFun
      (fun r : κ × ({ij : StrictUpper // ij.val.2 < n} ⊕ {i : ℕ // i < n}) ↦
        Sum.elim (fun ij ↦ ξ r.1 ij.val) (fun i ω ↦ (η r.1 i.val ω : ℂ)) r.2) P)
    (hξzero : ∀ a, ∀ ij : StrictUpper, ij.val.2 < n → ∫ ω, ξ a ij ω ∂P = 0)
    (hξp : ∀ a, ∀ ij : StrictUpper, ij.val.2 < n → MemLp (ξ a ij) (k₁ + k₂ : ℕ) P)
    (hηp : ∀ a, ∀ i < n, MemLp (η a i) (k₁ + k₂ : ℕ) P) (c₁ : Fin k₁ → κ) (c₂ : Fin k₂ → κ) :
    (∫ ω, (List.ofFn fun i ↦ wignerMatrix (ξ (c₁ i)) (η (c₁ i)) n ω).prod.trace *
        (List.ofFn fun j ↦ wignerMatrix (ξ (c₂ j)) (η (c₂ j)) n ω).prod.trace ∂P) -
        (∫ ω, (List.ofFn fun i ↦ wignerMatrix (ξ (c₁ i)) (η (c₁ i)) n ω).prod.trace ∂P) *
          (∫ ω, (List.ofFn fun j ↦ wignerMatrix (ξ (c₂ j)) (η (c₂ j)) n ω).prod.trace ∂P) =
      ∑ p : (Fin k₁ → Fin n) × (Fin k₂ → Fin n) with
        (∃ i j, s(p.1 i, p.1 (finRotate k₁ i)) = s(p.2 j, p.2 (finRotate k₂ j))) ∧
          ∀ t : Fin k₁ ⊕ Fin k₂,
            Sum.elim p.1 p.2 t ≠
              Sum.elim (fun i ↦ p.1 (finRotate k₁ i)) (fun j ↦ p.2 (finRotate k₂ j)) t →
              ∃ t' ≠ t,
                Sum.elim (fun i ↦ s(p.1 i, p.1 (finRotate k₁ i)))
                  (fun j ↦ s(p.2 j, p.2 (finRotate k₂ j))) t' =
                Sum.elim (fun i ↦ s(p.1 i, p.1 (finRotate k₁ i)))
                  (fun j ↦ s(p.2 j, p.2 (finRotate k₂ j))) t,
        ((∫ ω, (∏ i, wignerMatrix (ξ (c₁ i)) (η (c₁ i)) n ω (p.1 i) (p.1 (finRotate k₁ i))) *
            (∏ j, wignerMatrix (ξ (c₂ j)) (η (c₂ j)) n ω (p.2 j) (p.2 (finRotate k₂ j))) ∂P) -
          (∫ ω, ∏ i, wignerMatrix (ξ (c₁ i)) (η (c₁ i)) n ω (p.1 i) (p.1 (finRotate k₁ i)) ∂P) *
            ∫ ω, ∏ j, wignerMatrix (ξ (c₂ j)) (η (c₂ j)) n ω (p.2 j)
              (p.2 (finRotate k₂ j)) ∂P) := by
  have := hindep.isProbabilityMeasure
  rcases eq_or_ne k₁ 0 with rfl | hk₁
  · simp [integral_const_mul]
  rcases eq_or_ne k₂ 0 with rfl | hk₂
  · simp [integral_mul_const]
  have : NeZero k₁ := ⟨hk₁⟩
  have : NeZero k₂ := ⟨hk₂⟩
  have hint {k : ℕ} (hk : k ≤ k₁ + k₂) (c : Fin k → κ) (w : Fin k → Fin n) :
      Integrable (fun ω ↦ ∏ t, wignerMatrix (ξ (c t)) (η (c t)) n ω (w t) (w (finRotate k t))) P :=
    integrable_fun_prod_of_memLp_card fun t _ ↦ by
      simpa using memLp_wignerMatrix_apply
        (fun ij hij ↦ (hξp (c t) ij hij).mono_exponent (by exact_mod_cast hk))
        (fun i hi ↦ (hηp (c t) i hi).mono_exponent (by exact_mod_cast hk)) (w t) (w (finRotate k t))
  simp_rw [trace_list_ofFn_prod]
  have hmul_sum (ω : Ω) :
      (∑ w₁ : Fin k₁ → Fin n, ∏ i, wignerMatrix (ξ (c₁ i)) (η (c₁ i)) n ω
          (w₁ i) (w₁ (finRotate k₁ i))) *
        (∑ w₂ : Fin k₂ → Fin n, ∏ j, wignerMatrix (ξ (c₂ j)) (η (c₂ j)) n ω
          (w₂ j) (w₂ (finRotate k₂ j))) =
      ∑ p : (Fin k₁ → Fin n) × (Fin k₂ → Fin n),
        (∏ i, wignerMatrix (ξ (c₁ i)) (η (c₁ i)) n ω (p.1 i) (p.1 (finRotate k₁ i))) *
          (∏ j, wignerMatrix (ξ (c₂ j)) (η (c₂ j)) n ω (p.2 j) (p.2 (finRotate k₂ j))) := by
    rw [Fintype.sum_prod_type, sum_mul_sum]
  have hmul_int :
      (∑ w₁ : Fin k₁ → Fin n, ∫ ω, ∏ i, wignerMatrix (ξ (c₁ i)) (η (c₁ i)) n ω
          (w₁ i) (w₁ (finRotate k₁ i)) ∂P) *
        (∑ w₂ : Fin k₂ → Fin n, ∫ ω, ∏ j, wignerMatrix (ξ (c₂ j)) (η (c₂ j)) n ω
          (w₂ j) (w₂ (finRotate k₂ j)) ∂P) =
      ∑ p : (Fin k₁ → Fin n) × (Fin k₂ → Fin n),
        (∫ ω, ∏ i, wignerMatrix (ξ (c₁ i)) (η (c₁ i)) n ω (p.1 i) (p.1 (finRotate k₁ i)) ∂P) *
          ∫ ω, ∏ j, wignerMatrix (ξ (c₂ j)) (η (c₂ j)) n ω (p.2 j) (p.2 (finRotate k₂ j)) ∂P := by
    rw [Fintype.sum_prod_type, sum_mul_sum]
  simp_rw [hmul_sum]
  rw [integral_finsetSum _ fun p _ ↦
      integrable_prod_mul_prod_wignerMatrix_family_apply hξp hηp c₁ c₂ p.1 p.2,
    integral_finsetSum _ fun w₁ _ ↦ hint (Nat.le_add_right k₁ k₂) c₁ w₁,
    integral_finsetSum _ fun w₂ _ ↦ hint (Nat.le_add_left k₂ k₁) c₂ w₂,
    hmul_int, ← sum_sub_distrib]
  symm
  apply sum_filter_of_ne
  intro p _ hp
  by_contra hnot
  exact hp (integral_prod_mul_prod_sub_eq_zero_of_not_connected
    (fun a ij hij ↦ (hξp a ij hij).aestronglyMeasurable.aemeasurable)
    (fun a i hi ↦ (hηp a i hi).aestronglyMeasurable.aemeasurable)
    hindep hξzero c₁ c₂ p.1 p.2 hnot)

end ConnectedExpansion

section MomentBounds

/-- On a probability space, a uniform `(card ι₁ + card ι₂)`-th absolute moment bound `B` on the
`n × n` corners of a family of Wigner arrays controls the product of two expected products of
entries of the matrices of the family, indexed by `ι₁` and `ι₂` (`Nonempty (ι₁ ⊕ ι₂)`), without
independence or centering. -/
theorem norm_integral_prod_wignerMatrix_family_apply_mul_integral_prod_le
    [IsProbabilityMeasure P] {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] [Nonempty (ι₁ ⊕ ι₂)]
    {n : ℕ} {B : ℝ}
    (hξp : ∀ a, ∀ ij : StrictUpper, ij.val.2 < n →
      MemLp (ξ a ij) (Fintype.card ι₁ + Fintype.card ι₂ : ℕ) P)
    (hηp : ∀ a, ∀ i < n, MemLp (η a i) (Fintype.card ι₁ + Fintype.card ι₂ : ℕ) P)
    (hξ : ∀ a, ∀ ij : StrictUpper, ij.val.2 < n →
      ∫ ω, ‖ξ a ij ω‖ ^ (Fintype.card ι₁ + Fintype.card ι₂) ∂P ≤ B)
    (hη : ∀ a, ∀ i < n, ∫ ω, ‖η a i ω‖ ^ (Fintype.card ι₁ + Fintype.card ι₂) ∂P ≤ B)
    (c₁ : ι₁ → κ) (u₁ v₁ : ι₁ → Fin n) (c₂ : ι₂ → κ) (u₂ v₂ : ι₂ → Fin n) :
    ‖(∫ ω, ∏ s, wignerMatrix (ξ (c₁ s)) (η (c₁ s)) n ω (u₁ s) (v₁ s) ∂P) *
        ∫ ω, ∏ t, wignerMatrix (ξ (c₂ t)) (η (c₂ t)) n ω (u₂ t) (v₂ t) ∂P‖ ≤
      (Real.sqrt n)⁻¹ ^ (Fintype.card ι₁ + Fintype.card ι₂) * B := by
  set K := Fintype.card ι₁ + Fintype.card ι₂
  let F : ι₁ ⊕ ι₂ → Ω × Ω → ℂ := fun x z ↦
    match x with
    | .inl s => wignerMatrix (ξ (c₁ s)) (η (c₁ s)) n z.1 (u₁ s) (v₁ s)
    | .inr t => wignerMatrix (ξ (c₂ t)) (η (c₂ t)) n z.2 (u₂ t) (v₂ t)
  have hprod : (∫ ω, ∏ s, wignerMatrix (ξ (c₁ s)) (η (c₁ s)) n ω (u₁ s) (v₁ s) ∂P) *
      (∫ ω, ∏ t, wignerMatrix (ξ (c₂ t)) (η (c₂ t)) n ω (u₂ t) (v₂ t) ∂P) =
      ∫ z, ∏ x, F x z ∂P.prod P := by
    rw [← integral_prod_mul]
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    simp [F, Fintype.prod_sum_type]
  have hcard : Fintype.card (ι₁ ⊕ ι₂) = K := Fintype.card_sum
  have hK_ne : (K : ℝ) ≠ 0 := by
    rw [← hcard]
    exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hint (x : ι₁ ⊕ ι₂) : Integrable (fun z ↦ ‖F x z‖ ^ K) (P.prod P) := by
    have hK0 : K ≠ 0 := by rw [← hcard]; exact Fintype.card_ne_zero
    cases x with
    | inl s =>
      exact ((memLp_wignerMatrix_apply (hξp (c₁ s)) (hηp (c₁ s)) (u₁ s)
        (v₁ s)).integrable_norm_pow hK0).comp_fst P
    | inr t =>
      exact ((memLp_wignerMatrix_apply (hξp (c₂ t)) (hηp (c₂ t)) (u₂ t)
        (v₂ t)).integrable_norm_pow hK0).comp_snd P
  have hmom (x : ι₁ ⊕ ι₂) : ∫ z, ‖F x z‖ ^ K ∂P.prod P ≤ (Real.sqrt n)⁻¹ ^ K * B := by
    cases x with
    | inl s =>
      simpa [F, integral_fun_fst
        (fun ω ↦ ‖wignerMatrix (ξ (c₁ s)) (η (c₁ s)) n ω (u₁ s) (v₁ s)‖ ^ K)] using
        integral_norm_wignerMatrix_apply_pow_le (hξ (c₁ s)) (hη (c₁ s)) (u₁ s) (v₁ s)
    | inr t =>
      simpa [F, integral_fun_snd
        (fun ω ↦ ‖wignerMatrix (ξ (c₂ t)) (η (c₂ t)) n ω (u₂ t) (v₂ t)‖ ^ K)] using
        integral_norm_wignerMatrix_apply_pow_le (hξ (c₂ t)) (hη (c₂ t)) (u₂ t) (v₂ t)
  rw [hprod]
  calc
    ‖∫ z, ∏ x, F x z ∂P.prod P‖ ≤
        (K : ℝ)⁻¹ * ∑ x, ∫ z, ‖F x z‖ ^ K ∂P.prod P := by
      simpa [hcard] using norm_integral_prod_le_inv_card_mul_sum_integral_norm_pow F univ_nonempty
        (fun x _ ↦ by simpa [hcard] using hint x)
    _ ≤ (K : ℝ)⁻¹ * ∑ _x : ι₁ ⊕ ι₂, (Real.sqrt n)⁻¹ ^ K * B := by
      gcongr with x
      exact hmom x
    _ = (Real.sqrt n)⁻¹ ^ K * B := by simp [hcard, hK_ne]

private theorem norm_integral_prod_mul_prod_sub_wignerMatrix_le [IsProbabilityMeasure P]
    {k₁ k₂ n : ℕ} [Nonempty (Fin k₁ ⊕ Fin k₂)] {B : ℝ}
    (hξp : ∀ a, ∀ ij : StrictUpper, ij.val.2 < n → MemLp (ξ a ij) (k₁ + k₂ : ℕ) P)
    (hηp : ∀ a, ∀ i < n, MemLp (η a i) (k₁ + k₂ : ℕ) P)
    (hξ : ∀ a, ∀ ij : StrictUpper, ij.val.2 < n → ∫ ω, ‖ξ a ij ω‖ ^ (k₁ + k₂) ∂P ≤ B)
    (hη : ∀ a, ∀ i < n, ∫ ω, ‖η a i ω‖ ^ (k₁ + k₂) ∂P ≤ B) (c₁ : Fin k₁ → κ) (c₂ : Fin k₂ → κ)
    (p : (Fin k₁ → Fin n) × (Fin k₂ → Fin n)) :
    ‖(∫ ω, (∏ i, wignerMatrix (ξ (c₁ i)) (η (c₁ i)) n ω (p.1 i) (p.1 (finRotate k₁ i))) *
          (∏ j, wignerMatrix (ξ (c₂ j)) (η (c₂ j)) n ω (p.2 j) (p.2 (finRotate k₂ j))) ∂P) -
        (∫ ω, ∏ i, wignerMatrix (ξ (c₁ i)) (η (c₁ i)) n ω (p.1 i) (p.1 (finRotate k₁ i)) ∂P) *
          ∫ ω, ∏ j, wignerMatrix (ξ (c₂ j)) (η (c₂ j)) n ω (p.2 j) (p.2 (finRotate k₂ j)) ∂P‖ ≤
      2 * ((Real.sqrt n)⁻¹ ^ (k₁ + k₂) * B) := by
  have h1 : ‖∫ ω, (∏ i, wignerMatrix (ξ (c₁ i)) (η (c₁ i)) n ω (p.1 i) (p.1 (finRotate k₁ i))) *
      (∏ j, wignerMatrix (ξ (c₂ j)) (η (c₂ j)) n ω (p.2 j) (p.2 (finRotate k₂ j))) ∂P‖ ≤
      (Real.sqrt n)⁻¹ ^ (k₁ + k₂) * B := by
    have h := norm_integral_prod_wignerMatrix_family_apply_le (ι := Fin k₁ ⊕ Fin k₂)
      (fun a ij hij ↦ by simpa [Fintype.card_sum] using hξp a ij hij)
      (fun a i hi ↦ by simpa [Fintype.card_sum] using hηp a i hi)
      (fun a ij hij ↦ by simpa [Fintype.card_sum] using hξ a ij hij)
      (fun a i hi ↦ by simpa [Fintype.card_sum] using hη a i hi)
      (Sum.elim c₁ c₂) (Sum.elim p.1 p.2) (Sum.elim (p.1 ∘ finRotate k₁) (p.2 ∘ finRotate k₂))
    simpa only [Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, Function.comp_apply,
      Fintype.card_sum, Fintype.card_fin] using h
  have h2 : ‖(∫ ω, ∏ i, wignerMatrix (ξ (c₁ i)) (η (c₁ i)) n ω (p.1 i) (p.1 (finRotate k₁ i)) ∂P) *
      ∫ ω, ∏ j, wignerMatrix (ξ (c₂ j)) (η (c₂ j)) n ω (p.2 j) (p.2 (finRotate k₂ j)) ∂P‖ ≤
      (Real.sqrt n)⁻¹ ^ (k₁ + k₂) * B := by
    simpa using norm_integral_prod_wignerMatrix_family_apply_mul_integral_prod_le
      (by simpa using hξp) (by simpa using hηp) (by simpa using hξ) (by simpa using hη)
      c₁ p.1 (fun i ↦ p.1 (finRotate k₁ i)) c₂ p.2 (fun j ↦ p.2 (finRotate k₂ j))
  exact (norm_sub_le _ _).trans (by linarith)

/-- **Normalized two-trace covariance bound for Wigner words (uncentered difference form).** For a
nonempty index type `κ`, under jointly independent entries in the `n × n` corners in
`L^(k₁ + k₂)` with centered strictly upper coordinates and `(k₁ + k₂)`-th absolute moments
bounded by `B`, the covariance of the normalized traces `(n : ℂ)⁻¹ * tr W₁` and
`(n : ℂ)⁻¹ * tr W₂` of two words has norm at most `2 * ((k₁ + k₂) / 2)^(k₁ + k₂) * B / n²` for
all `k₁, k₂, n : ℕ`. -/
theorem norm_inv_mul_inv_mul_integral_trace_list_ofFn_mul_sub_wignerMatrix_le [Nonempty κ]
    {k₁ k₂ n : ℕ} {B : ℝ}
    (hindep : iIndepFun
      (fun r : κ × ({ij : StrictUpper // ij.val.2 < n} ⊕ {i : ℕ // i < n}) ↦
        Sum.elim (fun ij ↦ ξ r.1 ij.val) (fun i ω ↦ (η r.1 i.val ω : ℂ)) r.2) P)
    (hξzero : ∀ a, ∀ ij : StrictUpper, ij.val.2 < n → ∫ ω, ξ a ij ω ∂P = 0)
    (hξp : ∀ a, ∀ ij : StrictUpper, ij.val.2 < n → MemLp (ξ a ij) (k₁ + k₂ : ℕ) P)
    (hηp : ∀ a, ∀ i < n, MemLp (η a i) (k₁ + k₂ : ℕ) P)
    (hξ : ∀ a, ∀ ij : StrictUpper, ij.val.2 < n → ∫ ω, ‖ξ a ij ω‖ ^ (k₁ + k₂) ∂P ≤ B)
    (hη : ∀ a, ∀ i < n, ∫ ω, ‖η a i ω‖ ^ (k₁ + k₂) ∂P ≤ B) (c₁ : Fin k₁ → κ) (c₂ : Fin k₂ → κ) :
    ‖(n : ℂ)⁻¹ * (n : ℂ)⁻¹ *
        ((∫ ω, (List.ofFn fun i ↦ wignerMatrix (ξ (c₁ i)) (η (c₁ i)) n ω).prod.trace *
            (List.ofFn fun j ↦ wignerMatrix (ξ (c₂ j)) (η (c₂ j)) n ω).prod.trace ∂P) -
          (∫ ω, (List.ofFn fun i ↦ wignerMatrix (ξ (c₁ i)) (η (c₁ i)) n ω).prod.trace ∂P) *
            ∫ ω, (List.ofFn fun j ↦ wignerMatrix (ξ (c₂ j)) (η (c₂ j)) n ω).prod.trace ∂P)‖ ≤
      2 * ((((k₁ + k₂) / 2 : ℕ) : ℝ) ^ (k₁ + k₂)) * B / (n : ℝ) ^ 2 := by
  have := hindep.isProbabilityMeasure
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have hB : 0 ≤ B :=
    (integral_nonneg fun ω ↦ pow_nonneg (norm_nonneg (η (Classical.arbitrary κ) 0 ω)) _).trans
      (hη _ 0 (Nat.pos_of_ne_zero hn))
  have hpow : (n : ℝ) ^ ((k₁ + k₂) / 2) * (Real.sqrt n)⁻¹ ^ (k₁ + k₂) ≤ 1 := by
    have hinv : (Real.sqrt n)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (by exact_mod_cast Nat.pos_of_ne_zero hn))
    conv_lhs => enter [2, 2]; rw [← Nat.div_add_mod (k₁ + k₂) 2]
    rw [pow_add, ← mul_assoc, inv_pow, pow_mul, Real.sq_sqrt (Nat.cast_nonneg n),
      mul_inv_cancel₀ (pow_ne_zero _ (by positivity)), one_mul]
    rcases Nat.mod_two_eq_zero_or_one (k₁ + k₂) with h | h
    · simp [h]
    · simpa [h] using hinv
  set S : Finset ((Fin k₁ → Fin n) × (Fin k₂ → Fin n)) :=
    {p | (∃ i j, s(p.1 i, p.1 (finRotate k₁ i)) = s(p.2 j, p.2 (finRotate k₂ j))) ∧
          ∀ t : Fin k₁ ⊕ Fin k₂,
            Sum.elim p.1 p.2 t ≠
              Sum.elim (fun i ↦ p.1 (finRotate k₁ i)) (fun j ↦ p.2 (finRotate k₂ j)) t →
              ∃ t' ≠ t,
                Sum.elim (fun i ↦ s(p.1 i, p.1 (finRotate k₁ i)))
                  (fun j ↦ s(p.2 j, p.2 (finRotate k₂ j))) t' =
                Sum.elim (fun i ↦ s(p.1 i, p.1 (finRotate k₁ i)))
                  (fun j ↦ s(p.2 j, p.2 (finRotate k₂ j))) t}
  have hcard : #S ≤ n ^ ((k₁ + k₂) / 2) * ((k₁ + k₂) / 2) ^ (k₁ + k₂) := by
    simpa [S] using
      card_filter_shared_edge_and_no_singleton_nonloop_edge_le (β := Fin n) k₁ k₂
  rw [integral_trace_list_ofFn_mul_trace_list_ofFn_sub_wignerMatrix hindep hξzero hξp hηp c₁ c₂,
    norm_mul, norm_mul, norm_inv, Complex.norm_natCast]
  calc
    (n : ℝ)⁻¹ * (n : ℝ)⁻¹ * ‖∑ p ∈ S, _‖
      ≤ (n : ℝ)⁻¹ * (n : ℝ)⁻¹ * (#S * (2 * ((Real.sqrt n)⁻¹ ^ (k₁ + k₂) * B))) := by
        gcongr
        exact (norm_sum_le S _).trans ((sum_le_sum fun p hp ↦ by
          obtain ⟨-, ⟨i₀, -⟩, -⟩ := mem_filter.mp hp
          have : Nonempty (Fin k₁ ⊕ Fin k₂) := ⟨.inl i₀⟩
          exact norm_integral_prod_mul_prod_sub_wignerMatrix_le hξp hηp hξ hη c₁ c₂ p).trans
          (by simp))
    _ ≤ (n : ℝ)⁻¹ * (n : ℝ)⁻¹ *
        ((n ^ ((k₁ + k₂) / 2) * ((k₁ + k₂) / 2) ^ (k₁ + k₂) : ℕ) *
          (2 * ((Real.sqrt n)⁻¹ ^ (k₁ + k₂) * B))) := by gcongr
    _ = (2 * ((((k₁ + k₂) / 2 : ℕ) : ℝ) ^ (k₁ + k₂)) * B / (n : ℝ) ^ 2) *
        ((n : ℝ) ^ ((k₁ + k₂) / 2) * (Real.sqrt n)⁻¹ ^ (k₁ + k₂)) := by
        push_cast; have : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn; field_simp
    _ ≤ 2 * ((((k₁ + k₂) / 2 : ℕ) : ℝ) ^ (k₁ + k₂)) * B / (n : ℝ) ^ 2 :=
        mul_le_of_le_one_right (by positivity) hpow

private theorem integrable_trace_list_ofFn_mul_trace_list_ofFn_wignerMatrix [IsFiniteMeasure P]
    {k₁ k₂ n : ℕ}
    (hξp : ∀ a, ∀ ij : StrictUpper, ij.val.2 < n → MemLp (ξ a ij) (k₁ + k₂ : ℕ) P)
    (hηp : ∀ a, ∀ i < n, MemLp (η a i) (k₁ + k₂ : ℕ) P) (c₁ : Fin k₁ → κ) (c₂ : Fin k₂ → κ) :
    Integrable (fun ω ↦ (List.ofFn fun i ↦ wignerMatrix (ξ (c₁ i)) (η (c₁ i)) n ω).prod.trace *
      (List.ofFn fun j ↦ wignerMatrix (ξ (c₂ j)) (η (c₂ j)) n ω).prod.trace) P := by
  rcases eq_or_ne k₁ 0 with rfl | hk₁
  · simp only [List.ofFn_zero, List.prod_nil, trace_one, Fintype.card_fin]
    exact (integrable_trace_list_ofFn_wignerMatrix (n := n) (fun _ ↦ inferInstance)
      (fun a ij hij ↦ by simpa using hξp a ij hij) (fun a i hi ↦ by simpa using hηp a i hi)
      c₂).const_mul _
  rcases eq_or_ne k₂ 0 with rfl | hk₂
  · simp only [List.ofFn_zero, List.prod_nil, trace_one, Fintype.card_fin]
    exact (integrable_trace_list_ofFn_wignerMatrix (n := n) (fun _ ↦ inferInstance)
      (fun a ij hij ↦ by simpa using hξp a ij hij) (fun a i hi ↦ by simpa using hηp a i hi)
      c₁).mul_const _
  have : NeZero k₁ := ⟨hk₁⟩
  have : NeZero k₂ := ⟨hk₂⟩
  have hprod (ω : Ω) : (List.ofFn fun i ↦ wignerMatrix (ξ (c₁ i)) (η (c₁ i)) n ω).prod.trace *
      (List.ofFn fun j ↦ wignerMatrix (ξ (c₂ j)) (η (c₂ j)) n ω).prod.trace =
      ∑ p : (Fin k₁ → Fin n) × (Fin k₂ → Fin n),
        (∏ i, wignerMatrix (ξ (c₁ i)) (η (c₁ i)) n ω (p.1 i) (p.1 (finRotate k₁ i))) *
          (∏ j, wignerMatrix (ξ (c₂ j)) (η (c₂ j)) n ω (p.2 j) (p.2 (finRotate k₂ j))) := by
    rw [trace_list_ofFn_prod, trace_list_ofFn_prod, sum_mul_sum, ← univ_product_univ,
      sum_product]
  simp_rw [hprod]
  exact integrable_finsetSum _ fun p _ ↦
    integrable_prod_mul_prod_wignerMatrix_family_apply hξp hηp c₁ c₂ p.1 p.2

/-- **Centered normalized two-trace covariance bound for Wigner words.** For a nonempty index type
`κ`, under jointly independent entries in the `n × n` corners in `L^(k₁ + k₂)` with centered
strictly upper coordinates and `(k₁ + k₂)`-th absolute moments bounded by `B`, the expected product
of the centered normalized traces of two words `W₁` and `W₂` has norm at most
`2 * ((k₁ + k₂) / 2)^(k₁ + k₂) * B / n²` for all `k₁, k₂, n : ℕ`. -/
theorem norm_integral_inv_mul_trace_list_ofFn_wignerMatrix_sub_mul_le [Nonempty κ]
    {k₁ k₂ n : ℕ} {B : ℝ}
    (hindep : iIndepFun
      (fun r : κ × ({ij : StrictUpper // ij.val.2 < n} ⊕ {i : ℕ // i < n}) ↦
        Sum.elim (fun ij ↦ ξ r.1 ij.val) (fun i ω ↦ (η r.1 i.val ω : ℂ)) r.2) P)
    (hξzero : ∀ a, ∀ ij : StrictUpper, ij.val.2 < n → ∫ ω, ξ a ij ω ∂P = 0)
    (hξp : ∀ a, ∀ ij : StrictUpper, ij.val.2 < n → MemLp (ξ a ij) (k₁ + k₂ : ℕ) P)
    (hηp : ∀ a, ∀ i < n, MemLp (η a i) (k₁ + k₂ : ℕ) P)
    (hξ : ∀ a, ∀ ij : StrictUpper, ij.val.2 < n → ∫ ω, ‖ξ a ij ω‖ ^ (k₁ + k₂) ∂P ≤ B)
    (hη : ∀ a, ∀ i < n, ∫ ω, ‖η a i ω‖ ^ (k₁ + k₂) ∂P ≤ B) (c₁ : Fin k₁ → κ) (c₂ : Fin k₂ → κ) :
    ‖∫ ω, (((n : ℂ)⁻¹ * (List.ofFn fun i ↦ wignerMatrix (ξ (c₁ i)) (η (c₁ i)) n ω).prod.trace -
        ∫ ω', (n : ℂ)⁻¹ *
          (List.ofFn fun i ↦ wignerMatrix (ξ (c₁ i)) (η (c₁ i)) n ω').prod.trace ∂P) *
        ((n : ℂ)⁻¹ * (List.ofFn fun j ↦ wignerMatrix (ξ (c₂ j)) (η (c₂ j)) n ω).prod.trace -
          ∫ ω', (n : ℂ)⁻¹ *
            (List.ofFn fun j ↦ wignerMatrix (ξ (c₂ j)) (η (c₂ j)) n ω').prod.trace ∂P)) ∂P‖ ≤
      2 * ((((k₁ + k₂) / 2 : ℕ) : ℝ) ^ (k₁ + k₂)) * B / (n : ℝ) ^ 2 := by
  have := hindep.isProbabilityMeasure
  set X₁ : Ω → ℂ := fun ω ↦
    (n : ℂ)⁻¹ * (List.ofFn fun i ↦ wignerMatrix (ξ (c₁ i)) (η (c₁ i)) n ω).prod.trace
  set X₂ : Ω → ℂ := fun ω ↦
    (n : ℂ)⁻¹ * (List.ofFn fun j ↦ wignerMatrix (ξ (c₂ j)) (η (c₂ j)) n ω).prod.trace
  have hint₁ : Integrable X₁ P :=
    (integrable_trace_list_ofFn_wignerMatrix (n := n) (fun _ ↦ inferInstance)
      (fun a ij hij ↦ (hξp a ij hij).mono_exponent (by exact_mod_cast Nat.le_add_right k₁ k₂))
      (fun a i hi ↦ (hηp a i hi).mono_exponent (by exact_mod_cast Nat.le_add_right k₁ k₂))
      c₁).const_mul _
  have hint₂ : Integrable X₂ P :=
    (integrable_trace_list_ofFn_wignerMatrix (n := n) (fun _ ↦ inferInstance)
      (fun a ij hij ↦ (hξp a ij hij).mono_exponent (by exact_mod_cast Nat.le_add_left k₂ k₁))
      (fun a i hi ↦ (hηp a i hi).mono_exponent (by exact_mod_cast Nat.le_add_left k₂ k₁))
      c₂).const_mul _
  have hint₁₂ : Integrable (fun ω ↦ X₁ ω * X₂ ω) P := by
    have h := (integrable_trace_list_ofFn_mul_trace_list_ofFn_wignerMatrix hξp hηp c₁ c₂).const_mul
      ((n : ℂ)⁻¹ * (n : ℂ)⁻¹)
    exact h.congr (.of_forall fun ω ↦ by dsimp [X₁, X₂]; ring)
  set μ₁ := ∫ ω', X₁ ω' ∂P
  set μ₂ := ∫ ω', X₂ ω' ∂P
  have hsub₁ : Integrable (fun ω ↦ X₁ ω * X₂ ω - X₁ ω * μ₂) P := hint₁₂.sub (hint₁.mul_const μ₂)
  have hsub₂ : Integrable (fun ω ↦ μ₁ * X₂ ω - μ₁ * μ₂) P :=
    (hint₂.const_mul μ₁).sub (integrable_const (μ₁ * μ₂))
  have hexpand : ∫ ω, (X₁ ω - μ₁) * (X₂ ω - μ₂) ∂P =
      (n : ℂ)⁻¹ * (n : ℂ)⁻¹ *
        ((∫ ω, (List.ofFn fun i ↦ wignerMatrix (ξ (c₁ i)) (η (c₁ i)) n ω).prod.trace *
            (List.ofFn fun j ↦ wignerMatrix (ξ (c₂ j)) (η (c₂ j)) n ω).prod.trace ∂P) -
          (∫ ω, (List.ofFn fun i ↦ wignerMatrix (ξ (c₁ i)) (η (c₁ i)) n ω).prod.trace ∂P) *
            ∫ ω, (List.ofFn fun j ↦ wignerMatrix (ξ (c₂ j)) (η (c₂ j)) n ω).prod.trace ∂P) := by
    simp_rw [sub_mul, mul_sub]
    rw [integral_sub hsub₁ hsub₂, integral_sub hint₁₂ (hint₁.mul_const μ₂),
      integral_sub (hint₂.const_mul μ₁) (integrable_const (μ₁ * μ₂)),
      integral_mul_const, integral_const_mul, integral_const, probReal_univ, one_smul]
    have h12 : ∫ ω, X₁ ω * X₂ ω ∂P =
        (n : ℂ)⁻¹ * (n : ℂ)⁻¹ *
          ∫ ω, (List.ofFn fun i ↦ wignerMatrix (ξ (c₁ i)) (η (c₁ i)) n ω).prod.trace *
            (List.ofFn fun j ↦ wignerMatrix (ξ (c₂ j)) (η (c₂ j)) n ω).prod.trace ∂P := by
      rw [← integral_const_mul]
      exact integral_congr_ae (.of_forall fun ω ↦ by dsimp [X₁, X₂]; ring)
    rw [h12]
    simp only [μ₁, μ₂, X₁, X₂, integral_const_mul]
    ring
  rw [hexpand]
  exact norm_inv_mul_inv_mul_integral_trace_list_ofFn_mul_sub_wignerMatrix_le
    hindep hξzero hξp hηp hξ hη c₁ c₂

/-- **Mean-square concentration of normalized Wigner trace words.** For a nonempty index type
`κ`, under jointly independent entries in the `n × n` corners in `L^(2k)` with centered strictly
upper coordinates and `2k`-th absolute moments bounded by `B`, the mean-square deviation of the
normalized trace of a word `c : Fin k → κ` from its expectation is at most `2 * k^(2k) * B / n²`
for every `k` and `n`. -/
theorem integral_norm_inv_mul_trace_list_ofFn_wignerMatrix_sub_sq_le [Nonempty κ] {k n : ℕ}
    {B : ℝ}
    (hindep : iIndepFun
      (fun r : κ × ({ij : StrictUpper // ij.val.2 < n} ⊕ {i : ℕ // i < n}) ↦
        Sum.elim (fun ij ↦ ξ r.1 ij.val) (fun i ω ↦ (η r.1 i.val ω : ℂ)) r.2) P)
    (hξzero : ∀ a, ∀ ij : StrictUpper, ij.val.2 < n → ∫ ω, ξ a ij ω ∂P = 0)
    (hξp : ∀ a, ∀ ij : StrictUpper, ij.val.2 < n → MemLp (ξ a ij) (2 * k : ℕ) P)
    (hηp : ∀ a, ∀ i < n, MemLp (η a i) (2 * k : ℕ) P)
    (hξ : ∀ a, ∀ ij : StrictUpper, ij.val.2 < n → ∫ ω, ‖ξ a ij ω‖ ^ (2 * k) ∂P ≤ B)
    (hη : ∀ a, ∀ i < n, ∫ ω, ‖η a i ω‖ ^ (2 * k) ∂P ≤ B) (c : Fin k → κ) :
    ∫ ω, ‖(n : ℂ)⁻¹ * (List.ofFn fun t ↦ wignerMatrix (ξ (c t)) (η (c t)) n ω).prod.trace -
        ∫ ω', (n : ℂ)⁻¹ *
          (List.ofFn fun t ↦ wignerMatrix (ξ (c t)) (η (c t)) n ω').prod.trace ∂P‖ ^ 2 ∂P ≤
      2 * (k : ℝ) ^ (2 * k) * B / (n : ℝ) ^ 2 := by
  -- The centered normalized trace of the reversed word is the conjugate of that of `c`.
  set X : Ω → ℂ := fun ω ↦
    (n : ℂ)⁻¹ * (List.ofFn fun t ↦ wignerMatrix (ξ (c t)) (η (c t)) n ω).prod.trace
  set Y : Ω → ℂ := fun ω ↦ (n : ℂ)⁻¹ *
    (List.ofFn fun t ↦ wignerMatrix (ξ (c (Fin.rev t))) (η (c (Fin.rev t))) n ω).prod.trace
  have hXY (ω : Ω) : starRingEnd ℂ (X ω) = Y ω := by
    simp only [X, Y, map_mul, map_inv₀, map_natCast, ← Complex.star_def,
      star_trace_list_ofFn_prod_of_isHermitian fun _ ↦ wignerMatrix_isHermitian _ _ ω n]
  have hmean : starRingEnd ℂ (∫ ω, X ω ∂P) = ∫ ω, Y ω ∂P := by
    rw [← integral_conj]
    simp_rw [hXY]
  have hsq (ω : Ω) : (X ω - ∫ ω', X ω' ∂P) * (Y ω - ∫ ω', Y ω' ∂P) =
      ((‖X ω - ∫ ω', X ω' ∂P‖ ^ 2 : ℝ) : ℂ) := by
    rw [← hXY ω, ← hmean, ← map_sub, Complex.ofReal_pow]
    exact Complex.mul_conj' _
  have h2k : k + k = 2 * k := (two_mul k).symm
  have hdiv : (k + k) / 2 = k := by omega
  have hcov := norm_integral_inv_mul_trace_list_ofFn_wignerMatrix_sub_mul_le
    hindep hξzero (k₁ := k) (k₂ := k)
    (by simpa only [h2k] using hξp) (by simpa only [h2k] using hηp)
    (by simpa only [h2k] using hξ) (by simpa only [h2k] using hη) c fun t ↦ c (Fin.rev t)
  rw [hdiv, h2k] at hcov
  have heq : ∫ ω, ‖X ω - ∫ ω', X ω' ∂P‖ ^ 2 ∂P =
      ‖∫ ω, (X ω - ∫ ω', X ω' ∂P) * (Y ω - ∫ ω', Y ω' ∂P) ∂P‖ := by
    simp_rw [hsq, integral_complex_ofReal, Complex.norm_real, Real.norm_eq_abs]
    exact (abs_of_nonneg (integral_nonneg fun ω ↦ sq_nonneg _)).symm
  rw [heq]
  exact hcov

end MomentBounds

end Family

variable {ξ : StrictUpper → Ω → ℂ} {η : ℕ → Ω → ℝ}

/-- **Connected two-trace expansion of Wigner moments.** For independent entries in the `n × n`
corner in `L^(k₁ + k₂)` with centered strictly upper coordinates, subtracting the product of
expected traces from the expected product of traces restricts the double walk sum to pairs
`(w₁, w₂)` that share at least one unordered cyclic edge and have no singleton nonloop unordered
cyclic edge across `Fin k₁ ⊕ Fin k₂`. -/
theorem integral_trace_pow_mul_trace_pow_sub_wignerMatrix {k₁ k₂ n : ℕ}
    (hindep : iIndepFun
      (fun r : {ij : StrictUpper // ij.val.2 < n} ⊕ {i : ℕ // i < n} ↦
        Sum.elim (fun ij ↦ ξ ij.val) (fun i ω ↦ (η i.val ω : ℂ)) r) P)
    (hξzero : ∀ ij : StrictUpper, ij.val.2 < n → ∫ ω, ξ ij ω ∂P = 0)
    (hξp : ∀ ij : StrictUpper, ij.val.2 < n → MemLp (ξ ij) (k₁ + k₂ : ℕ) P)
    (hηp : ∀ i < n, MemLp (η i) (k₁ + k₂ : ℕ) P) :
    (∫ ω, (wignerMatrix ξ η n ω ^ k₁).trace * (wignerMatrix ξ η n ω ^ k₂).trace ∂P) -
        (∫ ω, (wignerMatrix ξ η n ω ^ k₁).trace ∂P) *
          (∫ ω, (wignerMatrix ξ η n ω ^ k₂).trace ∂P) =
      ∑ p : (Fin k₁ → Fin n) × (Fin k₂ → Fin n) with
        (∃ i j, s(p.1 i, p.1 (finRotate k₁ i)) = s(p.2 j, p.2 (finRotate k₂ j))) ∧
          ∀ t : Fin k₁ ⊕ Fin k₂,
            Sum.elim p.1 p.2 t ≠
              Sum.elim (fun i ↦ p.1 (finRotate k₁ i)) (fun j ↦ p.2 (finRotate k₂ j)) t →
              ∃ t' ≠ t,
                Sum.elim (fun i ↦ s(p.1 i, p.1 (finRotate k₁ i)))
                  (fun j ↦ s(p.2 j, p.2 (finRotate k₂ j))) t' =
                Sum.elim (fun i ↦ s(p.1 i, p.1 (finRotate k₁ i)))
                  (fun j ↦ s(p.2 j, p.2 (finRotate k₂ j))) t,
        ((∫ ω, (∏ i, wignerMatrix ξ η n ω (p.1 i) (p.1 (finRotate k₁ i))) *
            (∏ j, wignerMatrix ξ η n ω (p.2 j) (p.2 (finRotate k₂ j))) ∂P) -
          (∫ ω, ∏ i, wignerMatrix ξ η n ω (p.1 i) (p.1 (finRotate k₁ i)) ∂P) *
            ∫ ω, ∏ j, wignerMatrix ξ η n ω (p.2 j) (p.2 (finRotate k₂ j)) ∂P) := by
  simpa only [List.ofFn_const, List.prod_replicate] using
    integral_trace_list_ofFn_mul_trace_list_ofFn_sub_wignerMatrix (ξ := fun _ : Unit ↦ ξ)
      (η := fun _ ↦ η) (iIndepFun_unit_family_of_iIndepFun hindep) (fun _ ↦ hξzero)
      (fun _ ↦ hξp) (fun _ ↦ hηp) (fun _ ↦ ()) (fun _ ↦ ())

/-- On a probability space, a uniform `(card ι₁ + card ι₂)`-th absolute moment bound `B` on the
`n × n` corner controls the product of two expected products of Wigner entries indexed by
`ι₁` and `ι₂` (`Nonempty (ι₁ ⊕ ι₂)`), without independence or centering. -/
theorem norm_integral_prod_wignerMatrix_apply_mul_integral_prod_le [IsProbabilityMeasure P]
    {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] [Nonempty (ι₁ ⊕ ι₂)] {n : ℕ} {B : ℝ}
    (hξp : ∀ ij : StrictUpper, ij.val.2 < n →
      MemLp (ξ ij) (Fintype.card ι₁ + Fintype.card ι₂ : ℕ) P)
    (hηp : ∀ i < n, MemLp (η i) (Fintype.card ι₁ + Fintype.card ι₂ : ℕ) P)
    (hξ : ∀ ij : StrictUpper, ij.val.2 < n →
      ∫ ω, ‖ξ ij ω‖ ^ (Fintype.card ι₁ + Fintype.card ι₂) ∂P ≤ B)
    (hη : ∀ i < n, ∫ ω, ‖η i ω‖ ^ (Fintype.card ι₁ + Fintype.card ι₂) ∂P ≤ B)
    (u₁ v₁ : ι₁ → Fin n) (u₂ v₂ : ι₂ → Fin n) :
    ‖(∫ ω, ∏ s, wignerMatrix ξ η n ω (u₁ s) (v₁ s) ∂P) *
        ∫ ω, ∏ t, wignerMatrix ξ η n ω (u₂ t) (v₂ t) ∂P‖ ≤
      (Real.sqrt n)⁻¹ ^ (Fintype.card ι₁ + Fintype.card ι₂) * B :=
  norm_integral_prod_wignerMatrix_family_apply_mul_integral_prod_le (ξ := fun _ : Unit ↦ ξ)
    (η := fun _ ↦ η) (fun _ ↦ hξp) (fun _ ↦ hηp) (fun _ ↦ hξ) (fun _ ↦ hη)
    (fun _ ↦ ()) u₁ v₁ (fun _ ↦ ()) u₂ v₂

/-- **Normalized two-trace covariance bound (uncentered difference form).** Under independent
entries in the `n × n` corner in `L^(k₁ + k₂)` with centered strictly upper coordinates and
`(k₁ + k₂)`-th absolute moments bounded by `B`, the covariance of the normalized traces
`(n : ℂ)⁻¹ * tr(Hₙ ^ k₁)` and `(n : ℂ)⁻¹ * tr(Hₙ ^ k₂)` has norm at most
`2 * ((k₁ + k₂) / 2)^(k₁ + k₂) * B / n²` for all `k₁, k₂, n : ℕ`. -/
theorem norm_inv_mul_inv_mul_integral_trace_pow_mul_sub_wignerMatrix_le {k₁ k₂ n : ℕ} {B : ℝ}
    (hindep : iIndepFun
      (fun r : {ij : StrictUpper // ij.val.2 < n} ⊕ {i : ℕ // i < n} ↦
        Sum.elim (fun ij ↦ ξ ij.val) (fun i ω ↦ (η i.val ω : ℂ)) r) P)
    (hξzero : ∀ ij : StrictUpper, ij.val.2 < n → ∫ ω, ξ ij ω ∂P = 0)
    (hξp : ∀ ij : StrictUpper, ij.val.2 < n → MemLp (ξ ij) (k₁ + k₂ : ℕ) P)
    (hηp : ∀ i < n, MemLp (η i) (k₁ + k₂ : ℕ) P)
    (hξ : ∀ ij : StrictUpper, ij.val.2 < n → ∫ ω, ‖ξ ij ω‖ ^ (k₁ + k₂) ∂P ≤ B)
    (hη : ∀ i < n, ∫ ω, ‖η i ω‖ ^ (k₁ + k₂) ∂P ≤ B) :
    ‖(n : ℂ)⁻¹ * (n : ℂ)⁻¹ *
        ((∫ ω, (wignerMatrix ξ η n ω ^ k₁).trace * (wignerMatrix ξ η n ω ^ k₂).trace ∂P) -
          (∫ ω, (wignerMatrix ξ η n ω ^ k₁).trace ∂P) *
            ∫ ω, (wignerMatrix ξ η n ω ^ k₂).trace ∂P)‖ ≤
      2 * ((((k₁ + k₂) / 2 : ℕ) : ℝ) ^ (k₁ + k₂)) * B / (n : ℝ) ^ 2 := by
  simpa only [List.ofFn_const, List.prod_replicate] using
    norm_inv_mul_inv_mul_integral_trace_list_ofFn_mul_sub_wignerMatrix_le (ξ := fun _ : Unit ↦ ξ)
      (η := fun _ ↦ η) (iIndepFun_unit_family_of_iIndepFun hindep) (fun _ ↦ hξzero)
      (fun _ ↦ hξp) (fun _ ↦ hηp) (fun _ ↦ hξ) (fun _ ↦ hη) (fun _ ↦ ()) (fun _ ↦ ())

/-- **Centered normalized two-trace covariance bound.** Under independent entries in the `n × n`
corner in `L^(k₁ + k₂)` with centered strictly upper coordinates and `(k₁ + k₂)`-th absolute
moments bounded by `B`, the expected product of centered normalized traces of `Hₙ ^ k₁` and
`Hₙ ^ k₂` has norm at most `2 * ((k₁ + k₂) / 2)^(k₁ + k₂) * B / n²` for all `k₁, k₂, n : ℕ`. -/
theorem norm_integral_inv_mul_trace_pow_wignerMatrix_sub_mul_le {k₁ k₂ n : ℕ} {B : ℝ}
    (hindep : iIndepFun
      (fun r : {ij : StrictUpper // ij.val.2 < n} ⊕ {i : ℕ // i < n} ↦
        Sum.elim (fun ij ↦ ξ ij.val) (fun i ω ↦ (η i.val ω : ℂ)) r) P)
    (hξzero : ∀ ij : StrictUpper, ij.val.2 < n → ∫ ω, ξ ij ω ∂P = 0)
    (hξp : ∀ ij : StrictUpper, ij.val.2 < n → MemLp (ξ ij) (k₁ + k₂ : ℕ) P)
    (hηp : ∀ i < n, MemLp (η i) (k₁ + k₂ : ℕ) P)
    (hξ : ∀ ij : StrictUpper, ij.val.2 < n → ∫ ω, ‖ξ ij ω‖ ^ (k₁ + k₂) ∂P ≤ B)
    (hη : ∀ i < n, ∫ ω, ‖η i ω‖ ^ (k₁ + k₂) ∂P ≤ B) :
    ‖∫ ω, (((n : ℂ)⁻¹ * (wignerMatrix ξ η n ω ^ k₁).trace -
          ∫ ω', (n : ℂ)⁻¹ * (wignerMatrix ξ η n ω' ^ k₁).trace ∂P) *
        ((n : ℂ)⁻¹ * (wignerMatrix ξ η n ω ^ k₂).trace -
          ∫ ω', (n : ℂ)⁻¹ * (wignerMatrix ξ η n ω' ^ k₂).trace ∂P)) ∂P‖ ≤
      2 * ((((k₁ + k₂) / 2 : ℕ) : ℝ) ^ (k₁ + k₂)) * B / (n : ℝ) ^ 2 := by
  simpa only [List.ofFn_const, List.prod_replicate] using
    norm_integral_inv_mul_trace_list_ofFn_wignerMatrix_sub_mul_le (ξ := fun _ : Unit ↦ ξ)
      (η := fun _ ↦ η) (iIndepFun_unit_family_of_iIndepFun hindep) (fun _ ↦ hξzero)
      (fun _ ↦ hξp) (fun _ ↦ hηp) (fun _ ↦ hξ) (fun _ ↦ hη) (fun _ ↦ ()) (fun _ ↦ ())

/-- **Mean-square concentration of normalized Wigner traces.** Under independent entries in the
`n × n` corner in `L^(2k)` with centered strictly upper coordinates and `2k`-th absolute moments
bounded by `B`, the mean-square deviation of the normalized `k`-th trace of `Hₙ` is at most
`2 * k^(2k) * B / n²` for every `k` and `n`. -/
theorem integral_norm_inv_mul_trace_pow_wignerMatrix_sub_sq_le {k n : ℕ} {B : ℝ}
    (hindep : iIndepFun
      (fun r : {ij : StrictUpper // ij.val.2 < n} ⊕ {i : ℕ // i < n} ↦
        Sum.elim (fun ij ↦ ξ ij.val) (fun i ω ↦ (η i.val ω : ℂ)) r) P)
    (hξzero : ∀ ij : StrictUpper, ij.val.2 < n → ∫ ω, ξ ij ω ∂P = 0)
    (hξp : ∀ ij : StrictUpper, ij.val.2 < n → MemLp (ξ ij) (2 * k : ℕ) P)
    (hηp : ∀ i < n, MemLp (η i) (2 * k : ℕ) P)
    (hξ : ∀ ij : StrictUpper, ij.val.2 < n → ∫ ω, ‖ξ ij ω‖ ^ (2 * k) ∂P ≤ B)
    (hη : ∀ i < n, ∫ ω, ‖η i ω‖ ^ (2 * k) ∂P ≤ B) :
    ∫ ω, ‖(n : ℂ)⁻¹ * (wignerMatrix ξ η n ω ^ k).trace -
        ∫ ω', (n : ℂ)⁻¹ * (wignerMatrix ξ η n ω' ^ k).trace ∂P‖ ^ 2 ∂P ≤
      2 * (k : ℝ) ^ (2 * k) * B / (n : ℝ) ^ 2 := by
  simpa only [List.ofFn_const, List.prod_replicate] using
    integral_norm_inv_mul_trace_list_ofFn_wignerMatrix_sub_sq_le (ξ := fun _ : Unit ↦ ξ)
      (η := fun _ ↦ η) (iIndepFun_unit_family_of_iIndepFun hindep) (fun _ ↦ hξzero)
      (fun _ ↦ hξp) (fun _ ↦ hηp) (fun _ ↦ hξ) (fun _ ↦ hη) (fun _ ↦ ())

/-- The mean-square fluctuation of the normalized `k`-th trace of a Wigner matrix tends to zero as
`n → ∞` under independent corner entries in `L^(2k)` with centered strictly upper coordinates and
uniformly bounded `2k`-th absolute moments, including for triangular arrays on varying probability
spaces. -/
theorem tendsto_integral_norm_inv_mul_trace_pow_wignerMatrix_sub_sq
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)}
    {ξ : (n : ℕ) → StrictUpper → Ω n → ℂ} {η : (n : ℕ) → ℕ → Ω n → ℝ} {k : ℕ} {B : ℝ}
    (hindep : ∀ n, iIndepFun
      (fun r : {ij : StrictUpper // ij.val.2 < n} ⊕ {i : ℕ // i < n} ↦
        Sum.elim (fun ij ↦ ξ n ij.val) (fun i ω ↦ (η n i.val ω : ℂ)) r) (P n))
    (hξzero : ∀ n (ij : StrictUpper), ij.val.2 < n → ∫ ω, ξ n ij ω ∂P n = 0)
    (hξp : ∀ n (ij : StrictUpper), ij.val.2 < n → MemLp (ξ n ij) (2 * k : ℕ) (P n))
    (hηp : ∀ n, ∀ i < n, MemLp (η n i) (2 * k : ℕ) (P n))
    (hξ : ∀ n (ij : StrictUpper), ij.val.2 < n → ∫ ω, ‖ξ n ij ω‖ ^ (2 * k) ∂P n ≤ B)
    (hη : ∀ n, ∀ i < n, ∫ ω, ‖η n i ω‖ ^ (2 * k) ∂P n ≤ B) :
    Tendsto (fun n : ℕ ↦ ∫ ω,
      ‖(n : ℂ)⁻¹ * (wignerMatrix (ξ n) (η n) n ω ^ k).trace -
        ∫ ω', (n : ℂ)⁻¹ * (wignerMatrix (ξ n) (η n) n ω' ^ k).trace ∂P n‖ ^ 2 ∂P n)
      atTop (𝓝 0) := by
  have hlim : Tendsto (fun n : ℕ ↦ 2 * (k : ℝ) ^ (2 * k) * B / (n : ℝ) ^ 2) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.div_atTop
      ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop)
  exact squeeze_zero (fun n ↦ integral_nonneg fun _ ↦ sq_nonneg _)
    (fun n ↦ integral_norm_inv_mul_trace_pow_wignerMatrix_sub_sq_le
      (hindep n) (hξzero n) (hξp n) (hηp n) (hξ n) (hη n)) hlim

end TauCeti
