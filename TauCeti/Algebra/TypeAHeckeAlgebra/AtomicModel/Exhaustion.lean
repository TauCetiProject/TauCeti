/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Order
public import Mathlib.Order.Sum.Order
public import TauCeti.Algebra.TypeAHeckeAlgebra.AtomicModel.Basic
public import TauCeti.Algebra.TypeAHeckeAlgebra.Star.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.Ring.Units
import TauCeti.Algebra.TypeAHeckeAlgebra.AtomicModel.L2.Trace
import TauCeti.Algebra.TypeAHeckeAlgebra.OcneanuTrace.Geometric
import TauCeti.Algebra.TypeAHeckeAlgebra.OcneanuTrace.Positive

/-!
# Atomic models of the positive Markov traces at real parameters

Let `q` be a real parameter with `Q = q ^ 2 ≠ 1`. Every positive Markov trace on the infinite
type-A Hecke algebra over `ℂ` is the restriction of a product state on words: there are a
countable linearly ordered alphabet of positive and negative letters and weights `p > 0` of total
mass `1` such that the trace of an element `x` on `n` strands is

`∑' w, p (w 1) * ⋯ * p (w n) * ⟨w, ρ(x) w⟩`,

where `ρ` is the signed checked representation on the words of length `n`
(`TauCeti.InfiniteTypeAHeckeAlgebra.exists_signedChecked_trace_eq_ocneanuTrace`).

By Wenzl's classification the projection parameter of a positive Markov trace is one of the
discrete values `a_d(Q)`, realized by `|d|` letters of one sign with geometric weights, or lies in a
closed interval. On the interval, put `s = q * z`, where `z` is the Markov parameter, and
`c = Q - 1 - s`. The model has the alphabet `ℕ ⊕ₗ ℕᵒᵈ`, a block of order type `ω` followed by one of
order type `ω*`, one of each sign, and two geometric sequences of weights
(`TauCeti.twoBlockWeight`):

* for `Q > 1`, negative letters of weights `c / Q ^ (i + 1)`, then positive letters of weights
  `s / Q ^ (i + 1)`;
* for `Q < 1`, positive letters of weights `-c * Q ^ i`, then negative letters of weights
  `-s * Q ^ i`.

In this order the right slice of the R-matrix is the scalar `s` at every letter, including across
the junction of the two blocks, which gives the Markov rule. At an endpoint of the interval one of
the two blocks has weight zero, and is then removed. The hypothesis `Q ≠ 1` is needed: at `Q = 1`
the regular trace of the infinite symmetric group has no atomic model.

## Main definitions

* `TauCeti.twoBlockWeight`: two geometric sequences of weights on `ℕ ⊕ₗ ℕᵒᵈ`.

## Main results

* `TauCeti.hasSum_twoBlockWeight_eq_one_of_one_lt` and
  `TauCeti.hasSum_twoBlockWeight_eq_one_of_lt_one`: the weights of the two models have total
  mass `1`.
* `TauCeti.twoBlockWeight_rightSlice_of_one_lt` and
  `TauCeti.twoBlockWeight_rightSlice_of_lt_one`: their right slice is the scalar `s`.
* `TauCeti.InfiniteTypeAHeckeAlgebra.ocneanuTrace_toInfinite_eq_tsum`: an Ocneanu trace is the
  weighted sum over words of any model with real weights of total mass `1` whose right slice is the
  scalar `q * z`.
* `TauCeti.InfiniteTypeAHeckeAlgebra.ocneanuTrace_toInfinite_eq_tsum_of_one_lt` and
  `TauCeti.InfiniteTypeAHeckeAlgebra.ocneanuTrace_toInfinite_eq_tsum_of_lt_one`: the models on
  `ℕ ⊕ₗ ℕᵒᵈ`.
* `TauCeti.InfiniteTypeAHeckeAlgebra.exists_signedChecked_trace_eq_ocneanuTrace`: every positive
  Markov trace at a real parameter with `Q ≠ 1` has an atomic model.
* `TauCeti.InfiniteTypeAHeckeAlgebra.exists_signedCheckedRep_trace_eq_ocneanuTrace`: the same
  statement for the braid group representation.

## References

* H. Wenzl, *Hecke algebras of type A_n and subfactors*, Invent. Math. 92 (1988), 349–383,
  Theorem 3.6(a), for the classification of the positive Markov traces at real parameters.
* Yu. A. Neretin, *Some remarks on traces on the infinite-dimensional Iwahori–Hecke algebra*,
  arXiv:2101.02133, §§1.6–1.7 and §3.1, for the signed product model.
-/

public section

open Finsupp

namespace TauCeti

/-! ### Two geometric blocks -/

/-- The weights `A * t ^ i` on the first block and `B * t ^ i` on the second block of the ordered
alphabet `ℕ ⊕ₗ ℕᵒᵈ`. For `A, B ≥ 0` and `0 ≤ t ≤ 1` they do not increase away from the first
letter and away from the last letter. -/
def twoBlockWeight (A B t : ℝ) (a : ℕ ⊕ₗ ℕᵒᵈ) : ℝ :=
  Sum.elim (fun i ↦ A * t ^ i) (fun i ↦ B * t ^ OrderDual.ofDual i) (ofLex a)

section TwoBlock

variable (A B t : ℝ)

/-- The weights of the first block. -/
@[simp]
theorem twoBlockWeight_inl (i : ℕ) : twoBlockWeight A B t (toLex (.inl i)) = A * t ^ i := (rfl)

/-- The weights of the second block. -/
@[simp]
theorem twoBlockWeight_inr (i : ℕᵒᵈ) :
    twoBlockWeight A B t (toLex (.inr i)) = B * t ^ OrderDual.ofDual i := (rfl)

variable {A B t}

/-- The weights are nonnegative when `A`, `B` and `t` are. -/
theorem twoBlockWeight_nonneg (hA : 0 ≤ A) (hB : 0 ≤ B) (ht : 0 ≤ t) (a : ℕ ⊕ₗ ℕᵒᵈ) :
    0 ≤ twoBlockWeight A B t a := by
  induction a using Lex.rec with
  | h a => rcases a with i | i <;> simp only [twoBlockWeight_inl, twoBlockWeight_inr] <;>
      positivity

/-- The total weight of the two blocks. -/
theorem hasSum_twoBlockWeight (ht₀ : 0 ≤ t) (ht₁ : t < 1) :
    HasSum (twoBlockWeight A B t) ((A + B) / (1 - t)) := by
  have h := hasSum_geometric_of_lt_one ht₀ ht₁
  rw [add_div, div_eq_mul_inv, div_eq_mul_inv]
  exact toLex.hasSum_iff.1 (HasSum.sum (f := twoBlockWeight A B t ∘ toLex)
    ((h.mul_left A).congr_fun fun j ↦ by simp)
    ((OrderDual.ofDual.hasSum_iff.2 (h.mul_left B)).congr_fun fun j ↦ by simp))

/-- The total weight of the letters after a letter of the first block. -/
theorem tsum_Ioi_twoBlockWeight_inl (ht₀ : 0 ≤ t) (ht₁ : t < 1) (i : ℕ) :
    ∑' c : Set.Ioi (toLex (.inl i) : ℕ ⊕ₗ ℕᵒᵈ), twoBlockWeight A B t c =
      (A * t ^ (i + 1) + B) / (1 - t) := by
  have h := hasSum_geometric_of_lt_one ht₀ ht₁
  have ht : 1 - t ≠ 0 := (sub_pos.2 ht₁).ne'
  have key := HasSum.sum (f := (Set.Ioi (toLex (.inl i))).indicator (twoBlockWeight A B t) ∘ toLex)
    (((h.sub (hasSum_subtype_iff_indicator.1
      ((Finset.range (i + 1)).hasSum (t ^ ·)))).mul_left A).congr_fun fun j ↦ by
      rcases lt_or_ge i j with hj | hj
      · simp [hj, hj.not_ge]
      · simp [hj, hj.not_gt])
    ((OrderDual.ofDual.hasSum_iff.2 (h.mul_left B)).congr_fun fun j ↦ by simp)
  refine (hasSum_subtype_iff_indicator.2 (toLex.hasSum_iff.1 key)).tsum_eq.trans ?_
  rw [geom_sum_eq ht₁.ne, ← neg_div_neg_eq (t ^ (i + 1) - 1), neg_sub, neg_sub]
  field_simp
  ring

/-- The total weight of the letters after a letter of the second block. -/
theorem tsum_Ioi_twoBlockWeight_inr (ht₁ : t < 1) (i : ℕᵒᵈ) :
    ∑' c : Set.Ioi (toLex (.inr i) : ℕ ⊕ₗ ℕᵒᵈ), twoBlockWeight A B t c =
      B * (1 - t ^ OrderDual.ofDual i) / (1 - t) := by
  have key := HasSum.sum (f := (Set.Ioi (toLex (.inr i))).indicator (twoBlockWeight A B t) ∘ toLex)
    (hasSum_zero.congr_fun fun j ↦ by simp)
    ((OrderDual.ofDual.hasSum_iff.2 ((hasSum_subtype_iff_indicator.1
      ((Finset.range (OrderDual.ofDual i)).hasSum (t ^ ·))).mul_left B)).congr_fun fun j ↦ by
      simp [Set.indicator_apply, ← OrderDual.ofDual_lt_ofDual, -Finset.coe_range])
  refine (hasSum_subtype_iff_indicator.2 (toLex.hasSum_iff.1 key)).tsum_eq.trans ?_
  rw [geom_sum_eq ht₁.ne, ← neg_div_neg_eq (t ^ OrderDual.ofDual i - 1), neg_sub, neg_sub]
  ring

/-! The weights of the models on Wenzl's interval have total mass `1` and scalar right slice. -/

section Interval

variable {Q s : ℝ}

private theorem one_sub_inv_eq (hQ : 1 < Q) : 1 - Q⁻¹ = (Q - 1) / Q := by
  have : Q ≠ 0 := (zero_lt_one.trans hQ).ne'
  field_simp

/-- For `Q > 1`, the weights of the model on Wenzl's interval have total mass `1`. -/
theorem hasSum_twoBlockWeight_eq_one_of_one_lt (hQ : 1 < Q) :
    HasSum (twoBlockWeight ((Q - 1 - s) / Q) (s / Q) Q⁻¹) 1 := by
  have hQ₀ : Q ≠ 0 := (zero_lt_one.trans hQ).ne'
  have hQ₁ : Q - 1 ≠ 0 := (sub_pos.2 hQ).ne'
  convert hasSum_twoBlockWeight (inv_nonneg.2 (zero_lt_one.trans hQ).le)
    (inv_lt_one_of_one_lt₀ hQ) using 1
  rw [one_sub_inv_eq hQ]
  field_simp
  ring

/-- **The Markov identity for `Q > 1`.** The right slice of the R-matrix at every letter `b`,
with the letters of the second block positive, is the scalar `s`. -/
theorem twoBlockWeight_rightSlice_of_one_lt (hQ : 1 < Q) (b : ℕ ⊕ₗ ℕᵒᵈ) :
    (if (ofLex b).isRight then Q else -1) * twoBlockWeight ((Q - 1 - s) / Q) (s / Q) Q⁻¹ b +
      (Q - 1) * ∑' c : Set.Ioi b, twoBlockWeight ((Q - 1 - s) / Q) (s / Q) Q⁻¹ c = s := by
  have hQ₀ : Q ≠ 0 := (zero_lt_one.trans hQ).ne'
  have hQ₁ : Q - 1 ≠ 0 := (sub_pos.2 hQ).ne'
  have ht₀ : 0 ≤ Q⁻¹ := inv_nonneg.2 (zero_lt_one.trans hQ).le
  have ht₁ : Q⁻¹ < 1 := inv_lt_one_of_one_lt₀ hQ
  induction b using Lex.rec with
  | h b =>
    rcases b with i | i
    · rw [tsum_Ioi_twoBlockWeight_inl ht₀ ht₁, twoBlockWeight_inl, one_sub_inv_eq hQ]
      simp only [ofLex_toLex, Sum.isRight_inl, Bool.false_eq_true, ↓reduceIte, inv_pow, pow_succ]
      field_simp
      ring
    · rw [tsum_Ioi_twoBlockWeight_inr ht₁, twoBlockWeight_inr, one_sub_inv_eq hQ]
      simp only [ofLex_toLex, Sum.isRight_inr, ↓reduceIte, inv_pow]
      field_simp
      ring

/-- For `Q < 1`, the weights of the model on Wenzl's interval have total mass `1`. -/
theorem hasSum_twoBlockWeight_eq_one_of_lt_one (hQ₀ : 0 ≤ Q) (hQ : Q < 1) :
    HasSum (twoBlockWeight (s + 1 - Q) (-s) Q) 1 := by
  have hQ₁ : 1 - Q ≠ 0 := (sub_pos.2 hQ).ne'
  convert hasSum_twoBlockWeight hQ₀ hQ using 1
  field_simp
  ring

/-- **The Markov identity for `Q < 1`.** The right slice of the R-matrix at every letter `b`,
with the letters of the first block positive, is the scalar `s`. -/
theorem twoBlockWeight_rightSlice_of_lt_one (hQ₀ : 0 ≤ Q) (hQ : Q < 1) (b : ℕ ⊕ₗ ℕᵒᵈ) :
    (if (ofLex b).isLeft then Q else -1) * twoBlockWeight (s + 1 - Q) (-s) Q b +
      (Q - 1) * ∑' c : Set.Ioi b, twoBlockWeight (s + 1 - Q) (-s) Q c = s := by
  have hQ₁ : 1 - Q ≠ 0 := (sub_pos.2 hQ).ne'
  induction b using Lex.rec with
  | h b =>
    rcases b with i | i
    · rw [tsum_Ioi_twoBlockWeight_inl hQ₀ hQ, twoBlockWeight_inl]
      simp only [ofLex_toLex, Sum.isLeft_inl, ↓reduceIte]
      field_simp
      ring
    · rw [tsum_Ioi_twoBlockWeight_inr hQ, twoBlockWeight_inr]
      simp only [ofLex_toLex, Sum.isLeft_inr, Bool.false_eq_true, ↓reduceIte]
      field_simp
      ring

end Interval

end TwoBlock

namespace InfiniteTypeAHeckeAlgebra

open TypeAHeckeAlgebra (toInfinite signedChecked)

section Model

variable {𝕜 : Type*} [RCLike 𝕜] (q : 𝕜ˣ) {n : ℕ}

/-- **Atomic models of Ocneanu traces.** Let `Q = q ^ 2` and `s = q * z` be real, and let `p` be
real weights of total mass `1` on a linearly ordered alphabet of positive and negative letters. If
the right slice of the R-matrix is the scalar `s` at every letter, then the Ocneanu trace with
parameter `z` is the sum over the words of the diagonal coefficients of the signed checked
representation times the weights of the words. -/
theorem ocneanuTrace_toInfinite_eq_tsum {ι : Type*} [LinearOrder ι] (pos : ι → Prop)
    [DecidablePred pos] {p : ι → ℝ} (hp : HasSum p 1) {Q s : ℝ} {z : 𝕜} (hq : (q : 𝕜) ^ 2 = Q)
    (hz : (q : 𝕜) * z = s)
    (hs : ∀ b, (if pos b then Q else -1) * p b + (Q - 1) * ∑' c : Set.Ioi b, p c = s)
    (x : TypeAHeckeAlgebra 𝕜 q n) :
    ocneanuTrace 𝕜 q z (toInfinite 𝕜 q n x) =
      ∑' w : Fin n → ι, (∏ i, (p (w i) : 𝕜)) * signedChecked pos q x (single w 1) w := by
  let P : lp (fun _ : ι ↦ 𝕜) 1 :=
    ⟨fun a ↦ (p a : 𝕜), memℓp_gen (by simpa using hp.summable.abs)⟩
  have h := TypeAHeckeAlgebra.l2AtomicTrace_eq_ocneanuTrace pos q P (z := z)
    (by simp [P, ← RCLike.ofReal_tsum, hp.tsum_eq]) (fun b ↦ by
      have hb := congrArg ((↑) : ℝ → 𝕜) (hs b)
      push_cast [apply_ite ((↑) : ℝ → 𝕜), RCLike.ofReal_tsum] at hb
      rw [hq, hz]
      exact hb) x
  rw [← h, ← (TypeAHeckeAlgebra.hasSum_l2AtomicTrace pos q P x).tsum_eq]
  exact tsum_congr fun w ↦ mul_comm _ _

/-- **The atomic model on Wenzl's interval for `Q > 1`.** Let `Q = q ^ 2 > 1` and `s = q * z` be
real. The Ocneanu trace with parameter `z` is realized by negative letters of weights
`(Q - 1 - s) / Q ^ (i + 1)` in order type `ω`, followed by positive letters of weights
`s / Q ^ (i + 1)` in order type `ω*`. The weights are nonnegative for `0 ≤ s ≤ Q - 1`. -/
theorem ocneanuTrace_toInfinite_eq_tsum_of_one_lt {Q s : ℝ} {z : 𝕜} (hQ : 1 < Q)
    (hq : (q : 𝕜) ^ 2 = Q) (hz : (q : 𝕜) * z = s) (x : TypeAHeckeAlgebra 𝕜 q n) :
    ocneanuTrace 𝕜 q z (toInfinite 𝕜 q n x) =
      ∑' w : Fin n → ℕ ⊕ₗ ℕᵒᵈ,
        (∏ i, (twoBlockWeight ((Q - 1 - s) / Q) (s / Q) Q⁻¹ (w i) : 𝕜)) *
          signedChecked (fun a : ℕ ⊕ₗ ℕᵒᵈ ↦ (ofLex a).isRight) q x (single w 1) w :=
  ocneanuTrace_toInfinite_eq_tsum q _ (hasSum_twoBlockWeight_eq_one_of_one_lt hQ) hq hz
    (twoBlockWeight_rightSlice_of_one_lt hQ) x

/-- **The atomic model on Wenzl's interval for `Q < 1`.** Let `Q = q ^ 2 < 1` and `s = q * z` be
real. The Ocneanu trace with parameter `z` is realized by positive letters of weights
`(s + 1 - Q) * Q ^ i` in order type `ω`, followed by negative letters of weights `-s * Q ^ i` in
order type `ω*`. The weights are nonnegative for `Q - 1 ≤ s ≤ 0`. -/
theorem ocneanuTrace_toInfinite_eq_tsum_of_lt_one {Q s : ℝ} {z : 𝕜} (hQ₀ : 0 ≤ Q) (hQ : Q < 1)
    (hq : (q : 𝕜) ^ 2 = Q) (hz : (q : 𝕜) * z = s) (x : TypeAHeckeAlgebra 𝕜 q n) :
    ocneanuTrace 𝕜 q z (toInfinite 𝕜 q n x) =
      ∑' w : Fin n → ℕ ⊕ₗ ℕᵒᵈ,
        (∏ i, (twoBlockWeight (s + 1 - Q) (-s) Q (w i) : 𝕜)) *
          signedChecked (fun a : ℕ ⊕ₗ ℕᵒᵈ ↦ (ofLex a).isLeft) q x (single w 1) w :=
  ocneanuTrace_toInfinite_eq_tsum q _ (hasSum_twoBlockWeight_eq_one_of_lt_one hQ₀ hQ) hq hz
    (twoBlockWeight_rightSlice_of_lt_one hQ₀ hQ) x

end Model

section Exhaustion

open scoped ComplexOrder

variable (q : ℂˣ)

/-- Removing the letters of weight zero from an atomic model with nonnegative weights. -/
private theorem exists_pos_of_nonneg {ι : Type} [LinearOrder ι] [Countable ι] (pos : ι → Prop)
    [DecidablePred pos] {p : ι → ℝ} (hp₀ : ∀ a, 0 ≤ p a) (hp : HasSum p 1) {Q s : ℝ} {z : ℂ}
    (hq : (q : ℂ) ^ 2 = Q) (hz : (q : ℂ) * z = s)
    (hs : ∀ b, (if pos b then Q else -1) * p b + (Q - 1) * ∑' c : Set.Ioi b, p c = s) :
    ∃ (κ : Type) (_ : LinearOrder κ) (_ : Countable κ) (pos : κ → Prop) (_ : DecidablePred pos)
      (p : κ → ℝ), (∀ a, 0 < p a) ∧ HasSum p 1 ∧
      ∀ (n : ℕ) (x : TypeAHeckeAlgebra ℂ q n), ocneanuTrace ℂ q z (toInfinite ℂ q n x) =
        ∑' w : Fin n → κ, (∏ i, (p (w i) : ℂ)) * signedChecked pos q x (single w 1) w := by
  have hsupp : Function.support p ⊆ {a | 0 < p a} := fun a ha ↦ (hp₀ a).lt_of_ne' ha
  have hp' := (hasSum_subtype_iff_of_support_subset hsupp).2 hp
  refine ⟨{a // 0 < p a}, inferInstance, inferInstance, fun a ↦ pos a, inferInstance,
    fun a ↦ p a, fun a ↦ a.property, hp', fun n x ↦
      ocneanuTrace_toInfinite_eq_tsum q (fun a : {a // 0 < p a} ↦ pos a) hp' hq hz
        (fun b ↦ (congrArg ((if pos b then Q else -1) * p b + (Q - 1) * ·) ?_).trans (hs b)) x⟩
  -- The removed letters do not contribute to the right slices.
  calc ∑' c : Set.Ioi b, p c = ∑' c : {a // 0 < p a}, (Set.Ioi (b : ι)).indicator p c := by
        rw [tsum_subtype (Set.Ioi b) fun c : {a // 0 < p a} ↦ p c]
        exact tsum_congr fun c ↦ by simp [Set.indicator]
    _ = ∑' c : Set.Ioi (b : ι), p c := by
        rw [tsum_subtype (Set.Ioi (b : ι)) p]
        exact tsum_subtype_eq_of_support_subset (s := {a | 0 < p a})
          ((Function.support_subset_iff'.2 fun c hc ↦ by
            simp [Set.indicator, Function.notMem_support.1 fun h ↦ hc (hsupp h)]))

/-- Atomic models at the projection parameters in Wenzl's closed interval. -/
private theorem exists_atomicModel_of_mem_Icc {Q η : ℝ} {z : ℂ} (hQ₀ : 0 < Q) (hQ₁ : Q ≠ 1)
    (hq : (q : ℂ) ^ 2 = Q)
    (hη : η ∈ Set.Icc (min (1 / (1 + Q)) (Q / (1 + Q))) (max (1 / (1 + Q)) (Q / (1 + Q))))
    (hz : (q : ℂ) * z = ((1 + Q) * η - 1 : ℝ)) :
    ∃ (κ : Type) (_ : LinearOrder κ) (_ : Countable κ) (pos : κ → Prop) (_ : DecidablePred pos)
      (p : κ → ℝ), (∀ a, 0 < p a) ∧ HasSum p 1 ∧
      ∀ (n : ℕ) (x : TypeAHeckeAlgebra ℂ q n), ocneanuTrace ℂ q z (toInfinite ℂ q n x) =
        ∑' w : Fin n → κ, (∏ i, (p (w i) : ℂ)) * signedChecked pos q x (single w 1) w := by
  have h1Q : 0 < 1 + Q := by positivity
  have : Countable ℕᵒᵈ := OrderDual.ofDual.injective.countable
  have : Countable (ℕ ⊕ₗ ℕᵒᵈ) := ofLex.injective.countable
  rcases hQ₁.lt_or_gt with hQ | hQ
  · rw [min_eq_right (by gcongr), max_eq_left (by gcongr), Set.mem_Icc, div_le_iff₀ h1Q,
      le_div_iff₀ h1Q] at hη
    refine exists_pos_of_nonneg q _ (twoBlockWeight_nonneg ?_ ?_ hQ₀.le)
      (hasSum_twoBlockWeight_eq_one_of_lt_one hQ₀.le hQ) hq hz
      (twoBlockWeight_rightSlice_of_lt_one hQ₀.le hQ) <;> linarith
  · rw [min_eq_left (by gcongr), max_eq_right (by gcongr), Set.mem_Icc, div_le_iff₀ h1Q,
      le_div_iff₀ h1Q] at hη
    refine exists_pos_of_nonneg q _ (twoBlockWeight_nonneg (div_nonneg ?_ hQ₀.le)
      (div_nonneg ?_ hQ₀.le) (inv_nonneg.2 hQ₀.le))
      (hasSum_twoBlockWeight_eq_one_of_one_lt hQ) hq hz
      (twoBlockWeight_rightSlice_of_one_lt hQ) <;> linarith

/-- Atomic models at Wenzl's discrete projection parameters `a_d(Q)`: `|d|` letters of the sign of
`d` with geometric weights. -/
private theorem exists_atomicModel_of_wenzlParam {Q : ℝ} {z : ℂ} (hQ₀ : 0 < Q)
    (hq : (q : ℂ) ^ 2 = Q) {d : ℤ} (hd : d ≠ 0)
    (hz : z = q * wenzlParam d ((q : ℂ) ^ 2) - ↑q⁻¹ * (1 - wenzlParam d ((q : ℂ) ^ 2))) :
    ∃ (κ : Type) (_ : LinearOrder κ) (_ : Countable κ) (pos : κ → Prop) (_ : DecidablePred pos)
      (p : κ → ℝ), (∀ a, 0 < p a) ∧ HasSum p 1 ∧
      ∀ (n : ℕ) (x : TypeAHeckeAlgebra ℂ q n), ocneanuTrace ℂ q z (toInfinite ℂ q n x) =
        ∑' w : Fin n → κ, (∏ i, (p (w i) : ℂ)) * signedChecked pos q x (single w 1) w := by
  have h1Q : 1 + (q : ℂ) ^ 2 ≠ 0 := by
    rw [hq]
    exact_mod_cast (by positivity : 1 + Q ≠ 0)
  obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (Int.natAbs_ne_zero.2 hd)
  have hS : 0 < ∑ a ∈ Finset.range (r + 1), Q ^ a :=
    Finset.sum_pos (fun a _ ↦ pow_pos hQ₀ a) ⟨0, by simp⟩
  set c := (∑ a ∈ Finset.range (r + 1), Q ^ a)⁻¹
  have hc₀ : 0 < c := inv_pos.2 hS
  have hc : c * ∑ a ∈ Finset.range (r + 1), Q ^ a = 1 := inv_mul_cancel₀ hS.ne'
  have hcq : (c : ℂ) * ∑ a ∈ Finset.range (r + 1), ((q : ℂ) ^ 2) ^ a = 1 := by
    rw [hq]
    exact_mod_cast hc
  have hsum : ∑ a : Fin (r + 1), c * Q ^ (a : ℕ) = 1 := by
    rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun a ↦ Q ^ a), hc]
  rcases Int.natAbs_eq d with hd' | hd' <;> rw [hr] at hd' <;> subst hd'
  · rw [← ocneanuTrace_param_geometric h1Q hcq] at hz
    refine ⟨Fin (r + 1), inferInstance, inferInstance, fun _ ↦ True, inferInstance,
      fun a ↦ c * Q ^ (a : ℕ), fun a ↦ mul_pos hc₀ (pow_pos hQ₀ _), hsum ▸ hasSum_fintype _,
      fun n x ↦ ?_⟩
    rw [hz, ← TypeAHeckeAlgebra.atomicTrace_geometric_eq q hcq,
      TypeAHeckeAlgebra.atomicTrace_eq_sum, tsum_fintype]
    simp only [hq, Complex.ofReal_mul, Complex.ofReal_pow, mul_comm]
  · rw [← ocneanuTrace_param_negGeometric h1Q hcq] at hz
    refine ⟨Fin (r + 1), inferInstance, inferInstance, fun _ ↦ False, inferInstance,
      fun a ↦ c * Q ^ (a.rev : ℕ), fun a ↦ mul_pos hc₀ (pow_pos hQ₀ _), ?_, fun n x ↦ ?_⟩
    · rw [← hsum, ← Equiv.sum_comp Fin.revPerm]
      exact hasSum_fintype _
    rw [hz, ← TypeAHeckeAlgebra.atomicTrace_negGeometric_eq q hcq,
      TypeAHeckeAlgebra.atomicTrace_eq_sum, tsum_fintype]
    simp only [hq, Complex.ofReal_mul, Complex.ofReal_pow, mul_comm]

variable [hq : Fact (IsSelfAdjoint (q : ℂ))]

/-- **Every positive Markov trace at a real parameter with `Q ≠ 1` has an atomic model.** Let `q` be
real with `Q = q ^ 2 ≠ 1`, and suppose that the Ocneanu trace with parameter `z` is positive for the
involution fixing the generators. Then there are a countable linearly ordered alphabet of positive
and negative letters and weights `p > 0` of total mass `1` such that the trace of an element `x`
on `n` strands is the sum over the words `w` of length `n` of the diagonal coefficient of `x` at
`w`, in the signed checked representation, times the weight of `w`. -/
theorem exists_signedChecked_trace_eq_ocneanuTrace (hQ : (q : ℂ) ^ 2 ≠ 1) (z : ℂ)
    (hz : ∀ x : InfiniteTypeAHeckeAlgebra ℂ q, 0 ≤ ocneanuTrace ℂ q z (star x * x)) :
    ∃ (ι : Type) (_ : LinearOrder ι) (_ : Countable ι) (pos : ι → Prop) (_ : DecidablePred pos)
      (p : ι → ℝ), (∀ a, 0 < p a) ∧ HasSum p 1 ∧
      ∀ (n : ℕ) (x : TypeAHeckeAlgebra ℂ q n), ocneanuTrace ℂ q z (toInfinite ℂ q n x) =
        ∑' w : Fin n → ι, (∏ i, (p (w i) : ℂ)) * signedChecked pos q x (single w 1) w := by
  obtain ⟨η, hη, hzη⟩ := (ocneanuTrace_nonneg_iff_of_isSelfAdjoint q z).1 hz
  set Q := ((q : ℂ) ^ 2).re
  have hQc : (q : ℂ) ^ 2 = Q := (Complex.re_eq_ofReal_of_isSelfAdjoint (hq.out.pow 2)).1 rfl
  have hQ₀ : 0 < Q := by
    refine (Complex.nonneg_iff.1 hq.out.sq_nonneg).1.lt_of_ne' fun h ↦ q.ne_zero ?_
    simpa only [show Q = 0 from h, Complex.ofReal_zero, sq_eq_zero_iff] using hQc
  have hQ₁ : Q ≠ 1 := fun h ↦ hQ (by rw [hQc, h, Complex.ofReal_one])
  have h1Q : 1 + (q : ℂ) ^ 2 ≠ 0 := by
    rw [hQc]
    exact_mod_cast (by positivity : 1 + Q ≠ 0)
  have hu := q.val_mul_val_add_val_inv
  have hd : (q : ℂ) + ↑q⁻¹ ≠ 0 := right_ne_zero_of_mul (hu ▸ h1Q)
  have hz' := (div_eq_iff hd).1 hzη
  rcases mem_positiveMarkovSet.1 hη with hη | ⟨d, hd₀, hdη⟩
  · -- On the interval, `s = q * z = (1 + Q) * η - 1` lies between `0` and `Q - 1`.
    refine exists_atomicModel_of_mem_Icc q hQ₀ hQ₁ hQc hη ?_
    push_cast
    rw [← hQc]
    linear_combination (q : ℂ) * hz' + (η : ℂ) * hu - q.mul_inv
  · refine exists_atomicModel_of_wenzlParam q hQ₀ hQc hd₀ ?_
    have hηc : wenzlParam d ((q : ℂ) ^ 2) = η := by
      rw [hQc, ← hdη]
      exact (map_wenzlParam Complex.ofRealHom d Q).symm
    rw [hηc]
    linear_combination hz'

/-- **Atomic models of the positive Markov traces, for braids.** Let `q` be real with
`Q = q ^ 2 ≠ 1`, and suppose that the Ocneanu trace with parameter `z` is positive for the
involution fixing the generators. Then there are a countable linearly ordered alphabet of positive
and negative letters and weights `p > 0` of total mass `1` such that, for every braid `b` on `n`
strands with exponent sum `e`, the trace of the image of `b` is `q ^ (-e)` times the sum over the
words `w` of length `n` of the diagonal coefficient of `b` at `w`, in the signed checked braid
representation, times the weight of `w`. -/
theorem exists_signedCheckedRep_trace_eq_ocneanuTrace (hQ : (q : ℂ) ^ 2 ≠ 1) (z : ℂ)
    (hz : ∀ x : InfiniteTypeAHeckeAlgebra ℂ q, 0 ≤ ocneanuTrace ℂ q z (star x * x)) :
    ∃ (ι : Type) (_ : LinearOrder ι) (_ : Countable ι) (pos : ι → Prop) (_ : DecidablePred pos)
      (p : ι → ℝ), (∀ a, 0 < p a) ∧ HasSum p 1 ∧
      ∀ (n : ℕ) (b : BraidGroup n),
        ocneanuTrace ℂ q z (braidHom ℂ q n b : InfiniteTypeAHeckeAlgebra ℂ q) =
          (q : ℂ) ^ (-(Multiplicative.toAdd (ArtinGroup.exponentSum _ b))) *
            ∑' w : Fin n → ι, (∏ i, (p (w i) : ℂ)) *
              ((signedCheckedRep pos q b : Module.End ℂ ((Fin n → ι) →₀ ℂ)) (single w 1)) w := by
  obtain ⟨ι, hι, hc, pos, hpos, p, hp₀, hp, h⟩ :=
    exists_signedChecked_trace_eq_ocneanuTrace q hQ z hz
  refine ⟨ι, hι, hc, pos, hpos, p, hp₀, hp, fun n b ↦ ?_⟩
  rw [← TypeAHeckeAlgebra.toInfinite_braidHom, h, ← tsum_mul_left]
  refine tsum_congr fun w ↦ ?_
  rw [TypeAHeckeAlgebra.signedCheckedRep_eq_smul_signedChecked_braidHom, LinearMap.smul_apply,
    smul_apply, smul_eq_mul, Units.val_zpow_eq_zpow_val, zpow_neg]
  field_simp [zpow_ne_zero _ q.ne_zero]

end Exhaustion

end InfiniteTypeAHeckeAlgebra

end TauCeti
