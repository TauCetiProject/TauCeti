/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Choose.Multinomial
public import TauCeti.LinearAlgebra.CoordTensor.MatMulExponent
import Mathlib.Algebra.Order.Sub.Prod
import TauCeti.Algebra.BigOperators.Pi
import TauCeti.Algebra.Order.Floor.Semifield
import TauCeti.Algebra.Order.Pi
import TauCeti.Analysis.SpecificLimits.NatPowLe
import TauCeti.Data.Nat.Choose.Multinomial
import TauCeti.LinearAlgebra.CoordTensor.Bini

/-!
# Disjoint copies of a tensor

The direct sum `(List.replicate f t).sum` of `f` copies of a tensor `t`, written `f ⊙ t`, is
equivalent for restriction to the Kronecker product `⟨f⟩ ⊗ t` of `t` with the unit tensor
`⟨f⟩ = Nat.unaryCast f` (`TauCeti.CoordTensor.antisymmRel_restrictLE_sum_replicate`). The unit
tensors add and multiply as the natural numbers do, so disjoint copies can be counted in `ℕ`.

Two facts about powers follow. If `f` copies of `t` are a restriction of `⟨q f⟩`, then `f` copies
of the `s`-th Kronecker power of `t` are a restriction of `⟨qˢ f⟩`: the `f` copies are used again
for each factor. And, with at least one party, the `s`-th power of a direct sum
`t₀ ⊕ ⋯ ⊕ t_{p-1}` contains, for each `σ : Fin p → ℕ` with sum `s`, as many disjoint copies of the
product of the powers `tᵢ ^ σᵢ` as the multinomial coefficient of `σ` says. This bounds a power of
a sum from below by a single term of its multinomial expansion. These powers are the recursive
powers `npowRec s t`, as tensors form a semiring only up to equivalence.

Bläser's lemma on disjoint copies bounds the exponent `ω` of matrix multiplication by the tensor
rank of disjoint copies of one matrix multiplication tensor: for `f ≥ 1`, if `f ⊙ ⟨k, m, n⟩` has
tensor rank at most `q f`, then `(k m n) ^ (ω / 3) ≤ q`. The proof is Bläser's induction on a
power `s`, written with the unit tensor `⟨f⟩`. With at least one party, if `f ⊙ t` has tensor
rank at most `q f`, then `f ⊙ t ≤ ⟨q f⟩ ≈ ⟨q⟩ ⊗ ⟨f⟩`, so
`f ⊙ (t ⊗ u) ≈ (⟨f⟩ ⊗ t) ⊗ u ≤ ⟨q⟩ ⊗ (f ⊙ u)`, and the tensor rank of `f ⊙ (t ⊗ u)` is at most `q`
times that of `f ⊙ u`. As `⟨k ^ (s + 1), m ^ (s + 1), n ^ (s + 1)⟩` is a restriction of
`⟨k, m, n⟩ ⊗ ⟨k ^ s, m ^ s, n ^ s⟩`, induction on `s` bounds the tensor rank of
`f ⊙ ⟨k ^ s, m ^ s, n ^ s⟩` by `q ^ s f` for every `s`, over any commutative semiring. For
`f ≥ 1` the tensor `⟨k ^ s, m ^ s, n ^ s⟩` is a restriction of `f` copies of itself, and over a
nontrivial commutative semiring Bini's theorem gives `((k m n) ^ (ω / 3)) ^ s ≤ q ^ s f`. The
factor `f` disappears on taking `s`-th roots as `s` grows. Taking for `q` the least natural number
with `g ≤ q f`, where `g` is the tensor rank of `f ⊙ ⟨k, m, n⟩`, gives Bläser's form
`(k m n) ^ (ω / 3) ≤ ⌈g / f⌉`.

Bläser states the lemma as `ω ≤ 3 log ⌈g / f⌉ / log (k m n)`, which needs `k m n ≥ 2`; the form
with real powers also covers `k m n ≤ 1`. It is proved here over every nontrivial commutative
semiring, where Bini's theorem holds. Both hypotheses are needed. With `f = 0` the direct sum is
the zero tensor, of tensor rank `0`, and `⌈0 / 0⌉ = 0 < 1 = (1 * 1 * 1) ^ (ω / 3)`. Over the
trivial semiring every tensor has tensor rank `0` and `ω = 0`, so for `k = m = n = f = 1` the
right side is `0` and the left side is `1`.

## Main results

* `TauCeti.CoordTensor.unaryCast_mul_npowRec_restrictLE`: disjoint copies of a power.
* `TauCeti.CoordTensor.unaryCast_multinomial_mul_restrictLE_npowRec_sum`: with at least one
  party, disjoint copies in a power of a direct sum.
* `TauCeti.CoordTensor.tensorRank_sum_replicate_mul_le`: with at least one party, if `f ⊙ t` has
  tensor rank at most `q f`, then `f ⊙ (t ⊗ u)` has tensor rank at most `q` times that of `f ⊙ u`.
* `TauCeti.CoordTensor.tensorRank_sum_replicate_mmRect_pow_le`: over any commutative semiring,
  if `f ⊙ ⟨k, m, n⟩` has tensor rank at most `q f`, then for every `s` the tensor rank of
  `f ⊙ ⟨k ^ s, m ^ s, n ^ s⟩` is at most `q ^ s f`.
* `TauCeti.CoordTensor.rpow_matMulExponent_div_three_le_of_tensorRank_sum_replicate_le`: over a
  nontrivial commutative semiring, for `f ≥ 1`, if `f ⊙ ⟨k, m, n⟩` has tensor rank at most `q f`,
  then `(k m n) ^ (ω / 3) ≤ q`.
* `TauCeti.CoordTensor.rpow_matMulExponent_div_three_le_ceil_tensorRank_div`: **Bläser's lemma**,
  over a nontrivial commutative semiring, for `f ≥ 1`, `(k m n) ^ (ω / 3) ≤ ⌈g / f⌉`, where `g` is
  the tensor rank of `f ⊙ ⟨k, m, n⟩`.

## References

* M. Bläser, *Fast matrix multiplication*, Theory of Computing Library, Graduate Surveys 5
  (2013), Lemma 7.7 and the proof of Theorem 7.5, pp. 32–34.
-/

public section

namespace TauCeti.CoordTensor

section UnitTensor

variable {F ι : Type*} [CommSemiring F] [Fintype ι] [DecidableEq ι]

/-- With at least one party, the unit tensors `⟨m⟩` grow with `m`. Over a nontrivial commutative
semiring and with at least two parties the converse is
`TauCeti.CoordTensor.unaryCast_restrictLE_unaryCast_iff`. -/
theorem unaryCast_restrictLE_unaryCast [Nonempty ι] {m n : ℕ} (h : m ≤ n) :
    (Nat.unaryCast m : CoordTensor F ι).restrictLE (Nat.unaryCast n) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  exact (restrictLE_self_add _ _).trans (antisymmRel_restrictLE_unaryCast_add m k).2

/-- With at least one party, a tensor is a restriction of `f ≥ 1` disjoint copies of it. -/
theorem restrictLE_unaryCast_mul [Nonempty ι] {f : ℕ} (hf : f ≠ 0) (t : CoordTensor F ι) :
    t.restrictLE (Nat.unaryCast f * t) :=
  (antisymmRel_restrictLE_one_mul t).2.trans <|
    (antisymmRel_restrictLE_unaryCast_one.2.trans
      (unaryCast_restrictLE_unaryCast (Nat.one_le_iff_ne_zero.2 hf))).mul (restrictLE_refl t)

/-- If `f` disjoint copies of `t` are a restriction of the unit tensor `⟨q f⟩`, then `f` disjoint
copies of the `s`-th power of `t` are a restriction of `⟨qˢ f⟩`: after each factor, `⟨q f⟩` splits
into `q` blocks `⟨f⟩`, each of which serves for the next factor. -/
theorem unaryCast_mul_npowRec_restrictLE {t : CoordTensor F ι} {f q : ℕ}
    (h : (Nat.unaryCast f * t).restrictLE (Nat.unaryCast (q * f))) (s : ℕ) :
    (Nat.unaryCast f * npowRec s t).restrictLE (Nat.unaryCast (q ^ s * f)) := by
  induction s with
  | zero =>
    rw [pow_zero, Nat.one_mul, npowRec.eq_1]
    exact ((antisymmRel_restrictLE_mul_comm _ _).trans (antisymmRel_restrictLE_one_mul _)).1
  | succ s ih =>
    -- `f ⊙ (tˢ ⊗ t) ≤ ⟨qˢ f⟩ ⊗ t ≈ qˢ ⊙ (f ⊙ t) ≤ ⟨qˢ⟩ ⊗ ⟨q f⟩`.
    rw [pow_succ, Nat.mul_assoc, npowRec.eq_2]
    exact (antisymmRel_restrictLE_mul_assoc _ _ _).2.trans <| (ih.mul (restrictLE_refl t)).trans <|
      ((antisymmRel_restrictLE_unaryCast_mul _ _).1.mul (restrictLE_refl t)).trans <|
      (antisymmRel_restrictLE_mul_assoc _ _ _).1.trans <| ((restrictLE_refl _).mul h).trans
        (antisymmRel_restrictLE_unaryCast_mul _ _).2

/-- If `aᵢ` disjoint copies of `u` are a restriction of `tᵢ ⊗ v` for every `i`, then `∑ i, aᵢ`
disjoint copies of `u` are a restriction of `(t₀ ⊕ ⋯ ⊕ t_{p-1}) ⊗ v`. -/
theorem unaryCast_sum_mul_restrictLE_sum_mul {p : ℕ} (a : Fin p → ℕ) (t : Fin p → CoordTensor F ι)
    {u v : CoordTensor F ι} (h : ∀ i, (Nat.unaryCast (a i) * u).restrictLE (t i * v)) :
    (Nat.unaryCast (∑ i, a i) * u).restrictLE ((List.ofFn t).sum * v) := by
  induction p with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.sum_empty, List.ofFn_zero, List.sum_nil,
      Nat.unaryCast.eq_1]
    exact (antisymmRel_restrictLE_zero_mul u).1.trans (antisymmRel_restrictLE_zero_mul v).2
  | succ p ih =>
    rw [Fin.sum_univ_succ, List.ofFn_succ, List.sum_cons]
    exact ((antisymmRel_restrictLE_unaryCast_add _ _).1.mul (restrictLE_refl u)).trans <|
      (antisymmRel_restrictLE_add_mul _ _ _).1.trans <|
      ((h 0).add (ih _ _ fun i => h i.succ)).trans (antisymmRel_restrictLE_add_mul _ _ _).2

/-- **Disjoint copies in a power of a direct sum.** For `σ : Fin p → ℕ` let `g σ` be a tensor that
stands for the product of the powers `tᵢ ^ σᵢ`: `g 0` is a restriction of `1`, and raising `σ i` by
`1` gives a restriction of `tᵢ ⊗ g σ`. Then, with at least one party, the power of
`t₀ ⊕ ⋯ ⊕ t_{p-1}` with exponent `∑ i, σ i` contains `Nat.multinomial Finset.univ σ` disjoint copies
of `g σ`. -/
theorem unaryCast_multinomial_mul_restrictLE_npowRec_sum [Nonempty ι] {p : ℕ}
    (t : Fin p → CoordTensor F ι) {g : (Fin p → ℕ) → CoordTensor F ι} (hg₀ : (g 0).restrictLE 1)
    (hg : ∀ i σ, (g (σ + Pi.single i 1)).restrictLE (t i * g σ)) (σ : Fin p → ℕ) :
    (Nat.unaryCast (Nat.multinomial Finset.univ σ) * g σ).restrictLE
      (npowRec (∑ i, σ i) (List.ofFn t).sum) := by
  induction hs : ∑ i, σ i generalizing σ with
  | zero =>
    obtain rfl : σ = 0 := funext fun i => (Finset.sum_eq_zero_iff.1 hs) i (Finset.mem_univ i)
    have h1 : Nat.multinomial Finset.univ (0 : Fin p → ℕ) = 1 := by simp [Nat.multinomial]
    rw [h1, npowRec.eq_1]
    exact (antisymmRel_restrictLE_unaryCast_one.1.mul hg₀).trans
      (antisymmRel_restrictLE_one_mul 1).1
  | succ s ih =>
    -- Sort the words of type `σ` by their first letter.
    rw [Nat.multinomial_eq_sum_multinomial_sub_single (by omega), Finset.sum_filter,
      npowRec.eq_2]
    refine (unaryCast_sum_mul_restrictLE_sum_mul _ t fun i => ?_).trans
      (antisymmRel_restrictLE_mul_comm _ (npowRec s (List.ofFn t).sum)).1
    split_ifs with hi
    · have hσ : σ - Pi.single i 1 + Pi.single i 1 = σ :=
        tsub_add_cancel_of_le (Pi.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hi))
      have hs' : ∑ j, (σ - Pi.single i 1 : Fin p → ℕ) j = s := by
        rw [Nat.sum_sub_pi_single_one (Finset.mem_univ i) hi, hs, Nat.add_sub_cancel]
      have hstep := hg i (σ - Pi.single i 1)
      rw [hσ] at hstep
      -- Move the copies past the factor `t i`.
      exact ((restrictLE_refl _).mul hstep).trans <|
        (antisymmRel_restrictLE_mul_assoc _ _ _).2.trans <|
        ((antisymmRel_restrictLE_mul_comm _ _).1.mul (restrictLE_refl _)).trans <|
        (antisymmRel_restrictLE_mul_assoc _ _ _).1.trans <| (restrictLE_refl _).mul (ih _ hs')
    · rw [Nat.unaryCast.eq_1]
      exact (antisymmRel_restrictLE_zero_mul _).1.trans (zero_restrictLE _)

end UnitTensor

section Copies

variable {F ι : Type*} [CommSemiring F] [Fintype ι]

/-- **Regrouping disjoint copies.** With at least one party, if `f` disjoint copies of `t` have
tensor rank at most `q * f`, then for every tensor `u`, `f` disjoint copies of `t * u` have tensor
rank at most `q` times the tensor rank of `f` disjoint copies of `u`. -/
theorem tensorRank_sum_replicate_mul_le [Nonempty ι] {f q : ℕ} {t : CoordTensor F ι}
    (h : (List.replicate f t).sum.tensorRank ≤ q * f) (u : CoordTensor F ι) :
    (List.replicate f (t * u)).sum.tensorRank ≤ q * (List.replicate f u).sum.tensorRank := by
  classical
  have hc (v : CoordTensor F ι) := antisymmRel_restrictLE_sum_replicate f v
  rw [tensorRank_eq_of_antisymmRel (hc t)] at h
  rw [tensorRank_eq_of_antisymmRel (hc (t * u)), tensorRank_eq_of_antisymmRel (hc u)]
  -- `⟨f⟩ (t u) ≤ (⟨f⟩ t) u ≤ ⟨q f⟩ u ≤ (⟨q⟩ ⟨f⟩) u ≤ ⟨q⟩ (⟨f⟩ u)`.
  have ht : (Nat.unaryCast f * t).restrictLE (Nat.unaryCast (q * f)) :=
    restrictLE_unaryCast_iff.2 (tensorRank_le_iff.1 h)
  have hle : (Nat.unaryCast f * (t * u)).restrictLE (Nat.unaryCast q * (Nat.unaryCast f * u)) :=
    (antisymmRel_restrictLE_mul_assoc _ _ _).2.trans <| (ht.mul (restrictLE_refl u)).trans <|
      ((antisymmRel_restrictLE_unaryCast_mul q f).1.mul (restrictLE_refl u)).trans
        (antisymmRel_restrictLE_mul_assoc _ _ _).1
  have hq : (Nat.unaryCast q : CoordTensor F ι).tensorRank ≤ q :=
    tensorRank_le_iff.2 (restrictLE_unaryCast_iff.1 (restrictLE_refl _))
  exact (tensorRank_le_of_restrictLE hle).trans
    ((tensorRank_mul_le _ _).trans (Nat.mul_le_mul_right _ hq))

end Copies

section MatrixMultiplication

variable {F : Type*} [CommSemiring F]

/-- If `f` disjoint copies of `⟨k, m, n⟩` have tensor rank at most `q * f`, then for every `s`,
`f` disjoint copies of `⟨k ^ s, m ^ s, n ^ s⟩` have tensor rank at most `q ^ s * f`. -/
theorem tensorRank_sum_replicate_mmRect_pow_le {k m n f q : ℕ}
    (h : (List.replicate f (mmRect F k m n)).sum.tensorRank ≤ q * f) (s : ℕ) :
    (List.replicate f (mmRect F (k ^ s) (m ^ s) (n ^ s))).sum.tensorRank ≤ q ^ s * f := by
  induction s with
  | zero =>
    -- `f` copies of `⟨1, 1, 1⟩`, each of tensor rank at most `1`.
    rw [pow_zero, pow_zero, pow_zero, pow_zero, Nat.one_mul]
    refine (tensorRank_sum_replicate_le f _).trans ?_
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left f (tensorRank_mmRect_le F 1 1 1)
  | succ s ih =>
    -- `⟨k ^ (s + 1), m ^ (s + 1), n ^ (s + 1)⟩ ≤ ⟨k, m, n⟩ ⊗ ⟨k ^ s, m ^ s, n ^ s⟩`.
    have he := (antisymmRel_restrictLE_mmRect_mul F k m n (k ^ s) (m ^ s) (n ^ s)).2
    rw [← pow_succ', ← pow_succ', ← pow_succ'] at he
    refine (tensorRank_le_of_restrictLE (he.sum_replicate f)).trans
      (((tensorRank_sum_replicate_mul_le h _).trans (Nat.mul_le_mul_left q ih)).trans_eq ?_)
    ring

variable [Nontrivial F]

/-- **Disjoint copies.** Over a nontrivial commutative semiring, for `f ≠ 0`, if `f` disjoint
copies of `⟨k, m, n⟩` have tensor rank at most `q * f`, then `(k * m * n) ^ (ω / 3) ≤ q`, where
`ω` is the exponent of matrix multiplication. -/
theorem rpow_matMulExponent_div_three_le_of_tensorRank_sum_replicate_le {k m n f q : ℕ}
    (hf : f ≠ 0) (h : (List.replicate f (mmRect F k m n)).sum.tensorRank ≤ q * f) :
    ((k * m * n : ℕ) : ℝ) ^ (matMulExponent F / 3) ≤ q := by
  refine Real.le_of_eventually_pow_le_mul_pow_mul_pow (C := f) (k := 0) (Nat.cast_nonneg q)
    (Filter.Eventually.of_forall fun s => ?_)
  -- Let `M = ⟨k ^ s, m ^ s, n ^ s⟩`, with rank `R` and border rank `B`. Then
  -- `((k m n) ^ (ω / 3)) ^ s ≤ B(M) ≤ R(M) ≤ R(f ⊙ M) ≤ q ^ s f`.
  have hR : (mmRect F (k ^ s) (m ^ s) (n ^ s)).borderRank ≤ q ^ s * f :=
    (borderRank_le_tensorRank _).trans ((tensorRank_le_tensorRank_sum_replicate hf _).trans
      (tensorRank_sum_replicate_mmRect_pow_le h s))
  calc (((k * m * n : ℕ) : ℝ) ^ (matMulExponent F / 3)) ^ s
      = ((k ^ s * m ^ s * n ^ s : ℕ) : ℝ) ^ (matMulExponent F / 3) := by
        rw [Real.rpow_pow_comm (Nat.cast_nonneg _), ← Nat.cast_pow, mul_pow, mul_pow]
    _ ≤ (mmRect F (k ^ s) (m ^ s) (n ^ s)).borderRank :=
        rpow_matMulExponent_div_three_le_borderRank_mmRect F _ _ _
    _ ≤ ((q ^ s * f : ℕ) : ℝ) := by exact_mod_cast hR
    _ = f * (s : ℝ) ^ 0 * q ^ s := by push_cast; ring

variable (F) in
/-- **Bläser's lemma on disjoint copies.** Over a nontrivial commutative semiring, for `f ≠ 0`,
`(k * m * n) ^ (ω / 3) ≤ ⌈g / f⌉`, where `g` is the tensor rank of `f` disjoint copies of
`⟨k, m, n⟩` and `ω` is the exponent of matrix multiplication. -/
theorem rpow_matMulExponent_div_three_le_ceil_tensorRank_div (k m n : ℕ) {f : ℕ} (hf : f ≠ 0) :
    ((k * m * n : ℕ) : ℝ) ^ (matMulExponent F / 3) ≤
      ⌈((List.replicate f (mmRect F k m n)).sum.tensorRank : ℝ) / f⌉₊ := by
  set g := (List.replicate f (mmRect F k m n)).sum.tensorRank
  -- `g ≤ ⌈g / f⌉ f`.
  have hg := le_ceil_div_mul (t := (g : ℝ)) (Nat.cast_pos.2 (Nat.pos_of_ne_zero hf))
  exact rpow_matMulExponent_div_three_le_of_tensorRank_sum_replicate_le hf (by exact_mod_cast hg)

/-- The hypothesis `f ≠ 0` is needed: the direct sum of no copies of `⟨1, 1, 1⟩` is the zero
tensor, of tensor rank `0`, so the right side is `⌈0 / 0⌉ = 0`, while the left side is `1`. -/
example : ¬ ((1 * 1 * 1 : ℕ) : ℝ) ^ (matMulExponent F / 3) ≤
    ⌈((List.replicate 0 (mmRect F 1 1 1)).sum.tensorRank : ℝ) / (0 : ℕ)⌉₊ := by
  simp

end MatrixMultiplication

end TauCeti.CoordTensor
