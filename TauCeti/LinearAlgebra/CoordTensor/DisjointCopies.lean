/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Nat.Choose.Multinomial
public import TauCeti.LinearAlgebra.CoordTensor.Basic
import Mathlib.Algebra.Order.Sub.Prod
import TauCeti.Algebra.Order.Pi
import TauCeti.Data.Nat.Choose.Multinomial

/-!
# Disjoint copies of a tensor

The Kronecker product `Nat.unaryCast f * t` with the unit tensor `⟨f⟩` is, up to equivalence for
restriction, the direct sum of `f` disjoint copies of `t`. The unit tensors add and multiply as
the natural numbers do, so disjoint copies can be counted in `ℕ`.

Two facts about powers follow. If `f` copies of `t` are a restriction of `⟨q f⟩`, then `f` copies
of the `s`-th Kronecker power of `t` are a restriction of `⟨qˢ f⟩`: the `f` copies are used again
for each factor. And, with at least one party, the `s`-th power of a direct sum
`t₀ ⊕ ⋯ ⊕ t_{p-1}` contains, for each `σ : Fin p → ℕ` with sum `s`, as many disjoint copies of the
product of the powers `tᵢ ^ σᵢ` as the multinomial coefficient of `σ` says. This bounds a power of
a sum from below by a single term of its multinomial expansion.

Powers are the recursive powers `npowRec s t`, as tensors form a semiring only up to equivalence.

## Main results

* `TauCeti.CoordTensor.antisymmRel_restrictLE_unaryCast_add`,
  `TauCeti.CoordTensor.antisymmRel_restrictLE_unaryCast_mul`: sums and products of unit tensors.
* `TauCeti.CoordTensor.antisymmRel_restrictLE_sum_replicate`: the direct sum of `f` copies of `t`
  is equivalent to `Nat.unaryCast f * t`.
* `TauCeti.CoordTensor.unaryCast_mul_npowRec_restrictLE`: disjoint copies of a power.
* `TauCeti.CoordTensor.unaryCast_multinomial_mul_restrictLE_npowRec_sum`: with at least one
  party, disjoint copies in a power of a direct sum.

## References

* M. Bläser, *Fast matrix multiplication*, Theory of Computing Library, Graduate Surveys 5 (2013),
  Lemma 7.7 and the proof of Theorem 7.5, pp. 32–34.
-/

public section

namespace TauCeti

namespace CoordTensor

variable {F ι : Type*} [CommSemiring F] [Fintype ι] [DecidableEq ι]

/-- The direct sum of the unit tensors `⟨m⟩` and `⟨n⟩` is equivalent to `⟨m + n⟩`. -/
theorem antisymmRel_restrictLE_unaryCast_add (m n : ℕ) :
    AntisymmRel restrictLE (Nat.unaryCast (m + n) : CoordTensor F ι)
      (Nat.unaryCast m + Nat.unaryCast n) := by
  induction n with
  | zero =>
    rw [Nat.add_zero, Nat.unaryCast.eq_1]
    exact ((antisymmRel_restrictLE_add_comm _ _).trans (antisymmRel_restrictLE_zero_add _)).symm
  | succ n ih =>
    rw [← Nat.add_assoc, Nat.unaryCast.eq_2, Nat.unaryCast.eq_2]
    exact (antisymmRel_restrictLE_add ih (.refl _ 1)).trans (antisymmRel_restrictLE_add_assoc _ _ _)

/-- The Kronecker product of the unit tensors `⟨m⟩` and `⟨n⟩` is equivalent to `⟨m n⟩`. -/
theorem antisymmRel_restrictLE_unaryCast_mul (m n : ℕ) :
    AntisymmRel restrictLE (Nat.unaryCast (m * n) : CoordTensor F ι)
      (Nat.unaryCast m * Nat.unaryCast n) := by
  induction m with
  | zero =>
    rw [Nat.zero_mul, Nat.unaryCast.eq_1]
    exact (antisymmRel_restrictLE_zero_mul _).symm
  | succ m ih =>
    rw [Nat.succ_mul, Nat.unaryCast.eq_2]
    exact (antisymmRel_restrictLE_unaryCast_add _ _).trans <|
      (antisymmRel_restrictLE_add ih (antisymmRel_restrictLE_one_mul _).symm).trans
        (antisymmRel_restrictLE_add_mul _ _ _).symm

/-- The direct sum of `f` copies of `t` is equivalent to the Kronecker product of the unit tensor
`⟨f⟩` with `t`. -/
theorem antisymmRel_restrictLE_sum_replicate (f : ℕ) (t : CoordTensor F ι) :
    AntisymmRel restrictLE (List.replicate f t).sum (Nat.unaryCast f * t) := by
  induction f with
  | zero =>
    rw [List.replicate_zero, List.sum_nil, Nat.unaryCast.eq_1]
    exact (antisymmRel_restrictLE_zero_mul _).symm
  | succ f ih =>
    rw [List.replicate_succ, List.sum_cons, Nat.unaryCast.eq_2]
    exact (antisymmRel_restrictLE_add_comm _ _).trans <|
      (antisymmRel_restrictLE_add ih (antisymmRel_restrictLE_one_mul t).symm).trans
        (antisymmRel_restrictLE_add_mul _ _ _).symm

/-- With at least one party, the unit tensors `⟨m⟩` grow with `m`. Over a nontrivial commutative
semiring and with at least two parties the converse is
`TauCeti.CoordTensor.unaryCast_restrictLE_unaryCast_iff`. -/
theorem unaryCast_restrictLE_unaryCast [Nonempty ι] {m n : ℕ} (h : m ≤ n) :
    (Nat.unaryCast m : CoordTensor F ι).restrictLE (Nat.unaryCast n) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  exact (antisymmRel_restrictLE_zero_add _).2.trans <|
    ((zero_restrictLE (Nat.unaryCast k)).add (restrictLE_refl _)).trans <|
      (antisymmRel_restrictLE_add_comm _ _).1.trans (antisymmRel_restrictLE_unaryCast_add m k).2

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
        have := congrArg (fun τ : Fin p → ℕ => ∑ j, τ j) hσ
        simp only [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single', Finset.mem_univ,
          ite_true] at this
        omega
      have hstep := hg i (σ - Pi.single i 1)
      rw [hσ] at hstep
      -- Move the copies past the factor `t i`.
      exact ((restrictLE_refl _).mul hstep).trans <|
        (antisymmRel_restrictLE_mul_assoc _ _ _).2.trans <|
        ((antisymmRel_restrictLE_mul_comm _ _).1.mul (restrictLE_refl _)).trans <|
        (antisymmRel_restrictLE_mul_assoc _ _ _).1.trans <| (restrictLE_refl _).mul (ih _ hs')
    · rw [Nat.unaryCast.eq_1]
      exact (antisymmRel_restrictLE_zero_mul _).1.trans (zero_restrictLE _)

end CoordTensor

end TauCeti
