/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import TauCeti.Combinatorics.BooleanFunction.Threshold
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Data.Fintype.Lattice
import TauCeti.Algebra.MvPolynomial.AffineMap

/-!
# Sign-representation and threshold degree

A real polynomial `p` in the variables of `ι` *sign-represents* a Boolean function
`f : (ι → Bool) → Bool` when, at every point `x` of the cube, encoded in `ℝ^ι` by the `0`/`1`
vector `bit x`, the value of `p` is positive where `f` is `true` and negative where `f` is
`false`; in particular `p` has no zero on the cube. The *threshold degree* of `f` is the least
total degree of a polynomial that sign-represents it.

Every Boolean function on a finite cube is sign-represented by a polynomial of total degree at
most the number of variables (the sum over the points `y` of the cube of `±1` times the
polynomial `∏ i, (X i or 1 - X i)` that is `1` at `y` and `0` elsewhere), so the threshold degree
is attained and at most the number of variables. The functions of threshold degree `0` are the
constant functions.

The main result identifies the functions of threshold degree at most one with the functions
computed by a single neuron, `IsLinearThreshold`. A neuron may output `0` at points of the cube
where the function is `false`; lowering its bias by less than its least positive value on the cube
removes these zeros without changing the function, which gives a sign-representing polynomial of
degree at most one. Conversely a polynomial of total degree at most one is affine.

## Main definitions

* `TauCeti.SignRepresents p f`: the polynomial `p` sign-represents the Boolean function `f`.
* `TauCeti.thresholdDegree f`: the least total degree of a polynomial sign-representing `f`.

## Main results

* `TauCeti.exists_signRepresents_totalDegree_le_card`: every Boolean function on a finite cube
  is sign-represented by a polynomial of total degree at most the number of variables.
* `TauCeti.exists_totalDegree_eq_thresholdDegree`: the threshold degree is attained.
* `TauCeti.thresholdDegree_le_iff`: `thresholdDegree f ≤ d` exactly when some polynomial of total
  degree at most `d` sign-represents `f`.
* `TauCeti.thresholdDegree_eq_zero_iff`: the threshold degree vanishes exactly for constant
  functions.
* `TauCeti.isLinearThreshold_iff_thresholdDegree_le_one`: a Boolean function is computed by a
  single neuron if and only if its threshold degree is at most one.

## References

* M. Bun and J. Thaler, *Approximate degree in classical and quantum computing*, Foundations and
  Trends in Theoretical Computer Science 15 (2022), §2.1, equation (2), for sign-representation
  and threshold degree (on `{-1, 1}ⁿ`; the encodings differ by the affine change `t ↦ 1 - 2t`,
  which preserves total degree).
* R. O'Donnell, *Analysis of Boolean Functions*, Cambridge University Press, 2014, §5.1, for the
  remark that an affine threshold representation can be perturbed to avoid zeros on the cube.
-/

public section

open MvPolynomial

namespace TauCeti

variable {ι : Type*}

/-- A real polynomial `p` *sign-represents* a Boolean function `f` when at every point `x` of the
cube the value of `p` at the `0`/`1` vector `bit x` is positive if `f x` is `true` and negative if
`f x` is `false`. -/
def SignRepresents (p : MvPolynomial ι ℝ) (f : (ι → Bool) → Bool) : Prop :=
  ∀ x, 0 < (if f x then 1 else -1) * eval (bit x) p

/-- A polynomial sign-represents `f` exactly when it is positive at the points where `f` is
`true` and negative at the points where `f` is `false`. -/
theorem signRepresents_iff {p : MvPolynomial ι ℝ} {f : (ι → Bool) → Bool} :
    SignRepresents p f ↔
      ∀ x, (f x = true → 0 < eval (bit x) p) ∧ (f x = false → eval (bit x) p < 0) := by
  refine forall_congr' fun x ↦ ?_
  cases f x <;> simp

namespace SignRepresents

variable {p : MvPolynomial ι ℝ} {f : (ι → Bool) → Bool}

/-- A sign-representing polynomial is positive where the function is `true`. -/
theorem eval_pos (h : SignRepresents p f) {x : ι → Bool} (hx : f x = true) :
    0 < eval (bit x) p :=
  (signRepresents_iff.mp h x).1 hx

/-- A sign-representing polynomial is negative where the function is `false`. -/
theorem eval_neg (h : SignRepresents p f) {x : ι → Bool} (hx : f x = false) :
    eval (bit x) p < 0 :=
  (signRepresents_iff.mp h x).2 hx

/-- A sign-representing polynomial has no zero on the cube. -/
theorem eval_ne_zero (h : SignRepresents p f) (x : ι → Bool) : eval (bit x) p ≠ 0 := by
  cases hx : f x
  · exact (h.eval_neg hx).ne
  · exact (h.eval_pos hx).ne'

/-- A function sign-represented by `p` is the test of `p` for strict positivity on the cube. -/
theorem eq_decide_pos (h : SignRepresents p f) (x : ι → Bool) :
    f x = decide (0 < eval (bit x) p) := by
  cases hx : f x
  · simp [(h.eval_neg hx).le]
  · simp [h.eval_pos hx]

end SignRepresents

/-- The *threshold degree* of a Boolean function `f`: the least total degree of a real
polynomial that sign-represents `f`. On a finite cube such a polynomial exists
(`TauCeti.exists_signRepresents_totalDegree_le_card`), so the infimum is attained
(`TauCeti.exists_totalDegree_eq_thresholdDegree`). If no polynomial sign-represents `f`, which
can happen only for infinite `ι`, the value is `0` by convention, so there `thresholdDegree f = 0`
does not mean that `f` is constant. -/
noncomputable def thresholdDegree (f : (ι → Bool) → Bool) : ℕ :=
  sInf {d | ∃ p : MvPolynomial ι ℝ, p.totalDegree ≤ d ∧ SignRepresents p f}

/-- The threshold degree is at most the total degree of any sign-representing polynomial. -/
theorem thresholdDegree_le_totalDegree {p : MvPolynomial ι ℝ} {f : (ι → Bool) → Bool}
    (h : SignRepresents p f) : thresholdDegree f ≤ p.totalDegree :=
  Nat.sInf_le ⟨p, le_rfl, h⟩

/-- The polynomial `∏ i, (X i or 1 - X i)`, choosing `X i` where `y i` is `true`, takes the value
`1` at `bit y` and `0` at every other point of the cube. -/
private theorem eval_bit_prod_ite [Fintype ι] (x y : ι → Bool) :
    eval (bit x) (∏ i, if y i then X i else 1 - X i : MvPolynomial ι ℝ) =
      if x = y then 1 else 0 := by
  rw [map_prod]
  split_ifs with hxy
  · subst hxy
    exact Finset.prod_eq_one fun i _ ↦ by cases h : x i <;> simp [h]
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hxy
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by cases h : y i <;> simp_all)

/-- Every Boolean function on a finite cube is sign-represented by a polynomial whose total
degree is at most the number of variables. -/
theorem exists_signRepresents_totalDegree_le_card [Fintype ι] (f : (ι → Bool) → Bool) :
    ∃ p : MvPolynomial ι ℝ, p.totalDegree ≤ Fintype.card ι ∧ SignRepresents p f := by
  classical
  refine ⟨∑ y, C (if f y then 1 else -1) * ∏ i, (if y i then X i else 1 - X i), ?_, fun x ↦ ?_⟩
  · refine totalDegree_finsetSum_le fun y _ ↦ (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add, Fintype.card_eq_sum_ones]
    refine (totalDegree_finsetProd _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    split_ifs
    · exact (totalDegree_X i).le
    · exact (totalDegree_sub _ _).trans (max_le (by simp) (totalDegree_X i).le)
  · simp only [map_sum, map_mul, eval_C, eval_bit_prod_ite, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    cases f x <;> norm_num

/-- On a finite cube the threshold degree is attained by a sign-representing polynomial. -/
theorem exists_totalDegree_eq_thresholdDegree [Finite ι] (f : (ι → Bool) → Bool) :
    ∃ p : MvPolynomial ι ℝ, p.totalDegree = thresholdDegree f ∧ SignRepresents p f := by
  cases nonempty_fintype ι
  obtain ⟨p, hp, h⟩ := Nat.sInf_mem (s := {d | ∃ p : MvPolynomial ι ℝ,
    p.totalDegree ≤ d ∧ SignRepresents p f}) ⟨_, exists_signRepresents_totalDegree_le_card f⟩
  exact ⟨p, le_antisymm hp (thresholdDegree_le_totalDegree h), h⟩

/-- On a finite cube, `thresholdDegree f ≤ d` exactly when some polynomial of total degree at
most `d` sign-represents `f`. -/
theorem thresholdDegree_le_iff [Finite ι] {f : (ι → Bool) → Bool} {d : ℕ} :
    thresholdDegree f ≤ d ↔ ∃ p : MvPolynomial ι ℝ, p.totalDegree ≤ d ∧ SignRepresents p f := by
  refine ⟨fun hd ↦ ?_, fun ⟨p, hp, h⟩ ↦ (thresholdDegree_le_totalDegree h).trans hp⟩
  obtain ⟨p, hp, h⟩ := exists_totalDegree_eq_thresholdDegree f
  exact ⟨p, hp.trans_le hd, h⟩

/-- The threshold degree of a Boolean function is at most the number of variables. -/
theorem thresholdDegree_le_card [Fintype ι] (f : (ι → Bool) → Bool) :
    thresholdDegree f ≤ Fintype.card ι :=
  thresholdDegree_le_iff.mpr (exists_signRepresents_totalDegree_le_card f)

/-- On a finite cube the threshold degree of `f` is `0` exactly when `f` is constant. -/
theorem thresholdDegree_eq_zero_iff [Finite ι] {f : (ι → Bool) → Bool} :
    thresholdDegree f = 0 ↔ ∃ b, ∀ x, f x = b := by
  constructor
  · intro h0
    obtain ⟨p, hp, h⟩ := exists_totalDegree_eq_thresholdDegree f
    obtain ⟨c, rfl⟩ : ∃ c, p = C c := ⟨_, totalDegree_eq_zero_iff_eq_C.mp (hp.trans h0)⟩
    exact ⟨decide (0 < c), fun x ↦ by rw [h.eq_decide_pos x, eval_C]⟩
  · rintro ⟨b, hb⟩
    refine Nat.eq_zero_of_le_zero ((thresholdDegree_le_totalDegree
      (p := C (if b then 1 else -1)) fun x ↦ ?_).trans_eq (totalDegree_C _))
    rw [hb, eval_C]
    cases b <;> norm_num

/-- **The single neuron computes exactly the functions of threshold degree at most one.** A
Boolean function is a linear threshold function, in the zero-as-`false` convention of
`TauCeti.IsLinearThreshold`, if and only if it is sign-represented by a real polynomial of total
degree at most one. -/
theorem isLinearThreshold_iff_thresholdDegree_le_one {n : ℕ} (f : (Fin n → Bool) → Bool) :
    IsLinearThreshold f ↔ thresholdDegree f ≤ 1 := by
  rw [isLinearThreshold_iff_exists_weights, thresholdDegree_le_iff]
  constructor
  · rintro ⟨w, b, hf⟩
    set ℓ : (Fin n → Bool) → ℝ := fun x ↦ (∑ j, w j * bit x j) + b with hℓ
    -- Choose `ε > 0` below every positive value of the output `ℓ` on the cube.
    obtain ⟨x₀, hx₀⟩ := Finite.exists_min fun x ↦ if 0 < ℓ x then ℓ x else 1
    set ε := (if 0 < ℓ x₀ then ℓ x₀ else 1) / 2 with hε
    have hε0 : 0 < ε := half_pos (by split_ifs with h <;> simp [h])
    have hεlt (x) (hx : 0 < ℓ x) : ε < ℓ x := by
      have := hx₀ x
      simp only [hx, ↓reduceIte] at this
      linarith
    -- The affine polynomial `ℓ - ε` has no zero on the cube and the sign of `f`.
    let a : (Fin n → ℝ) →ᵃ[ℝ] ℝ := ∑ j, w j • AffineMap.proj j + AffineMap.const ℝ _ (b - ε)
    refine ⟨a.toMvPolynomial, a.totalDegree_toMvPolynomial_le,
      signRepresents_iff.mpr fun x ↦ ?_⟩
    have ha : eval (bit x) a.toMvPolynomial = ℓ x - ε := by
      rw [AffineMap.eval_toMvPolynomial]
      simp [a, hℓ]
      ring
    have hfx := hf x
    rw [ha]
    refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
    · rw [hx, eq_comm, decide_eq_true_iff] at hfx
      linarith [hεlt x hfx]
    · rw [hx, eq_comm, decide_eq_false_iff_not, not_lt] at hfx
      linarith
  · rintro ⟨p, hp, h⟩
    obtain ⟨a, rfl⟩ := AffineMap.exists_toMvPolynomial_eq_of_totalDegree_le_one hp
    refine ⟨fun j ↦ a.linear (Pi.single j 1), a 0, fun x ↦ ?_⟩
    rw [h.eq_decide_pos x, AffineMap.toMvPolynomial_eq_sum]
    simp

end TauCeti
