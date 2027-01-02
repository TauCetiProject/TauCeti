/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Height.NumberField

import all Mathlib.NumberTheory.Height.Basic
import Mathlib.Algebra.FiniteSupport.Basic

/-!
# The affine height of a tuple

Mathlib's `Height.mulHeight` is a height on projective space: it is invariant under scaling
(`Height.mulHeight_smul_eq_mulHeight`), so it is a function of the line through a tuple rather
than of the tuple. Quantities that are not homogeneous in the tuple, such as the value
`∑ i, a i * x i` of a linear form or the determinant of a matrix, scale with their arguments, so
no bound on their height can be stated in terms of the projective heights of the arguments, which
are scale-invariant. This file defines the **affine
height** of a tuple `x : ι → K`, the projective height of the tuple with a coordinate `1`
appended:

`Height.mulHeightAff x = Height.mulHeight fun o : Option ι ↦ o.elim 1 x`,

and its logarithm `Height.logHeightAff`. For a finite index type `ι`, the local factor at each
place is `max (⨆ i, v (x i)) 1` (`Height.mulHeightAff_eq`), so the affine height is the tuple
analogue of `Height.mulHeight₁` and agrees with it on a one-element tuple
(`Height.mulHeightAff_unique`, `Height.mulHeightAff_fin_one`).

The affine height is deliberately not invariant under scaling
(`Height.exists_mulHeightAff_smul_ne`). What it gains is domination: for finite index types, it
bounds the projective height of the tuple and the height of every coordinate, and it can only
drop under re-indexing. In the other direction, it is bounded above by the product of the
scalar heights of the coordinates.

## Main definitions

* `Height.mulHeightAff`: the multiplicative affine height of a tuple.
* `Height.logHeightAff`: its logarithm.

## Main results

* `Height.mulHeightAff_eq`: for finite `ι`, the affine height as a product of the local factors
  `max (⨆ i, v (x i)) 1`; `Height.prod_mulHeightAff_eq` and `Height.prod_mulHeightAff_pow_eq`
  split a finite product of (powers of) affine heights into the products of these local factors
  place by place.
* `Height.iSup_option_elim_eq_max`, `Height.iSup_option_elim_smul_le`: the local factor
  `max (⨆ i, v (x i)) 1` for any multiplicative `v`, and, for nonnegative `v`, its bound for a
  scalar multiple; `Height.mul_log_iSup_option_elim_smul_le` turns a logarithmic bound for `v c`
  and the local sup norm of `x` into one for the local factor of `c • x`.
* `Height.hasFiniteMulSupport_max_iSup_nonarchAbsVal`: the nonarchimedean local factors are `1`
  at all but finitely many places.
* `Height.mulHeight_le_mulHeightAff`, `Height.mulHeight₁_le_mulHeightAff`: for finite `ι`, the
  affine height dominates the projective height of the tuple and the height of each coordinate.
  The second fails for `Height.mulHeight`.
* `Height.mulHeightAff_le_prod_mulHeight₁`: for finite `ι`, the affine height is at most
  `∏ i, mulHeight₁ (x i)`; `Height.logHeightAff_le_sum_logHeight₁` is its logarithmic form.
* `Height.exists_mulHeightAff_le_mulHeight₁_pow_card`: the affine height is at most the power
  `card ι` of the height of some coordinate;
  `Height.exists_logHeightAff_le_card_mul_logHeight₁` is its logarithmic form.
* `Height.mulHeight_le_prod_mulHeight₁` and `Height.logHeight_le_sum_logHeight₁` give the
  corresponding projective bounds by comparing projective and affine heights.
* `Height.mulHeightAff_comp_le`, `Height.mulHeightAff_comp_equiv`: monotonicity under
  re-indexing between finite index types, and equality for a bijection between arbitrary ones.
* `Height.mulHeight_cons_one`: for `x : Fin n → K`, prepending the coordinate `1` with
  `Fin.cons` instead of appending it gives the same height.
* `Height.mulHeightAff_zero`, `Height.mulHeightAff_one`: the zero tuple and the
  tuple of ones have affine height `1`.
* `Height.mulHeightAff_unique`, `Height.mulHeightAff_fin_one`: on a one-element tuple the
  affine height is `Height.mulHeight₁`; `Height.mulHeightAff_const`: so it is on a constant
  tuple over any nonempty index type.
* `Height.exists_mulHeightAff_smul_ne`: the affine height is not invariant under scaling.

## Implementation notes

The appended coordinate is indexed by `none : Option ι`. The type `Option ι` is finite when `ι`
is, and re-indexing along `f : ι → ι'` becomes re-indexing along `Option.map f`.

The finiteness of the multiplicative support of the nonarchimedean local factors rests on
`Height.hasFiniteMulSupport_iSup_nonarchAbsVal`, which is `private` in
`Mathlib/NumberTheory/Height/Basic.lean`; it is reached by `import all`, as Mathlib's own
`Mathlib/NumberTheory/Height/MvPolynomial.lean` does.

## References

* E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*, Cambridge University Press,
  2006, §1.5.
* The statements and proofs follow `ArithmeticHeights/Affine.lean` of `rwst/Subspace-Theorems`
  (commit `e443c24`, Apache 2.0), restated against Mathlib's height API.
-/

public section

open Real

namespace Height

open AdmissibleAbsValues

variable {K : Type*} [Field K] [AdmissibleAbsValues K] {ι ι' : Type*}

/-- The **affine height** of a tuple `x : ι → K`: the projective height `Height.mulHeight` of
the tuple with a coordinate `1` appended.

Unlike `Height.mulHeight` it is not invariant under scaling
(`Height.exists_mulHeightAff_smul_ne`); for finite `ι` it dominates the projective height
(`Height.mulHeight_le_mulHeightAff`) and the height of every coordinate
(`Height.mulHeight₁_le_mulHeightAff`). -/
noncomputable def mulHeightAff (x : ι → K) : ℝ :=
  mulHeight fun o : Option ι ↦ o.elim 1 x

/-- The **affine logarithmic height** of a tuple, the logarithm of `Height.mulHeightAff`. -/
noncomputable def logHeightAff (x : ι → K) : ℝ :=
  log (mulHeightAff x)

/-- The defining formula of `Height.mulHeightAff`, to unfold it into `Height.mulHeight`. -/
lemma mulHeightAff_def (x : ι → K) :
    mulHeightAff x = mulHeight fun o : Option ι ↦ o.elim 1 x :=
  (rfl)

/-- The defining formula of `Height.logHeightAff` as the logarithm of `Height.mulHeightAff`. -/
lemma logHeightAff_eq_log_mulHeightAff (x : ι → K) : logHeightAff x = log (mulHeightAff x) :=
  (rfl)

/-- The affine height does not change under a bijective re-indexing. -/
lemma mulHeightAff_comp_equiv (e : ι ≃ ι') (x : ι' → K) :
    mulHeightAff (x ∘ e) = mulHeightAff x := by
  have h : (fun o : Option ι ↦ o.elim 1 (x ∘ e)) =
      (fun o : Option ι' ↦ o.elim 1 x) ∘ Equiv.optionCongr e := by ext (_ | _) <;> rfl
  rw [mulHeightAff_def, mulHeightAff_def, h, mulHeight_comp_equiv]

/-- The tuple of ones has affine height `1`: appending a coordinate `1` gives the tuple of ones
on `Option ι`. -/
@[simp]
lemma mulHeightAff_one : mulHeightAff (1 : ι → K) = 1 := by
  have h : (fun o : Option ι ↦ o.elim 1 (1 : ι → K)) = 1 := by ext (_ | _) <;> rfl
  rw [mulHeightAff_def, h, mulHeight_one]

/-- The tuple of ones has affine logarithmic height `0`. -/
@[simp]
lemma logHeightAff_one : logHeightAff (1 : ι → K) = 0 := by
  simp [logHeightAff_eq_log_mulHeightAff]

/-- The logarithmic form of `Height.mulHeightAff_comp_equiv`. -/
lemma logHeightAff_comp_equiv (e : ι ≃ ι') (x : ι' → K) :
    logHeightAff (x ∘ e) = logHeightAff x := by
  simp only [logHeightAff_eq_log_mulHeightAff, mulHeightAff_comp_equiv]

/-- The affine height may equally be computed by prepending the coordinate `1` to a tuple
indexed by `Fin n`: the projective height of `Fin.cons 1 x` is `Height.mulHeightAff x`. -/
@[simp]
lemma mulHeight_cons_one {n : ℕ} (x : Fin n → K) :
    mulHeight (Fin.cons 1 x : Fin (n + 1) → K) = mulHeightAff x := by
  have h : (Fin.cons 1 x : Fin (n + 1) → K) = (fun o : Option (Fin n) ↦ o.elim 1 x) ∘
      finSuccEquiv n := by
    funext i
    cases i using Fin.cases <;> simp
  rw [h, mulHeight_comp_equiv, mulHeightAff_def]

/-- The logarithmic form of `Height.mulHeight_cons_one`. -/
@[simp]
lemma logHeight_cons_one {n : ℕ} (x : Fin n → K) :
    logHeight (Fin.cons 1 x : Fin (n + 1) → K) = logHeightAff x := by
  rw [logHeight_eq_log_mulHeight, mulHeight_cons_one, logHeightAff_eq_log_mulHeightAff]

/-- The affine height of a constant tuple on a nonempty index type is the height of its value.
No finiteness is needed: the coordinates take only the values `1` and `x`. -/
@[simp]
lemma mulHeightAff_const [Nonempty ι] (x : K) :
    mulHeightAff (fun _ : ι ↦ x) = mulHeight₁ x := by
  have key (v : AbsoluteValue K ℝ) : ⨆ o : Option ι, v (o.elim 1 fun _ ↦ x) = max (v x) 1 := by
    refine ciSup_eq_of_forall_le_of_forall_lt_exists_gt (fun o ↦ ?_) fun c hc ↦ ?_
    · cases o <;> simp
    rcases le_total 1 (v x) with h | h
    · exact ⟨some (Classical.arbitrary ι), by simpa [max_eq_left h] using hc⟩
    · exact ⟨none, by simpa [max_eq_right h] using hc⟩
  have hx : (fun o : Option ι ↦ o.elim 1 fun _ ↦ x) ≠ 0 := fun h ↦ one_ne_zero (congrFun h none)
  simp only [mulHeightAff_def, mulHeight_eq hx, key, mulHeight₁_eq]

/-- The logarithmic form of `Height.mulHeightAff_const`. -/
@[simp]
lemma logHeightAff_const [Nonempty ι] (x : K) :
    logHeightAff (fun _ : ι ↦ x) = logHeight₁ x := by
  rw [logHeightAff_eq_log_mulHeightAff, mulHeightAff_const, logHeight₁_eq_log_mulHeight₁]

/-- The zero tuple has affine height `1`, with no finiteness assumption on its index type. -/
@[simp]
lemma mulHeightAff_zero : mulHeightAff (0 : ι → K) = 1 := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · rw [Subsingleton.elim (0 : ι → K) 1, mulHeightAff_one]
  · exact (mulHeightAff_const (0 : K)).trans mulHeight₁_zero

/-- The zero tuple has affine logarithmic height `0`. -/
@[simp]
lemma logHeightAff_zero : logHeightAff (0 : ι → K) = 0 := by
  simp [logHeightAff_eq_log_mulHeightAff]

section Finite

variable [Finite ι] [Finite ι']

section LocalFactor

variable {F : Type*}

section GroupWithZero

variable {G₀ : Type*} [GroupWithZero G₀] [FunLike F G₀ ℝ] [MonoidWithZeroHomClass F G₀ ℝ]
  [NonnegHomClass F G₀ ℝ]

/-- The local sup norm `⨆ i, v (x i)` of a finite tuple is positive exactly when the tuple is
nonzero. -/
@[simp]
lemma iSup_apply_pos_iff {v : F} {x : ι → G₀} : 0 < ⨆ i, v (x i) ↔ x ≠ 0 := by
  refine ⟨?_, fun hx ↦ ?_⟩
  · rintro h rfl
    simp at h
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  exact ((apply_nonneg v _).lt_of_ne' ((map_ne_zero v).mpr hi)).trans_le
    (Finite.le_ciSup_of_le i le_rfl)

end GroupWithZero

variable {M₀ : Type*} [MulZeroOneClass M₀] [FunLike F M₀ ℝ] [MonoidWithZeroHomClass F M₀ ℝ]
  [NonnegHomClass F M₀ ℝ]

omit [NonnegHomClass F M₀ ℝ] in
/-- The local sup norm of a tuple with a coordinate `1` appended is at least `1`. -/
lemma one_le_iSup_option_elim (v : F) (x : ι → M₀) : 1 ≤ ⨆ o : Option ι, v (o.elim 1 x) :=
  Finite.le_ciSup_of_le none (by simp)

omit [NonnegHomClass F M₀ ℝ] in
/-- The local factor of the affine height: the local sup norm of a tuple with a coordinate `1`
appended is `max (⨆ i, v (x i)) 1`. -/
lemma iSup_option_elim_eq_max (v : F) (x : ι → M₀) :
    ⨆ o : Option ι, v (o.elim 1 x) = max (⨆ i, v (x i)) 1 := by
  refine le_antisymm (ciSup_le fun o ↦ ?_) (max_le ?_ (one_le_iSup_option_elim v x))
  · cases o with
    | none => simp
    | some i => exact le_max_of_le_left (Finite.le_ciSup_of_le i le_rfl)
  · cases isEmpty_or_nonempty ι with
    | inl h => simpa using zero_le_one.trans (one_le_iSup_option_elim v x)
    | inr h => exact ciSup_le fun i ↦ Finite.le_ciSup_of_le (some i) le_rfl

omit [Finite ι] in
/-- The local factor of the affine height of a scalar multiple `c • x` is at most
`max (v c * ⨆ i, v (x i)) 1`. -/
lemma iSup_option_elim_smul_le (v : F) (c : M₀) (x : ι → M₀) :
    ⨆ o : Option ι, v (o.elim 1 (c • x)) ≤ max (v c * ⨆ i, v (x i)) 1 := by
  rw [Real.mul_iSup_of_nonneg (apply_nonneg v c)]
  by_cases hb : BddAbove (Set.range fun o : Option ι ↦ v (o.elim 1 (c • x)))
  · refine ciSup_le fun o ↦ ?_
    cases o with
    | none => simp
    | some i =>
      refine le_max_of_le_left (le_ciSup_of_le (hb.mono ?_) i (by simp [map_mul]))
      rintro _ ⟨j, rfl⟩
      exact ⟨some j, by simp [map_mul]⟩
  · rw [Real.iSup_of_not_bddAbove hb]
    exact zero_le_one.trans (le_max_right _ _)

/-- A logarithmic bound `m * log (v c) + m * log (⨆ i, v (x i)) ≤ B` with `0 ≤ B` bounds `m`
times the logarithm of the local factor of the affine height of `c • x`. -/
lemma mul_log_iSup_option_elim_smul_le (v : F) {x : ι → M₀} {c : M₀} {m B : ℝ} (hB : 0 ≤ B)
    (h : m * log (v c) + m * log (⨆ i, v (x i)) ≤ B) :
    m * log (⨆ o : Option ι, v (o.elim 1 (c • x))) ≤ B := by
  have hA := one_le_iSup_option_elim v (c • x)
  -- for `m ≤ 0` the left side is nonpositive, since the local factor is at least `1`
  rcases le_or_gt m 0 with hm | hm
  · exact (mul_nonpos_of_nonpos_of_nonneg hm (log_nonneg hA)).trans hB
  calc m * log (⨆ o : Option ι, v (o.elim 1 (c • x)))
      ≤ m * log (max (v c * ⨆ i, v (x i)) 1) :=
        mul_le_mul_of_nonneg_left (log_le_log (zero_lt_one.trans_le hA)
          (iSup_option_elim_smul_le v c x)) hm.le
    _ ≤ B := by
      rcases le_total (v c * ⨆ i, v (x i)) 1 with h1 | h1
      · simpa [max_eq_right h1] using hB
      · -- `1 ≤ v c * ⨆ i, v (x i)` forces both factors to be nonzero
        obtain ⟨hvc, hs⟩ := mul_ne_zero_iff.mp (one_pos.trans_le h1).ne'
        rwa [max_eq_left h1, log_mul hvc hs, mul_add]

end LocalFactor

/-- The affine height as a product of local factors: at each place `v` the factor is
`max (⨆ i, v (x i)) 1`, the tuple analogue of the local factor `max (v x) 1` of
`Height.mulHeight₁`. -/
lemma mulHeightAff_eq (x : ι → K) :
    mulHeightAff x = (archAbsVal.map fun v ↦ max (⨆ i, v (x i)) 1).prod *
      ∏ᶠ v : nonarchAbsVal, max (⨆ i, v.val (x i)) 1 := by
  have hx : (fun o : Option ι ↦ o.elim 1 x) ≠ 0 := fun h ↦ one_ne_zero (congrFun h none)
  simp only [mulHeightAff_def, mulHeight_eq hx, iSup_option_elim_eq_max]

/-- The nonarchimedean local factor `max (⨆ i, v (x i)) 1` of the affine height is `1` at all
but finitely many places. -/
lemma hasFiniteMulSupport_max_iSup_nonarchAbsVal (x : ι → K) :
    (fun v : nonarchAbsVal ↦ max (⨆ i, v.val (x i)) 1).HasFiniteMulSupport := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [Function.HasFiniteMulSupport]
  fun_prop (disch := exact hx)

/-- If a nonzero value is bounded place by place by the `d`-th power of the affine local
factors of `x`, with an extra factor `C` at the archimedean places, then
`1 ≤ C ^ totalWeight K * mulHeightAff x ^ d`. The factor `C` can be smaller than one. -/
lemma one_le_pow_mul_mulHeightAff_pow {z : K} (hz : z ≠ 0) (x : ι → K) {C : ℝ}
    (d : ℕ)
    (harch : ∀ v ∈ archAbsVal, v z ≤ C * max (⨆ i, v (x i)) 1 ^ d)
    (hnonarch : ∀ v ∈ nonarchAbsVal, v z ≤ max (⨆ i, v (x i)) 1 ^ d) :
    1 ≤ C ^ totalWeight K * mulHeightAff x ^ d := by
  have harch_prod : (archAbsVal.map fun v ↦ C * max (⨆ i, v (x i)) 1 ^ d).prod =
      C ^ totalWeight K * (archAbsVal.map fun v ↦ max (⨆ i, v (x i)) 1).prod ^ d := by
    simp only [Multiset.prod_map_mul, Multiset.prod_map_pow, Multiset.map_const',
      Multiset.prod_replicate, totalWeight]
  calc
    1 = _ := (product_formula hz).symm
    _ ≤ (archAbsVal.map fun v ↦ C * max (⨆ i, v (x i)) 1 ^ d).prod *
        ∏ᶠ v : nonarchAbsVal, max (⨆ i, v.val (x i)) 1 ^ d :=
      mul_le_mul
        (Multiset.prod_map_le_prod_map₀ _ _ (fun v _ ↦ v.nonneg _) harch)
        (finprod_le_finprod₀ (hasFiniteMulSupport hz) (fun v ↦ v.val.nonneg _)
          ((hasFiniteMulSupport_max_iSup_nonarchAbsVal x).pow d) fun v ↦ hnonarch v v.prop)
        (finprod_nonneg fun v ↦ v.val.nonneg _)
        (Multiset.prod_map_nonneg fun v hv ↦ (v.nonneg _).trans (harch v hv))
    _ = _ := by
      rw [harch_prod]
      simp only [mulHeightAff_eq, mul_pow, mul_assoc,
        finprod_pow (hasFiniteMulSupport_max_iSup_nonarchAbsVal x)]

/-- A finite product of powers of affine heights, split place by place: the local factor at `v`
is the product `∏ k, max (⨆ i, v (y k i)) 1 ^ d k` of the powers of the local factors of the
tuples `y k`. -/
lemma prod_mulHeightAff_pow_eq {κ : Type*} [Fintype κ] {ι : κ → Type*} [∀ k, Finite (ι k)]
    (y : ∀ k, ι k → K) (d : κ → ℕ) :
    ∏ k, mulHeightAff (y k) ^ d k =
      (archAbsVal.map fun v ↦ ∏ k, max (⨆ i, v (y k i)) 1 ^ d k).prod *
        ∏ᶠ v : nonarchAbsVal, ∏ k, max (⨆ i, v.val (y k i)) 1 ^ d k := by
  simp only [mulHeightAff_eq, mul_pow, ← Multiset.prod_map_pow]
  rw [Finset.prod_mul_distrib, Multiset.prod_map_prod, finprod_prod_comm _ _ fun k _ ↦
    Function.HasFiniteMulSupport.fun_pow (hasFiniteMulSupport_max_iSup_nonarchAbsVal (y k)) (d k)]
  exact congrArg _ (Finset.prod_congr rfl fun k _ ↦
    finprod_pow (hasFiniteMulSupport_max_iSup_nonarchAbsVal (y k)) (d k))

/-- A finite product of affine heights, split place by place: the local factor at `v` is the
product `∏ k, max (⨆ i, v (y k i)) 1` of the local factors of the tuples `y k`. -/
lemma prod_mulHeightAff_eq {κ : Type*} [Fintype κ] {ι : κ → Type*} [∀ k, Finite (ι k)]
    (y : ∀ k, ι k → K) :
    ∏ k, mulHeightAff (y k) = (archAbsVal.map fun v ↦ ∏ k, max (⨆ i, v (y k i)) 1).prod *
      ∏ᶠ v : nonarchAbsVal, ∏ k, max (⨆ i, v.val (y k i)) 1 := by
  simpa only [Pi.one_apply, pow_one] using prod_mulHeightAff_pow_eq y 1

/-- The affine height of a tuple is at least `1`. -/
lemma one_le_mulHeightAff (x : ι → K) : 1 ≤ mulHeightAff x :=
  one_le_mulHeight _

/-- The affine height of a tuple is positive. -/
lemma mulHeightAff_pos (x : ι → K) : 0 < mulHeightAff x :=
  mulHeight_pos _

/-- The affine height of a tuple is nonzero. -/
lemma mulHeightAff_ne_zero (x : ι → K) : mulHeightAff x ≠ 0 :=
  mulHeight_ne_zero _

/-- The affine logarithmic height of a tuple is nonnegative. -/
lemma logHeightAff_nonneg (x : ι → K) : 0 ≤ logHeightAff x :=
  logHeight_nonneg _

/-- The projective height of a tuple is at most its affine height. -/
lemma mulHeight_le_mulHeightAff (x : ι → K) : mulHeight x ≤ mulHeightAff x :=
  mulHeight_comp_le some fun o : Option ι ↦ o.elim 1 x

/-- The logarithmic form of `Height.mulHeight_le_mulHeightAff`. -/
lemma logHeight_le_logHeightAff (x : ι → K) : logHeight x ≤ logHeightAff x :=
  log_le_log (mulHeight_pos _) (mulHeight_le_mulHeightAff x)

/-- The affine height of `x ∘ f` is at most that of `x`, for any re-indexing `f`. -/
lemma mulHeightAff_comp_le (f : ι → ι') (x : ι' → K) :
    mulHeightAff (x ∘ f) ≤ mulHeightAff x := by
  have h : (fun o : Option ι ↦ o.elim 1 (x ∘ f)) =
      (fun o : Option ι' ↦ o.elim 1 x) ∘ Option.map f := by ext (_ | _) <;> rfl
  rw [mulHeightAff_def, mulHeightAff_def, h]
  exact mulHeight_comp_le _ _

/-- The logarithmic form of `Height.mulHeightAff_comp_le`. -/
lemma logHeightAff_comp_le (f : ι → ι') (x : ι' → K) :
    logHeightAff (x ∘ f) ≤ logHeightAff x :=
  log_le_log (mulHeightAff_pos _) (mulHeightAff_comp_le f x)

end Finite

/-- On a one-element tuple the affine height is the height `Height.mulHeight₁` of the unique
coordinate. -/
lemma mulHeightAff_unique [Unique ι] (x : ι → K) : mulHeightAff x = mulHeight₁ (x default) := by
  simp [mulHeightAff_eq, mulHeight₁_eq]

/-- The logarithmic form of `Height.mulHeightAff_unique`. -/
lemma logHeightAff_unique [Unique ι] (x : ι → K) : logHeightAff x = logHeight₁ (x default) := by
  rw [logHeightAff_eq_log_mulHeightAff, logHeight₁_eq_log_mulHeight₁, mulHeightAff_unique]

/-- The affine height of `![x]` is `Height.mulHeight₁ x`: with the appended coordinate `1`, the
affine height of a one-element tuple recovers the height of its entry. -/
@[simp]
lemma mulHeightAff_fin_one (x : K) : mulHeightAff ![x] = mulHeight₁ x :=
  mulHeightAff_unique _

/-- The logarithmic form of `Height.mulHeightAff_fin_one`. -/
@[simp]
lemma logHeightAff_fin_one (x : K) : logHeightAff ![x] = logHeight₁ x :=
  logHeightAff_unique _

/-- The height of each coordinate is at most the affine height of the tuple. The analogous
bound for `Height.mulHeight` is false, since the projective height is invariant under scaling. -/
lemma mulHeight₁_le_mulHeightAff [Finite ι] (x : ι → K) (i : ι) :
    mulHeight₁ (x i) ≤ mulHeightAff x := by
  simpa [mulHeightAff_unique] using mulHeightAff_comp_le (fun _ : Unit ↦ i) x

/-- The logarithmic form of `Height.mulHeight₁_le_mulHeightAff`. -/
lemma logHeight₁_le_logHeightAff [Finite ι] (x : ι → K) (i : ι) :
    logHeight₁ (x i) ≤ logHeightAff x :=
  log_le_log (mulHeight₁_pos _) (mulHeight₁_le_mulHeightAff x i)

/-- The affine height is at most the product of the scalar heights of its coordinates. -/
lemma mulHeightAff_le_prod_mulHeight₁ [Fintype ι] (x : ι → K) :
    mulHeightAff x ≤ ∏ i, mulHeight₁ (x i) := by
  classical
  -- The affine tuple occurs among the coordinates of the Segre product of `(x i, 1)`.
  let e : Option ι → ι → Fin 2 := fun o i ↦ if o = some i then 0 else 1
  have he : (fun o : Option ι ↦ o.elim 1 x) =
      (fun s : ι → Fin 2 ↦ ∏ i, ![x i, 1] (s i)) ∘ e := by
    funext o
    cases o with
    | none => simp [e]
    | some j => simp [e, apply_ite]
  rw [mulHeightAff_def, he]
  calc
    _ ≤ mulHeight (fun s : ι → Fin 2 ↦ ∏ i, ![x i, 1] (s i)) := mulHeight_comp_le e _
    _ = ∏ i, mulHeight₁ (x i) := by
      rw [mulHeight_fun_prod_eq (by simp)]
      simp only [mulHeight₁_eq_mulHeight]

/-- Some coordinate `x j` satisfies `mulHeightAff x ≤ mulHeight₁ (x j) ^ card ι`. -/
lemma exists_mulHeightAff_le_mulHeight₁_pow_card [Fintype ι] [Nonempty ι] (x : ι → K) :
    ∃ j, mulHeightAff x ≤ mulHeight₁ (x j) ^ Fintype.card ι := by
  obtain ⟨j, hj⟩ := Finite.exists_max fun j ↦ mulHeight₁ (x j)
  exact ⟨j, (mulHeightAff_le_prod_mulHeight₁ x).trans <|
    (Finset.prod_le_prod₀ (fun i _ ↦ mulHeight₁_nonneg (x i)) fun i _ ↦ hj i).trans_eq (by simp)⟩

/-- The affine logarithmic height is at most the sum of the scalar logarithmic heights. -/
lemma logHeightAff_le_sum_logHeight₁ [Fintype ι] (x : ι → K) :
    logHeightAff x ≤ ∑ i, logHeight₁ (x i) := by
  simpa [logHeightAff_eq_log_mulHeightAff, logHeight₁_eq_log_mulHeight₁,
    Real.log_prod (fun i _ ↦ mulHeight₁_ne_zero (x i))] using
    Real.log_le_log (mulHeightAff_pos x) (mulHeightAff_le_prod_mulHeight₁ x)

/-- Some coordinate `x j` satisfies `logHeightAff x ≤ card ι * logHeight₁ (x j)`. -/
lemma exists_logHeightAff_le_card_mul_logHeight₁ [Fintype ι] [Nonempty ι] (x : ι → K) :
    ∃ j, logHeightAff x ≤ Fintype.card ι * logHeight₁ (x j) := by
  obtain ⟨j, hj⟩ := exists_mulHeightAff_le_mulHeight₁_pow_card x
  exact ⟨j, by simpa [logHeightAff_eq_log_mulHeightAff, logHeight₁_eq_log_mulHeight₁] using
    Real.log_le_log (mulHeightAff_pos x) hj⟩

/-- The projective height `mulHeight x` is at most the product of the scalar heights of the
coordinates of `x`. -/
lemma mulHeight_le_prod_mulHeight₁ [Fintype ι] (x : ι → K) : mulHeight x ≤ ∏ i, mulHeight₁ (x i) :=
  (mulHeight_le_mulHeightAff x).trans (mulHeightAff_le_prod_mulHeight₁ x)

/-- The projective logarithmic height `logHeight x` is at most the sum of the scalar
logarithmic heights of the coordinates of `x`. -/
lemma logHeight_le_sum_logHeight₁ [Fintype ι] (x : ι → K) : logHeight x ≤ ∑ i, logHeight₁ (x i) :=
  (logHeight_le_logHeightAff x).trans (logHeightAff_le_sum_logHeight₁ x)

/-- **The affine height is not invariant under scaling.** Over `ℚ`, doubling the tuple `![1]`
changes its affine height from `1` to `2`, while the projective height of every tuple is
unchanged by scaling (`Height.mulHeight_smul_eq_mulHeight`). -/
theorem exists_mulHeightAff_smul_ne :
    ∃ (c : ℚ) (x : Fin 1 → ℚ), c ≠ 0 ∧ mulHeightAff (c • x) ≠ mulHeightAff x := by
  refine ⟨2, ![1], two_ne_zero, ?_⟩
  have h2 : mulHeight₁ (2 : ℚ) = 2 := by exact_mod_cast Rat.mulHeight₁_natCast 2
  simp [Matrix.smul_cons, h2]

/-! ### Examples -/

/-- Over `ℚ`, the tuples `![1]` and `![2]` have affine heights `1` and `2` but the same
projective height `1`. -/
example :
    mulHeightAff (![1] : Fin 1 → ℚ) = 1 ∧ mulHeightAff (![2] : Fin 1 → ℚ) = 2 ∧
      mulHeight (![1] : Fin 1 → ℚ) = 1 ∧ mulHeight (![2] : Fin 1 → ℚ) = 1 := by
  have h2 : mulHeight₁ (2 : ℚ) = 2 := by exact_mod_cast Rat.mulHeight₁_natCast 2
  simp [h2]

end Height
