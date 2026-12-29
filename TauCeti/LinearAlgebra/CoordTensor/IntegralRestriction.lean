/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Ring.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import TauCeti.Analysis.AbsoluteValue.LogTwo
public import TauCeti.LinearAlgebra.CoordTensor.Pad
import Mathlib.Data.Fintype.Order
import TauCeti.Algebra.Order.AbsoluteValue.Basic
import TauCeti.Analysis.AbsoluteValue.LinearForms

/-!
# Integral restrictions and the entry size of coordinate tensors

Let `v` be an absolute value on a commutative semiring `R`, with "valuation ring"
`O_v = {x : v x ≤ 1}`. A coordinate tensor `U` is an *integral restriction* of `T` for `v`,
`TauCeti.CoordTensor.IsIntegralRestriction v U T`, when `U` is a restriction of `T`
(`TauCeti.CoordTensor.restrictLE`) by matrices with entries in `O_v`, one at each party.

The *entry size* `e_v(T) = log₂ max_x v(T_x)` of a tensor `T`, with the value `⊥` (that is,
`-∞`) at zero tensors, is `TauCeti.CoordTensor.entrySize v T`. It is additive under the Kronecker
product, moves by `log₂ v(c)` under scaling by `c ≠ 0`, is unchanged by padding, and, for a
nonarchimedean `v`, does not increase under integral restrictions, whose entries are
`O_v`-linear combinations of the entries of `T`. These are the laws of a flexible price
(`TauCeti.IsFlexiblePrice`), and integral restrictions are the restrictions under which flexible
prices are monotone.

## Main definitions

* `TauCeti.CoordTensor.IsIntegralRestriction`: restriction by matrices with entries in `O_v`.
* `TauCeti.CoordTensor.entrySize`: the entry size `log₂ max_x v(T_x)`.

## Main results

* `TauCeti.CoordTensor.IsIntegralRestriction.refl`,
  `TauCeti.CoordTensor.IsIntegralRestriction.trans`: integral restriction is reflexive, and
  transitive for a nonarchimedean absolute value.
* `TauCeti.CoordTensor.IsIntegralRestriction.add`,
  `TauCeti.CoordTensor.IsIntegralRestriction.mul`: integral restriction is compatible with the
  direct sum and the Kronecker product.
* `TauCeti.CoordTensor.IsIntegralRestriction.map`, `TauCeti.CoordTensor.entrySize_map`: a ring
  homomorphism that carries `O_v` into `O_w` carries integral restrictions for `v` to those for
  `w`, and a map `f` with `w ∘ f = v` carries the entry size for `v` to that for `w`.
* `TauCeti.CoordTensor.isIntegralRestriction_trivial_iff`: for the trivial absolute value,
  integral restrictions are all restrictions.
* `TauCeti.CoordTensor.isIntegralRestriction_of_coeff_eq`: reading the coordinates of `T` through
  maps of indices gives an integral restriction of `T`.
* `TauCeti.CoordTensor.isIntegralRestriction_coeff_smul_one`: every entry of `T`, as a scalar
  tensor, is an integral restriction of `T`.
* `TauCeti.CoordTensor.isIntegralRestriction_of_coeff_eq_mul_prod`: `c` times a simple tensor with
  factors in `O_v` is an integral restriction of the scalar tensor `c`.
* `TauCeti.CoordTensor.entrySize_eq_sup_logTwo`: the entry size is the largest `log₂ v(T_x)`.
* `TauCeti.CoordTensor.entrySize_mul`, `TauCeti.CoordTensor.entrySize_smul`,
  `TauCeti.CoordTensor.entrySize_pad`, `TauCeti.CoordTensor.IsIntegralRestriction.entrySize_le`:
  the laws of a flexible price for the entry size.
* `TauCeti.CoordTensor.entrySize_eq_zero_of_forall_abv_le_one`: a tensor whose coordinates all
  have absolute value at most `1`, with equality at one of them, has entry size `0`.
* `TauCeti.CoordTensor.entrySize_add`: with at least one party, the entry size of a direct sum is
  the maximum of the entry sizes.

## References

* OpenAI, *Adelic comparison for tensors and Hodge filtrations*, December 11, 2026 edition, in the
  repository [openai/math](https://github.com/openai/math); not peer reviewed. The laws of the
  entry size under Kronecker products, scaling and integral restrictions are among the rules that
  Theorem A.1 (1)–(2), p. 6, states for its price functionals; the direct-sum rule there is a
  different one. That paper uses natural logarithms.
-/

public section

open Matrix

namespace TauCeti.CoordTensor

variable {R ι : Type*} [CommSemiring R]

section IntegralRestriction

variable [Fintype ι] [DecidableEq ι] {v : AbsoluteValue R ℝ} {T T' U : CoordTensor R ι}

/-- `U` is an integral restriction of `T` for the absolute value `v`: `U = (⊗_p A_p) · T` for
matrices `A_p` with entries in `O_v = {x : v x ≤ 1}`, one at each party. -/
def IsIntegralRestriction (v : AbsoluteValue R ℝ) (U T : CoordTensor R ι) : Prop :=
  ∃ A : ∀ p, Matrix (Fin (U.dim p)) (Fin (T.dim p)) R,
    (∀ p i j, v (A p i j) ≤ 1) ∧ U.coeff = kroneckerPi A *ᵥ T.coeff

/-- Integral restriction unfolded. -/
theorem isIntegralRestriction_iff :
    IsIntegralRestriction v U T ↔ ∃ A : ∀ p, Matrix (Fin (U.dim p)) (Fin (T.dim p)) R,
      (∀ p i j, v (A p i j) ≤ 1) ∧ U.coeff = kroneckerPi A *ᵥ T.coeff :=
  Iff.rfl

/-- An integral restriction is a restriction. -/
theorem IsIntegralRestriction.restrictLE (h : IsIntegralRestriction v U T) : U.restrictLE T :=
  let ⟨A, _, hA⟩ := h
  restrictLE_iff.mpr ⟨A, hA⟩

/-- Reading the coordinates of `T` through maps `f p` of the indices of each party gives an integral
restriction of `T`. -/
theorem isIntegralRestriction_of_coeff_eq [Nontrivial R] (v : AbsoluteValue R ℝ)
    (f : ∀ p, Fin (U.dim p) → Fin (T.dim p)) (h : ∀ x, U.coeff x = T.coeff fun p => f p (x p)) :
    IsIntegralRestriction v U T := by
  refine ⟨fun p => (1 : Matrix (Fin (T.dim p)) (Fin (T.dim p)) R).submatrix (f p) id,
    fun p i j => ?_, (funext h).trans (kroneckerPi_one_submatrix_mulVec f T.coeff).symm⟩
  simp only [submatrix_apply, Matrix.one_apply]
  split_ifs <;> simp

/-- Every tensor is an integral restriction of itself. -/
@[refl]
theorem IsIntegralRestriction.refl [Nontrivial R] (v : AbsoluteValue R ℝ) (T : CoordTensor R ι) :
    IsIntegralRestriction v T T :=
  isIntegralRestriction_of_coeff_eq v (fun _ i => i) fun _ => rfl

/-- For a nonarchimedean absolute value, integral restriction is transitive. -/
theorem IsIntegralRestriction.trans (hv : IsNonarchimedean v)
    (h₁ : IsIntegralRestriction v U T) (h₂ : IsIntegralRestriction v T T') :
    IsIntegralRestriction v U T' := by
  obtain ⟨A, hA₁, hA₂⟩ := h₁
  obtain ⟨B, hB₁, hB₂⟩ := h₂
  refine ⟨fun p => A p * B p, fun p i j => ?_, by rw [hA₂, hB₂, mulVec_mulVec, kroneckerPi_mul]⟩
  simpa only [mul_apply'] using
    v.apply_dotProduct_le_one_of_isNonarchimedean hv (hA₁ p i) fun k => hB₁ p k j

/-- Integral restriction is compatible with the direct sum. -/
theorem IsIntegralRestriction.add {U' : CoordTensor R ι} (h : IsIntegralRestriction v U T)
    (h' : IsIntegralRestriction v U' T') : IsIntegralRestriction v (U + U') (T + T') := by
  obtain ⟨A, hA₁, hA₂⟩ := h
  obtain ⟨A', hA₁', hA₂'⟩ := h'
  refine ⟨_, fun p i j => ?_, coeff_add_eq_kroneckerPi_mulVec hA₂ hA₂'⟩
  rw [reindex_apply, submatrix_apply]
  rcases finSumFinEquiv.symm i with i | i <;> rcases finSumFinEquiv.symm j with j | j <;>
    simp [hA₁, hA₁']

/-- Integral restriction is compatible with the Kronecker product. -/
theorem IsIntegralRestriction.mul {U' : CoordTensor R ι} (h : IsIntegralRestriction v U T)
    (h' : IsIntegralRestriction v U' T') : IsIntegralRestriction v (U * U') (T * T') := by
  obtain ⟨A, hA₁, hA₂⟩ := h
  obtain ⟨A', hA₁', hA₂'⟩ := h'
  refine ⟨_, fun p i j => ?_, coeff_mul_eq_kroneckerPi_mulVec hA₂ hA₂'⟩
  rw [reindex_apply, submatrix_apply, kroneckerMap_apply, map_mul]
  exact (mul_le_of_le_one_right (v.nonneg _) (hA₁' _ _ _)).trans (hA₁ _ _ _)

/-- A ring homomorphism `f` that carries `O_v` into `O_w`, applied to the coordinates, carries
integral restrictions for `v` to integral restrictions for `w`. -/
theorem IsIntegralRestriction.map {R' : Type*} [CommSemiring R'] {w : AbsoluteValue R' ℝ}
    (h : IsIntegralRestriction v U T) (f : R →+* R') (hf : ∀ a, v a ≤ 1 → w (f a) ≤ 1) :
    IsIntegralRestriction w (U.map f) (T.map f) := by
  obtain ⟨A, hA₁, hA₂⟩ := h
  exact ⟨_, fun p i j => hf _ (hA₁ p i j), coeff_map_eq_kroneckerPi_mulVec hA₂ f⟩

/-- The integral restrictions of `0` are the zero tensors. -/
@[simp]
theorem isIntegralRestriction_zero_iff : IsIntegralRestriction v U 0 ↔ U.coeff = 0 :=
  ⟨fun h => restrictLE_zero_iff.mp h.restrictLE, fun h => ⟨fun _ => 0, by simp, by
    rw [h, funext coeff_zero]
    exact (mulVec_zero _).symm⟩⟩

/-- For the trivial absolute value, `O_v` is the whole ring, so integral restrictions are all
restrictions. -/
@[simp]
theorem isIntegralRestriction_trivial_iff [DecidablePred fun x : R => x = 0] [NoZeroDivisors R] :
    IsIntegralRestriction AbsoluteValue.trivial U T ↔ U.restrictLE T := by
  refine ⟨IsIntegralRestriction.restrictLE, fun h => ?_⟩
  obtain ⟨A, hA⟩ := restrictLE_iff.mp h
  refine ⟨A, fun p i j => ?_, hA⟩
  rcases eq_or_ne (A p i j) 0 with h | h
  · simp [h]
  · rw [AbsoluteValue.trivial_apply h]

/-- Every entry `T_x` of `T`, as a scalar tensor (dimension `1` at every party), is an integral
restriction of `T`. -/
theorem isIntegralRestriction_coeff_smul_one [Nontrivial R] (v : AbsoluteValue R ℝ)
    (T : CoordTensor R ι) (x : ∀ p, Fin (T.dim p)) :
    IsIntegralRestriction v ⟨(1 : CoordTensor R ι).dim, T.coeff x • (1 : CoordTensor R ι).coeff⟩
      T :=
  isIntegralRestriction_of_coeff_eq v (fun p _ => x p) fun _ => by simp

/-- If `T_x = c · ∏_p u_p(x_p)` with every `v(u_p(i)) ≤ 1`, then `T` is an integral restriction
of the scalar tensor `c`. -/
theorem isIntegralRestriction_of_coeff_eq_mul_prod (T : CoordTensor R ι) (c : R)
    (u : ∀ p, Fin (T.dim p) → R) (hu : ∀ p i, v (u p i) ≤ 1)
    (hT : ∀ x, T.coeff x = c * ∏ p, u p (x p)) :
    IsIntegralRestriction v T ⟨(1 : CoordTensor R ι).dim, c • (1 : CoordTensor R ι).coeff⟩ := by
  refine ⟨fun p => Matrix.of fun i _ => u p i, fun p i _ => by simpa only [of_apply] using hu p i,
    funext fun x => ?_⟩
  have : Unique (∀ p, Fin ((⟨(1 : CoordTensor R ι).dim, c • (1 : CoordTensor R ι).coeff⟩ :
      CoordTensor R ι).dim p)) := by
    refine @Pi.unique _ _ fun p => ?_
    dsimp only
    rw [dim_one]
    infer_instance
  rw [hT, mulVec, dotProduct, Fintype.sum_unique]
  simp [mul_comm]

end IntegralRestriction

section EntrySize

variable (v : AbsoluteValue R ℝ)

/-- The entry size `e_v(T) = log₂ max_x v(T_x)` of a tensor, and `⊥` (that is, `-∞`) for a zero
tensor. -/
noncomputable def entrySize (T : CoordTensor R ι) : WithBot ℝ := by
  classical exact if T.coeff = 0 then ⊥ else ((Real.logb 2 (⨆ x, v (T.coeff x)) : ℝ) : WithBot ℝ)

variable {v} {T U : CoordTensor R ι}

/-- The entry size of a zero tensor is `⊥`. -/
theorem entrySize_of_coeff_eq_zero (hT : T.coeff = 0) : T.entrySize v = ⊥ := by
  simp [entrySize, hT]

/-- The entry size of the tensor `0` is `⊥`. -/
@[simp]
theorem entrySize_zero : (0 : CoordTensor R ι).entrySize v = ⊥ :=
  entrySize_of_coeff_eq_zero (funext coeff_zero)

/-- The entry size of a nonzero tensor is `log₂` of the largest absolute value of an entry. -/
theorem entrySize_of_coeff_ne_zero (hT : T.coeff ≠ 0) :
    T.entrySize v = ((Real.logb 2 (⨆ x, v (T.coeff x)) : ℝ) : WithBot ℝ) := by
  simp [entrySize, hT]

/-- The entry size is `⊥` exactly at zero tensors. -/
@[simp]
theorem entrySize_eq_bot_iff : T.entrySize v = ⊥ ↔ T.coeff = 0 := by
  by_cases hT : T.coeff = 0
  · simp [entrySize_of_coeff_eq_zero hT, hT]
  · simp [entrySize_of_coeff_ne_zero hT, hT]

/-- If `w (f a) = v a` for every `a`, then the entry size of `T.map f` for `w` is that of `T` for
`v`. -/
theorem entrySize_map {R' : Type*} [CommSemiring R'] {w : AbsoluteValue R' ℝ} {f : R → R'}
    (hf : ∀ a, w (f a) = v a) (T : CoordTensor R ι) : (T.map f).entrySize w = T.entrySize v := by
  have h0 : (T.map f).coeff = 0 ↔ T.coeff = 0 :=
    coeff_map_eq_zero_iff fun a => by rw [← w.eq_zero, hf, v.eq_zero]
  by_cases hT : T.coeff = 0
  · rw [entrySize_of_coeff_eq_zero hT, entrySize_of_coeff_eq_zero (h0.2 hT)]
  · rw [entrySize_of_coeff_ne_zero hT, entrySize_of_coeff_ne_zero (mt h0.1 hT)]
    simp only [coeff_map, hf, dim_map]

variable [Finite ι]

/-- The entry size of a nonzero tensor is `log₂ v(T_x)` at a nonzero entry `T_x` of largest
absolute value. -/
theorem exists_entrySize_eq (hT : T.coeff ≠ 0) :
    ∃ x, T.coeff x ≠ 0 ∧ (∀ y, v (T.coeff y) ≤ v (T.coeff x)) ∧
      T.entrySize v = ((Real.logb 2 (v (T.coeff x)) : ℝ) : WithBot ℝ) := by
  obtain ⟨x, hx, hxs⟩ := v.exists_ne_zero_and_apply_eq_ciSup hT
  exact ⟨x, hx, fun y => hxs ▸ Finite.le_ciSup (fun y => v (T.coeff y)) y,
    by rw [entrySize_of_coeff_ne_zero hT, hxs]⟩

/-- Every nonzero entry `T_x` has `log₂ v(T_x) ≤ e_v(T)`. -/
theorem logb_abv_coeff_le_entrySize {x : ∀ p, Fin (T.dim p)} (hx : T.coeff x ≠ 0) :
    ((Real.logb 2 (v (T.coeff x)) : ℝ) : WithBot ℝ) ≤ T.entrySize v := by
  have hT : T.coeff ≠ 0 := Function.ne_iff.mpr ⟨x, hx⟩
  rw [entrySize_of_coeff_ne_zero hT, WithBot.coe_le_coe]
  exact Real.logb_le_logb_of_le one_lt_two (v.pos hx)
    (Finite.le_ciSup (fun y => v (T.coeff y)) x)

/-- The entry size is at most `b` when `log₂ v(T_x) ≤ b` at every nonzero entry. -/
theorem entrySize_le_iff {b : WithBot ℝ} :
    T.entrySize v ≤ b ↔
      ∀ x, T.coeff x ≠ 0 → ((Real.logb 2 (v (T.coeff x)) : ℝ) : WithBot ℝ) ≤ b := by
  refine ⟨fun h x hx => (logb_abv_coeff_le_entrySize hx).trans h, fun h => ?_⟩
  by_cases hT : T.coeff = 0
  · simp [entrySize_of_coeff_eq_zero hT]
  · obtain ⟨x, hx, -, hxs⟩ := exists_entrySize_eq (v := v) hT
    exact hxs ▸ h x hx

omit [Finite ι] in
/-- A tensor whose coordinates all have absolute value at most `1`, with equality at one of them,
has entry size `0`. -/
theorem entrySize_eq_zero_of_forall_abv_le_one {x₀ : ∀ p, Fin (T.dim p)}
    (hx₀ : v (T.coeff x₀) = 1) (h : ∀ x, v (T.coeff x) ≤ 1) : T.entrySize v = 0 := by
  have : Nonempty (∀ p, Fin (T.dim p)) := ⟨x₀⟩
  have hsup : ⨆ x, v (T.coeff x) = 1 :=
    le_antisymm (ciSup_le h) (le_ciSup_of_le ⟨1, Set.forall_mem_range.2 h⟩ x₀ hx₀.ge)
  have hT : T.coeff x₀ ≠ 0 := v.ne_zero_iff.1 (hx₀ ▸ one_ne_zero)
  rw [entrySize_of_coeff_ne_zero (Function.ne_iff.2 ⟨x₀, hT⟩), hsup, Real.logb_one,
    WithBot.coe_zero]

omit [Finite ι] in
/-- The entry size of the unit tensor is `0`. -/
@[simp]
theorem entrySize_one [Nontrivial R] : (1 : CoordTensor R ι).entrySize v = 0 :=
  entrySize_eq_zero_of_forall_abv_le_one (x₀ := fun _ => 0) (by simp) (by simp)

/-- The entry size is additive under the Kronecker product: the largest absolute value of an
entry of `T * U` is the product of those of `T` and `U`. -/
@[simp]
theorem entrySize_mul (T U : CoordTensor R ι) :
    (T * U).entrySize v = T.entrySize v + U.entrySize v := by
  have key : ⨆ z, v ((T * U).coeff z) = (⨆ x, v (T.coeff x)) * ⨆ y, v (U.coeff y) := by
    rw [← Real.iSup_fun_mul_eq_iSup_mul_iSup_of_nonneg]
    refine ((Equiv.piCongrRight fun p => (finProdFinEquiv.symm :
      Fin (T.dim p * U.dim p) ≃ _)).trans
        (Equiv.arrowProdEquivProdArrow _ _ _)).iSup_congr fun z => ?_
    simp [coeff_mul]
  by_cases hT : T.coeff = 0
  · have : (T * U).coeff = 0 := funext fun z => by simp [coeff_mul, hT]
    simp [entrySize_of_coeff_eq_zero this, entrySize_of_coeff_eq_zero hT]
  by_cases hU : U.coeff = 0
  · have : (T * U).coeff = 0 := funext fun z => by simp [coeff_mul, hU]
    simp [entrySize_of_coeff_eq_zero this, entrySize_of_coeff_eq_zero hU]
  obtain ⟨x, hx, hxT⟩ := v.exists_ne_zero_and_apply_eq_ciSup hT
  obtain ⟨y, hy, hyU⟩ := v.exists_ne_zero_and_apply_eq_ciSup hU
  have hT' : 0 < ⨆ x, v (T.coeff x) := hxT ▸ v.pos hx
  have hU' : 0 < ⨆ y, v (U.coeff y) := hyU ▸ v.pos hy
  have hTU : (T * U).coeff ≠ 0 := fun h => (mul_pos hT' hU').ne (by rw [← key, h]; simp)
  rw [entrySize_of_coeff_ne_zero hTU, entrySize_of_coeff_ne_zero hT, entrySize_of_coeff_ne_zero hU,
    key, Real.logb_mul hT'.ne' hU'.ne', WithBot.coe_add]

omit [Finite ι] in
/-- With at least one party, the entry size of a direct sum is the maximum of the entry sizes. With
no party, the two scalars are added. -/
@[simp]
theorem entrySize_add [Fintype ι] [Nonempty ι] (T U : CoordTensor R ι) :
    (T + U).entrySize v = max (T.entrySize v) (U.entrySize v) := by
  have p₀ : ι := Classical.arbitrary ι
  refine le_antisymm (entrySize_le_iff.mpr fun x hx => ?_)
    (max_le (entrySize_le_iff.mpr fun x hx => ?_) (entrySize_le_iff.mpr fun x hx => ?_))
  · rw [coeff_add] at hx ⊢
    by_cases hT : ∀ p, (x p : ℕ) < T.dim p
    · have hU : ¬ ∀ p, T.dim p ≤ (x p : ℕ) := fun h => (hT p₀).not_ge (h p₀)
      simp only [hT, hU, implies_true, dite_true, dite_false, add_zero] at hx ⊢
      exact le_max_of_le_left (logb_abv_coeff_le_entrySize hx)
    · by_cases hU : ∀ p, T.dim p ≤ (x p : ℕ)
      · simp only [hT, hU, implies_true, dite_true, dite_false, zero_add] at hx ⊢
        exact le_max_of_le_right (logb_abv_coeff_le_entrySize hx)
      · simp [hT, hU] at hx
  · have hU : ¬ ∀ p, T.dim p ≤ (x p : ℕ) := fun h => (x p₀).isLt.not_ge (h p₀)
    have h : (T + U).coeff (fun p => Fin.castAdd (U.dim p) (x p)) = T.coeff x := by
      simp [coeff_add, hU]
    exact h ▸ logb_abv_coeff_le_entrySize (h ▸ hx)
  · have h : (T + U).coeff (fun p => Fin.natAdd (T.dim p) (x p)) = U.coeff x := by
      simp [coeff_add]
    exact h ▸ logb_abv_coeff_le_entrySize (h ▸ hx)

/-- Scaling by `c ≠ 0` adds `log₂ v(c)` to the entry size. -/
theorem entrySize_smul (T : CoordTensor R ι) {c : R} (hc : c ≠ 0) :
    (⟨T.dim, c • T.coeff⟩ : CoordTensor R ι).entrySize v =
      ((Real.logb 2 (v c) : ℝ) : WithBot ℝ) + T.entrySize v := by
  by_cases hT : T.coeff = 0
  · have : (⟨T.dim, c • T.coeff⟩ : CoordTensor R ι).coeff = 0 := by simp [hT]
    simp [entrySize_of_coeff_eq_zero this, entrySize_of_coeff_eq_zero hT]
  have key : ⨆ x, v ((⟨T.dim, c • T.coeff⟩ : CoordTensor R ι).coeff x) =
      v c * ⨆ x, v (T.coeff x) := by
    simp [Real.mul_iSup_of_nonneg (v.nonneg c)]
  obtain ⟨x, hx, hxT⟩ := v.exists_ne_zero_and_apply_eq_ciSup hT
  have hT' : 0 < ⨆ x, v (T.coeff x) := hxT ▸ v.pos hx
  have hcT : (⟨T.dim, c • T.coeff⟩ : CoordTensor R ι).coeff ≠ 0 := fun h =>
    (mul_pos (v.pos hc) hT').ne (by rw [← key, h]; simp)
  rw [entrySize_of_coeff_ne_zero hcT, entrySize_of_coeff_ne_zero hT, key,
    Real.logb_mul (v.pos hc).ne' hT'.ne', WithBot.coe_add]

omit [Finite ι] in
/-- With finitely many indices, the entry size is the largest `log₂ v(T_x)` over the entries, an
entry `0` contributing `⊥`. -/
theorem entrySize_eq_sup_logTwo [Fintype ι] [DecidableEq ι] :
    T.entrySize v = Finset.univ.sup fun x => v.logTwo (T.coeff x) := by
  refine le_antisymm (entrySize_le_iff.2 fun x hx => ?_) (Finset.sup_le fun x _ => ?_)
  · rw [← AbsoluteValue.logTwo_of_ne_zero hx]
    exact Finset.le_sup (f := fun x => v.logTwo (T.coeff x)) (Finset.mem_univ x)
  · by_cases hx : T.coeff x = 0
    · rw [hx, AbsoluteValue.logTwo_zero]
      exact bot_le
    · rw [AbsoluteValue.logTwo_of_ne_zero hx]
      exact logb_abv_coeff_le_entrySize hx

omit [Finite ι] in
/-- For a nonarchimedean absolute value, the entry size does not increase under integral
restrictions. -/
theorem IsIntegralRestriction.entrySize_le [Fintype ι] [DecidableEq ι] [Nontrivial R]
    (hv : IsNonarchimedean v)
    (h : IsIntegralRestriction v U T) : U.entrySize v ≤ T.entrySize v := by
  obtain ⟨A, hA₁, hA₂⟩ := h
  refine entrySize_le_iff.mpr fun x hx => ?_
  have hT : T.coeff ≠ 0 := fun h0 => hx (by simp [hA₂, h0])
  rw [entrySize_of_coeff_ne_zero hT, WithBot.coe_le_coe]
  refine Real.logb_le_logb_of_le one_lt_two (v.pos hx) ?_
  rw [hA₂, mulVec]
  refine (v.apply_dotProduct_le_mul_of_isNonarchimedean hv zero_le_one
    (Real.iSup_nonneg fun y => v.nonneg _) (fun z => ?_)
    (Finite.le_ciSup fun y => v (T.coeff y))).trans_eq (one_mul _)
  rw [kroneckerPi_apply, map_prod]
  exact Finset.prod_le_one₀ (fun p _ => v.nonneg _) fun p _ => hA₁ p _ _

omit [Finite ι] in
/-- Padding does not change the entry size. -/
@[simp]
theorem entrySize_pad {X : Type*} [DecidableEq X] {S S' : Finset X} (h : S ⊆ S')
    (T : CoordTensor R S) : (pad h T).entrySize v = T.entrySize v := by
  by_cases hT : T.coeff = 0
  · rw [entrySize_of_coeff_eq_zero hT,
      entrySize_of_coeff_eq_zero ((coeff_pad_eq_zero_iff h T).mpr hT)]
  · rw [entrySize_of_coeff_ne_zero hT,
      entrySize_of_coeff_ne_zero (mt (coeff_pad_eq_zero_iff h T).mp hT)]
    simp only [coeff_pad]
    rw [(padEquiv h T).iSup_comp (g := fun y => v (T.coeff y))]

omit [Finite ι] in
/-- For the trivial absolute value, every nonzero tensor has entry size `0`. -/
theorem entrySize_trivial [DecidablePred fun x : R => x = 0] [NoZeroDivisors R]
    (hT : T.coeff ≠ 0) : T.entrySize AbsoluteValue.trivial = 0 := by
  obtain ⟨x₀, hx₀⟩ := Function.ne_iff.1 hT
  refine entrySize_eq_zero_of_forall_abv_le_one (AbsoluteValue.trivial_apply hx₀) fun x => ?_
  by_cases hx : T.coeff x = 0
  · simp [hx]
  · exact (AbsoluteValue.trivial_apply hx).le

end EntrySize

end TauCeti.CoordTensor
