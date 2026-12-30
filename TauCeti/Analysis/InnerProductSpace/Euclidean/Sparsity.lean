/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.InformationTheory.Hamming
public import TauCeti.Analysis.Convex.Subdifferential.Basic
public import TauCeti.Analysis.Convex.ClosedProperConvex
public import TauCeti.Basic.Real.Sign
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.Chebyshev
import TauCeti.Analysis.SpecialFunctions.Pow.FiniteSum
import TauCeti.InformationTheory.Hamming

/-!
# Sparse vectors: restricted `ℓ¹` norms and best sparse approximation

The number of nonzero coordinates of `x : EuclideanSpace ℝ ι` is Mathlib's
`hammingNorm (WithLp.ofLp x)`, and `x` is `s`-sparse when this is at most `s`. Its
subadditivity is `TauCeti.hammingNorm_add_le`.

This file defines the restricted `ℓ¹` norm `∑_{j ∈ S} |xⱼ|` of `x` on a finite set `S` of
coordinates and the `ℓ¹` error `σₛ(x)₁ = inf {‖x - y‖₁ | y is s-sparse}` of the best `s`-sparse
approximation of `x` (Foucart–Rauhut, Def 2.2).

## Main definitions

* `EuclideanSpace.restrictedL1Norm x S`: the restricted `ℓ¹` norm `∑_{j ∈ S} |xⱼ|`; on
  `Finset.univ` it is the `ℓ¹` norm `‖x‖₁`.
* `EuclideanSpace.bestSparseL1Error x s`: the best `s`-sparse `ℓ¹` error `σₛ(x)₁`.

## Main results

* `EuclideanSpace.restrictedL1Norm_add_le`, `EuclideanSpace.restrictedL1Norm_smul`: the
  restricted norm is a seminorm in `x`, continuous (`EuclideanSpace.continuous_restrictedL1Norm`)
  and convex (`EuclideanSpace.convexOn_restrictedL1Norm`);
  `EuclideanSpace.restrictedL1Norm_univ_eq_norm`: on `Finset.univ` it is the norm of `PiLp 1`,
  and it dominates the Euclidean norm (`EuclideanSpace.norm_le_restrictedL1Norm_univ`).
* `EuclideanSpace.restrictedL1Norm_toLp_indicator`: on `T`, the restricted norm of the
  truncation of `x` to `S` is the restricted norm of `x` on `T ∩ S`.
* `EuclideanSpace.toLp_indicator_apply_of_notMem`, `EuclideanSpace.norm_sq_toLp_indicator`: the
  truncation of `x` to `B` vanishes off `B`, and its squared norm is `∑_{j ∈ B} xⱼ²`;
  `EuclideanSpace.hammingNorm_toLp_indicator_le`: it is `#B`-sparse.
* `EuclideanSpace.inner_toLp_indicator_toLp_indicator_of_disjoint`: truncations to disjoint sets
  of coordinates are orthogonal.
* `EuclideanSpace.sum_toLp_indicator_fiber`: `x` is the sum of its truncations to the fibres of a
  map `ℓ : ι → ℕ` with values below `N`.
* `EuclideanSpace.restrictedL1Norm_le_sqrt_card_mul_norm_toLp_indicator`:
  `‖x_B‖₁ ≤ √#B ‖x_B‖`, and hence `‖x_B‖₁ ≤ √#B ‖x‖`
  (`EuclideanSpace.restrictedL1Norm_le_sqrt_card_mul_norm`).
* `EuclideanSpace.norm_toLp_indicator_le_div_sqrt`: if `#B ≤ s`, `c ≥ 0` and `s |xⱼ| ≤ c` on
  `B`, then `‖x_B‖ ≤ c / √s`.
* `EuclideanSpace.norm_toLp_indicator_le_div_sqrt_add`: square-root lifting, if `|xⱼ| ∈ [m, M]`
  on `B` and `m ≤ 0` unless `#B ≥ s`, then `‖x_B‖ ≤ ‖x_B‖₁ / √s + √s (M - m) / 4`
  (Foucart–Rauhut, Lemma 6.14).
* `EuclideanSpace.restrictedL1Norm_pos_of_compl_le`: a nonzero `x` with
  `‖x_{Sᶜ}‖₁ ≤ L ‖x_S‖₁` has `‖x_S‖₁ > 0`.
* `EuclideanSpace.restrictedL1Norm_univ_add_restrictedL1Norm_compl_le`: for `β` vanishing
  outside `S`, `‖β‖₁ + ‖Δ_{Sᶜ}‖₁ ≤ ‖β + Δ‖₁ + ‖Δ_S‖₁`.
* `EuclideanSpace.restrictedL1Norm_compl_sub_le`: for all `x`, `z`,
  `‖(z - x)_{Sᶜ}‖₁ ≤ ‖z‖₁ - ‖x‖₁ + 2 ‖x_{Sᶜ}‖₁ + ‖(z - x)_S‖₁`.
* `EuclideanSpace.mem_subdifferential_restrictedL1Norm_iff`: the subdifferential
  `TauCeti.subdifferential` of `λ ‖·‖₁` at `x` for `λ ≥ 0` and the inner product pairing,
  computed coordinatewise: `cⱼ = λ sign xⱼ` where `xⱼ ≠ 0` and `|cⱼ| ≤ λ` where `xⱼ = 0`.
  `EuclideanSpace.forall_sum_mul_sub_le_iff` is the same statement for the raw subgradient
  inequality, and `EuclideanSpace.forall_sum_mul_sub_le_iff_forall_mul_sub_le` is the reduction
  to one coordinate, valid for every `λ`; the scalar case is
  `Real.forall_mul_sub_le_mul_abs_sub_abs_iff`.
* `EuclideanSpace.bestSparseL1Error_le_restrictedL1Norm_sub`,
  `EuclideanSpace.le_bestSparseL1Error_iff_forall_sparse`: `σₛ(x)₁` is the greatest lower bound
  of the `ℓ¹` distances from `x` to `s`-sparse vectors.
* `EuclideanSpace.le_bestSparseL1Error_iff`: the lower bounds of `σₛ(x)₁` are the common lower
  bounds of the restricted norms of `x` on the complements of sets of at most `s` coordinates;
  by `EuclideanSpace.exists_restrictedL1Norm_compl_eq_bestSparseL1Error` one of these restricted
  norms equals `σₛ(x)₁`.
* `EuclideanSpace.bestSparseL1Error_eq_restrictedL1Norm_compl`: if `S` is a set of `s` largest
  coordinates of `|x|`, then `σₛ(x)₁` is the restricted norm of `x` on `Sᶜ`.
  `EuclideanSpace.exists_card_eq_and_forall_abs_le`: for `s` at most the number of coordinates,
  such a set exists.
* `EuclideanSpace.sum_abs_rpow_compl_le`: if `S` is a nonempty set of largest coordinates of
  `|x|`, then `∑_{j ∉ S} |xⱼ|^q ≤ (‖x_S‖₁ / #S)^{q - 1} ‖x_{Sᶜ}‖₁` for `1 ≤ q`.
* `EuclideanSpace.exists_bestSparseL1Error_eq_restrictedL1Norm_sub`: the infimum defining
  `σₛ(x)₁` is attained.
* `EuclideanSpace.bestSparseL1Error_eq_zero_iff`: `σₛ(x)₁ = 0` iff `x` is `s`-sparse.
* `EuclideanSpace.bestSparseL1Error_right_antitone`,
  `EuclideanSpace.bestSparseL1Error_le_restrictedL1Norm_univ`,
  `EuclideanSpace.bestSparseL1Error_zero`, `EuclideanSpace.bestSparseL1Error_eq_zero_of_card_le`:
  `σₛ(x)₁` is antitone in `s`, at most `‖x‖₁`, equal to `‖x‖₁` for `s = 0`, and `0` once `s` is
  at least the number of coordinates.

## References

* S. Foucart and H. Rauhut, *A Mathematical Introduction to Compressive Sensing*, Birkhäuser,
  2013, Def 2.2 (p. 42) and Lemma 6.14 (p. 144).

The definitions are adapted from the lean-CKSD project (<https://github.com/bjbraams/lean-CKSD>),
file `CKSD/Nonparametric/Basic.lean`. `EuclideanSpace.sum_toLp_indicator_fiber` and
`EuclideanSpace.norm_sq_toLp_indicator` are adapted from `eq_blockVector_zero_add_sum` and
`norm_blockVector_sq` in `CKSD/Nonparametric/SparseRecovery/Nullspace.lean`, restated for an
arbitrary finite index type and for truncations instead of block vectors.
`EuclideanSpace.restrictedL1Norm_univ_add_restrictedL1Norm_compl_le` isolates a step of the proof
of `hasNullspaceProperty_iff` in `CKSD/Nonparametric/SparseRecovery/Basic.lean`.
`EuclideanSpace.restrictedL1Norm_compl_sub_le` is adapted from `restrictedL1_compl_sub_le` in
`NASC/SparseRecovery/NullSpaceProperty.lean` of the lean-NASC project
(<https://github.com/bjbraams/lean-NASC>).
`EuclideanSpace.norm_toLp_indicator_le_div_sqrt_add` is adapted from
`sqrt_sum_sq_le_sum_div_sqrt_add` in `CKSD/Nonparametric/SparseRecovery/Nullspace.lean`, with
weaker hypotheses. The other proofs are new.
-/

public section

noncomputable section

open Finset

namespace EuclideanSpace

variable {ι : Type*}

/-! ### The restricted `ℓ¹` norm -/

/-- The restricted `ℓ¹` norm `∑_{j ∈ S} |xⱼ|` of `x` on a finite set `S` of coordinates. On
`Finset.univ` it is the `ℓ¹` norm `‖x‖₁`. -/
def restrictedL1Norm (x : EuclideanSpace ℝ ι) (S : Finset ι) : ℝ :=
  ∑ j ∈ S, |x j|

/-- The restricted `ℓ¹` norm is the sum of the absolute coordinates in `S`. -/
theorem restrictedL1Norm_def (x : EuclideanSpace ℝ ι) (S : Finset ι) :
    x.restrictedL1Norm S = ∑ j ∈ S, |x j| :=
  (rfl)

@[simp]
theorem restrictedL1Norm_empty (x : EuclideanSpace ℝ ι) : x.restrictedL1Norm ∅ = 0 := by
  simp [restrictedL1Norm_def]

/-- The restricted `ℓ¹` norm of the zero vector vanishes. -/
@[simp]
theorem restrictedL1Norm_zero (S : Finset ι) : (0 : EuclideanSpace ℝ ι).restrictedL1Norm S = 0 := by
  simp [restrictedL1Norm_def]

/-- The restricted `ℓ¹` norm on a single coordinate is its absolute value. -/
@[simp]
theorem restrictedL1Norm_singleton (x : EuclideanSpace ℝ ι) (j : ι) :
    x.restrictedL1Norm {j} = |x j| := by
  simp [restrictedL1Norm_def]

/-- The restricted `ℓ¹` norm is invariant under negation. -/
@[simp]
theorem restrictedL1Norm_neg (x : EuclideanSpace ℝ ι) (S : Finset ι) :
    (-x).restrictedL1Norm S = x.restrictedL1Norm S := by
  simp [restrictedL1Norm_def]

/-- The restricted `ℓ¹` norm on `S` vanishes iff every coordinate in `S` vanishes. -/
theorem restrictedL1Norm_eq_zero_iff {x : EuclideanSpace ℝ ι} {S : Finset ι} :
    x.restrictedL1Norm S = 0 ↔ ∀ j ∈ S, x j = 0 := by
  rw [restrictedL1Norm_def, sum_eq_zero_iff_of_nonneg fun _ _ ↦ abs_nonneg _]
  simp only [abs_eq_zero]

/-- The restricted `ℓ¹` norm on a disjoint union is the sum of the restricted norms. -/
theorem restrictedL1Norm_union [DecidableEq ι] (x : EuclideanSpace ℝ ι) {S T : Finset ι}
    (h : Disjoint S T) :
    x.restrictedL1Norm (S ∪ T) = x.restrictedL1Norm S + x.restrictedL1Norm T := by
  rw [restrictedL1Norm_def, restrictedL1Norm_def, restrictedL1Norm_def, sum_union h]

/-- The restricted `ℓ¹` norm is nonnegative. -/
theorem restrictedL1Norm_nonneg (x : EuclideanSpace ℝ ι) (S : Finset ι) :
    0 ≤ x.restrictedL1Norm S := by
  rw [restrictedL1Norm_def]
  exact sum_nonneg fun _ _ ↦ abs_nonneg _

/-- The restricted `ℓ¹` norm is monotone in the set of coordinates. -/
theorem restrictedL1Norm_mono (x : EuclideanSpace ℝ ι) {S T : Finset ι} (h : S ⊆ T) :
    x.restrictedL1Norm S ≤ x.restrictedL1Norm T := by
  rw [restrictedL1Norm_def, restrictedL1Norm_def]
  exact sum_le_sum_of_subset_of_nonneg h fun _ _ _ ↦ abs_nonneg _

/-- The restricted `ℓ¹` norm satisfies the triangle inequality. -/
theorem restrictedL1Norm_add_le (x y : EuclideanSpace ℝ ι) (S : Finset ι) :
    (x + y).restrictedL1Norm S ≤ x.restrictedL1Norm S + y.restrictedL1Norm S := by
  rw [restrictedL1Norm_def, restrictedL1Norm_def, restrictedL1Norm_def, ← sum_add_distrib]
  exact sum_le_sum fun j _ ↦ by simpa only [PiLp.add_apply] using abs_add_le (x j) (y j)

/-- The restricted `ℓ¹` norm is absolutely homogeneous. -/
theorem restrictedL1Norm_smul (c : ℝ) (x : EuclideanSpace ℝ ι) (S : Finset ι) :
    (c • x).restrictedL1Norm S = |c| * x.restrictedL1Norm S := by
  rw [restrictedL1Norm_def, restrictedL1Norm_def, mul_sum]
  simp only [PiLp.smul_apply, smul_eq_mul, abs_mul]

/-- The restricted `ℓ¹` norm is continuous. -/
@[fun_prop]
theorem continuous_restrictedL1Norm (S : Finset ι) :
    Continuous fun x : EuclideanSpace ℝ ι ↦ x.restrictedL1Norm S := by
  simp only [restrictedL1Norm_def]
  fun_prop

/-- The restricted `ℓ¹` norm is convex. -/
theorem convexOn_restrictedL1Norm (S : Finset ι) :
    ConvexOn ℝ Set.univ fun x : EuclideanSpace ℝ ι ↦ x.restrictedL1Norm S := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
  calc (a • x + b • y).restrictedL1Norm S
      ≤ (a • x).restrictedL1Norm S + (b • y).restrictedL1Norm S := restrictedL1Norm_add_le _ _ S
    _ = a • x.restrictedL1Norm S + b • y.restrictedL1Norm S := by
      rw [restrictedL1Norm_smul, restrictedL1Norm_smul, abs_of_nonneg ha, abs_of_nonneg hb,
        smul_eq_mul, smul_eq_mul]

/-- The nonnegative multiple of the coordinatewise ℓ¹ norm is a closed proper convex
extended-real function. -/
theorem closedProperConvex_mul_sum_abs [Fintype ι] {lam : ℝ}
    (hlam : 0 ≤ lam) :
    TauCeti.ClosedProperConvex
      (fun x : EuclideanSpace ℝ ι ↦ ((lam * ∑ j, |x j| : ℝ) : EReal)) := by
  have hc := (EuclideanSpace.convexOn_restrictedL1Norm (ι := ι) Finset.univ).smul hlam
  have hcont := (EuclideanSpace.continuous_restrictedL1Norm (ι := ι) Finset.univ).const_mul lam
  simpa only [Pi.smul_apply, smul_eq_mul, EuclideanSpace.restrictedL1Norm_def] using
    hc.closedProperConvex_coe hcont.lowerSemicontinuous

/-- If every coordinate of `|x|` in `S` dominates every coordinate outside `S`, then the
restricted norm of `x` on any set `T` with at most as many elements as `S` is at most its
restricted norm on `S`. -/
theorem restrictedL1Norm_le_of_card_le (x : EuclideanSpace ℝ ι)
    {S T : Finset ι} (hTS : #T ≤ #S) (hS : ∀ i ∈ S, ∀ j ∉ S, |x j| ≤ |x i|) :
    x.restrictedL1Norm T ≤ x.restrictedL1Norm S := by
  classical
  have hcard : #(T \ S) ≤ #(S \ T) := card_sdiff_le_card_sdiff_iff.mpr hTS
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := ↥(T \ S)) (β := ↥(S \ T))
    (by simpa only [Fintype.card_coe] using hcard)
  -- Each coordinate in `T \ S` is dominated by its image under `e` in `S \ T`.
  have hle : x.restrictedL1Norm (T \ S) ≤ x.restrictedL1Norm (S \ T) := by
    rw [restrictedL1Norm_def, restrictedL1Norm_def, ← sum_attach (T \ S) fun j ↦ |x j|,
      ← sum_attach (S \ T) fun j ↦ |x j|]
    refine sum_le_sum_of_injOn e e.injective.injOn (fun _ _ ↦ mem_attach _ _)
      (fun j _ ↦ hS _ (mem_sdiff.1 (e j).property).1 _ (mem_sdiff.1 j.property).2)
      fun _ _ _ ↦ abs_nonneg _
  have hT := sum_inter_add_sum_sdiff T S fun j ↦ |x j|
  have hS' := sum_inter_add_sum_sdiff S T fun j ↦ |x j|
  rw [inter_comm] at hS'
  simp only [restrictedL1Norm_def] at hle ⊢
  linarith

/-- The restricted `ℓ¹` norm on `T` of the truncation of `x` to `S`, which replaces the
coordinates of `x` outside `S` by zero, is the restricted norm of `x` on `T ∩ S`. -/
@[simp]
theorem restrictedL1Norm_toLp_indicator [DecidableEq ι] (x : EuclideanSpace ℝ ι)
    (S T : Finset ι) :
    restrictedL1Norm (WithLp.toLp 2 ((S : Set ι).indicator (WithLp.ofLp x))) T =
      x.restrictedL1Norm (T ∩ S) := by
  simp only [restrictedL1Norm_def, Set.indicator_apply, mem_coe, apply_ite,
    abs_zero, sum_ite_mem]

/-- The truncation of `x` to `B` vanishes at every coordinate outside `B`. -/
theorem toLp_indicator_apply_of_notMem (x : EuclideanSpace ℝ ι) {B : Finset ι} {j : ι}
    (hj : j ∉ B) : WithLp.toLp 2 ((B : Set ι).indicator (WithLp.ofLp x)) j = 0 := by
  rw [PiLp.toLp_apply, Set.indicator_of_notMem (mem_coe.not.2 hj)]

/-- A vector vanishing outside `T` has the same restricted `ℓ¹` norm on `U ∩ T` as on `U`. -/
theorem restrictedL1Norm_inter_eq_of_forall_notMem [DecidableEq ι]
    {v : EuclideanSpace ℝ ι} {T : Finset ι} (hv : ∀ j ∉ T, v j = 0) (U : Finset ι) :
    v.restrictedL1Norm (U ∩ T) = v.restrictedL1Norm U := by
  rw [restrictedL1Norm_def, restrictedL1Norm_def]
  refine sum_subset inter_subset_left fun j hjU hj ↦ ?_
  rw [hv j fun hjT ↦ hj (mem_inter.2 ⟨hjU, hjT⟩), abs_zero]

variable [Fintype ι]

/-- Every vector is a difference `z - x`, where `x` is its negated truncation to `S` and
`z` its truncation to `Sᶜ`. Their full `ℓ¹` norms are the restricted norms of the original
vector, and `x` has zero restricted norm off `S`. -/
theorem exists_sub_eq_and_restrictedL1Norm_eq [DecidableEq ι]
    (v : EuclideanSpace ℝ ι) (S : Finset ι) :
    ∃ x z : EuclideanSpace ℝ ι, z - x = v ∧
      x.restrictedL1Norm univ = v.restrictedL1Norm S ∧
      z.restrictedL1Norm univ = v.restrictedL1Norm Sᶜ ∧ x.restrictedL1Norm Sᶜ = 0 := by
  refine ⟨-WithLp.toLp 2 ((S : Set ι).indicator (WithLp.ofLp v)),
    WithLp.toLp 2 (((Sᶜ : Finset ι) : Set ι).indicator (WithLp.ofLp v)), ?_, ?_⟩
  · ext j
    by_cases hj : j ∈ S <;> simp [hj]
  · simp only [restrictedL1Norm_neg, restrictedL1Norm_toLp_indicator, univ_inter]
    simp

/-- A vector is the sum of its truncations to the fibres of a map `ℓ : ι → ℕ` with values
below `N`. -/
theorem sum_toLp_indicator_fiber (x : EuclideanSpace ℝ ι) {ℓ : ι → ℕ} {N : ℕ}
    (hℓ : ∀ j, ℓ j < N) :
    ∑ k ∈ range N, WithLp.toLp 2 (((({j | ℓ j = k} : Finset ι)) : Set ι).indicator
      (WithLp.ofLp x)) = x := by
  ext j
  rw [WithLp.ofLp_sum, Finset.sum_apply, sum_eq_single (ℓ j)]
  · simp
  · intro k _ hk
    rw [WithLp.ofLp_toLp, Set.indicator_of_notMem (by simpa using Ne.symm hk)]
  · exact fun h ↦ absurd (mem_range.2 (hℓ j)) h

/-- The truncation of `x` to `B` is `#B`-sparse. -/
theorem hammingNorm_toLp_indicator_le (x : EuclideanSpace ℝ ι) (B : Finset ι) :
    hammingNorm (WithLp.ofLp (WithLp.toLp 2 ((B : Set ι).indicator (WithLp.ofLp x)))) ≤ #B := by
  rw [WithLp.ofLp_toLp]
  exact TauCeti.hammingNorm_indicator_le B _

/-- Truncations of `x` and `y` to disjoint sets of coordinates are orthogonal. -/
theorem inner_toLp_indicator_toLp_indicator_of_disjoint (x y : EuclideanSpace ℝ ι)
    {B C : Finset ι} (h : Disjoint B C) :
    inner ℝ (WithLp.toLp 2 ((B : Set ι).indicator (WithLp.ofLp x)))
      (WithLp.toLp 2 ((C : Set ι).indicator (WithLp.ofLp y))) = 0 := by
  rw [PiLp.inner_apply]
  refine sum_eq_zero fun j _ ↦ ?_
  by_cases hj : j ∈ B
  · rw [toLp_indicator_apply_of_notMem y (disjoint_left.1 h hj), inner_zero_right]
  · rw [toLp_indicator_apply_of_notMem x hj, inner_zero_left]

/-- The squared norm of the truncation of `x` to `B` is `∑_{j ∈ B} xⱼ²`. -/
@[simp]
theorem norm_sq_toLp_indicator (x : EuclideanSpace ℝ ι) (B : Finset ι) :
    ‖WithLp.toLp 2 ((B : Set ι).indicator (WithLp.ofLp x))‖ ^ 2 = ∑ j ∈ B, x j ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  refine (sum_congr rfl fun j _ ↦ congrArg (· ^ 2) (PiLp.toLp_apply 2 _ _ j)).trans ?_
  exact sum_indicator_subset_of_eq_zero _ (fun _ a ↦ a ^ 2) (subset_univ B)
    fun _ ↦ zero_pow two_ne_zero

/-- **Cauchy–Schwarz on a set of coordinates.** `‖x_B‖₁ ≤ √#B ‖x_B‖`. -/
theorem restrictedL1Norm_le_sqrt_card_mul_norm_toLp_indicator (x : EuclideanSpace ℝ ι)
    (B : Finset ι) :
    x.restrictedL1Norm B ≤ √(#B : ℝ) * ‖WithLp.toLp 2 ((B : Set ι).indicator (WithLp.ofLp x))‖ := by
  refine (pow_le_pow_iff_left₀ (x.restrictedL1Norm_nonneg B) (by positivity)
    two_ne_zero).1 ?_
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), norm_sq_toLp_indicator,
    restrictedL1Norm_def]
  simpa only [sq_abs] using sq_sum_le_card_mul_sum_sq (s := B) (f := fun j ↦ |x j|)

/-- `‖x_B‖₁ ≤ √#B ‖x‖`: the restricted `ℓ¹` norm on `B` is at most `√#B` times the Euclidean
norm. -/
theorem restrictedL1Norm_le_sqrt_card_mul_norm (x : EuclideanSpace ℝ ι) (B : Finset ι) :
    x.restrictedL1Norm B ≤ √(#B : ℝ) * ‖x‖ := by
  refine (x.restrictedL1Norm_le_sqrt_card_mul_norm_toLp_indicator B).trans ?_
  gcongr
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  rw [norm_sq_toLp_indicator, EuclideanSpace.real_norm_sq_eq]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ B) fun j _ _ ↦ sq_nonneg _

/-- If `B` has at most `s` coordinates, `c ≥ 0`, and `s |xⱼ| ≤ c` for every `j ∈ B`, then the
truncation of `x` to `B` has norm at most `c / √s`. -/
theorem norm_toLp_indicator_le_div_sqrt (x : EuclideanSpace ℝ ι) {B : Finset ι}
    {s : ℕ} {c : ℝ} (hc : 0 ≤ c) (hB : #B ≤ s) (h : ∀ j ∈ B, s * |x j| ≤ c) :
    ‖WithLp.toLp 2 ((B : Set ι).indicator (WithLp.ofLp x))‖ ≤ c / √(s : ℝ) := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · obtain rfl : B = ∅ := card_eq_zero.1 (Nat.le_zero.1 hB)
    simp [← Pi.zero_def]
  have hs' : (0 : ℝ) < s := Nat.cast_pos.2 hs
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
  rw [norm_sq_toLp_indicator, div_pow, Real.sq_sqrt hs'.le]
  calc ∑ j ∈ B, x j ^ 2 ≤ ∑ _j ∈ B, (c / s) ^ 2 := by
        refine sum_le_sum fun j hj ↦ ?_
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) ((le_div_iff₀' hs').2 (h j hj)) 2
    _ = #B * (c / s) ^ 2 := by rw [sum_const, nsmul_eq_mul]
    _ ≤ s * (c / s) ^ 2 := by gcongr
    _ = c ^ 2 / s := by field_simp

/-- **Square-root lifting** (Foucart–Rauhut, Lemma 6.14). For `s > 0`, if the coordinates of
`|x|` on `B` lie in `[m, M]` and `m ≤ 0` unless `B` has at least `s` coordinates, then the
truncation of `x` to `B` has norm at most `‖x_B‖₁ / √s + √s (M - m) / 4`. -/
theorem norm_toLp_indicator_le_div_sqrt_add (x : EuclideanSpace ℝ ι) {B : Finset ι} {s : ℕ}
    (hs : 0 < s) {m M : ℝ} (hmM : m ≤ M) (hx : ∀ j ∈ B, m ≤ |x j| ∧ |x j| ≤ M)
    (hfull : #B < s → m ≤ 0) :
    ‖WithLp.toLp 2 ((B : Set ι).indicator (WithLp.ofLp x))‖ ≤
      x.restrictedL1Norm B / √(s : ℝ) + √(s : ℝ) / 4 * (M - m) := by
  set q := √(s : ℝ)
  have hq : 0 < q := Real.sqrt_pos.2 (Nat.cast_pos.2 hs)
  have hq2 : q ^ 2 = s := Real.sq_sqrt (Nat.cast_nonneg _)
  rcases B.eq_empty_or_nonempty with rfl | ⟨j₀, hj₀⟩
  · simp only [coe_empty, Set.indicator_empty, restrictedL1Norm_empty, zero_div, zero_add]
    simp only [← Pi.zero_def, WithLp.toLp_zero, norm_zero]
    nlinarith
  -- Work with `m' = max m 0`, which is still a lower bound of `|x|` on `B`.
  set m' := max m 0
  have hM : m' ≤ M := max_le hmM ((abs_nonneg _).trans (hx j₀ hj₀).2)
  set T := x.restrictedL1Norm B with hT_def
  have hT : 0 ≤ T := x.restrictedL1Norm_nonneg B
  -- `∑_B (M - |xⱼ|) (|xⱼ| - m') ≥ 0` and `#B M m' ≥ s M m'` give `∑_B xⱼ² ≤ (M + m') T - s M m'`.
  have h1 : ∑ j ∈ B, x j ^ 2 ≤ (M + m') * T - #B * (M * m') := by
    have h := sum_nonneg fun j hj ↦ mul_nonneg (sub_nonneg.2 (hx j hj).2)
      (sub_nonneg.2 (max_le (hx j hj).1 (abs_nonneg (x j))))
    have e : ∑ j ∈ B, (M - |x j|) * (|x j| - m') =
        (M + m') * T - ∑ j ∈ B, x j ^ 2 - #B * (M * m') := by
      rw [hT_def, restrictedL1Norm_def]
      calc
        _ = ∑ j ∈ B, ((M + m') * |x j| - x j ^ 2 - M * m') := by
          refine sum_congr rfl fun j _ ↦ ?_
          rw [← sq_abs (x j)]
          ring
        _ = _ := by
          simp only [sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
          ring
    linarith
  have h2 : (s : ℝ) * (M * m') ≤ #B * (M * m') := by
    rcases lt_or_ge #B s with h | h
    · rw [show m' = 0 from max_eq_right (hfull h)]; simp
    · have : 0 ≤ M * m' := mul_nonneg (le_max_right _ _ |>.trans hM) (le_max_right _ _)
      gcongr
  have hsq : ‖WithLp.toLp 2 ((B : Set ι).indicator (WithLp.ofLp x))‖ ^ 2 ≤
      (T / q + q / 4 * (M - m')) ^ 2 := by
    rw [norm_sq_toLp_indicator]
    have e : (T / q + q / 4 * (M - m')) ^ 2 - ((M + m') * T - s * (M * m')) =
        (T / q - q * m' - q * (M - m') / 4) ^ 2 +
          s * m' * (M - m') / 2 := by
      rw [← hq2]; field_simp; ring
    nlinarith [sq_nonneg (T / q - q * m' - q * (M - m') / 4),
      mul_nonneg (mul_nonneg (Nat.cast_nonneg s : (0 : ℝ) ≤ s) (le_max_right m 0))
        (sub_nonneg.2 hM)]
  refine ((pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hsq).trans ?_
  gcongr
  exact le_max_left _ _

/-- On all coordinates, the restricted norm is the norm of `x` in `PiLp 1`. -/
theorem restrictedL1Norm_univ_eq_norm (x : EuclideanSpace ℝ ι) :
    x.restrictedL1Norm univ = ‖WithLp.toLp 1 (WithLp.ofLp x)‖ := by
  rw [restrictedL1Norm_def, PiLp.norm_eq_of_L1]
  simp

/-- The Euclidean norm is at most the `ℓ¹` norm. -/
theorem norm_le_restrictedL1Norm_univ (x : EuclideanSpace ℝ ι) :
    ‖x‖ ≤ x.restrictedL1Norm univ := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_le_left (x.restrictedL1Norm_nonneg univ),
    restrictedL1Norm_def]
  simpa only [Real.norm_eq_abs, sq_abs] using
    sum_sq_le_sq_sum_of_nonneg (s := univ) fun j _ ↦ abs_nonneg (x j)

/-- The restricted `ℓ¹` norms on a set and on its complement add up to the `ℓ¹` norm. -/
theorem restrictedL1Norm_add_restrictedL1Norm_compl [DecidableEq ι] (x : EuclideanSpace ℝ ι)
    (S : Finset ι) : x.restrictedL1Norm S + x.restrictedL1Norm Sᶜ = x.restrictedL1Norm univ := by
  simp only [restrictedL1Norm_def]
  exact sum_add_sum_compl S _

/-- A nonzero vector of a cone `‖x_{Sᶜ}‖₁ ≤ L ‖x_S‖₁` has a positive restricted `ℓ¹` norm on
`S`. -/
theorem restrictedL1Norm_pos_of_compl_le [DecidableEq ι] {x : EuclideanSpace ℝ ι}
    {S : Finset ι} {L : ℝ} (hx : x ≠ 0) (h : x.restrictedL1Norm Sᶜ ≤ L * x.restrictedL1Norm S) :
    0 < x.restrictedL1Norm S := by
  refine (x.restrictedL1Norm_nonneg S).lt_of_ne fun h0 ↦ hx ?_
  rw [← h0, mul_zero] at h
  have hu := x.restrictedL1Norm_add_restrictedL1Norm_compl S
  rw [← h0, le_antisymm h (x.restrictedL1Norm_nonneg _), add_zero] at hu
  ext j
  exact restrictedL1Norm_eq_zero_iff.1 hu.symm j (mem_univ j)

/-- If `β` vanishes outside `S`, then perturbing it by `Δ` changes its `ℓ¹` norm by at least
`‖Δ_{Sᶜ}‖₁ - ‖Δ_S‖₁`: `‖β‖₁ + ‖Δ_{Sᶜ}‖₁ ≤ ‖β + Δ‖₁ + ‖Δ_S‖₁`. -/
theorem restrictedL1Norm_univ_add_restrictedL1Norm_compl_le [DecidableEq ι]
    {β : EuclideanSpace ℝ ι} {S : Finset ι} (hβ : ∀ j ∉ S, β j = 0) (Δ : EuclideanSpace ℝ ι) :
    β.restrictedL1Norm univ + Δ.restrictedL1Norm Sᶜ ≤
      (β + Δ).restrictedL1Norm univ + Δ.restrictedL1Norm S := by
  have hβc : β.restrictedL1Norm Sᶜ = 0 :=
    restrictedL1Norm_eq_zero_iff.2 fun j hj ↦ hβ j (mem_compl.1 hj)
  have hc : (β + Δ).restrictedL1Norm Sᶜ = Δ.restrictedL1Norm Sᶜ := by
    rw [restrictedL1Norm_def, restrictedL1Norm_def]
    exact sum_congr rfl fun j hj ↦ by simp [hβ j (mem_compl.1 hj)]
  have hS : β.restrictedL1Norm S ≤ (β + Δ).restrictedL1Norm S + Δ.restrictedL1Norm S := by
    simpa using (β + Δ).restrictedL1Norm_add_le (-Δ) S
  have hβ' := β.restrictedL1Norm_add_restrictedL1Norm_compl S
  have hβΔ := (β + Δ).restrictedL1Norm_add_restrictedL1Norm_compl S
  linarith

/-- Moving from `x` to `z` costs on `Sᶜ` at most the `ℓ¹` gap, twice the mass of `x` on `Sᶜ`, and
the change on `S`: `‖(z - x)_{Sᶜ}‖₁ ≤ ‖z‖₁ - ‖x‖₁ + 2 ‖x_{Sᶜ}‖₁ + ‖(z - x)_S‖₁`. -/
theorem restrictedL1Norm_compl_sub_le [DecidableEq ι]
    (x z : EuclideanSpace ℝ ι) (S : Finset ι) :
    (z - x).restrictedL1Norm Sᶜ ≤ z.restrictedL1Norm univ - x.restrictedL1Norm univ +
      2 * x.restrictedL1Norm Sᶜ + (z - x).restrictedL1Norm S := by
  have hc : (z - x).restrictedL1Norm Sᶜ ≤ z.restrictedL1Norm Sᶜ + x.restrictedL1Norm Sᶜ := by
    simpa [sub_eq_add_neg] using restrictedL1Norm_add_le z (-x) Sᶜ
  have hS : x.restrictedL1Norm S ≤ z.restrictedL1Norm S + (z - x).restrictedL1Norm S := by
    have h := restrictedL1Norm_add_le z (x - z) S
    rwa [add_sub_cancel, ← neg_sub, restrictedL1Norm_neg] at h
  linarith [z.restrictedL1Norm_add_restrictedL1Norm_compl S,
    x.restrictedL1Norm_add_restrictedL1Norm_compl S]

/-- The subgradient inequality of `λ‖·‖₁` at `x`, for the pairing `(c, d) ↦ ∑ⱼ cⱼ dⱼ`,
separates over the coordinates: it holds for every `b` iff `cⱼ (t - xⱼ) ≤ λ (|t| - |xⱼ|)` for
every coordinate `j` and every real `t`. -/
theorem forall_sum_mul_sub_le_iff_forall_mul_sub_le (x : EuclideanSpace ℝ ι) (c : ι → ℝ)
    (lam : ℝ) :
    (∀ b : EuclideanSpace ℝ ι,
        ∑ j, c j * (b j - x j) ≤ lam * (b.restrictedL1Norm univ - x.restrictedL1Norm univ)) ↔
      ∀ j t, c j * (t - x j) ≤ lam * (|t| - |x j|) := by
  classical
  simp only [restrictedL1Norm_def, ← sum_sub_distrib, mul_sum]
  refine ⟨fun H j t ↦ ?_, fun H b ↦ sum_le_sum fun j _ ↦ H j (b j)⟩
  -- Test the inequality with the vector that agrees with `x` except at `j`, where it is `t`.
  have hb := H (x + EuclideanSpace.single j (t - x j))
  rw [sum_eq_single j (fun k _ hk ↦ by simp [hk]) (by simp),
    sum_eq_single j (fun k _ hk ↦ by simp [hk]) (by simp)] at hb
  simpa using hb

/-- For `λ ≥ 0`, the subgradients of `λ‖·‖₁` at `x`, for the pairing `(c, d) ↦ ∑ⱼ cⱼ dⱼ`: the
inequality `∑ⱼ cⱼ (bⱼ - xⱼ) ≤ λ (‖b‖₁ - ‖x‖₁)` holds for every `b` iff for every `j`,
`cⱼ = λ sign xⱼ` when `xⱼ ≠ 0` and `|cⱼ| ≤ λ` when `xⱼ = 0`. -/
theorem forall_sum_mul_sub_le_iff (x : EuclideanSpace ℝ ι) (c : ι → ℝ) {lam : ℝ}
    (hlam : 0 ≤ lam) :
    (∀ b : EuclideanSpace ℝ ι,
        ∑ j, c j * (b j - x j) ≤ lam * (b.restrictedL1Norm univ - x.restrictedL1Norm univ)) ↔
      ∀ j, (x j ≠ 0 → c j = lam * Real.sign (x j)) ∧ (x j = 0 → |c j| ≤ lam) := by
  rw [forall_sum_mul_sub_le_iff_forall_mul_sub_le]
  exact forall_congr' fun j ↦ Real.forall_mul_sub_le_mul_abs_sub_abs_iff hlam

/-- **The subdifferential of `λ‖·‖₁`**, for `λ ≥ 0` and the inner product pairing: `c` is a
subgradient of `b ↦ λ ‖b‖₁` at `x` iff for every `j`, `cⱼ = λ sign xⱼ` when `xⱼ ≠ 0` and
`|cⱼ| ≤ λ` when `xⱼ = 0`. -/
theorem mem_subdifferential_restrictedL1Norm_iff (x c : EuclideanSpace ℝ ι) {lam : ℝ}
    (hlam : 0 ≤ lam) :
    c ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ ι))
        (fun b ↦ ((lam * b.restrictedL1Norm univ : ℝ) : EReal)) x ↔
      ∀ j, (x j ≠ 0 → c j = lam * Real.sign (x j)) ∧ (x j = 0 → |c j| ≤ lam) := by
  rw [TauCeti.mem_subdifferential_coe_iff, ← forall_sum_mul_sub_le_iff x c hlam]
  refine forall_congr' fun b ↦ ?_
  have hinner : innerₗ (EuclideanSpace ℝ ι) (b - x) c = ∑ j, c j * (b j - x j) := by
    simp [PiLp.inner_apply, mul_sub, sum_sub_distrib]
  rw [hinner]
  constructor <;> intro h <;> linarith

/-! ### The best `s`-sparse `ℓ¹` error -/

/-- The `ℓ¹` error `σₛ(x)₁ = inf {‖x - y‖₁ | y is s-sparse}` of the best `s`-sparse approximation
of `x`. -/
def bestSparseL1Error (x : EuclideanSpace ℝ ι) (s : ℕ) : ℝ :=
  ⨅ y : {y : EuclideanSpace ℝ ι // hammingNorm (WithLp.ofLp y) ≤ s},
    (x - y.val).restrictedL1Norm univ

/-- `σₛ(x)₁` is the infimum of the `ℓ¹` distances from `x` to `s`-sparse vectors. -/
theorem bestSparseL1Error_def (x : EuclideanSpace ℝ ι) (s : ℕ) :
    x.bestSparseL1Error s = ⨅ y : {y : EuclideanSpace ℝ ι // hammingNorm (WithLp.ofLp y) ≤ s},
      (x - y.val).restrictedL1Norm univ :=
  (rfl)

/-- There is a vector with at most `#T` nonzero coordinates whose `ℓ¹` distance to `x` is the
restricted norm of `x` on `Tᶜ`. One such vector is the truncation of `x` to `T`, which replaces
the coordinates of `x` outside `T` by zero. -/
theorem exists_hammingNorm_le_card_and_restrictedL1Norm_sub_eq_restrictedL1Norm_compl
    [DecidableEq ι] (x : EuclideanSpace ℝ ι) (T : Finset ι) :
    ∃ y : EuclideanSpace ℝ ι, hammingNorm (WithLp.ofLp y) ≤ #T ∧
      (x - y).restrictedL1Norm univ = x.restrictedL1Norm Tᶜ := by
  refine ⟨WithLp.toLp 2 ((T : Set ι).indicator (WithLp.ofLp x)), ?_, ?_⟩
  · exact x.hammingNorm_toLp_indicator_le T
  · -- The residual `x - y` is the truncation of `x` to `Tᶜ`.
    have hres : WithLp.ofLp (x - WithLp.toLp 2 ((T : Set ι).indicator (WithLp.ofLp x))) =
        ((Tᶜ : Finset ι) : Set ι).indicator (WithLp.ofLp x) := by
      rw [WithLp.ofLp_sub, WithLp.ofLp_toLp, coe_compl, Set.indicator_compl]
    rw [restrictedL1Norm_def, restrictedL1Norm_def, hres]
    exact sum_indicator_subset_of_eq_zero _ (fun _ a ↦ |a|) (subset_univ _) fun _ ↦ abs_zero

/-- A vector vanishing outside `T` has `ℓ¹` distance to `x` at least the restricted norm of `x`
on `Tᶜ`. -/
theorem restrictedL1Norm_compl_le_restrictedL1Norm_sub [DecidableEq ι]
    (x : EuclideanSpace ℝ ι) {y : EuclideanSpace ℝ ι} {T : Finset ι} (hy : ∀ j ∉ T, y j = 0) :
    x.restrictedL1Norm Tᶜ ≤ (x - y).restrictedL1Norm univ := by
  calc x.restrictedL1Norm Tᶜ = (x - y).restrictedL1Norm Tᶜ := by
        rw [restrictedL1Norm_def, restrictedL1Norm_def]
        exact sum_congr rfl fun j hj ↦ by simp [hy j (mem_compl.1 hj)]
    _ ≤ (x - y).restrictedL1Norm univ := (x - y).restrictedL1Norm_mono (subset_univ _)

/-- `σₛ(x)₁` is at most the `ℓ¹` distance from `x` to any `s`-sparse vector. -/
theorem bestSparseL1Error_le_restrictedL1Norm_sub (x : EuclideanSpace ℝ ι) {s : ℕ}
    {y : EuclideanSpace ℝ ι} (hy : hammingNorm (WithLp.ofLp y) ≤ s) :
    x.bestSparseL1Error s ≤ (x - y).restrictedL1Norm univ := by
  rw [bestSparseL1Error_def]
  refine ciInf_le (f := fun y : {y : EuclideanSpace ℝ ι // hammingNorm (WithLp.ofLp y) ≤ s} ↦
    (x - y.val).restrictedL1Norm univ) ⟨0, ?_⟩ ⟨y, hy⟩
  rintro _ ⟨z, rfl⟩
  exact restrictedL1Norm_nonneg _ _

/-- A real `c` is a lower bound of `σₛ(x)₁` iff it is a lower bound of the `ℓ¹` distances from
`x` to the `s`-sparse vectors. -/
theorem le_bestSparseL1Error_iff_forall_sparse (x : EuclideanSpace ℝ ι) {s : ℕ} {c : ℝ} :
    c ≤ x.bestSparseL1Error s ↔
      ∀ y : EuclideanSpace ℝ ι, hammingNorm (WithLp.ofLp y) ≤ s →
        c ≤ (x - y).restrictedL1Norm univ := by
  rw [bestSparseL1Error_def]
  exact le_ciInf_set_iff (s := {y : EuclideanSpace ℝ ι | hammingNorm (WithLp.ofLp y) ≤ s})
    (f := fun y ↦ (x - y).restrictedL1Norm univ) ⟨0, by simp⟩
    ⟨0, by rintro _ ⟨y, -, rfl⟩; exact restrictedL1Norm_nonneg _ _⟩

/-- A real `c` is a lower bound of `σₛ(x)₁` iff it is a lower bound of the restricted norms of `x`
on the complements of all sets of at most `s` coordinates. The infimum of these restricted norms
is a minimum: `σₛ(x)₁` is itself the restricted norm of `x` on the complement of some set of at
most `s` coordinates (`EuclideanSpace.exists_restrictedL1Norm_compl_eq_bestSparseL1Error`). -/
theorem le_bestSparseL1Error_iff [DecidableEq ι] (x : EuclideanSpace ℝ ι) {s : ℕ} {c : ℝ} :
    c ≤ x.bestSparseL1Error s ↔ ∀ T : Finset ι, #T ≤ s → c ≤ x.restrictedL1Norm Tᶜ := by
  rw [le_bestSparseL1Error_iff_forall_sparse]
  refine ⟨fun hc T hT ↦ ?_, fun hc y hy ↦ ?_⟩
  · obtain ⟨y, hy, hxy⟩ :=
      x.exists_hammingNorm_le_card_and_restrictedL1Norm_sub_eq_restrictedL1Norm_compl T
    exact (hc y (hy.trans hT)).trans_eq hxy
  · classical
    rw [TauCeti.hammingNorm_eq_card_toFinset_support] at hy
    exact (hc _ hy).trans
      (x.restrictedL1Norm_compl_le_restrictedL1Norm_sub fun j hj ↦ by simpa using hj)

/-- `σₛ(x)₁` is at most the restricted norm of `x` on the complement of any set of at most `s`
coordinates. -/
theorem bestSparseL1Error_le_restrictedL1Norm_compl [DecidableEq ι] (x : EuclideanSpace ℝ ι)
    {s : ℕ} {T : Finset ι} (hT : #T ≤ s) : x.bestSparseL1Error s ≤ x.restrictedL1Norm Tᶜ :=
  (x.le_bestSparseL1Error_iff.1 le_rfl) T hT

/-- `σₛ(x)₁` is nonnegative. -/
theorem bestSparseL1Error_nonneg (x : EuclideanSpace ℝ ι) (s : ℕ) :
    0 ≤ x.bestSparseL1Error s := by
  classical
  exact x.le_bestSparseL1Error_iff.2 fun T _ ↦ x.restrictedL1Norm_nonneg _

/-- `σₛ(x)₁` is at most the `ℓ¹` norm of `x`. -/
theorem bestSparseL1Error_le_restrictedL1Norm_univ (x : EuclideanSpace ℝ ι) (s : ℕ) :
    x.bestSparseL1Error s ≤ x.restrictedL1Norm univ := by
  classical
  simpa using x.bestSparseL1Error_le_restrictedL1Norm_compl (T := ∅) (Nat.zero_le s)

/-- `σₛ(x)₁` is antitone in the sparsity level `s`. -/
theorem bestSparseL1Error_right_antitone (x : EuclideanSpace ℝ ι) :
    Antitone x.bestSparseL1Error := by
  classical
  exact fun s s' hss' ↦ x.le_bestSparseL1Error_iff.2 fun T hT ↦
    x.bestSparseL1Error_le_restrictedL1Norm_compl (hT.trans hss')

/-- `σₛ(x)₁` is the restricted norm of `x` on the complement of some set of at most `s`
coordinates. -/
theorem exists_restrictedL1Norm_compl_eq_bestSparseL1Error [DecidableEq ι]
    (x : EuclideanSpace ℝ ι) (s : ℕ) :
    ∃ T : Finset ι, #T ≤ s ∧ x.restrictedL1Norm Tᶜ = x.bestSparseL1Error s := by
  obtain ⟨T, hT, hmin⟩ := exists_min_image (univ.filter fun T : Finset ι ↦ #T ≤ s)
    (fun T ↦ x.restrictedL1Norm Tᶜ) ⟨∅, by simp⟩
  have hTs : #T ≤ s := (mem_filter.1 hT).2
  refine ⟨T, hTs, le_antisymm ?_ (x.bestSparseL1Error_le_restrictedL1Norm_compl hTs)⟩
  exact x.le_bestSparseL1Error_iff.2 fun T' hT' ↦ hmin T' (by simpa using hT')

/-- The infimum defining `σₛ(x)₁` is attained at an `s`-sparse vector. -/
theorem exists_bestSparseL1Error_eq_restrictedL1Norm_sub (x : EuclideanSpace ℝ ι) (s : ℕ) :
    ∃ y : EuclideanSpace ℝ ι, hammingNorm (WithLp.ofLp y) ≤ s ∧
      x.bestSparseL1Error s = (x - y).restrictedL1Norm univ := by
  classical
  obtain ⟨T, hTs, hT⟩ := x.exists_restrictedL1Norm_compl_eq_bestSparseL1Error s
  obtain ⟨y, hy, hxy⟩ :=
    x.exists_hammingNorm_le_card_and_restrictedL1Norm_sub_eq_restrictedL1Norm_compl T
  exact ⟨y, hy.trans hTs, hT ▸ hxy.symm⟩

/-- If `S` is a set of `s` largest coordinates of `|x|`, then `σₛ(x)₁` is the restricted norm of
`x` on `Sᶜ`. -/
theorem bestSparseL1Error_eq_restrictedL1Norm_compl [DecidableEq ι] (x : EuclideanSpace ℝ ι)
    {s : ℕ} {S : Finset ι} (hS : #S = s) (hmax : ∀ i ∈ S, ∀ j ∉ S, |x j| ≤ |x i|) :
    x.bestSparseL1Error s = x.restrictedL1Norm Sᶜ := by
  refine le_antisymm (x.bestSparseL1Error_le_restrictedL1Norm_compl hS.le) ?_
  refine x.le_bestSparseL1Error_iff.2 fun T hT ↦ ?_
  have h := x.restrictedL1Norm_le_of_card_le (hT.trans hS.ge) hmax
  have hS' := x.restrictedL1Norm_add_restrictedL1Norm_compl S
  have hT' := x.restrictedL1Norm_add_restrictedL1Norm_compl T
  linarith

/-- For `s` at most the number of coordinates, some set `S` of `s` coordinates carries `s` largest
coordinates of `|x|`: every coordinate of `|x|` in `S` dominates every coordinate outside `S`. By
`EuclideanSpace.bestSparseL1Error_eq_restrictedL1Norm_compl`, the truncation of `x` to `S` is then
a best `s`-sparse approximation of `x`. -/
theorem exists_card_eq_and_forall_abs_le (x : EuclideanSpace ℝ ι) {s : ℕ}
    (hs : s ≤ Fintype.card ι) :
    ∃ S : Finset ι, #S = s ∧ ∀ i ∈ S, ∀ j ∉ S, |x j| ≤ |x i| := by
  classical
  -- A set of `s` coordinates with the largest restricted norm.
  obtain ⟨S, hS, hmax⟩ := exists_max_image (univ.powersetCard s) x.restrictedL1Norm
    (powersetCard_nonempty.2 (by simpa using hs))
  have hSs : #S = s := (mem_powersetCard.1 hS).2
  refine ⟨S, hSs, fun i hi j hj ↦ ?_⟩
  -- Exchanging `i` for `j` gives another set of `s` coordinates.
  have hj' : j ∉ S.erase i := fun h ↦ hj (mem_of_mem_erase h)
  have hpos := card_pos.2 ⟨i, hi⟩
  have h := hmax (insert j (S.erase i)) (mem_powersetCard.2 ⟨subset_univ _, by
    rw [card_insert_of_notMem hj', card_erase_of_mem hi]
    omega⟩)
  rw [restrictedL1Norm_def, restrictedL1Norm_def, sum_insert hj', ← add_sum_erase S _ hi] at h
  linarith

/-- If every coordinate of `|x|` on a nonempty set `S` dominates every coordinate off `S`, then
for `1 ≤ q`, `∑_{j ∉ S} |xⱼ|^q ≤ (‖x_S‖₁ / #S)^{q - 1} ‖x_{Sᶜ}‖₁`: each coordinate off `S` is
at most the arithmetic mean of `|x|` on `S`. -/
theorem sum_abs_rpow_compl_le [DecidableEq ι] (x : EuclideanSpace ℝ ι) {q : ℝ} (hq : 1 ≤ q)
    {S : Finset ι} (hS : S.Nonempty) (hmax : ∀ i ∈ S, ∀ j ∉ S, |x j| ≤ |x i|) :
    ∑ j ∈ Sᶜ, |x j| ^ q ≤ (x.restrictedL1Norm S / #S) ^ (q - 1) * x.restrictedL1Norm Sᶜ := by
  apply Sᶜ.sum_rpow_le_rpow_mul_sum (fun j ↦ |x j|) hq
  intro j hj
  refine ⟨abs_nonneg _, ?_⟩
  rw [restrictedL1Norm_def, ← expect_eq_sum_div_card]
  exact le_expect hS fun i hi ↦ hmax i hi j (mem_compl.mp hj)

/-- `σ₀(x)₁` is the `ℓ¹` norm of `x`. -/
@[simp]
theorem bestSparseL1Error_zero (x : EuclideanSpace ℝ ι) :
    x.bestSparseL1Error 0 = x.restrictedL1Norm univ := by
  classical
  refine le_antisymm (x.bestSparseL1Error_le_restrictedL1Norm_univ 0)
    (x.le_bestSparseL1Error_iff.2 fun T hT ↦ ?_)
  rw [card_eq_zero.1 (Nat.le_zero.1 hT), compl_empty]

/-- `σₛ(x)₁ = 0` iff `x` is `s`-sparse. -/
@[simp]
theorem bestSparseL1Error_eq_zero_iff (x : EuclideanSpace ℝ ι) {s : ℕ} :
    x.bestSparseL1Error s = 0 ↔ hammingNorm (WithLp.ofLp x) ≤ s := by
  classical
  constructor
  · intro h
    obtain ⟨T, hTs, hT⟩ := x.exists_restrictedL1Norm_compl_eq_bestSparseL1Error s
    rw [h, restrictedL1Norm_eq_zero_iff] at hT
    rw [TauCeti.hammingNorm_eq_ncard_support]
    refine (Set.ncard_le_ncard (t := (T : Set ι)) (fun j hj ↦ ?_) T.finite_toSet).trans
      ((Set.ncard_coe_finset T).trans_le hTs)
    by_contra hjT
    exact Function.mem_support.1 hj (hT j (mem_compl.2 hjT))
  · intro h
    have hle := x.bestSparseL1Error_le_restrictedL1Norm_sub h
    rw [sub_self, restrictedL1Norm_zero] at hle
    exact le_antisymm hle (x.bestSparseL1Error_nonneg s)

/-- For `s` at least the number of coordinates, every vector is `s`-sparse, so `σₛ(x)₁ = 0`. -/
theorem bestSparseL1Error_eq_zero_of_card_le (x : EuclideanSpace ℝ ι) {s : ℕ}
    (hs : Fintype.card ι ≤ s) : x.bestSparseL1Error s = 0 :=
  x.bestSparseL1Error_eq_zero_iff.2 (hammingNorm_le_card_fintype.trans hs)

end EuclideanSpace
