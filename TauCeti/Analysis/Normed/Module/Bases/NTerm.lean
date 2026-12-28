/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import TauCeti.Analysis.Approximation.ApproximationScheme.ApproxError
public import TauCeti.Analysis.Normed.Module.Bases.Temlyakov
public import TauCeti.Analysis.Normed.Module.Bases.Basic
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import TauCeti.Analysis.Approximation.Stechkin
import TauCeti.Analysis.MeanInequalities
import TauCeti.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-!
# `N`-term approximation from a basis

For a family `e` of vectors, `Σ_N` is the (nonlinear) set of the linear combinations of at most `N`
members of `e`, and `σ_N(f)` is the distance of `f` to `Σ_N`. For a basis with Temlyakov's property
of exponent `p` (`TauCeti.IsTemlyakov`), the `ℓ^τ` quasi-norms `‖f‖_{ℓ^τ}` of the coefficients,
`0 < τ < p`, govern the decay of `σ_N(f)`: with `α = 1/τ - 1/p` there are constants `C` such that

* `σ_N(f) ≤ C N^(-α) ‖f‖_{ℓ^τ}` for all `f` (Jackson's inequality);
* `‖g‖_{ℓ^τ} ≤ C N^α ‖g‖` for all `g ∈ Σ_N` (Bernstein's inequality).

Jackson's inequality holds for a basis whose expansions converge along any nontrivial summation
filter, in particular for classical Schauder bases, and without completeness. Bernstein's
inequality holds whenever the coordinate projections are uniformly bounded, in particular for
unconditional bases of Banach spaces.

## Main definitions

* `TauCeti.nTermSet`: the set `Σ_N` of the linear combinations of at most `N` members of a family.
* `TauCeti.nTermError`: the distance `σ_N(f)` to `Σ_N`, the error of best `N`-term approximation.
* `GeneralSchauderBasis.coeffNorm`: the `ℓ^τ` quasi-norm of the coefficients, in `ℝ≥0∞`.

## Main results

* `GeneralSchauderBasis.nTermError_le_coeffNorm`: Jackson's inequality.
* `UnconditionalSchauderBasis.exists_mul_card_rpow_le_norm`: if `#S` coefficients of `f` have norm
  at least `t`, then `t (#S)^(1/p) ≤ C ‖f‖`.
* `UnconditionalSchauderBasis.coeffNorm_le_of_mem_nTermSet`: Bernstein's inequality.

## References

* R. A. DeVore, *Nonlinear approximation*, Acta Numerica 7 (1998), 51–150, §7, (7.30)–(7.31),
  p. 115, Theorem 5, p. 116, and Theorem 6, p. 117.
* A. Cohen, *Numerical Analysis of Wavelet Methods*, Studies in Mathematics and its
  Applications 32, North-Holland, 2003, Theorem 4.3.2, (4.3.21)–(4.3.22), p. 258.
-/

public section

open Finset Filter Metric
open scoped ENNReal NNReal Topology

namespace TauCeti

section NTermSet

variable {ι 𝕜 E : Type*} [Semiring 𝕜] [AddCommMonoid E] [Module 𝕜 E] {e : ι → E} {N : ℕ}
  {g : E}

variable (𝕜) in
/-- The set of the linear combinations of at most `N` members of the family `e`. It is not a
submodule in general. -/
def nTermSet (e : ι → E) (N : ℕ) : Set E :=
  {g | ∃ Λ : Finset ι, #Λ ≤ N ∧ ∃ a : ι → 𝕜, g = ∑ i ∈ Λ, a i • e i}

/-- Membership in `nTermSet`: being a linear combination of at most `N` members of the family. -/
theorem mem_nTermSet_iff :
    g ∈ nTermSet 𝕜 e N ↔ ∃ Λ : Finset ι, #Λ ≤ N ∧ ∃ a : ι → 𝕜, g = ∑ i ∈ Λ, a i • e i :=
  Iff.rfl

/-- A linear combination over at most `N` indices belongs to `nTermSet`. -/
theorem sum_smul_mem_nTermSet {Λ : Finset ι} (hΛ : #Λ ≤ N) (a : ι → 𝕜) :
    ∑ i ∈ Λ, a i • e i ∈ nTermSet 𝕜 e N :=
  mem_nTermSet_iff.2 ⟨Λ, hΛ, a, rfl⟩

/-- Zero is a linear combination of no terms. -/
@[simp]
theorem zero_mem_nTermSet : 0 ∈ nTermSet 𝕜 e N := by
  simpa using sum_smul_mem_nTermSet (𝕜 := 𝕜) (e := e) (Λ := ∅) (Nat.zero_le N) 0

/-- `nTermSet` is nonempty. -/
theorem nTermSet_nonempty : (nTermSet 𝕜 e N).Nonempty :=
  ⟨0, zero_mem_nTermSet⟩

/-- The only linear combination of no terms is zero. -/
@[simp]
theorem nTermSet_zero : nTermSet 𝕜 e 0 = {0} := by
  ext g
  simp [mem_nTermSet_iff]

variable (𝕜 e) in
/-- `nTermSet` increases with the number of terms. -/
theorem nTermSet_mono : Monotone (nTermSet 𝕜 e) := fun _ _ hNM _ hg ↦
  let ⟨Λ, hΛ, a, ha⟩ := mem_nTermSet_iff.1 hg
  mem_nTermSet_iff.2 ⟨Λ, hΛ.trans hNM, a, ha⟩

/-- `nTermSet` is closed under scalar multiplication. -/
theorem smul_mem_nTermSet (c : 𝕜) (hg : g ∈ nTermSet 𝕜 e N) : c • g ∈ nTermSet 𝕜 e N := by
  obtain ⟨Λ, hΛ, a, rfl⟩ := mem_nTermSet_iff.1 hg
  simpa only [smul_sum, smul_smul] using sum_smul_mem_nTermSet hΛ fun i ↦ c * a i

/-- Adding approximants adds their term budgets, even when their supports overlap. -/
theorem add_mem_nTermSet {M : ℕ} {f : E} (hf : f ∈ nTermSet 𝕜 e M)
    (hg : g ∈ nTermSet 𝕜 e N) : f + g ∈ nTermSet 𝕜 e (M + N) := by
  classical
  obtain ⟨s, hs, a, rfl⟩ := mem_nTermSet_iff.1 hf
  obtain ⟨t, ht, b, rfl⟩ := mem_nTermSet_iff.1 hg
  refine mem_nTermSet_iff.2 ⟨s ∪ t, (card_union_le _ _).trans (Nat.add_le_add hs ht),
    fun i ↦ (if i ∈ s then a i else 0) + (if i ∈ t then b i else 0), ?_⟩
  simp only [add_smul, ite_smul, zero_smul, sum_add_distrib, ← sum_filter]
  rw [filter_mem_eq_inter, filter_mem_eq_inter, union_inter_cancel_left, union_inter_cancel_right]

end NTermSet

section

variable {ι 𝕜 E : Type*} [Semiring 𝕜] [AddCommMonoid E] [PseudoMetricSpace E] [Module 𝕜 E]
  {e : ι → E} {N : ℕ} {f g : E}

variable (𝕜) in
/-- The error of best `N`-term approximation of `f` from the family `e`: the distance of `f` to
the set of the linear combinations of at most `N` members of `e`. -/
noncomputable def nTermError (e : ι → E) (N : ℕ) (f : E) : ℝ :=
  infDist f (nTermSet 𝕜 e N)

/-- The error of best `N`-term approximation as a distance to a set. -/
theorem nTermError_def : nTermError 𝕜 e N f = infDist f (nTermSet 𝕜 e N) :=
  (rfl)

/-- The error of best `N`-term approximation is nonnegative. -/
theorem nTermError_nonneg : 0 ≤ nTermError 𝕜 e N f :=
  infDist_nonneg

variable (𝕜 e f) in
/-- Allowing more terms can only decrease the best approximation error. -/
theorem nTermError_antitone : Antitone fun N ↦ nTermError 𝕜 e N f :=
  fun _ _ h ↦ infDist_le_infDist_of_subset (nTermSet_mono 𝕜 e h) nTermSet_nonempty

/-- The error of best `N`-term approximation vanishes on the combinations of `N` terms. -/
theorem nTermError_eq_zero_of_mem (hg : g ∈ nTermSet 𝕜 e N) : nTermError 𝕜 e N g = 0 :=
  infDist_zero_of_mem hg

/-- The error of best `N`-term approximation of zero is zero. -/
@[simp]
theorem nTermError_zero_right : nTermError 𝕜 e N 0 = 0 :=
  nTermError_eq_zero_of_mem zero_mem_nTermSet

end

section NTermError

variable {ι 𝕜 E : Type*} [Semiring 𝕜] [SeminormedAddCommGroup E] [Module 𝕜 E] {e : ι → E}
  {N : ℕ} {f g : E}

/-- The error of best `N`-term approximation is at most that of any particular approximation by
`N` terms. -/
theorem nTermError_le_norm_sub (hg : g ∈ nTermSet 𝕜 e N) : nTermError 𝕜 e N f ≤ ‖f - g‖ :=
  (infDist_le_dist_of_mem hg).trans_eq (dist_eq_norm f g)

/-- A lower bound on the best error is equivalent to the same bound for every approximant. -/
theorem le_nTermError_iff {r : ℝ} :
    r ≤ nTermError 𝕜 e N f ↔ ∀ g ∈ nTermSet 𝕜 e N, r ≤ ‖f - g‖ := by
  rw [nTermError_def, le_infDist nTermSet_nonempty]
  simp only [dist_eq_norm]

/-- A strict upper bound on the best error is attained as a strict bound by some approximant. -/
theorem nTermError_lt_iff {r : ℝ} :
    nTermError 𝕜 e N f < r ↔ ∃ g ∈ nTermSet 𝕜 e N, ‖f - g‖ < r := by
  rw [nTermError_def, infDist_lt_iff nTermSet_nonempty]
  simp only [dist_eq_norm]

/-- The error of best approximation by no terms is the norm. -/
@[simp]
theorem nTermError_zero_left : nTermError 𝕜 e 0 f = ‖f‖ := by
  rw [nTermError_def, nTermSet_zero, infDist_singleton, dist_zero_right]

variable (𝕜 e) in
/-- Best approximation errors are subadditive when the term budgets are added. -/
theorem nTermError_add_le (M N : ℕ) (f g : E) :
    nTermError 𝕜 e (M + N) (f + g) ≤ nTermError 𝕜 e M f + nTermError 𝕜 e N g := by
  rw [← sub_le_iff_le_add, le_nTermError_iff]
  intro x hx
  rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_nTermError_iff]
  intro y hy
  rw [sub_le_iff_le_add']
  refine (nTermError_le_norm_sub (add_mem_nTermSet hx hy)).trans ?_
  rw [add_sub_add_comm]
  exact norm_add_le _ _

end NTermError

section

variable {ι E : Type*} [SeminormedAddCommGroup E]

/-- Negation preserves best approximation error. -/
@[simp]
theorem nTermError_neg (𝕜 : Type*) [Ring 𝕜] [Module 𝕜 E] (e : ι → E) (N : ℕ) (f : E) :
    nTermError 𝕜 e N (-f) = nTermError 𝕜 e N f := by
  have h (x : E) : nTermError 𝕜 e N (-x) ≤ nTermError 𝕜 e N x := by
    refine le_nTermError_iff.2 fun g hg ↦ ?_
    have hneg := nTermError_le_norm_sub (f := -x) (smul_mem_nTermSet (-1 : 𝕜) hg)
    rwa [neg_one_smul, neg_sub_neg, norm_sub_rev] at hneg
  exact le_antisymm (h f) (by simpa using h (-f))

open scoped Pointwise in
/-- Best approximation error is absolutely homogeneous. -/
@[simp]
theorem nTermError_smul {𝕜 : Type*} [NormedDivisionRing 𝕜] [Module 𝕜 E] [NormSMulClass 𝕜 E]
    (e : ι → E) (N : ℕ) (c : 𝕜) (f : E) :
    nTermError 𝕜 e N (c • f) = ‖c‖ * nTermError 𝕜 e N f := by
  by_cases hc : c = 0
  · simp [hc]
  have hs : c • nTermSet 𝕜 e N = nTermSet 𝕜 e N :=
    Set.Subset.antisymm (Set.smul_set_subset_iff.2 fun _ hg ↦ smul_mem_nTermSet c hg)
      fun g hg ↦ ⟨c⁻¹ • g, smul_mem_nTermSet _ hg, smul_inv_smul₀ hc g⟩
  rw [nTermError_def, nTermError_def, ← infDist_smul₀, hs]

end

section Scheme

variable {ι 𝕜 E : Type*} [NormedField 𝕜]

section

variable [AddCommGroup E] [Module 𝕜 E] (q : QuasiENorm 𝕜 E) (e : ι → E)
  (he : ∀ i, e i ∈ q.finiteSubmodule)

/-- Approximation by sums of at most `N` terms from a family of finite quasi-norm. -/
def QuasiENorm.nTermScheme : ApproximationScheme q where
  level := nTermSet 𝕜 e
  monotone_level := nTermSet_mono 𝕜 e
  level_zero := nTermSet_zero
  level_subset_finiteSubmodule := by
    rintro n x ⟨s, _, a, rfl⟩
    exact q.finiteSubmodule.sum_mem fun i _ ↦ q.finiteSubmodule.smul_mem (a i) (he i)
  smul_mem c := smul_mem_nTermSet c
  add_mem := add_mem_nTermSet

/-- The levels of the scheme are the sets of `N`-term sums. -/
@[simp]
theorem QuasiENorm.nTermScheme_level (N : ℕ) :
    (q.nTermScheme e he).level N = nTermSet 𝕜 e N := (rfl)

end

variable [SeminormedAddCommGroup E] [Module 𝕜 E] [NormSMulClass 𝕜 E]
variable (𝕜) (e : ι → E)

/-- The extended error of the scheme agrees with the real best approximation error. -/
theorem ofReal_nTermError (N : ℕ) (f : E) :
    ENNReal.ofReal (nTermError 𝕜 e N f) = ((QuasiENorm.ofENorm 𝕜 E).nTermScheme e
      (by simp [QuasiENorm.mem_finiteSubmodule])).approxError N f := by
  rw [ApproximationScheme.approxError_ofENorm, QuasiENorm.nTermScheme_level, nTermError_def,
    infDist, ENNReal.ofReal_toReal (infEDist_ne_top nTermSet_nonempty)]

end Scheme

end TauCeti

open TauCeti

namespace GeneralSchauderBasis

variable {ι 𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {L : SummationFilter ι} (b : GeneralSchauderBasis ι 𝕜 E L) {p τ : ℝ}

/-- The `ℓ^τ` quasi-norm `(∑ i, ‖cᵢ(f)‖^τ)^(1/τ)` of the coefficients of `f` in a basis, as an
extended nonnegative real; intended for `0 < τ`. -/
noncomputable def coeffNorm (τ : ℝ) (f : E) : ℝ≥0∞ :=
  (∑' i, ‖b.coord i f‖ₑ ^ τ) ^ (1 / τ)

/-- The defining formula of the `ℓ^τ` quasi-norm of the coefficients. -/
theorem coeffNorm_def (τ : ℝ) (f : E) :
    b.coeffNorm τ f = (∑' i, ‖b.coord i f‖ₑ ^ τ) ^ (1 / τ) :=
  (rfl)

/-- The `τ`-th power of the `ℓ^τ` quasi-norm of the coefficients. -/
theorem coeffNorm_rpow (hτ : τ ≠ 0) (f : E) :
    b.coeffNorm τ f ^ τ = ∑' i, ‖b.coord i f‖ₑ ^ τ := by
  rw [coeffNorm_def, one_div, ENNReal.rpow_inv_rpow hτ]

/-- The `ℓ^τ` quasi-norm of the coefficients of a finite linear combination of basis vectors. -/
theorem coeffNorm_sum_smul (hτ : 0 ≤ τ) (Λ : Finset ι) (a : ι → 𝕜) :
    b.coeffNorm τ (∑ i ∈ Λ, a i • b i) = (∑ i ∈ Λ, ‖a i‖ₑ ^ τ) ^ (1 / τ) := by
  classical
  obtain rfl | hτ := hτ.eq_or_lt
  · simp [coeffNorm_def]
  rw [coeffNorm_def, tsum_eq_sum (s := Λ) fun i hi ↦ by
    simp [b.coord_sum_of_notMem a hi, hτ]]
  congr 1
  exact sum_congr rfl fun i hi ↦ by rw [b.coord_sum a hi]

/-- The `ℓ^τ` quasi-norm of the coefficients of zero is zero. -/
@[simp]
theorem coeffNorm_zero (hτ : 0 < τ) : b.coeffNorm τ 0 = 0 := by
  simp [coeffNorm_def, hτ]

/-- The `ℓ^τ` quasi-norm of the coefficients vanishes only at zero. -/
@[simp]
theorem coeffNorm_eq_zero_iff [L.NeBot] (hτ : 0 < τ) {f : E} : b.coeffNorm τ f = 0 ↔ f = 0 := by
  rw [← b.forall_coord_eq_zero_iff]
  simp [coeffNorm_def, hτ, hτ.not_gt, ENNReal.rpow_eq_zero_iff]

/-- Negating a vector preserves its coefficient quasi-norm. -/
@[simp]
theorem coeffNorm_neg (τ : ℝ) (f : E) : b.coeffNorm τ (-f) = b.coeffNorm τ f := by
  simp [coeffNorm_def]

/-- The coefficient quasi-norm is absolutely homogeneous. -/
@[simp]
theorem coeffNorm_smul (hτ : 0 < τ) (c : 𝕜) (f : E) :
    b.coeffNorm τ (c • f) = ‖c‖ₑ * b.coeffNorm τ f := by
  simp only [coeffNorm_def, map_smul, smul_eq_mul, eNorm_mul,
    ENNReal.mul_rpow_of_nonneg _ _ hτ.le, ENNReal.tsum_mul_left]
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), one_div, ENNReal.rpow_rpow_inv hτ.ne']

/-- For exponents in `(0, 1]`, the `τ`-th power of the coefficient quasi-norm is subadditive. -/
theorem coeffNorm_add_rpow_le (hτ : 0 < τ) (h₁ : τ ≤ 1) (f g : E) :
    b.coeffNorm τ (f + g) ^ τ ≤ b.coeffNorm τ f ^ τ + b.coeffNorm τ g ^ τ := by
  simp only [coeffNorm_rpow _ hτ.ne', ← tsum_add]
  refine tsum_le_tsum fun i ↦ ?_
  rw [map_add]
  exact (ENNReal.rpow_le_rpow (eNorm_add_le _ _) hτ.le).trans
    (ENNReal.rpow_add_le_add_rpow _ _ hτ.le h₁)

/-- The coefficient quasi-norm satisfies a quasi-triangle inequality, even for infinite values. -/
theorem coeffNorm_add_le (hτ : 0 < τ) (f g : E) :
    b.coeffNorm τ (f + g) ≤ ENNReal.LpAddConst (ENNReal.ofReal τ) *
      (b.coeffNorm τ f + b.coeffNorm τ g) := by
  rcases le_total 1 τ with h₁ | h₁
  · rw [ENNReal.LpAddConst_of_one_le (by simpa using ENNReal.ofReal_le_ofReal h₁), one_mul]
    refine le_trans ?_ (ENNReal.Lp_add_le_tsum (fun i ↦ ‖b.coord i f‖ₑ)
      (fun i ↦ ‖b.coord i g‖ₑ) h₁)
    refine ENNReal.rpow_le_rpow (tsum_le_tsum fun i ↦ ?_) (by positivity)
    rw [map_add]
    exact ENNReal.rpow_le_rpow (eNorm_add_le _ _) hτ.le
  have h := ENNReal.rpow_le_rpow (b.coeffNorm_add_rpow_le hτ h₁ f g) (inv_nonneg.mpr hτ.le)
  rw [ENNReal.rpow_rpow_inv hτ.ne'] at h
  refine h.trans ?_
  simpa only [ENNReal.toReal_ofReal hτ.le, ENNReal.rpow_rpow_inv hτ.ne'] using
    ENNReal.rpow_add_le_mul_rpow_add_rpow'' (p := ENNReal.ofReal τ)
      (b.coeffNorm τ f ^ τ) (b.coeffNorm τ g ^ τ)

/-- For exponents at least one the coefficient norm satisfies the triangle inequality. -/
theorem coeffNorm_add_le_of_one_le (hτ : 1 ≤ τ) (f g : E) :
    b.coeffNorm τ (f + g) ≤ b.coeffNorm τ f + b.coeffNorm τ g := by
  simpa only [ENNReal.LpAddConst_of_one_le (by simpa using ENNReal.ofReal_le_ofReal hτ :
    1 ≤ ENNReal.ofReal τ), one_mul] using b.coeffNorm_add_le (zero_lt_one.trans_le hτ) f g

/-- The extended coefficient quasi-norm bundled for use with approximation spaces. -/
noncomputable def coeffQuasiENorm (hτ : 0 < τ) : QuasiENorm 𝕜 E where
  toFun := b.coeffNorm τ
  map_smul' := b.coeffNorm_smul hτ
  exists_add_le' := by
    refine ⟨(ENNReal.LpAddConst (ENNReal.ofReal τ)).toNNReal, fun f g ↦ ?_⟩
    rw [ENNReal.coe_toNNReal (ENNReal.LpAddConst_lt_top _).ne]
    exact b.coeffNorm_add_le hτ f g

/-- Evaluation of the bundled coefficient quasi-norm. -/
@[simp]
theorem coeffQuasiENorm_apply (hτ : 0 < τ) (f : E) :
    b.coeffQuasiENorm hτ f = b.coeffNorm τ f := (rfl)

/-- The quasi-triangle constant of the coefficient quasi-norm is bounded by the ℓ^τ constant. -/
theorem K_coeffQuasiENorm_le (hτ : 0 < τ) :
    ((b.coeffQuasiENorm hτ).K : ℝ≥0∞) ≤ ENNReal.LpAddConst (ENNReal.ofReal τ) :=
  QuasiENorm.K_le _ (ENNReal.one_le_LpAddConst _) (b.coeffNorm_add_le hτ)

/-- The coefficient quasi-norm satisfies the power triangle inequality for `min 1 τ`. -/
theorem isRhoNorm_coeffQuasiENorm (hτ : 0 < τ) :
    (b.coeffQuasiENorm hτ).IsRhoNorm (min 1 τ) := by
  refine (QuasiENorm.isRhoNorm_iff _).2 fun f g ↦ ?_
  simp only [coeffQuasiENorm_apply]
  rcases le_total 1 τ with h | h
  · rw [min_eq_left h]
    simpa using b.coeffNorm_add_le_of_one_le h f g
  · rw [min_eq_right h]
    exact b.coeffNorm_add_rpow_le hτ h f g

/-- The coefficient quasi-norm is definite for a nontrivial summation filter. -/
theorem isDefinite_coeffQuasiENorm [L.NeBot] (hτ : 0 < τ) :
    (b.coeffQuasiENorm hτ).IsDefinite :=
  (QuasiENorm.isDefinite_iff _).2 fun _ ↦ (b.coeffNorm_eq_zero_iff hτ).mp

/-- A finite sum of `τ`-th powers of norms of coefficients is at most the `τ`-th power of their
`ℓ^τ` quasi-norm, if the latter is finite. -/
theorem sum_norm_coord_rpow_le (hτ : 0 < τ) {f : E} (hf : b.coeffNorm τ f ≠ ⊤) (A : Finset ι) :
    ∑ i ∈ A, ‖b.coord i f‖ ^ τ ≤ (b.coeffNorm τ f).toReal ^ τ := by
  rw [ENNReal.toReal_rpow, b.coeffNorm_rpow hτ.ne',
    ← ENNReal.ofReal_le_iff_le_toReal
      (by rw [← b.coeffNorm_rpow hτ.ne']; exact ENNReal.rpow_ne_top_of_nonneg hτ.le hf),
    ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity]
  simp only [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hτ.le, ofReal_norm]
  exact sum_le_tsum A

/-- If the sum of the powered coefficient norms is at most `N t^τ`, keeping at most `N` terms
leaves coefficients of norm at most `t`. A uniform bound `R` on the resulting finite sums
then bounds the remainder. -/
private theorem nTermError_le_of_sum_rpow_le [L.NeBot] {R t : ℝ} {N : ℕ} {f : E} (hτ : 0 ≤ τ)
    (ht : 0 ≤ t) (hf : ∀ A : Finset ι, ∑ i ∈ A, ‖b.coord i f‖ ^ τ ≤ N * t ^ τ)
    (hR : ∀ (A : Finset ι) (a : ι → 𝕜), (∀ i ∈ A, ‖a i‖ ≤ t) → ∑ i ∈ A, ‖a i‖ ^ τ ≤ N * t ^ τ →
      ‖∑ i ∈ A, a i • b i‖ ≤ R) :
    nTermError 𝕜 b N f ≤ R := by
  classical
  have htτ : 0 ≤ t ^ τ := by positivity
  obtain htτ | htτ := htτ.eq_or_lt
  · -- All coefficients vanish.
    have hc (i : ι) : b.coord i f = 0 := by
      have h : ‖b.coord i f‖ ^ τ = 0 :=
        le_antisymm (by simpa [← htτ] using hf {i}) (by positivity)
      exact norm_eq_zero.1 ((Real.rpow_eq_zero_iff_of_nonneg (norm_nonneg _)).1 h).1
    rw [b.forall_coord_eq_zero_iff.1 hc, nTermError_zero_right]
    simpa using hR ∅ 0 (by simp) (by simp [← htτ])
  let ε := ENNReal.ofReal (t ^ τ)
  have hε : ε ≠ 0 := (ENNReal.ofReal_pos.2 htτ).ne'
  have hsum : ∑' i, ENNReal.ofReal (‖b.coord i f‖ ^ τ) ≤ N * ε := by
    refine CompleteLattice.summable.tsum_le_of_sum_le fun A ↦ ?_
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity)]
    simpa only [ENNReal.ofReal_mul (Nat.cast_nonneg N), ENNReal.ofReal_natCast, ε] using
      ENNReal.ofReal_le_ofReal (hf A)
  obtain ⟨hfin, hcard⟩ := ENNReal.finset_card_const_le_le_of_tsum_le
    (ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top) hsum hε
  rw [ENNReal.mul_div_cancel_right hε ENNReal.ofReal_ne_top] at hcard
  set Λ := hfin.toFinset
  have hΛ {i : ι} (hi : t < ‖b.coord i f‖) : i ∈ Λ :=
    hfin.mem_toFinset.2 (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow ht hi.le hτ))
  refine (nTermError_le_norm_sub (sum_smul_mem_nTermSet (show #Λ ≤ N by exact_mod_cast hcard)
    fun i ↦ b.coord i f)).trans ?_
  -- The remainder is the limit of finite sums whose coefficients are at most `t`.
  refine le_of_tendsto ((b.tendsto_proj f).sub_const _).norm ?_
  have := b.leAtTop
  filter_upwards [L.le_atTop (eventually_ge_atTop Λ)] with A hA
  rw [b.proj_apply, ← sum_sdiff hA, add_sub_cancel_right]
  exact hR _ _ (fun i hi ↦ not_lt.1 (mt hΛ (mem_sdiff.1 hi).2)) (hf _)

/-- **Jackson's inequality** for `N`-term approximation with the upper Temlyakov bound of
exponent `p`: for `0 < τ < p` there is a constant `C` with
`σ_N(f) ≤ C N^(-(1/τ - 1/p)) ‖f‖_{ℓ^τ}` for all `f` and `N`. The right-hand side may be infinite,
and it is for `N = 0` and `f ≠ 0`. -/
theorem nTermError_le_coeffNorm_of_upperTemlyakovBound
    [L.NeBot] (hT : HasUpperTemlyakovBound 𝕜 b p) (hτ : 0 < τ) (hτp : τ < p) :
    ∃ C : ℝ≥0, ∀ (f : E) (N : ℕ), ENNReal.ofReal (nTermError 𝕜 b N f) ≤
      C * (N : ℝ≥0∞) ^ (-(1 / τ - 1 / p)) * b.coeffNorm τ f := by
  obtain ⟨K, hK₀, hK⟩ := hT.exists_norm_sum_le hτ.le hτp
  have hp : 0 < p := hτ.trans hτp
  have hα : 0 < 1 / τ - 1 / p := sub_pos.2 (one_div_lt_one_div_of_lt hτ hτp)
  lift K to ℝ≥0 using hK₀.le
  have hK₁ : (K : ℝ≥0∞) ≠ 0 := by exact_mod_cast hK₀.ne'
  refine ⟨K, fun f N ↦ ?_⟩
  obtain rfl | hf₀ := eq_or_ne f 0
  · simp
  have hc₀ : b.coeffNorm τ f ≠ 0 := (b.coeffNorm_eq_zero_iff hτ).not.2 hf₀
  obtain rfl | hN := eq_or_ne N 0
  · rw [Nat.cast_zero, ENNReal.zero_rpow_of_neg (neg_lt_zero.2 hα), ENNReal.mul_top hK₁,
      ENNReal.top_mul hc₀]
    exact le_top
  have hN₁ : (N : ℝ≥0∞) ^ (-(1 / τ - 1 / p)) ≠ 0 := by
    simp [ENNReal.rpow_eq_zero_iff, hN]
  obtain hf | hf := eq_or_ne (b.coeffNorm τ f) ⊤
  · rw [hf, ENNReal.mul_top (mul_ne_zero hK₁ hN₁)]
    exact le_top
  set s := (b.coeffNorm τ f).toReal
  have hs : 0 < s := ENNReal.toReal_pos hc₀ hf
  have h : nTermError 𝕜 b N f ≤ K * (N : ℝ) ^ (-(1 / τ - 1 / p)) * s := by
    have hN' : (0 : ℝ) < N := by positivity
    -- The threshold `t = s N^(-1/τ)`.
    have ht : N * (s * (N : ℝ) ^ (-(1 / τ))) ^ τ = s ^ τ := by
      rw [Real.mul_rpow hs.le (by positivity), ← Real.rpow_mul hN'.le, neg_mul,
        one_div_mul_cancel hτ.ne', Real.rpow_neg_one]
      field_simp
    refine b.nTermError_le_of_sum_rpow_le hτ.le (t := s * (N : ℝ) ^ (-(1 / τ))) (by positivity)
      (ht ▸ b.sum_norm_coord_rpow_le hτ hf) fun A a ha hA ↦ (hK A a _ ha).trans ?_
    have hexp : -(1 / τ) * (1 - τ / p) = -(1 / τ - 1 / p) := by field_simp
    have hs' : s ^ (1 - τ / p) * s ^ (τ / p) = s := by
      rw [← Real.rpow_add hs, sub_add_cancel, Real.rpow_one]
    calc K * (s * (N : ℝ) ^ (-(1 / τ))) ^ (1 - τ / p) * (∑ i ∈ A, ‖a i‖ ^ τ) ^ (1 / p)
        ≤ K * (s * (N : ℝ) ^ (-(1 / τ))) ^ (1 - τ / p) * (s ^ τ) ^ (1 / p) := by
          gcongr
          · exact sum_nonneg fun _ _ ↦ by positivity
          · exact hA.trans_eq ht
      _ = K * (N : ℝ) ^ (-(1 / τ - 1 / p)) * s := by
          rw [Real.mul_rpow hs.le (by positivity), ← Real.rpow_mul hN'.le, hexp,
            ← Real.rpow_mul hs.le, mul_one_div]
          linear_combination K * (N : ℝ) ^ (-(1 / τ - 1 / p)) * hs'
  refine (ENNReal.ofReal_le_ofReal h).trans_eq ?_
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_toReal hf,
    ← ENNReal.ofReal_rpow_of_pos (by positivity), ENNReal.ofReal_natCast]

/-- **Jackson's inequality** for `N`-term approximation from a basis with Temlyakov's property of
exponent `p`: for `0 < τ < p` there is a constant `C` with
`σ_N(f) ≤ C N^(-(1/τ - 1/p)) ‖f‖_{ℓ^τ}` for all `f` and `N`. The right-hand side may be infinite,
and it is for `N = 0` and `f ≠ 0`. -/
theorem nTermError_le_coeffNorm [L.NeBot] (hT : IsTemlyakov 𝕜 b p) (hτ : 0 < τ) (hτp : τ < p) :
    ∃ C : ℝ≥0, ∀ (f : E) (N : ℕ), ENNReal.ofReal (nTermError 𝕜 b N f) ≤
      C * (N : ℝ≥0∞) ^ (-(1 / τ - 1 / p)) * b.coeffNorm τ f :=
  b.nTermError_le_coeffNorm_of_upperTemlyakovBound hT.upper hτ hτp

/-- For a basis with uniformly bounded projections and the lower Temlyakov bound, if the
coefficients of `f` have norm at least `t` on a finite set `S`, then `t (#S)^(1/p)` is at most
a constant times `‖f‖`. For `0 < p` this is a weak `ℓ^p` bound on the coefficients of `f`. -/
theorem exists_mul_card_rpow_le_norm_of_bound {K : ℝ≥0} (hK : ∀ A, ‖b.proj A‖ ≤ K)
    (hT : HasLowerTemlyakovBound 𝕜 b p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : E) (S : Finset ι) (t : ℝ), (∀ i ∈ S, t ≤ ‖b.coord i f‖) →
      t * (#S : ℝ) ^ (1 / p) ≤ C * ‖f‖ := by
  obtain ⟨C₁, hC₁, h⟩ := hasLowerTemlyakovBound_iff.1 hT
  refine ⟨(K : ℝ) / C₁, by positivity, fun f S t ht ↦ ?_⟩
  rw [div_mul_eq_mul_div, le_div_iff₀' hC₁, ← mul_assoc]
  calc C₁ * t * (#S : ℝ) ^ (1 / p) ≤ ‖b.proj S f‖ := by
        simpa only [b.proj_apply] using h S (fun i ↦ b.coord i f) t ht
    _ ≤ (K : ℝ) * ‖f‖ :=
        (b.proj S).le_of_opNorm_le (hK S) f

/-- **Bernstein's inequality** for a basis with uniformly bounded coordinate projections and
the lower Temlyakov bound of exponent `p`: for `0 < τ < p` there is a constant `C` with
`‖g‖_{ℓ^τ} ≤ C N^(1/τ - 1/p) ‖g‖` for every combination `g` of at most `N` basis vectors. -/
theorem coeffNorm_le_of_mem_nTermSet_of_bound_of_lowerTemlyakovBound
    {K : ℝ≥0} (hK : ∀ A, ‖b.proj A‖ ≤ K) (hT : HasLowerTemlyakovBound 𝕜 b p)
    (hτ : 0 < τ) (hτp : τ < p) :
    ∃ C : ℝ≥0, ∀ (N : ℕ), ∀ g ∈ nTermSet 𝕜 b N,
      b.coeffNorm τ g ≤ C * (N : ℝ≥0∞) ^ (1 / τ - 1 / p) * ‖g‖ₑ := by
  obtain ⟨C, hC, h⟩ := b.exists_mul_card_rpow_le_norm_of_bound hK hT
  have hp : 0 < p := hτ.trans hτp
  have hα : 0 < 1 / τ - 1 / p := sub_pos.2 (one_div_lt_one_div_of_lt hτ hτp)
  have hθ : 0 < 1 - τ / p := sub_pos.2 ((div_lt_one hp).2 hτp)
  set D : ℝ := C * ((1 - τ / p)⁻¹) ^ (1 / τ)
  have hD : 0 ≤ D := by positivity
  refine ⟨D.toNNReal, fun N g hg ↦ ?_⟩
  obtain ⟨Λ, hΛ, a, rfl⟩ := mem_nTermSet_iff.1 hg
  set g := ∑ i ∈ Λ, a i • b i
  have hsum : ∑ i ∈ Λ, ‖a i‖ ^ τ ≤ (C * ‖g‖) ^ τ * ((#Λ : ℝ) ^ (1 - τ / p) / (1 - τ / p)) :=
    sum_rpow_le_of_forall_mul_card_rpow_le (fun _ _ ↦ norm_nonneg _) hτ.le hτp
      fun S hS t ht ↦ h g S t fun i hi ↦ by rw [b.coord_sum a (hS hi)]; exact ht i hi
  have hreal : (∑ i ∈ Λ, ‖a i‖ ^ τ) ^ (1 / τ) ≤ D * (N : ℝ) ^ (1 / τ - 1 / p) * ‖g‖ := by
    have hexp : (1 - τ / p) * (1 / τ) = 1 / τ - 1 / p := by field_simp
    calc (∑ i ∈ Λ, ‖a i‖ ^ τ) ^ (1 / τ)
        ≤ ((C * ‖g‖) ^ τ * ((N : ℝ) ^ (1 - τ / p) * (1 - τ / p)⁻¹)) ^ (1 / τ) := by
          refine Real.rpow_le_rpow (sum_nonneg fun _ _ ↦ by positivity) (hsum.trans ?_)
            (by positivity)
          rw [div_eq_mul_inv]
          gcongr
      _ = D * (N : ℝ) ^ (1 / τ - 1 / p) * ‖g‖ := by
          have hCg : ((C * ‖g‖) ^ τ) ^ (1 / τ) = C * ‖g‖ := by
            rw [one_div, Real.rpow_rpow_inv (by positivity) hτ.ne']
          rw [Real.mul_rpow (by positivity) (by positivity), hCg,
            Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (Nat.cast_nonneg N),
            hexp]
          ring
  have hleft : b.coeffNorm τ g = ENNReal.ofReal ((∑ i ∈ Λ, ‖a i‖ ^ τ) ^ (1 / τ)) := by
    rw [b.coeffNorm_sum_smul hτ.le, ← ENNReal.ofReal_rpow_of_nonneg
      (sum_nonneg fun _ _ ↦ by positivity) (by positivity),
      ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity]
    simp only [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hτ.le, ofReal_norm]
  rw [hleft]
  refine (ENNReal.ofReal_le_ofReal hreal).trans_eq ?_
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hD, ofReal_norm,
    ← ENNReal.ofReal_rpow_of_nonneg (by positivity) hα.le, ENNReal.ofReal_natCast,
    ENNReal.ofNNReal_toNNReal]

end GeneralSchauderBasis

namespace UnconditionalSchauderBasis

variable {ι 𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [CompleteSpace E] (b : UnconditionalSchauderBasis ι 𝕜 E) {p τ : ℝ}

/-- For an unconditional basis with the lower Temlyakov bound, if the coefficients of
`f` have norm at least `t` on a finite set `S`, then `t (#S)^(1/p)` is at most a constant times
`‖f‖`. For `0 < p` this is a weak `ℓ^p` bound on the coefficients of `f`. -/
theorem exists_mul_card_rpow_le_norm (hT : HasLowerTemlyakovBound 𝕜 b p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : E) (S : Finset ι) (t : ℝ), (∀ i ∈ S, t ≤ ‖b.coord i f‖) →
      t * (#S : ℝ) ^ (1 / p) ≤ C * ‖f‖ :=
  b.exists_mul_card_rpow_le_norm_of_bound b.norm_proj_le_nnNormProjBound hT

/-- **Bernstein's inequality** for `N`-term approximation from an unconditional basis with
the lower Temlyakov bound of exponent `p`: for `0 < τ < p` there is a constant `C` with
`‖g‖_{ℓ^τ} ≤ C N^(1/τ - 1/p) ‖g‖` for every combination `g` of at most `N` basis vectors. -/
theorem coeffNorm_le_of_mem_nTermSet_of_lowerTemlyakovBound
    (hT : HasLowerTemlyakovBound 𝕜 b p) (hτ : 0 < τ) (hτp : τ < p) :
    ∃ C : ℝ≥0, ∀ (N : ℕ), ∀ g ∈ nTermSet 𝕜 b N,
      b.coeffNorm τ g ≤ C * (N : ℝ≥0∞) ^ (1 / τ - 1 / p) * ‖g‖ₑ :=
  b.coeffNorm_le_of_mem_nTermSet_of_bound_of_lowerTemlyakovBound
    b.norm_proj_le_nnNormProjBound hT hτ hτp

/-- **Bernstein's inequality** for `N`-term approximation from an unconditional basis with
Temlyakov's property of exponent `p`: for `0 < τ < p` there is a constant `C` with
`‖g‖_{ℓ^τ} ≤ C N^(1/τ - 1/p) ‖g‖` for every combination `g` of at most `N` basis vectors. -/
theorem coeffNorm_le_of_mem_nTermSet (hT : IsTemlyakov 𝕜 b p) (hτ : 0 < τ) (hτp : τ < p) :
    ∃ C : ℝ≥0, ∀ (N : ℕ), ∀ g ∈ nTermSet 𝕜 b N,
      b.coeffNorm τ g ≤ C * (N : ℝ≥0∞) ^ (1 / τ - 1 / p) * ‖g‖ₑ :=
  b.coeffNorm_le_of_mem_nTermSet_of_lowerTemlyakovBound hT.lower hτ hτp

end UnconditionalSchauderBasis
