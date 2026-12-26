/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.RCLike.Extend
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.Algebra.Module.ZLattice.Transference.Ellipsoid
import TauCeti.NumberTheory.Zsqrtd.GaussianInt

/-!
# Transference with Gaussian integer tests

Let `X` be a complex `ι × κ` matrix, `y ∈ ℂ^ι`, `B ≥ 0`, `ε ≥ 0` and `C ≥ 4 |ι|²`. Suppose that
the real part of `∑ i, p i * y i` lies within `1 / 8` of an integer for every vector `p` of
Gaussian integers with `ε |p i| ≤ C` for all `i` and `B |∑ i, p i * X i j| ≤ C` for all `j`. Then
some `z ∈ ℂ^κ` with `|z j| ≤ B` for all `j` has `y i - (X z) i` within `ε` of a Gaussian integer
for every `i` (`Matrix.exists_forall_norm_le_forall_norm_sub_mulVec_sub_le_of_forall_re`). In
particular this holds when `∑ i, p i * y i = 0` for every such `p`
(`Matrix.exists_forall_norm_le_forall_norm_sub_mulVec_sub_le_of_forall_sum_eq_zero`). This is a
quantitative Kronecker theorem: `y` is approximated by the image under `X` of a bounded vector,
modulo the Gaussian integers, unless some small integral relation detects that it is not.

For `ε > 0` the statement is transference along a linear surjection
(`ZLattice.exists_mem_sub_eq_apply_norm_le_of_forall_dual`) for the map
`A (u, u') = ε u + B X u'` from `ℂ^ι × ℂ^κ`, with its real Euclidean structure, onto `ℂ^ι`, seen
as a real vector space of dimension `2 |ι|`, and for the subgroup of Gaussian integer vectors.
A real linear form on `ℂ^ι` that is integral on the Gaussian integer vectors is
`v ↦ re (∑ i, p i * v i)` for a Gaussian integer vector `p`
(`Module.Dual.exists_gaussianInt_forall_apply_eq_re_sum`). Evaluating such a form along `A` at the
basis vectors of `ℂ^ι × ℂ^κ` shows that a form with `‖f ∘ A‖ ≤ C` passes the tests above. The case
`ε = 0` follows by a limit argument, as the vectors `X z + g` with `|z j| ≤ B` for all `j` and `g` a
Gaussian integer vector form a closed set.
-/

public section

open Complex Metric Set
open scoped Pointwise

namespace Matrix

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {ε B C : ℝ}

/-- The complex linear map `(u, u') ↦ ε u + B X u'` from `ℂ^ι × ℂ^κ`, with its Euclidean
structure, to `ℂ^ι`. -/
private noncomputable def gaussianTransferenceMap (X : Matrix ι κ ℂ) (ε B : ℝ) :
    EuclideanSpace ℂ (ι ⊕ κ) →ₗ[ℂ] ι → ℂ :=
  ((ε : ℂ) • LinearMap.funLeft ℂ ℂ Sum.inl +
      (B : ℂ) • X.mulVecLin ∘ₗ LinearMap.funLeft ℂ ℂ Sum.inr) ∘ₗ
    (WithLp.linearEquiv 2 ℂ ((ι ⊕ κ) → ℂ)).toLinearMap

omit [Fintype ι] in
private theorem gaussianTransferenceMap_apply (X : Matrix ι κ ℂ) (ε B : ℝ)
    (u : EuclideanSpace ℂ (ι ⊕ κ)) (i : ι) :
    gaussianTransferenceMap X ε B u i =
      ε * u (.inl i) + B * (X *ᵥ fun j ↦ u (.inr j)) i := by
  have hinr : LinearMap.funLeft ℂ ℂ Sum.inr u.ofLp = fun j ↦ u (.inr j) := by ext; simp
  simp [gaussianTransferenceMap, WithLp.coe_linearEquiv, hinr]

omit [Fintype ι] in
private theorem gaussianTransferenceMap_surjective (X : Matrix ι κ ℂ) (hε : ε ≠ 0) (B : ℝ) :
    Function.Surjective (gaussianTransferenceMap X ε B) := fun v ↦
  ⟨WithLp.toLp 2 (Sum.elim (fun i ↦ (ε : ℂ)⁻¹ * v i) 0), by
    ext i
    simp [gaussianTransferenceMap_apply, ofReal_ne_zero.mpr hε, ← Pi.zero_def]⟩

/-- If `re (∑ i, p i * (ε u + B X u') i)` is at most `C ‖(u, u')‖` in absolute value for all
`(u, u')`, then so is `|∑ i, p i * (ε u + B X u') i|`, as this sum is complex linear in
`(u, u')`. -/
private theorem norm_sum_mul_gaussianTransferenceMap_le (X : Matrix ι κ ℂ) {p : ι → ℂ}
    (hp : ∀ u, |(∑ i, p i * gaussianTransferenceMap X ε B u i).re| ≤ C * ‖u‖)
    (u : EuclideanSpace ℂ (ι ⊕ κ)) :
    ‖∑ i, p i * gaussianTransferenceMap X ε B u i‖ ≤ C * ‖u‖ := by
  rcases eq_or_ne u 0 with rfl | hu
  · simp
  have hC : 0 ≤ C := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hp u)) (norm_pos_iff.mpr hu)
  let l : Module.Dual ℂ (EuclideanSpace ℂ (ι ⊕ κ)) :=
    ∑ i, p i • LinearMap.proj i ∘ₗ gaussianTransferenceMap X ε B
  have hl (v) : l v = ∑ i, p i * gaussianTransferenceMap X ε B v i := by simp [l]
  have h := (Module.Dual.extendRCLikeₗ.symm l).norm_extendRCLike_le_seminorm
    (p := C.toNNReal • normSeminorm ℂ (EuclideanSpace ℂ (ι ⊕ κ)))
    (fun v ↦ by simpa [Module.Dual.extendRCLikeₗ_symm_apply, hl, NNReal.smul_def, hC] using hp v) u
  rw [← Module.Dual.extendRCLikeₗ_apply, LinearEquiv.apply_symm_apply, hl] at h
  simpa [NNReal.smul_def, hC] using h

/-- If `re (∑ i, p i * (ε u + B X u') i)` is at most `C ‖(u, u')‖` in absolute value for all
`(u, u')`, then `ε |p i| ≤ C`: test at the basis vector of the coordinate `i` of `u`. -/
private theorem mul_norm_le_of_forall_abs_re_sum_le (X : Matrix ι κ ℂ) {p : ι → ℂ}
    (hp : ∀ u, |(∑ i, p i * gaussianTransferenceMap X ε B u i).re| ≤ C * ‖u‖) (i : ι) :
    ε * ‖p i‖ ≤ C := by
  classical
  refine (mul_le_mul_of_nonneg_right (le_abs_self ε) (norm_nonneg _)).trans ?_
  simpa [gaussianTransferenceMap_apply, ← Pi.zero_def, mul_comm] using
    norm_sum_mul_gaussianTransferenceMap_le X hp (EuclideanSpace.single (.inl i) 1)

/-- If `re (∑ i, p i * (ε u + B X u') i)` is at most `C ‖(u, u')‖` in absolute value for all
`(u, u')`, then `B |∑ i, p i * X i j| ≤ C`: test at the basis vector of the coordinate `j` of
`u'`. -/
private theorem mul_norm_sum_le_of_forall_abs_re_sum_le (X : Matrix ι κ ℂ) {p : ι → ℂ}
    (hp : ∀ u, |(∑ i, p i * gaussianTransferenceMap X ε B u i).re| ≤ C * ‖u‖) (j : κ) :
    B * ‖∑ i, p i * X i j‖ ≤ C := by
  classical
  refine (mul_le_mul_of_nonneg_right (le_abs_self B) (norm_nonneg _)).trans ?_
  simpa [gaussianTransferenceMap_apply, ← Pi.single_apply, mul_left_comm _ (B : ℂ),
    ← Finset.mul_sum] using
    norm_sum_mul_gaussianTransferenceMap_le X hp (EuclideanSpace.single (.inr j) 1)

variable (X : Matrix ι κ ℂ) (y : ι → ℂ) in
/-- The case `ε > 0` of transference with Gaussian integer tests: transference along the
surjection `(u, u') ↦ ε u + B X u'`. -/
private theorem exists_forall_norm_sub_mulVec_sub_le_of_pos (hε : 0 < ε)
    (hB : 0 ≤ B) (hC : 4 * (Fintype.card ι : ℝ) ^ 2 ≤ C)
    (htest : ∀ p : ι → GaussianInt, (∀ i, ε * ‖(p i : ℂ)‖ ≤ C) →
      (∀ j, B * ‖∑ i, (p i : ℂ) * X i j‖ ≤ C) →
      ∃ k : ℤ, |(∑ i, (p i : ℂ) * y i).re - k| ≤ 1 / 8) :
    ∃ z : κ → ℂ, ∃ g : ι → GaussianInt,
      (∀ j, ‖z j‖ ≤ B) ∧ ∀ i, ‖y i - (X *ᵥ z) i - g i‖ ≤ ε := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨0, 0, fun _ ↦ by simpa using hB, isEmptyElim⟩
  have hC0 : 0 < C := lt_of_lt_of_le (by have := Fintype.card_pos (α := ι); positivity) hC
  -- Transference along `A (u, u') = ε u + B X u'` for the Gaussian integer vectors `L`.
  set A := (gaussianTransferenceMap X ε B).restrictScalars ℝ
  let L : Submodule ℤ (ι → ℂ) :=
    LinearMap.range (LinearMap.compLeft GaussianInt.toComplex.toAddMonoidHom.toIntLinearMap ι)
  have hL (g : ι → GaussianInt) :
      LinearMap.compLeft GaussianInt.toComplex.toAddMonoidHom.toIntLinearMap ι g =
        fun i ↦ (g i : ℂ) := by
    ext i
    simp
  -- A real linear form on `ℂ^ι` integral on `L` is `v ↦ re (∑ i, p i * v i)` for a vector `p` of
  -- Gaussian integers, and `‖f ∘ A‖ ≤ C` makes `p` pass the tests.
  have htest' (f : Module.Dual ℝ (ι → ℂ)) (hfL : ∀ z ∈ L, ∃ k : ℤ, f z = k)
      (hfA : ∀ u, |f (A u)| ≤ C * ‖u‖) : ∃ k : ℤ, |f y - k| ≤ 1 / 8 := by
    obtain ⟨p, hp⟩ := f.exists_gaussianInt_forall_apply_eq_re_sum fun g ↦ hfL _ ⟨g, hL g⟩
    have hfA' (u : EuclideanSpace ℂ (ι ⊕ κ)) :
        |(∑ i, (p i : ℂ) * gaussianTransferenceMap X ε B u i).re| ≤ C * ‖u‖ := by
      simpa only [hp, A, LinearMap.restrictScalars_apply] using hfA u
    rw [hp]
    exact htest p (mul_norm_le_of_forall_abs_re_sum_le X hfA')
      (mul_norm_sum_le_of_forall_abs_re_sum_le X hfA')
  obtain ⟨_, ⟨g, rfl⟩, u, hyu, hu⟩ := ZLattice.exists_mem_sub_eq_apply_norm_le_of_forall_dual L y
    (gaussianTransferenceMap_surjective X hε.ne' B) hC0 htest'
  have hu1 : ‖u‖ ≤ 1 := by
    refine hu.trans ((div_le_one hC0).mpr ?_)
    have hfin : (Module.finrank ℝ (ι → ℂ) : ℝ) = 2 * Fintype.card ι := by
      simp [Module.finrank_pi_fintype, Complex.finrank_real_complex, mul_comm]
    rw [hfin]
    linarith
  refine ⟨(B : ℂ) • fun j ↦ u (.inr j), g, fun j ↦ ?_, fun i ↦ ?_⟩
  · rw [Pi.smul_apply, smul_eq_mul, norm_mul, norm_real, Real.norm_of_nonneg hB]
    exact mul_le_of_le_one_right hB ((PiLp.norm_apply_le u _).trans hu1)
  · have hi := congrFun hyu i
    rw [hL, Pi.sub_apply, LinearMap.restrictScalars_apply, gaussianTransferenceMap_apply] at hi
    rw [mulVec_smul, Pi.smul_apply, smul_eq_mul,
      show y i - B * (X *ᵥ fun j ↦ u (.inr j)) i - g i = ε * u (.inl i) by
        linear_combination hi,
      norm_mul, norm_real, Real.norm_of_nonneg hε.le]
    exact mul_le_of_le_one_right hε.le ((PiLp.norm_apply_le u _).trans hu1)

variable (X : Matrix ι κ ℂ) (y : ι → ℂ) in
/-- **Transference with Gaussian integer tests.** Let `X` be a complex `ι × κ` matrix,
`y ∈ ℂ^ι`, `ε ≥ 0`, `B ≥ 0` and `C ≥ 4 |ι|²`. Suppose that the real part of `∑ i, p i * y i` lies
within `1 / 8` of an integer for every vector `p` of Gaussian integers with `ε |p i| ≤ C` for all
`i` and `B |∑ i, p i * X i j| ≤ C` for all `j`. Then there are `z ∈ ℂ^κ` with `|z j| ≤ B` for all
`j` and a vector `g` of Gaussian integers with `|y i - (X z) i - g i| ≤ ε` for all `i`. -/
theorem exists_forall_norm_le_forall_norm_sub_mulVec_sub_le_of_forall_re (hε : 0 ≤ ε)
    (hB : 0 ≤ B) (hC : 4 * (Fintype.card ι : ℝ) ^ 2 ≤ C)
    (htest : ∀ p : ι → GaussianInt, (∀ i, ε * ‖(p i : ℂ)‖ ≤ C) →
      (∀ j, B * ‖∑ i, (p i : ℂ) * X i j‖ ≤ C) →
      ∃ k : ℤ, |(∑ i, (p i : ℂ) * y i).re - k| ≤ 1 / 8) :
    ∃ z : κ → ℂ, ∃ g : ι → GaussianInt,
      (∀ j, ‖z j‖ ≤ B) ∧ ∀ i, ‖y i - (X *ᵥ z) i - g i‖ ≤ ε := by
  rcases hε.eq_or_lt with rfl | hε
  swap
  · exact exists_forall_norm_sub_mulVec_sub_le_of_pos X y hε hB hC htest
  -- For `ε = 0`, the vectors `X z + g` form a closed set, and the case `ε > 0` puts `y` in its
  -- closure.
  have hC0 : 0 ≤ C := le_trans (by positivity) hC
  have hy : y ∈ closure ((X *ᵥ ·) '' univ.pi (fun _ ↦ closedBall 0 B) +
      univ.pi fun _ : ι ↦ range ((↑) : GaussianInt → ℂ)) := by
    refine Metric.mem_closure_iff.mpr fun δ hδ ↦ ?_
    obtain ⟨z, g, hz, hg⟩ := exists_forall_norm_sub_mulVec_sub_le_of_pos X y (half_pos hδ) hB hC
      fun p _ ↦ htest p fun _ ↦ by simpa using hC0
    refine ⟨X *ᵥ z + fun i ↦ (g i : ℂ), add_mem_add ⟨z, by simpa using hz, rfl⟩ (by simp), ?_⟩
    refine ((dist_pi_le_iff (half_pos hδ).le).mpr fun i ↦ ?_).trans_lt (half_lt_self hδ)
    simpa [dist_eq_norm, sub_sub] using hg i
  rw [((isClosed_set_pi fun _ _ ↦ GaussianInt.isClosed_range_toComplex).add_left_of_isCompact
    ((isCompact_univ_pi fun _ ↦ isCompact_closedBall 0 B).image (by fun_prop))).closure_eq] at hy
  obtain ⟨_, ⟨z, hz, rfl⟩, v, hv, rfl⟩ := hy
  choose g hg using fun i ↦ hv i (mem_univ i)
  exact ⟨z, g, by simpa using hz, by simp [hg]⟩

variable (X : Matrix ι κ ℂ) (y : ι → ℂ) in
/-- **Transference with vanishing Gaussian integer relations.** Let `X` be a complex `ι × κ`
matrix, `y ∈ ℂ^ι`, `ε ≥ 0`, `B ≥ 0` and `C ≥ 4 |ι|²`. If `∑ i, p i * y i = 0` for every vector `p`
of Gaussian integers with `ε |p i| ≤ C` for all `i` and `B |∑ i, p i * X i j| ≤ C` for all `j`,
then there are `z ∈ ℂ^κ` with `|z j| ≤ B` for all `j` and a vector `g` of Gaussian integers with
`|y i - (X z) i - g i| ≤ ε` for all `i`. -/
theorem exists_forall_norm_le_forall_norm_sub_mulVec_sub_le_of_forall_sum_eq_zero (hε : 0 ≤ ε)
    (hB : 0 ≤ B) (hC : 4 * (Fintype.card ι : ℝ) ^ 2 ≤ C)
    (hrel : ∀ p : ι → GaussianInt, (∀ i, ε * ‖(p i : ℂ)‖ ≤ C) →
      (∀ j, B * ‖∑ i, (p i : ℂ) * X i j‖ ≤ C) → ∑ i, (p i : ℂ) * y i = 0) :
    ∃ z : κ → ℂ, ∃ g : ι → GaussianInt,
      (∀ j, ‖z j‖ ≤ B) ∧ ∀ i, ‖y i - (X *ᵥ z) i - g i‖ ≤ ε :=
  exists_forall_norm_le_forall_norm_sub_mulVec_sub_le_of_forall_re X y hε hB hC
    fun p hp hpX ↦ ⟨0, by simp [hrel p hp hpX]⟩

end Matrix
