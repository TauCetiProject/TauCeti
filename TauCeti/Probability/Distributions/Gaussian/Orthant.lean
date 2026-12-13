/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude, The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.NullSets
import TauCeti.Probability.Distributions.Gaussian.Symmetry

/-!
# The equicorrelated Gaussian orthant with correlation one half

A centred Gaussian vector with unit variances and all correlations `1/2`, indexed by a finite type
with `n` elements, has all coordinates positive with probability `1 / (n + 1)`
(`TauCeti.Probability.measureReal_orthant_multivariateGaussian_equicorr_half`).

The proof realises the vector from a standard Gaussian vector `Z` indexed by `Option ι`, one more
coordinate than the target: `X i = (Z none - Z (some i)) / √2` has the stated covariance, and all
`X i` are positive exactly when `Z none` is the strict maximum of the coordinates of `Z`. The
standard Gaussian law is invariant under permutations of the coordinates, and two coordinates
almost surely differ (`TauCeti.Probability.ae_apply_ne_apply_stdGaussian`), so each coordinate
of a standard Gaussian vector indexed by a finite type with `m` elements is the strict maximum with
probability `1 / m` (`TauCeti.Probability.measureReal_stdGaussian_forall_ne_lt`).

For two coordinates the value `1/3` is Sheppard's quadrant probability `1/4 + arcsin(1/2)/(2π)`.

## Main results

* `TauCeti.Probability.ae_apply_ne_apply_stdGaussian`: distinct coordinates of a standard
  Gaussian vector are almost surely different.
* `TauCeti.Probability.measureReal_stdGaussian_forall_ne_lt`: each coordinate of a standard
  Gaussian vector is the strict maximum with probability `1 / card ι`.
* `TauCeti.Probability.measureReal_orthant_multivariateGaussian_equicorr_half`: the positive
  orthant probability `1 / (card ι + 1)` for the equicorrelated law with correlation `1/2`.
-/

public section

noncomputable section

open Function MeasureTheory ProbabilityTheory Set

namespace TauCeti.Probability

variable {ι : Type*} [Fintype ι]

/-- Two distinct coordinates of a standard Gaussian vector are almost surely different: the
hyperplane `{z | z a = z b}` is a proper subspace, hence Lebesgue-null and Gaussian-null. -/
theorem ae_apply_ne_apply_stdGaussian {a b : ι} (hab : a ≠ b) :
    ∀ᵐ z ∂stdGaussian (EuclideanSpace ℝ ι), z a ≠ z b := by
  classical
  let f : EuclideanSpace ℝ ι →L[ℝ] ℝ := EuclideanSpace.proj a - EuclideanSpace.proj b
  have hs : LinearMap.ker (f : EuclideanSpace ℝ ι →ₗ[ℝ] ℝ) ≠ ⊤ := by
    intro htop
    have h : EuclideanSpace.single a (1 : ℝ) ∈ LinearMap.ker (f : EuclideanSpace ℝ ι →ₗ[ℝ] ℝ) :=
      htop ▸ Submodule.mem_top
    simp [f, hab] at h
  refine ae_iff.2 (measure_mono_null (fun z hz => ?_)
    (stdGaussian_absolutelyContinuous_volume (Measure.addHaar_submodule volume _ hs)))
  simpa [f, sub_eq_zero] using hz

/-- **Each coordinate is the strict maximum with equal probability.** For a standard Gaussian
vector indexed by a finite type `ι`, the coordinate `j` exceeds every other coordinate with
probability `1 / card ι`. -/
theorem measureReal_stdGaussian_forall_ne_lt (j : ι) :
    (stdGaussian (EuclideanSpace ℝ ι)).real {z | ∀ i ≠ j, z i < z j} =
      (Fintype.card ι : ℝ)⁻¹ := by
  classical
  set μ := stdGaussian (EuclideanSpace ℝ ι)
  let A : ι → Set (EuclideanSpace ℝ ι) := fun k ↦ {z | ∀ i ≠ k, z i < z k}
  have hA : ∀ k, MeasurableSet (A k) := fun k ↦ by
    simp only [A, ofPred_forall]
    exact .iInter fun i ↦ .iInter fun _ ↦ measurableSet_lt (by fun_prop) (by fun_prop)
  -- Swapping the coordinates `j` and `k` preserves `μ` and carries `A j` to `A k`.
  have hperm : ∀ k, μ.real (A k) = μ.real (A j) := fun k ↦ by
    let e := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap j k)
    have he : e ⁻¹' A k = A j := by
      ext z
      simp only [A, mem_preimage, mem_ofPred_eq, e, LinearIsometryEquiv.piLpCongrLeft_apply,
        Equiv.piCongrLeft'_apply, Equiv.symm_swap, Equiv.swap_apply_right]
      refine (Equiv.swap j k).forall_congr fun {i} ↦ ?_
      simp only [ne_eq, Equiv.swap_apply_eq_iff, Equiv.swap_apply_left]
    rw [← he, e.measurePreserving_stdGaussian.measureReal_preimage (hA k).nullMeasurableSet]
  have hdisj : Pairwise (Disjoint on A) := fun k l hkl ↦
    disjoint_left.2 fun z hk hl ↦ (hk l hkl.symm).asymm (hl k hkl)
  -- Almost surely the coordinates are pairwise distinct, so some coordinate is the strict maximum.
  have hcover : ∀ᵐ z ∂μ, z ∈ ⋃ k, A k := by
    have hne : ∀ᵐ z ∂μ, ∀ a b : ι, a ≠ b → z a ≠ z b := by
      simp only [ae_all_iff]
      exact fun a b hab ↦ ae_apply_ne_apply_stdGaussian hab
    filter_upwards [hne] with z hz
    obtain ⟨k, -, hk⟩ := Finset.exists_max_image Finset.univ (fun i ↦ z i) ⟨j, Finset.mem_univ j⟩
    exact mem_iUnion.2 ⟨k, fun i hi ↦ (hk i (Finset.mem_univ i)).lt_of_ne (hz i k hi)⟩
  have hone : μ.real (⋃ k, A k) = 1 := by
    rw [measureReal_def, (prob_compl_eq_zero_iff (MeasurableSet.iUnion hA)).1 (ae_iff.1 hcover),
      ENNReal.toReal_one]
  rw [measureReal_iUnion_fintype hdisj hA, Finset.sum_congr rfl fun k _ ↦ hperm k,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hone
  exact eq_inv_of_mul_eq_one_right hone

variable [DecidableEq ι]

/-- The matrix with rows `(Z none - Z (some i)) / √2`, which realises the equicorrelated
covariance with correlation `1/2` from a standard Gaussian vector indexed by `Option ι`. -/
private def equicorrHalfFactor : Matrix ι (Option ι) ℝ :=
  Matrix.of fun i k ↦ k.elim (√2)⁻¹ fun l ↦ if l = i then -(√2)⁻¹ else 0

private lemma equicorrHalfFactor_mul_transpose :
    equicorrHalfFactor * (1 : Matrix (Option ι) (Option ι) ℝ) *
        (equicorrHalfFactor : Matrix ι (Option ι) ℝ).transpose =
      Matrix.of fun i j : ι ↦ if i = j then (1 : ℝ) else 1 / 2 := by
  ext i j
  simp only [Matrix.mul_one, Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_option,
    equicorrHalfFactor, Matrix.of_apply, Option.elim_none, Option.elim_some, mul_ite, ite_mul,
    mul_zero, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, neg_mul_neg]
  rcases eq_or_ne i j with rfl | hij
  · norm_num [← mul_inv]
  · norm_num [hij, hij.symm, ← mul_inv]

private lemma equicorrHalfFactor_apply_pos_iff (z : EuclideanSpace ℝ (Option ι)) (i : ι) :
    0 < (equicorrHalfFactor : Matrix ι (Option ι) ℝ).mulVec z.ofLp i ↔ z (some i) < z none := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_option,
    equicorrHalfFactor, Matrix.of_apply, Option.elim_none, Option.elim_some, ite_mul, neg_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [← sub_eq_add_neg, ← mul_sub, mul_pos_iff_of_pos_left (by positivity), sub_pos]

/-- **The equicorrelated orthant with correlation one half.** For a finite index type `ι`, the
centred Gaussian law on `EuclideanSpace ℝ ι` with unit variances and all correlations `1/2` gives
the open positive orthant the probability `1 / (card ι + 1)`.

For `ι = Fin 2` this is Sheppard's quadrant probability `1/3` at correlation `1/2`; for `ι` empty
the orthant is the whole space and the value is `1`. -/
theorem measureReal_orthant_multivariateGaussian_equicorr_half :
    (multivariateGaussian 0 (Matrix.of fun i j : ι ↦ if i = j then (1 : ℝ) else 1 / 2)).real
        {x | ∀ i, 0 < x i} =
      1 / (Fintype.card ι + 1) := by
  have hmap := map_affine_multivariateGaussian (0 : EuclideanSpace ℝ (Option ι))
    Matrix.PosSemidef.one equicorrHalfFactor 0
  rw [map_zero, add_zero, equicorrHalfFactor_mul_transpose, multivariateGaussian_zero_one] at hmap
  have hmeas : MeasurableSet {x : EuclideanSpace ℝ ι | ∀ i, 0 < x i} := by
    simp only [ofPred_forall]
    exact .iInter fun i ↦ measurableSet_lt measurable_const (by fun_prop)
  have hpre : (fun z ↦ (equicorrHalfFactor : Matrix ι (Option ι) ℝ).toEuclideanLin z + 0) ⁻¹'
      {x | ∀ i, 0 < x i} = {z | ∀ k ≠ none, z k < z none} := by
    ext z
    simp [equicorrHalfFactor_apply_pos_iff, Option.forall]
  rw [← hmap, map_measureReal_apply (by fun_prop) hmeas, hpre,
    measureReal_stdGaussian_forall_ne_lt, Fintype.card_option, Nat.cast_add, Nat.cast_one,
    one_div]

end TauCeti.Probability
