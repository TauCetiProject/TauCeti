/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Order
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Support
public import TauCeti.Analysis.PositiveDefinite.FourierAtom
import Mathlib.GroupTheory.CosetCover
import Mathlib.LinearAlgebra.Vandermonde
import TauCeti.Analysis.Bochner.Fourier.Convention

/-!
# Strictly positive definite functions from the spectral support

A function `Φ` on an additive group is strictly positive definite when the translation kernel
`(x, y) ↦ Φ (x - y)` is Mathlib's `Matrix.PosDef`, which quantifies over finitely supported
coefficient vectors. This file proves that the Fourier transform `v ↦ ∫ q, fourierAtom v q ∂μ`
of a finite Borel measure `μ` on a real inner product space is strictly positive definite as soon
as the support of `μ` has an interior point. The quadratic form of a coefficient vector `c` is
`∫ ‖∑ᵢ conj (cᵢ) e^{-2πi⟪xᵢ, q⟫}‖² ∂μ`; if it vanishes, the exponential sum vanishes on the support
of `μ`, hence on an open set, and exponentials with distinct frequencies are linearly independent
on every nonempty open set.

## Main results

* `Matrix.posDef_map_ofReal_iff`: a real matrix is positive definite exactly when it is positive
  definite as a complex matrix.
* `TauCeti.posDef_ofReal_iff`: a real function is strictly positive definite with complex
  coefficients exactly when it is with real ones.
* `TauCeti.exists_injective_inner_left`: finitely many distinct vectors have distinct inner
  products with some vector.
* `TauCeti.eq_zero_of_sum_fourierAtom_eq_zero`: Fourier atoms at distinct points are linearly
  independent on every nonempty open set.
* `TauCeti.posDef_of_interior_support_nonempty`: the strict form of the easy half of Bochner's
  theorem.

The linear independence of the exponentials and the strict positivity follow
`NASC/SplinesAndKernels/PositiveDefiniteKernels.lean` of B. Braams, `lean-NASC`
(<https://github.com/bjbraams/lean-NASC>): the exponential sum is sampled at equally spaced
points of a short segment, which gives a nonsingular Vandermonde system.

## References

* H. Wendland, *Scattered Data Approximation*, Cambridge University Press, 2005, Theorem 6.3,
  Lemma 6.7 and Theorem 6.8.
-/

public section

open MeasureTheory
open scoped ComplexOrder ComplexConjugate Matrix

/-! ### Real and complex coefficients -/

section OfReal

variable {n : Type*} {A : Matrix n n ℝ}

/-- The Hermitian form of a real symmetric matrix at a complex vector is the sum of the forms at
the real and the imaginary part. -/
private theorem sum_star_mul_ofReal_mul (hA : A.IsHermitian) (s : Finset n) (z : n → ℂ) :
    ∑ i ∈ s, ∑ j ∈ s, star (z i) * (A i j : ℂ) * z j =
      ((∑ i ∈ s, ∑ j ∈ s, (z i).re * A i j * (z j).re +
        ∑ i ∈ s, ∑ j ∈ s, (z i).im * A i j * (z j).im : ℝ) : ℂ) := by
  have hre (i j : n) : (star (z i) * (A i j : ℂ) * z j).re =
      (z i).re * A i j * (z j).re + (z i).im * A i j * (z j).im := by
    simp only [Complex.star_def, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  have him (i j : n) : (star (z i) * (A i j : ℂ) * z j).im =
      (z i).re * A i j * (z j).im - (z i).im * A i j * (z j).re := by
    simp only [Complex.star_def, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  apply Complex.ext
  · simp only [Complex.re_sum, hre, Finset.sum_add_distrib, Complex.ofReal_re]
  · simp only [Complex.im_sum, him, Finset.sum_sub_distrib, Complex.ofReal_im]
    rw [sub_eq_zero, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hij : A j i = A i j := hA.apply i j
    rw [hij]
    ring

/-- The form of a real matrix at a finitely supported real vector, as a sum over any finite set
containing the support. -/
private theorem finsuppSum_eq_sum {x : n →₀ ℝ} {s : Finset n} (hs : x.support ⊆ s) :
    (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * A i j * xj) =
      ∑ i ∈ s, ∑ j ∈ s, x i * A i j * x j := by
  rw [Finsupp.sum_of_support_subset _ hs _ (by simp)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finsupp.sum_of_support_subset _ hs _ (by simp)]
  simp

/-- A real matrix is positive definite exactly when it is positive definite as a complex matrix:
a complex coefficient vector `a + ib` gives the form `aᵀAa + bᵀAb` when `A` is symmetric.
Wendland, *Scattered Data Approximation*, Theorem 6.3. -/
theorem Matrix.posDef_map_ofReal_iff : (A.map ((↑) : ℝ → ℂ)).PosDef ↔ A.PosDef := by
  have hherm : (A.map ((↑) : ℝ → ℂ)).IsHermitian ↔ A.IsHermitian := by
    simp [Matrix.IsHermitian.ext_iff, Matrix.IsSymm.ext_iff]
  refine ⟨fun hA ↦ ⟨hherm.1 hA.1, fun x hx ↦ ?_⟩, fun hA ↦ ⟨hherm.2 hA.1, fun z hz ↦ ?_⟩⟩
  · have hy : x.mapRange ((↑) : ℝ → ℂ) Complex.ofReal_zero ≠ 0 := by
      rw [← Finsupp.mapRange_zero (f := ((↑) : ℝ → ℂ)) (hf := Complex.ofReal_zero)]
      exact (Finsupp.mapRange_injective _ Complex.ofReal_zero Complex.ofReal_injective).ne hx
    have h := hA.2 hy
    rw [Finsupp.sum_mapRange_index fun i ↦ by simp] at h
    simp only [Finsupp.sum_mapRange_index, Complex.star_def, Complex.conj_ofReal,
      Matrix.map_apply, mul_zero, implies_true] at h
    simp only [Finsupp.sum, star_trivial] at h ⊢
    exact_mod_cast h
  · let a : n →₀ ℝ := z.mapRange Complex.re Complex.zero_re
    let b : n →₀ ℝ := z.mapRange Complex.im Complex.zero_im
    have hQ : (z.sum fun i zi ↦ z.sum fun j zj ↦ star zi * A.map ((↑) : ℝ → ℂ) i j * zj) =
        (((a.sum fun i xi ↦ a.sum fun j xj ↦ star xi * A i j * xj) +
          b.sum fun i xi ↦ b.sum fun j xj ↦ star xi * A i j * xj : ℝ) : ℂ) := by
      rw [finsuppSum_eq_sum Finsupp.support_mapRange, finsuppSum_eq_sum Finsupp.support_mapRange]
      exact sum_star_mul_ofReal_mul hA.1 z.support z
    rw [hQ, Complex.zero_lt_real]
    by_cases ha : a = 0
    · have hb : b ≠ 0 := fun hb ↦ hz <| Finsupp.ext fun i ↦
        Complex.ext (DFunLike.congr_fun ha i) (DFunLike.congr_fun hb i)
      exact add_pos_of_nonneg_of_pos (hA.posSemidef.2 a) (hA.2 hb)
    · exact add_pos_of_pos_of_nonneg (hA.2 ha) (hA.posSemidef.2 b)

end OfReal

namespace TauCeti

/-- A real function on a type with a subtraction, such as an additive group, is strictly positive
definite with complex coefficients exactly when it is with real ones; the real condition
includes that the function is even. Wendland, *Scattered Data Approximation*, Theorem 6.3. -/
theorem posDef_ofReal_iff {G : Type*} [Sub G] (Φ : G → ℝ) :
    Matrix.PosDef (fun x y : G ↦ (Φ (x - y) : ℂ)) ↔ Matrix.PosDef (fun x y : G ↦ Φ (x - y)) :=
  Matrix.posDef_map_ofReal_iff (A := fun x y : G ↦ Φ (x - y))

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### Exponentials are independent on open sets -/

/-- Finitely many distinct vectors have distinct inner products with some vector: a real vector
space is not a finite union of proper subspaces. -/
theorem exists_injective_inner_left {ι : Type*} [Finite ι] {x : ι → E}
    (hx : Function.Injective x) : ∃ v : E, Function.Injective fun i ↦ inner ℝ v (x i) := by
  classical
  have _i : Fintype ι := Fintype.ofFinite ι
  let H (ij : ι × ι) : Subspace ℝ E := (innerSL ℝ (x ij.1 - x ij.2)).ker
  let S := (Finset.univ.filter fun ij : ι × ι ↦ ij.1 ≠ ij.2).image H
  have hS : ⊤ ∉ S := by
    intro h
    obtain ⟨⟨i, j⟩, hij, htop⟩ := Finset.mem_image.mp h
    have hm : x i - x j ∈ H (i, j) := by rw [htop]; exact Submodule.mem_top
    have hz : inner ℝ (x i - x j) (x i - x j) = 0 := LinearMap.mem_ker.mp hm
    exact sub_ne_zero.mpr (hx.ne (Finset.mem_filter.mp hij).2) (inner_self_eq_zero.mp hz)
  obtain ⟨v, hv⟩ := (Set.ne_univ_iff_exists_notMem _).mp
    (Subspace.biUnion_ne_univ_of_top_notMem hS)
  refine ⟨v, fun i j hij ↦ ?_⟩
  by_contra h
  refine hv (Set.mem_iUnion₂.mpr ⟨H (i, j),
    Finset.mem_image.mpr ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, rfl⟩, ?_⟩)
  have hij' : inner ℝ (x i) v = inner ℝ (x j) v :=
    (real_inner_comm v (x i)).trans (hij.trans (real_inner_comm v (x j)).symm)
  apply LinearMap.mem_ker.mpr
  simpa only [ContinuousLinearMap.coe_coe, innerSL_apply_apply, inner_sub_left, sub_eq_zero]
    using hij'

/-- A step `δ` so small that `N` steps from `w` in the direction `v` stay in the ball of radius
`ε`, and that the phases `δ t i` stay in `(-1/2, 1/2)`. -/
private theorem exists_sample_step {N : ℕ} (t : Fin N → ℝ) (v w : E) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), (∀ i, |δ * t i| < 1 / 2) ∧
      ∀ k : Fin N, w + ((k.val : ℝ) * δ) • v ∈ Metric.ball w ε := by
  let M := ∑ i, |t i|
  let δ := min (ε / (((N : ℝ) + 1) * (‖v‖ + 1))) (1 / (2 * (M + 1)))
  have hδ : 0 < δ := lt_min (div_pos hε (by positivity)) (by positivity)
  refine ⟨δ, hδ, fun i ↦ ?_, fun k ↦ ?_⟩
  · have hi : |t i| ≤ M := Finset.single_le_sum (fun j _ ↦ abs_nonneg (t j)) (Finset.mem_univ i)
    rw [abs_mul, abs_of_pos hδ]
    calc δ * |t i| ≤ 1 / (2 * (M + 1)) * M :=
          mul_le_mul (min_le_right _ _) hi (abs_nonneg _) (by positivity)
      _ < 1 / 2 := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
          linarith
  · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]
    have hk : (k.val : ℝ) < (N : ℝ) + 1 := (Nat.cast_lt.mpr k.isLt).trans (lt_add_one _)
    have hprod : (k.val : ℝ) * ‖v‖ < ((N : ℝ) + 1) * (‖v‖ + 1) :=
      (mul_le_mul_of_nonneg_right hk.le (norm_nonneg v)).trans_lt
        (mul_lt_mul_of_pos_left (lt_add_one _) (by positivity))
    calc (k.val : ℝ) * δ * ‖v‖ = δ * ((k.val : ℝ) * ‖v‖) := by ring
      _ < δ * (((N : ℝ) + 1) * (‖v‖ + 1)) := mul_lt_mul_of_pos_left hprod hδ
      _ ≤ ε := (le_div_iff₀ (by positivity)).mp (min_le_left _ _)

/-- Along a segment, the values of a Fourier atom at equally spaced points are a geometric
sequence. -/
private theorem fourierAtom_add_natCast_mul_smul (q w v : E) (δ : ℝ) (k : ℕ) :
    fourierAtom q (w + ((k : ℝ) * δ) • v) = fourierAtom q w * fourierAtom q (δ • v) ^ k := by
  simp only [fourierAtom_apply, inner_add_left, real_inner_smul_left, ← Complex.exp_natCast_mul,
    ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Two Fourier atoms with phases in `(-1/2, 1/2)` agree only when the phases agree. -/
private theorem inner_eq_of_fourierAtom_smul_eq {q r v : E} {δ : ℝ} (hδ : 0 < δ)
    (hq : |δ * inner ℝ v q| < 1 / 2) (hr : |δ * inner ℝ v r| < 1 / 2)
    (h : fourierAtom q (δ • v) = fourierAtom r (δ • v)) : inner ℝ v q = inner ℝ v r := by
  rw [fourierAtom_apply, fourierAtom_apply, Complex.exp_eq_exp_iff_exists_int] at h
  obtain ⟨m, hm⟩ := h
  simp only [real_inner_smul_left] at hm
  have hre : δ * inner ℝ v r - δ * inner ℝ v q = (m : ℝ) := by
    have hc : ((δ * inner ℝ v r - δ * inner ℝ v q : ℝ) : ℂ) = ((m : ℝ) : ℂ) := by
      push_cast at hm ⊢
      apply mul_right_cancel₀ Complex.two_pi_I_ne_zero
      linear_combination hm
    exact_mod_cast hc
  have hm0 : m = 0 := by
    have hlt : |(m : ℝ)| < 1 := by
      rw [← hre, abs_lt]
      constructor <;> linarith [abs_lt.mp hq, abs_lt.mp hr]
    exact Int.abs_lt_one_iff.mp (by exact_mod_cast hlt)
  rw [hm0, Int.cast_zero, sub_eq_zero] at hre
  exact (mul_left_cancel₀ hδ.ne' hre).symm

/-- **Fourier atoms at distinct points are linearly independent on every nonempty open set**: if
`∑ⱼ cⱼ e^{-2πi⟪xⱼ, ω⟫} = 0` for all `ω` in a nonempty open set and the `xⱼ` are distinct, then
`c = 0`. Wendland, *Scattered Data Approximation*, Lemma 6.7. -/
theorem eq_zero_of_sum_fourierAtom_eq_zero {N : ℕ} {x : Fin N → E} (hx : Function.Injective x)
    {U : Set E} (hU : IsOpen U) (hU' : U.Nonempty) (c : Fin N → ℂ)
    (h : ∀ ω ∈ U, ∑ j, c j * fourierAtom (x j) ω = 0) : c = 0 := by
  obtain ⟨w, hw⟩ := hU'
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU w hw
  obtain ⟨v, hv⟩ := exists_injective_inner_left hx
  obtain ⟨δ, hδ, harg, hsample⟩ := exists_sample_step (fun i ↦ inner ℝ v (x i)) v w hε
  have hz : Function.Injective fun i ↦ fourierAtom (x i) (δ • v) := fun i j hij ↦
    hv (inner_eq_of_fourierAtom_smul_eq hδ (harg i) (harg j) hij)
  have hb : (Matrix.vandermonde fun i ↦ fourierAtom (x i) (δ • v))ᵀ *ᵥ
      (fun i ↦ c i * fourierAtom (x i) w) = 0 := by
    funext k
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
    refine Eq.trans (Finset.sum_congr rfl fun i _ ↦ ?_) (h _ (hball (hsample k)))
    rw [Matrix.transpose_apply, Matrix.vandermonde_apply, fourierAtom_add_natCast_mul_smul]
    ring
  have hb0 := Matrix.mulVec_injective_of_det_ne_zero
    (by rw [Matrix.det_transpose]; exact Matrix.det_vandermonde_ne_zero_iff.mpr hz)
    (hb.trans (Matrix.mulVec_zero _).symm)
  funext i
  exact (mul_eq_zero.mp (congrFun hb0 i)).resolve_right
    (norm_ne_zero_iff.mp (by rw [norm_fourierAtom]; exact one_ne_zero))

/-! ### Strict positivity from the spectral support -/

/-- A Fourier atom at a difference of points is a product of an atom and a conjugate atom. -/
private theorem fourierAtom_sub_left (q r v : E) :
    fourierAtom (q - r) v = fourierAtom q v * conj (fourierAtom r v) := by
  simp only [fourierAtom_apply, ← Complex.exp_conj, ← Complex.exp_add, inner_sub_right, map_mul,
    map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_sub]
  congr 1
  ring

variable [MeasurableSpace E] [OpensMeasurableSpace E]

/-- The quadratic form of the Fourier transform of a finite measure is the integral of the
squared modulus of an exponential sum. -/
private theorem sum_integral_fourierAtom_sub (μ : Measure E) [IsFiniteMeasure μ] (c : E →₀ ℂ) :
    (c.sum fun x cx ↦ c.sum fun y cy ↦ star cx * (∫ q, fourierAtom (x - y) q ∂μ) * cy) =
      ((∫ q, ‖∑ x ∈ c.support, star (c x) * fourierAtom x q‖ ^ 2 ∂μ : ℝ) : ℂ) := by
  have hpt (q : E) : ((‖∑ x ∈ c.support, star (c x) * fourierAtom x q‖ ^ 2 : ℝ) : ℂ) =
      ∑ x ∈ c.support, ∑ y ∈ c.support, star (c x) * fourierAtom (x - y) q * c y := by
    rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    rw [fourierAtom_sub_left, map_mul, Complex.star_def, Complex.conj_conj]
    ring
  have hint (x y : E) : Integrable (fun q ↦ star (c x) * fourierAtom (x - y) q * c y) μ :=
    ((integrable_fourierAtom μ (x - y)).const_mul _).mul_const _
  rw [← integral_complex_ofReal]
  simp only [hpt, Finsupp.sum]
  rw [integral_finsetSum _ fun x _ ↦ integrable_finsetSum _ fun y _ ↦ hint x y]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [integral_finsetSum _ fun y _ ↦ hint x y]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [integral_mul_const, integral_const_mul]

/-- **Strict Bochner**: if the support of a finite Borel measure `μ` has an interior point, then
`v ↦ ∫ q, fourierAtom v q ∂μ` is strictly positive definite. Wendland, *Scattered Data
Approximation*, Theorem 6.8. -/
theorem posDef_of_interior_support_nonempty (μ : Measure E) [IsFiniteMeasure μ]
    (hμ : (interior μ.support).Nonempty) :
    Matrix.PosDef (fun x y : E ↦ ∫ q, fourierAtom (x - y) q ∂μ) := by
  have hps := posSemidef_fourierConventionCharFun_sub (ν := μ)
  refine ⟨hps.1, fun c hc ↦ (hps.2 c).lt_of_ne fun h0 ↦ hc ?_⟩
  rw [sum_integral_fourierAtom_sub, eq_comm, Complex.ofReal_eq_zero] at h0
  let g (q : E) : ℂ := ∑ x ∈ c.support, star (c x) * fourierAtom x q
  have hg : Continuous g :=
    continuous_finsetSum _ fun x _ ↦ continuous_const.mul (continuous_fourierAtom x)
  have hb (q : E) : ‖g q‖ ≤ ∑ x ∈ c.support, ‖c x‖ :=
    (norm_sum_le _ _).trans_eq <| Finset.sum_congr rfl fun x _ ↦ by
      rw [norm_mul, norm_star, norm_fourierAtom, mul_one]
  have hI : Integrable (fun q ↦ ‖g q‖ ^ 2) μ :=
    (integrable_const ((∑ x ∈ c.support, ‖c x‖) ^ 2)).mono' (hg.norm.pow 2).aestronglyMeasurable
      (ae_of_all _ fun q ↦ by
        simpa only [Real.norm_of_nonneg (sq_nonneg _)] using
          pow_le_pow_left₀ (norm_nonneg _) (hb q) 2)
  have hnn : 0 ≤ fun q ↦ ‖g q‖ ^ 2 := fun _ ↦ sq_nonneg _
  have hzero : {q | g q = 0} ∈ ae μ := ((integral_eq_zero_iff_of_nonneg hnn hI).mp h0).mono
    fun q hq ↦ norm_eq_zero.mp (sq_eq_zero_iff.mp hq)
  have hsupp := Measure.support_subset_of_isClosed (isClosed_eq hg continuous_const) hzero
  let e := c.support.equivFin
  have hc' := eq_zero_of_sum_fourierAtom_eq_zero (x := fun k ↦ ((e.symm k : c.support) : E))
    (Subtype.val_injective.comp e.symm.injective) isOpen_interior hμ
    (fun k ↦ star (c (e.symm k))) fun ω hω ↦ by
      rw [Equiv.sum_comp e.symm fun a : c.support ↦ star (c a) * fourierAtom (a : E) ω,
        Finset.sum_coe_sort c.support fun a ↦ star (c a) * fourierAtom a ω]
      exact hsupp (interior_subset hω)
  ext a
  by_contra ha
  have h := congrFun hc' (e ⟨a, Finsupp.mem_support_iff.mpr ha⟩)
  simp only [Equiv.symm_apply_apply, Pi.zero_apply, star_eq_zero] at h
  exact ha h

end TauCeti
