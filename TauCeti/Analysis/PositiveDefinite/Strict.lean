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
public import TauCeti.Analysis.InnerProductSpace.FiniteSeparation
public import TauCeti.LinearAlgebra.Matrix.PosDef.Basic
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

* `TauCeti.Matrix.posDef_map_ofReal_iff`: a real matrix is positive definite exactly when it is
  positive definite as a complex matrix.
* `TauCeti.posDef_ofReal_iff`: a real function is strictly positive definite with complex
  coefficients exactly when it is with real ones.
* `TauCeti.exists_injective_inner_right`: finitely many distinct vectors have distinct inner
  products with some vector.
* `TauCeti.eq_zero_of_sum_fourierAtom_eq_zero`: Fourier atoms at distinct points are linearly
  independent on every nonempty open set.
* `MeasureTheory.Measure.posDef_of_interior_support_nonempty`: the strict form of the
  easy half of Bochner's theorem.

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

namespace TauCeti

/-- A real function on a type with a subtraction, such as an additive group, is strictly positive
definite with complex coefficients exactly when it is with real ones; the real condition
includes symmetry of the kernel (and hence evenness of the function on an additive group).
Wendland, *Scattered Data Approximation*, Theorem 6.3. -/
theorem posDef_ofReal_iff {G : Type*} [Sub G] (Φ : G → ℝ) :
    Matrix.PosDef (fun x y : G ↦ (Φ (x - y) : ℂ)) ↔ Matrix.PosDef (fun x y : G ↦ Φ (x - y)) :=
  Matrix.posDef_map_ofReal_iff (A := fun x y : G ↦ Φ (x - y))

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### Exponentials are independent on open sets -/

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

/-- **Fourier atoms at distinct points are linearly independent on every nonempty open set**: if
`∑ⱼ cⱼ e^{-2πi⟪xⱼ, ω⟫} = 0` for all `ω` in a nonempty open set and the `xⱼ` are distinct, then
`c = 0`. Wendland, *Scattered Data Approximation*, Lemma 6.7. -/
theorem eq_zero_of_sum_fourierAtom_eq_zero {ι : Type*} [Fintype ι] {x : ι → E}
    (hx : Function.Injective x) {U : Set E} (hU : IsOpen U) (hU' : U.Nonempty) (c : ι → ℂ)
    (h : ∀ ω ∈ U, ∑ j, c j * fourierAtom (x j) ω = 0) : c = 0 := by
  let e := (Fintype.equivFin ι).symm
  suffices hc : c ∘ e = 0 by
    funext i
    simpa [e] using congrFun hc (e.symm i)
  let x' := x ∘ e
  have hx' : Function.Injective x' := hx.comp e.injective
  have h' (ω : E) (hω : ω ∈ U) : ∑ j, (c ∘ e) j * fourierAtom (x' j) ω = 0 := by
    dsimp only [x', Function.comp_apply]
    rw [Equiv.sum_comp e fun a ↦ c a * fourierAtom (x a) ω]
    exact h ω hω
  obtain ⟨w, hw⟩ := hU'
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU w hw
  obtain ⟨v, hv⟩ := exists_injective_inner_right hx'
  obtain ⟨δ, hδ, harg, hsample⟩ := exists_sample_step (fun i ↦ inner ℝ v (x' i)) v w hε
  have hz : Function.Injective fun i ↦ fourierAtom (x' i) (δ • v) := fun i j hij ↦
    hv (inner_eq_of_fourierAtom_smul_eq hδ (harg i) (harg j) hij)
  have hb : (Matrix.vandermonde fun i ↦ fourierAtom (x' i) (δ • v))ᵀ *ᵥ
      (fun i ↦ (c ∘ e) i * fourierAtom (x' i) w) = 0 := by
    funext k
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
    refine Eq.trans (Finset.sum_congr rfl fun i _ ↦ ?_) (h' _ (hball (hsample k)))
    rw [Matrix.transpose_apply, Matrix.vandermonde_apply, fourierAtom_add_right,
      mul_smul, Nat.cast_smul_eq_nsmul ℝ, fourierAtom_nsmul_right]
    ring
  have hb0 := Matrix.mulVec_injective_of_det_ne_zero
    (by rw [Matrix.det_transpose]; exact Matrix.det_vandermonde_ne_zero_iff.mpr hz)
    (hb.trans (Matrix.mulVec_zero _).symm)
  funext i
  exact (mul_eq_zero.mp (congrFun hb0 i)).resolve_right
    (norm_ne_zero_iff.mp (by rw [norm_fourierAtom]; exact one_ne_zero))

/-! ### Strict positivity from the spectral support -/

end TauCeti

namespace MeasureTheory.Measure

open TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [MeasurableSpace E] [OpensMeasurableSpace E]

/-- The quadratic form of the Fourier transform of a finite measure is the integral of the
squared modulus of an exponential sum. -/
private theorem sum_integral_fourierAtom_sub (μ : Measure E) [IsFiniteMeasure μ] (c : E →₀ ℂ) :
    (c.sum fun x cx ↦ c.sum fun y cy ↦ star cx * (∫ q, fourierAtom (x - y) q ∂μ) * cy) =
      ((∫ q, ‖∑ x ∈ c.support, star (c x) * fourierAtom x q‖ ^ 2 ∂μ : ℝ) : ℂ) := by
  have hpt (q : E) : ((‖∑ x ∈ c.support, star (c x) * fourierAtom x q‖ ^ 2 : ℝ) : ℂ) =
      ∑ x ∈ c.support, ∑ y ∈ c.support, star (c x) * fourierAtom (x - y) q * c y := by
    rw [Complex.ofReal_pow, ← Complex.mul_conj', _root_.map_sum, Finset.sum_mul_sum]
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
  classical
  have hc' := eq_zero_of_sum_fourierAtom_eq_zero (x := fun k : c.support ↦ (k : E))
    Subtype.val_injective isOpen_interior hμ
    (fun k ↦ star (c k)) fun ω hω ↦ by
      rw [Finset.sum_coe_sort c.support fun a ↦ star (c a) * fourierAtom a ω]
      exact hsupp (interior_subset hω)
  ext a
  by_contra ha
  have h := congrFun hc' ⟨a, Finsupp.mem_support_iff.mpr ha⟩
  simp only [Pi.zero_apply, star_eq_zero] at h
  exact ha h

end MeasureTheory.Measure
