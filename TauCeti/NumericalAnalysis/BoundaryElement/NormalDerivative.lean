/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import TauCeti.Analysis.Sobolev.Fractional.Boundary
public import TauCeti.Analysis.Sobolev.LipschitzDomain.C2Domain.Basic
public import TauCeti.NumericalAnalysis.BoundaryElement.LayerPotential
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Inner
import TauCeti.Analysis.InnerProductSpace.OuterUnitNormal
import TauCeti.Analysis.Normed.Lp.ProdLp
import TauCeti.Analysis.Sobolev.LipschitzDomain.C2Domain.NormalEstimate
import TauCeti.Analysis.Sobolev.LipschitzDomain.SurfaceMeasure.Growth
import TauCeti.MeasureTheory.Integral.DistRpow
import TauCeti.MeasureTheory.Measure.Typeclasses.Finite

/-!
# The normal derivative of the single-layer potential near the boundary

Let `Ω ⊆ ℝ × E` be a `C²` domain with compact boundary `Γ = ∂Ω`, surface measure
`σ = TauCeti.boundaryMeasure Ω` and outer unit normal `ν = Set.outerUnitNormal Ω`, and let `φ` be a
bounded density on `Γ`. When the point `x + t ν(x)` crosses the boundary at `x`, that is when `t`
changes its sign, both the normal derivative `⟪ν(x), ∇ S φ (x + t ν(x))⟫` of the single-layer
potential and the double-layer potential `D φ (x + t ν(x))` jump. We prove that their **sum has no
jump**: it converges to `K' φ (x) + K φ (x)`, the sum of the adjoint double-layer operator
(`TauCeti.adjointDoubleLayer`) and the double-layer operator (`TauCeti.doubleLayerPotential` at the
boundary point `x`), at the rate `C |t| ‖φ‖_∞` with `C` independent of `x` and `φ`. The jump
relation of either potential therefore follows from that of the other, with the opposite jump. This
is the step from the double-layer to the single-layer potential in Kress, Theorem 6.19.

The gradient of `S φ` off `Γ` is an integral, so with `z = x + t ν(x)` the sum has the kernel
`k_t(y) = ⟪ν(y) - ν(x), z - y⟫ / (ω |z - y|^m)`, `m = dim (ℝ × E)`. On a `C²` boundary
`|ν(y) - ν(x)| ≤ L |x - y|` and `|⟪ν(x), x - y⟫| ≤ L |x - y|²`, and the difference `k_t - k_0` is at
most a constant times `(|t| r² + min (r², t²)) / r^m`, where `r = |x - y|`. As `Γ` has dimension
`m - 1`, the integral of this bound over `Γ` is at most a constant times `|t|`. Kress uses the same
kernel to deduce the continuity of the sum, without a rate.

## Main results

* `Set.IsC2Domain.exists_abs_adjointDoubleLayer_add_doubleLayerPotential_sub_le`: the estimate in
  every dimension, with the normal derivative written as an integral.
* `Set.IsC2Domain.exists_abs_inner_gradient_singleLayerPotential_add_doubleLayerPotential_sub_le`:
  the estimate for the normal derivative of the single-layer potential in the plane and in space.
* `Set.IsC2Domain.tendstoUniformly_inner_gradient_singleLayerPotential_add_doubleLayerPotential`:
  uniform convergence of the sum.
* `Set.IsC2Domain.tendstoUniformlyOn_inner_gradient_singleLayerPotential_iff`,
  `Set.IsC2Domain.tendsto_inner_gradient_singleLayerPotential_iff`: the jump relations of the two
  potentials are equivalent.

## References

* R. Kress, *Linear Integral Equations*, 3rd ed., Springer, 2014, Lemma 6.16, Theorem 6.18 and
  Theorem 6.19.
-/

public section

open Filter InnerProductSpace MeasureTheory Metric Module Set
open scoped ENNReal NNReal Gradient RealInnerProductSpace Topology

namespace TauCeti

/-! ### The difference of the kernels -/

/-- If `r ≤ 2 R`, then `R⁻ᵐ` and `r⁻ᵐ` differ by at most `m 2ᵐ |R² - r²| / rᵐ⁺²`. -/
private theorem abs_inv_pow_sub_inv_pow_le (m : ℕ) {r R : ℝ} (hr : 0 < r) (hR : r ≤ 2 * R) :
    |(R ^ m)⁻¹ - (r ^ m)⁻¹| ≤ m * 2 ^ m * (|R ^ 2 - r ^ 2| / r ^ 2) * (r ^ m)⁻¹ := by
  have hR0 : 0 < R := by linarith
  have hu0 : 0 ≤ r / R := by positivity
  have h1 : |(r / R) ^ m - 1| ≤ |r / R - 1| * m * 2 ^ (m - 1) := by
    have h := abs_pow_sub_pow_le (r / R) 1 m
    rw [one_pow] at h
    refine h.trans ?_
    gcongr
    rw [abs_one, abs_of_nonneg hu0]
    exact max_le ((div_le_iff₀ hR0).2 hR) one_le_two
  have h2 : |r / R - 1| ≤ 2 * (|R ^ 2 - r ^ 2| / r ^ 2) := by
    have hsq : |R ^ 2 - r ^ 2| = |r - R| * (R + r) := by
      rw [show R ^ 2 - r ^ 2 = -(r - R) * (R + r) by ring, abs_mul, abs_neg,
        abs_of_pos (by positivity : 0 < R + r)]
    rw [div_sub_one hR0.ne', abs_div, abs_of_pos hR0, hsq, ← mul_div_assoc,
      div_le_div_iff₀ hR0 (by positivity)]
    nlinarith [mul_nonneg (abs_nonneg (r - R)) (mul_nonneg hr.le (sub_nonneg.2 hR)),
      mul_nonneg (abs_nonneg (r - R)) (mul_nonneg hR0.le hR0.le),
      mul_nonneg (abs_nonneg (r - R)) (mul_nonneg hr.le hR0.le)]
  have h3 : (R ^ m)⁻¹ - (r ^ m)⁻¹ = ((r / R) ^ m - 1) * (r ^ m)⁻¹ := by
    rw [div_pow]
    field_simp
  rw [h3, abs_mul, abs_of_pos (by positivity : 0 < (r ^ m)⁻¹)]
  gcongr
  rcases m.eq_zero_or_pos with rfl | hm
  · simp
  calc |(r / R) ^ m - 1| ≤ |r / R - 1| * m * 2 ^ (m - 1) := h1
    _ ≤ 2 * (|R ^ 2 - r ^ 2| / r ^ 2) * m * 2 ^ (m - 1) := by gcongr
    _ = m * 2 ^ m * (|R ^ 2 - r ^ 2| / r ^ 2) := by
        rw [← mul_pow_sub_one hm.ne' (2 : ℝ)]
        ring

/-- If `r ≤ 2 R`, then `R⁻ᵐ ≤ 2ᵐ r⁻ᵐ`. -/
private theorem inv_pow_le_two_pow_mul_inv_pow (m : ℕ) {r R : ℝ} (hr : 0 < r) (hR : r ≤ 2 * R) :
    (R ^ m)⁻¹ ≤ 2 ^ m * (r ^ m)⁻¹ := by
  have hR0 : 0 < R := by linarith
  rw [← div_eq_mul_inv, inv_le_comm₀ (by positivity) (by positivity), inv_div,
    div_le_iff₀ (by positivity), ← mul_pow]
  gcongr
  linarith

/-- The part of the scalar kernel estimate that comes from the change of the denominator. -/
private theorem abs_mul_abs_inv_pow_sub_inv_pow_le (m : ℕ) {L r R p s t : ℝ} (hL : 0 ≤ L)
    (hr : 0 < r) (hrR : r ≤ 2 * R) (hR : R ^ 2 = r ^ 2 + 2 * t * s + t ^ 2)
    (hs : |s| ≤ L * r ^ 2) (hp : |p| ≤ 2 * L * r ^ 2) :
    |p| * |(R ^ m)⁻¹ - (r ^ m)⁻¹| ≤
      (4 * m * L ^ 2 * (|t| * r ^ 2) + (2 * m + 4) * L * min (r ^ 2) (t ^ 2)) *
        (2 ^ m * (r ^ m)⁻¹) := by
  have hR0 : 0 < R := by linarith
  have hX : 0 ≤ (r ^ m)⁻¹ := by positivity
  have hY : 0 ≤ (R ^ m)⁻¹ := by positivity
  rcases le_total (r ^ 2) (t ^ 2) with hrt | hrt
  · -- For `r ≤ |t|` the two powers are bounded separately.
    have hRr := inv_pow_le_two_pow_mul_inv_pow m hr hrR
    have h2m : (r ^ m)⁻¹ ≤ 2 ^ m * (r ^ m)⁻¹ :=
      le_mul_of_one_le_left hX (one_le_pow₀ one_le_two)
    have hsub : |(R ^ m)⁻¹ - (r ^ m)⁻¹| ≤ 2 * (2 ^ m * (r ^ m)⁻¹) := by
      rw [abs_le]
      constructor <;> linarith
    rw [min_eq_left hrt]
    calc _ ≤ 2 * L * r ^ 2 * (2 * (2 ^ m * (r ^ m)⁻¹)) := by gcongr
      _ = (0 + (0 + 4) * L * r ^ 2) * (2 ^ m * (r ^ m)⁻¹) := by ring
      _ ≤ _ := by gcongr <;> positivity
  · have hRsub : |R ^ 2 - r ^ 2| / r ^ 2 ≤ 2 * |t| * L + t ^ 2 / r ^ 2 := by
      rw [div_le_iff₀ (by positivity), add_mul, div_mul_cancel₀ _ (by positivity), hR]
      calc |r ^ 2 + 2 * t * s + t ^ 2 - r ^ 2| = |2 * t * s + t ^ 2| := by ring_nf
        _ ≤ |2 * t * s| + |t ^ 2| := abs_add_le _ _
        _ ≤ 2 * |t| * (L * r ^ 2) + t ^ 2 := by
          rw [abs_sq, abs_mul, abs_mul, abs_two]
          gcongr
        _ = 2 * |t| * L * r ^ 2 + t ^ 2 := by ring
    rw [min_eq_right hrt]
    calc _ ≤ 2 * L * r ^ 2 *
          (m * 2 ^ m * (2 * |t| * L + t ^ 2 / r ^ 2) * (r ^ m)⁻¹) := by
          gcongr
          exact (abs_inv_pow_sub_inv_pow_le m hr hrR).trans (by gcongr)
      _ = (4 * m * L ^ 2 * (|t| * r ^ 2) + (2 * m + 0) * L * t ^ 2) *
          (2 ^ m * (r ^ m)⁻¹) := by
          field_simp
          ring
      _ ≤ _ := by gcongr; norm_num

/-- The scalar form of the kernel estimate. With `w = x - y`, `r = |w|`, `R = |w + t ν(x)|` and
`a = ν(y) - ν(x)` it is applied to `p = ⟪a, w⟫`, `q = ⟪a, ν(x)⟫` and `s = ⟪ν(x), w⟫`. -/
private theorem abs_add_div_pow_sub_div_pow_le (m : ℕ) {L r R p q s t : ℝ} (hL : 0 ≤ L)
    (hr : 0 < r) (hrR : r ≤ 2 * R) (hR : R ^ 2 = r ^ 2 + 2 * t * s + t ^ 2)
    (hs : |s| ≤ L * r ^ 2) (hp : |p| ≤ 2 * L * r ^ 2) (hq : |q| ≤ L ^ 2 * r ^ 2) :
    |(p + t * q) / R ^ m - p / r ^ m| ≤
      ((4 * m + 1) * L ^ 2 + (2 * m + 4) * L) * 2 ^ m *
        ((|t| * r ^ 2 + min (r ^ 2) (t ^ 2)) * (r ^ m)⁻¹) := by
  have hR0 : 0 < R := by linarith
  have hRr := inv_pow_le_two_pow_mul_inv_pow m hr hrR
  have htq : |t * q| * (R ^ m)⁻¹ ≤ |t| * (L ^ 2 * r ^ 2) * (2 ^ m * (r ^ m)⁻¹) := by
    rw [abs_mul]
    gcongr
  calc _ = |p * ((R ^ m)⁻¹ - (r ^ m)⁻¹) + t * q * (R ^ m)⁻¹| := by
        simp only [div_eq_mul_inv]
        ring_nf
    _ ≤ |p| * |(R ^ m)⁻¹ - (r ^ m)⁻¹| + |t * q| * (R ^ m)⁻¹ := by
        refine (abs_add_le _ _).trans_eq ?_
        rw [abs_mul, abs_mul _ (R ^ m)⁻¹, abs_of_nonneg (by positivity : 0 ≤ (R ^ m)⁻¹)]
    _ ≤ _ := add_le_add (abs_mul_abs_inv_pow_sub_inv_pow_le m hL hr hrR hR hs hp) htq
    _ = (((4 * m + 1) * L ^ 2) * (|t| * r ^ 2) + (2 * m + 4) * L * min (r ^ 2) (t ^ 2)) *
          (2 ^ m * (r ^ m)⁻¹) := by ring
    _ ≤ (((4 * m + 1) * L ^ 2 + (2 * m + 4) * L) * (|t| * r ^ 2) +
          ((4 * m + 1) * L ^ 2 + (2 * m + 4) * L) * min (r ^ 2) (t ^ 2)) *
          (2 ^ m * (r ^ m)⁻¹) := by
        gcongr
        · exact le_add_of_nonneg_right (by positivity)
        · exact le_add_of_nonneg_left (by positivity)
    _ = _ := by ring

section Kernel

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] [Nontrivial F]

/-- The sum of the kernels of `⟪n, ∇ S φ⟫` and `D φ` at `z` is
`⟪ν(y) - n, z - y⟫ / (ω |z - y|^m)`. -/
private theorem doubleLayerKernel_const_add_doubleLayerKernel (ν : F → F) (n z y : F) :
    doubleLayerKernel (fun _ ↦ n) y z + doubleLayerKernel ν z y =
      (roundSphereVolume (finrank ℝ F - 1))⁻¹ * (⟪ν y - n, z - y⟫ / ‖z - y‖ ^ finrank ℝ F) := by
  simp only [doubleLayerKernel_eq_inner_div, inner_sub_left]
  rw [← neg_sub z y, norm_neg, inner_neg_right, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv,
    mul_inv]
  ring

/-- **The kernel estimate.** Under the estimates satisfied by the unit normal `ν` of a `C²`
boundary, the sum of the kernels of `⟪ν(x), ∇ S φ⟫` and `D φ` changes between `x` and `x + t ν(x)`
by at most a constant times `(|t| r² + min (r², t²)) / r^m`, `r = |x - y|`. -/
private theorem abs_doubleLayerKernel_add_sub_le {L t : ℝ} (hL : 0 ≤ L) {ν : F → F} {x y : F}
    (hx : ‖ν x‖ = 1) (hy : ‖ν y‖ = 1) (hνx : |⟪ν x, x - y⟫| ≤ L * ‖x - y‖ ^ 2)
    (hνy : |⟪ν y, x - y⟫| ≤ L * ‖x - y‖ ^ 2) (hν : ‖ν y - ν x‖ ≤ L * ‖x - y‖)
    (hrR : ‖x - y‖ ≤ 2 * ‖x + t • ν x - y‖) :
    |doubleLayerKernel (fun _ ↦ ν x) y (x + t • ν x) + doubleLayerKernel ν (x + t • ν x) y -
        (doubleLayerKernel ν y x + doubleLayerKernel ν x y)| ≤
      (roundSphereVolume (finrank ℝ F - 1))⁻¹ *
        (((4 * finrank ℝ F + 1) * L ^ 2 + (2 * finrank ℝ F + 4) * L) * 2 ^ finrank ℝ F) *
          ((|t| * ‖x - y‖ ^ 2 + min (‖x - y‖ ^ 2) (t ^ 2)) * (‖x - y‖ ^ finrank ℝ F)⁻¹) := by
  have hω := roundSphereVolume_pos (finrank ℝ F - 1)
  have hmin : 0 ≤ min (‖x - y‖ ^ 2) (t ^ 2) := by positivity
  have h0 := doubleLayerKernel_const_add_doubleLayerKernel ν (ν x) x y
  rw [doubleLayerKernel_def (fun _ ↦ ν x), ← doubleLayerKernel_def ν y x] at h0
  rw [doubleLayerKernel_const_add_doubleLayerKernel, h0, ← mul_sub, abs_mul,
    abs_of_pos (inv_pos.2 hω), mul_assoc]
  gcongr
  rcases eq_or_ne x y with rfl | hxy
  · rw [sub_self, inner_zero_left, inner_zero_left, zero_div, zero_div, sub_zero, abs_zero]
    positivity
  have hz : x + t • ν x - y = x - y + t • ν x := add_sub_right_comm _ _ _
  have hp : |⟪ν y - ν x, x - y⟫| ≤ 2 * L * ‖x - y‖ ^ 2 := by
    rw [inner_sub_left]
    linarith [abs_sub ⟪ν y, x - y⟫ ⟪ν x, x - y⟫]
  have hq : |⟪ν y - ν x, ν x⟫| ≤ L ^ 2 * ‖x - y‖ ^ 2 := by
    have h1 : ⟪ν y - ν x, ν x⟫ = -(‖ν y - ν x‖ ^ 2 / 2) := by
      rw [norm_sub_sq_real, inner_sub_left, real_inner_self_eq_norm_sq, hx, hy]
      ring
    rw [h1, abs_neg, abs_of_nonneg (by positivity), ← mul_pow]
    linarith [pow_le_pow_left₀ (norm_nonneg _) hν 2, sq_nonneg ‖ν y - ν x‖]
  have hR : ‖x + t • ν x - y‖ ^ 2 = ‖x - y‖ ^ 2 + 2 * t * ⟪ν x, x - y⟫ + t ^ 2 := by
    rw [hz, norm_add_sq_real, inner_smul_right, norm_smul, hx, mul_one, Real.norm_eq_abs, sq_abs,
      real_inner_comm, mul_assoc]
  have h := abs_add_div_pow_sub_div_pow_le (finrank ℝ F) hL
    (norm_pos_iff.2 (sub_ne_zero.2 hxy)) hrR hR hνx hp hq
  rwa [← inner_smul_right, ← inner_add_right, ← hz] at h

end Kernel

section Boundary

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Ω : Set (WithLp 2 (ℝ × E))}

/-! ### Integration over the boundary -/

private theorem sq_mul_inv_pow_succ (d : ℕ) {r : ℝ} (hr : 0 < r) :
    r ^ 2 * (r ^ (d + 1))⁻¹ = r ^ (1 - d : ℝ) := by
  rw [← div_eq_mul_inv, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_sub hr]
  congr 1
  push_cast
  ring

/-- The kernel bound is at most the sum of three terms with known integrals: a weakly singular
kernel times `|t|`, a weakly singular kernel on the ball of radius `2 |t|`, and `t² r^(-d-1)` off
the ball of radius `|t|`. -/
private theorem ofReal_kernelBound_le {F : Type*} [NormedAddCommGroup F] (d : ℕ) {t : ℝ}
    (ht : t ≠ 0) (x y : F) :
    ENNReal.ofReal ((|t| * ‖x - y‖ ^ 2 + min (‖x - y‖ ^ 2) (t ^ 2)) * (‖x - y‖ ^ (d + 1))⁻¹) ≤
      ENNReal.ofReal |t| * ENNReal.ofReal (‖x - y‖ ^ (1 - d : ℝ)) +
        (ball x (2 * |t|)).indicator (fun y ↦ ENNReal.ofReal (‖x - y‖ ^ (1 - d : ℝ))) y +
        {y | |t| < dist y x}.indicator
          (fun y ↦ ENNReal.ofReal (t ^ 2) * ENNReal.ofReal (dist y x ^ (-(d + 1 : ℝ)))) y := by
  rcases eq_or_ne x y with rfl | hxy
  · simp
  have hr : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hxy)
  have ht' : 0 < |t| := abs_pos.2 ht
  have e1 := sq_mul_inv_pow_succ d hr
  have e2 : (‖x - y‖ ^ (d + 1))⁻¹ = ‖x - y‖ ^ (-(d + 1 : ℝ)) := by
    rw [Real.rpow_neg hr.le]
    norm_cast
  have hdist : dist y x = ‖x - y‖ := by rw [dist_comm, dist_eq_norm]
  rw [add_mul, mul_assoc, e1, ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul ht'.le, add_assoc]
  gcongr
  rcases le_or_gt ‖x - y‖ |t| with h | h
  · rw [indicator_of_mem (by rw [mem_ball, hdist]; linarith)]
    refine le_add_right (ENNReal.ofReal_le_ofReal ?_)
    rw [← e1]
    gcongr
    exact min_le_left _ _
  · rw [indicator_of_mem (s := {y | |t| < dist y x}) (by rwa [mem_ofPred_eq, hdist]), hdist,
      ← ENNReal.ofReal_mul (sq_nonneg t)]
    refine le_add_left (ENNReal.ofReal_le_ofReal ?_)
    rw [← e2]
    gcongr
    exact min_le_right _ _

/-- The integral of `|x - y|^(1 - d)` over the part of the boundary in the ball of radius `r` about
`x` is at most `A r`, and for `x` on the boundary its integral over the whole boundary is at most
`A`. -/
private theorem exists_lintegral_rpow_one_sub_le (hΩ : Ω.IsC2Domain) (hc : IsCompact (frontier Ω)) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ x ∈ frontier Ω,
      (∀ r : ℝ, 0 ≤ r → ∫⁻ y in ball x r, ENNReal.ofReal (‖x - y‖ ^ (1 - finrank ℝ E : ℝ))
        ∂boundaryMeasure Ω ≤ ENNReal.ofReal (A * r)) ∧
      ∫⁻ y, ENNReal.ofReal (‖x - y‖ ^ (1 - finrank ℝ E : ℝ)) ∂boundaryMeasure Ω ≤
        ENNReal.ofReal A := by
  obtain ⟨A, hA⟩ := (hΩ.isLipschitzDomainWith one_pos).exists_lintegral_ball_rpow_le hc one_pos
  set ρ := diam (frontier Ω) + 1
  have hρ : 1 ≤ ρ := le_add_of_nonneg_left diam_nonneg
  have hAle (x : WithLp 2 (ℝ × E)) {r : ℝ} (hr : 0 ≤ r) :
      ∫⁻ y in ball x r, ENNReal.ofReal (‖x - y‖ ^ (1 - finrank ℝ E : ℝ)) ∂boundaryMeasure Ω ≤
        ENNReal.ofReal (|A| * r) := by
    refine (hA x r).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [Real.rpow_one]
    gcongr
    exact le_abs_self A
  refine ⟨|A| * ρ, by positivity, fun x hx ↦ ⟨fun r hr ↦ (hAle x hr).trans ?_, ?_⟩⟩
  · gcongr
    exact le_mul_of_one_le_right (abs_nonneg A) hρ
  -- The boundary is contained in the ball of radius `ρ` about `x`.
  have hball : (boundaryMeasure Ω).restrict (ball x ρ) = boundaryMeasure Ω := by
    refine Measure.restrict_eq_self_of_ae_mem ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 (boundaryMeasure_compl_frontier Ω)] with y hy
    exact mem_ball.2 ((dist_le_diam_of_mem hc.isBounded (not_not.1 hy) hx).trans_lt
      (lt_add_one _))
  have h := hAle x (zero_le_one.trans hρ)
  rwa [hball] at h

/-- The integral of `t² |x - y|^(-d-1)` over the boundary points `y` with `|x - y| > |t|` is at most
a constant times `|t|`. -/
private theorem exists_lintegral_sq_mul_rpow_le (hΩ : Ω.IsC2Domain) (hc : IsCompact (frontier Ω)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (x : WithLp 2 (ℝ × E)) (t : ℝ), t ≠ 0 →
      ∫⁻ y in {y | |t| < dist y x}, ENNReal.ofReal (t ^ 2) *
        ENNReal.ofReal (dist y x ^ (-(finrank ℝ E + 1 : ℝ))) ∂boundaryMeasure Ω ≤
          ENNReal.ofReal (B * |t|) := by
  obtain ⟨B, hB⟩ :=
    (hΩ.isLipschitzDomainWith one_pos).exists_forall_boundaryMeasure_closedBall_le hc
  set d : ℝ := (finrank ℝ E : ℝ)
  set κ : ℝ := 2 ^ d / (1 - 2 ^ (d - (d + 1)))
  refine ⟨B * |κ|, by positivity, fun x t ht ↦ ?_⟩
  have ht' : 0 < |t| := abs_pos.2 ht
  have hpow : t ^ 2 * |t| ^ (d - (d + 1)) = |t| := by
    rw [sub_add_cancel_left, Real.rpow_neg_one, ← sq_abs]
    field_simp
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  calc _ ≤ ENNReal.ofReal (t ^ 2) * (B * ENNReal.ofReal (κ * |t| ^ (d - (d + 1)))) := by
        gcongr
        exact setLIntegral_ofReal_dist_rpow_neg_le
          (fun r hr ↦ (measure_mono ball_subset_closedBall).trans (hB x r (ht'.trans hr)))
          (lt_add_one d) ht'
    _ ≤ ENNReal.ofReal (t ^ 2) * (B * ENNReal.ofReal (|κ| * |t| ^ (d - (d + 1)))) := by
        gcongr
        exact le_abs_self κ
    _ = ENNReal.ofReal (B * |κ| * |t|) := by
        rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        linear_combination (B * |κ|) * hpow

/-- The integral of the kernel bound over the boundary is at most a constant times `|t|`. -/
private theorem exists_lintegral_kernelBound_le (hΩ : Ω.IsC2Domain) (hc : IsCompact (frontier Ω)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ frontier Ω, ∀ t : ℝ,
      ∫⁻ y, ENNReal.ofReal ((|t| * ‖x - y‖ ^ 2 + min (‖x - y‖ ^ 2) (t ^ 2)) *
        (‖x - y‖ ^ (finrank ℝ E + 1))⁻¹) ∂boundaryMeasure Ω ≤ ENNReal.ofReal (C * |t|) := by
  obtain ⟨A, hA0, hA⟩ := exists_lintegral_rpow_one_sub_le hΩ hc
  obtain ⟨B, hB0, hB⟩ := exists_lintegral_sq_mul_rpow_le hΩ hc
  refine ⟨A + A * 2 + B, by positivity, fun x hx t ↦ ?_⟩
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  have hmeas : Measurable fun y ↦ ENNReal.ofReal (‖x - y‖ ^ (1 - finrank ℝ E : ℝ)) := by fun_prop
  have hset : MeasurableSet {y | |t| < dist y x} := measurableSet_lt (by fun_prop) (by fun_prop)
  calc _ ≤ ∫⁻ y, (ENNReal.ofReal |t| * ENNReal.ofReal (‖x - y‖ ^ (1 - finrank ℝ E : ℝ)) +
          (ball x (2 * |t|)).indicator
            (fun y ↦ ENNReal.ofReal (‖x - y‖ ^ (1 - finrank ℝ E : ℝ))) y +
          {y | |t| < dist y x}.indicator (fun y ↦ ENNReal.ofReal (t ^ 2) *
            ENNReal.ofReal (dist y x ^ (-(finrank ℝ E + 1 : ℝ)))) y) ∂boundaryMeasure Ω :=
        lintegral_mono fun y ↦ ofReal_kernelBound_le _ ht x y
    _ ≤ ENNReal.ofReal |t| * ENNReal.ofReal A + ENNReal.ofReal (A * (2 * |t|)) +
          ENNReal.ofReal (B * |t|) := by
        have hm₁ : Measurable fun y ↦
            ENNReal.ofReal |t| * ENNReal.ofReal (‖x - y‖ ^ (1 - finrank ℝ E : ℝ)) :=
          hmeas.const_mul _
        have hm₂ : Measurable fun y ↦
            ENNReal.ofReal |t| * ENNReal.ofReal (‖x - y‖ ^ (1 - finrank ℝ E : ℝ)) +
              (ball x (2 * |t|)).indicator
                (fun y ↦ ENNReal.ofReal (‖x - y‖ ^ (1 - finrank ℝ E : ℝ))) y :=
          hm₁.add (hmeas.indicator measurableSet_ball)
        rw [lintegral_add_left hm₂,
          lintegral_add_left hm₁, lintegral_const_mul _ hmeas,
          lintegral_indicator measurableSet_ball, lintegral_indicator hset]
        gcongr
        exacts [(hA x hx).2, (hA x hx).1 _ (by positivity), hB x t ht]
    _ = _ := by
        rw [← ENNReal.ofReal_mul (abs_nonneg t), ← ENNReal.ofReal_add (by positivity)
          (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring

/-! ### Integrability of the kernels -/

private theorem isFiniteMeasure_boundaryMeasure (hΩ : Ω.IsC2Domain)
    (hc : IsCompact (frontier Ω)) : IsFiniteMeasure (boundaryMeasure Ω) := by
  obtain ⟨C, hC⟩ :=
    (hΩ.isLipschitzDomainWith one_pos).exists_forall_boundaryMeasure_closedBall_le hc
  exact hc.isFiniteMeasure_of_measure_closedBall_le (boundaryMeasure_compl_frontier Ω)
    ENNReal.coe_ne_top one_pos fun x _ r hr _ ↦ hC x r hr

private theorem ae_mem_frontier : ∀ᵐ y ∂boundaryMeasure Ω, y ∈ frontier Ω := by
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 (boundaryMeasure_compl_frontier Ω)] with y hy
  exact not_not.1 hy

private theorem aestronglyMeasurable_doubleLayerKernel (hΩ : Ω.IsC2Domain)
    (z : WithLp 2 (ℝ × E)) :
    AEStronglyMeasurable (doubleLayerKernel Ω.outerUnitNormal z) (boundaryMeasure Ω) := by
  have hν : AEStronglyMeasurable Ω.outerUnitNormal (boundaryMeasure Ω) := by
    rw [boundaryMeasure_def]
    exact hΩ.continuousOn_outerUnitNormal.aestronglyMeasurable isClosed_frontier.measurableSet
  simp only [funext (doubleLayerKernel_def Ω.outerUnitNormal z)]
  exact AEStronglyMeasurable.inner hν ((measurable_divergenceKernel _).comp
    (measurable_const.sub measurable_id)).aestronglyMeasurable

private theorem measurable_doubleLayerKernel_left (ν : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E))
    (z : WithLp 2 (ℝ × E)) : Measurable fun y ↦ doubleLayerKernel ν y z := by
  simp only [doubleLayerKernel_def]
  exact Measurable.inner measurable_const ((measurable_divergenceKernel _).comp
    (measurable_id.sub measurable_const))

/-- At a boundary point `x` both kernels are bounded by a constant times `|x - y|^(1 - d)`, hence
integrable. -/
private theorem integrable_doubleLayerKernel_of_mem_frontier (hΩ : Ω.IsC2Domain)
    (hc : IsCompact (frontier Ω)) {x : WithLp 2 (ℝ × E)} (hx : x ∈ frontier Ω) :
    Integrable (fun y ↦ doubleLayerKernel Ω.outerUnitNormal y x) (boundaryMeasure Ω) ∧
      Integrable (doubleLayerKernel Ω.outerUnitNormal x) (boundaryMeasure Ω) := by
  obtain ⟨L, hL⟩ := hΩ.exists_abs_inner_outerUnitNormal_le_of_isCompact_frontier hc
  obtain ⟨A, -, hA⟩ := exists_lintegral_rpow_one_sub_le hΩ hc
  have hdim : finrank ℝ (WithLp 2 (ℝ × E)) = finrank ℝ E + 1 := by simp [Nat.add_comm]
  have hω := roundSphereVolume_pos (finrank ℝ (WithLp 2 (ℝ × E)) - 1)
  set ω := roundSphereVolume (finrank ℝ (WithLp 2 (ℝ × E)) - 1)
  have hint : Integrable (fun y ↦ ω⁻¹ * |L| * ‖x - y‖ ^ (1 - finrank ℝ E : ℝ))
      (boundaryMeasure Ω) := by
    refine Integrable.const_mul ⟨Measurable.aestronglyMeasurable (by fun_prop), ?_⟩ _
    rw [hasFiniteIntegral_iff_ofReal (.of_forall fun y ↦ by positivity)]
    exact (hA x hx).2.trans_lt ENNReal.ofReal_lt_top
  have hbound {y : WithLp 2 (ℝ × E)} {a : ℝ} (ha : |a| ≤ L * ‖x - y‖ ^ 2) :
      ‖a / (ω * ‖x - y‖ ^ finrank ℝ (WithLp 2 (ℝ × E)))‖ ≤
        ω⁻¹ * |L| * ‖x - y‖ ^ (1 - finrank ℝ E : ℝ) := by
    rcases eq_or_ne x y with rfl | hxy
    · have ha0 : a = 0 := by simpa using ha
      rw [ha0, zero_div, norm_zero]
      positivity
    rw [← sq_mul_inv_pow_succ _ (norm_pos_iff.2 (sub_ne_zero.2 hxy)), hdim, Real.norm_eq_abs,
      abs_div, abs_of_nonneg (by positivity : 0 ≤ ω * _), div_eq_mul_inv, mul_inv]
    calc _ ≤ |L| * ‖x - y‖ ^ 2 * (ω⁻¹ * (‖x - y‖ ^ (finrank ℝ E + 1))⁻¹) := by
          gcongr
          exact ha.trans (by gcongr; exact le_abs_self L)
      _ = _ := by ring
  constructor
  · refine hint.mono' (measurable_doubleLayerKernel_left _ x).aestronglyMeasurable ?_
    filter_upwards [ae_mem_frontier] with y hy
    rw [doubleLayerKernel_eq_inner_div, norm_sub_rev]
    refine hbound ?_
    rw [← neg_sub, inner_neg_right, abs_neg]
    exact (hL x hx y hy).1
  · refine hint.mono' (aestronglyMeasurable_doubleLayerKernel hΩ x) ?_
    filter_upwards [ae_mem_frontier] with y hy
    rw [doubleLayerKernel_eq_inner_div]
    refine hbound ?_
    rw [← neg_sub, inner_neg_right, abs_neg, norm_neg]
    exact (hL y hy x hx).1

/-- At a point `z` with positive distance from the boundary both kernels are bounded, hence
integrable. -/
private theorem integrable_doubleLayerKernel_of_le_norm_sub (hΩ : Ω.IsC2Domain)
    (hc : IsCompact (frontier Ω)) {z : WithLp 2 (ℝ × E)} {ε : ℝ} (hε : 0 < ε)
    (hz : ∀ y ∈ frontier Ω, ε ≤ ‖z - y‖) (n : WithLp 2 (ℝ × E)) :
    Integrable (fun y ↦ doubleLayerKernel (fun _ ↦ n) y z) (boundaryMeasure Ω) ∧
      Integrable (doubleLayerKernel Ω.outerUnitNormal z) (boundaryMeasure Ω) := by
  have := isFiniteMeasure_boundaryMeasure hΩ hc
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ y ∈ frontier Ω,
      ‖divergenceKernel (volume : Measure (WithLp 2 (ℝ × E))) (z - y)‖ ≤ M := by
    refine ⟨_, fun y hy ↦ (norm_divergenceKernel_le _ _).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hε (hz y hy) ?_) (by positivity))⟩
    exact sub_nonpos.2 (Nat.one_le_cast.2 finrank_pos)
  constructor
  · refine .of_bound (measurable_doubleLayerKernel_left _ z).aestronglyMeasurable (‖n‖ * M) ?_
    filter_upwards [ae_mem_frontier] with y hy
    rw [doubleLayerKernel_def, ← neg_sub, divergenceKernel_neg, inner_neg_right, norm_neg]
    exact (norm_inner_le_norm _ _).trans (by gcongr; exact hM y hy)
  · refine .of_bound (aestronglyMeasurable_doubleLayerKernel hΩ z) M ?_
    filter_upwards [ae_mem_frontier] with y hy
    rw [doubleLayerKernel_def]
    refine (norm_inner_le_norm _ _).trans ?_
    rw [hΩ.norm_outerUnitNormal hy, one_mul]
    exact hM y hy

/-! ### The estimate -/

/-- If the `L¹` norm of `k₁ + k₂ - (k₃ + k₄)` is at most `B`, then the integrals of the four
kernels against `φ` satisfy the corresponding estimate with the bound `B ‖φ‖_∞`. -/
private theorem abs_integral_add_sub_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {k₁ k₂ k₃ k₄ φ : α → ℝ} (h₁ : Integrable k₁ μ) (h₂ : Integrable k₂ μ) (h₃ : Integrable k₃ μ)
    (h₄ : Integrable k₄ μ) (hφ : MemLp φ ∞ μ) {B : ℝ} (hB : 0 ≤ B)
    (h : ∫⁻ y, ‖k₁ y + k₂ y - (k₃ y + k₄ y)‖ₑ ∂μ ≤ ENNReal.ofReal B) :
    |∫ y, k₁ y * φ y ∂μ + ∫ y, k₂ y * φ y ∂μ - (∫ y, k₃ y * φ y ∂μ + ∫ y, k₄ y * φ y ∂μ)| ≤
      B * lpNorm φ ∞ μ := by
  have hN : 0 ≤ lpNorm φ ∞ μ := lpNorm_nonneg
  have hint {k : α → ℝ} (hk : Integrable k μ) : Integrable (fun y ↦ k y * φ y) μ :=
    hk.mul_of_top_left hφ
  have h₁₂ : Integrable (fun y ↦ k₁ y * φ y + k₂ y * φ y) μ := (hint h₁).add (hint h₂)
  have h₃₄ : Integrable (fun y ↦ k₃ y * φ y + k₄ y * φ y) μ := (hint h₃).add (hint h₄)
  rw [← integral_add (hint h₁) (hint h₂), ← integral_add (hint h₃) (hint h₄),
    ← integral_sub h₁₂ h₃₄, ← ENNReal.ofReal_le_ofReal_iff (by positivity),
    ← Real.eNorm_eq_ofReal_abs, mul_comm,
    ENNReal.ofReal_mul hN]
  refine (eNorm_integral_le_lintegral_eNorm _).trans (le_trans ?_ (mul_le_mul_right h _))
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_le_lpNorm_exponent_top hφ] with y hy
  rw [← add_mul, ← add_mul, ← sub_mul, eNorm_mul, mul_comm]
  gcongr
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal hy

/-- The integral over the boundary of the change of the kernel between `x` and `x + t ν(x)`. -/
private theorem exists_lintegral_enorm_doubleLayerKernel_add_sub_le (hΩ : Ω.IsC2Domain)
    (hc : IsCompact (frontier Ω)) :
    ∃ C δ : ℝ, 0 ≤ C ∧ 0 < δ ∧ ∀ x ∈ frontier Ω, ∀ t : ℝ, |t| ≤ δ →
      ∫⁻ y, ‖doubleLayerKernel (fun _ ↦ Ω.outerUnitNormal x) y (x + t • Ω.outerUnitNormal x) +
          doubleLayerKernel Ω.outerUnitNormal (x + t • Ω.outerUnitNormal x) y -
          (doubleLayerKernel Ω.outerUnitNormal y x + doubleLayerKernel Ω.outerUnitNormal x y)‖ₑ
        ∂boundaryMeasure Ω ≤ ENNReal.ofReal (C * |t|) := by
  obtain ⟨L, hL⟩ := hΩ.exists_abs_inner_outerUnitNormal_le_of_isCompact_frontier hc
  obtain ⟨δ, hδ, hdist⟩ :=
    hΩ.exists_norm_sq_div_two_add_sq_le_norm_add_smul_outerUnitNormal_sub_sq hc
  obtain ⟨C, hC0, hC⟩ := exists_lintegral_kernelBound_le hΩ hc
  have hdim : finrank ℝ (WithLp 2 (ℝ × E)) = finrank ℝ E + 1 := by simp [Nat.add_comm]
  have hω := roundSphereVolume_pos (finrank ℝ (WithLp 2 (ℝ × E)) - 1)
  set M : ℝ := (roundSphereVolume (finrank ℝ (WithLp 2 (ℝ × E)) - 1))⁻¹ *
    (((4 * finrank ℝ (WithLp 2 (ℝ × E)) + 1) * |L| ^ 2 +
      (2 * finrank ℝ (WithLp 2 (ℝ × E)) + 4) * |L|) * 2 ^ finrank ℝ (WithLp 2 (ℝ × E)))
  have hM : 0 ≤ M := by positivity
  refine ⟨M * C, δ, by positivity, hδ, fun x hx t ht ↦ ?_⟩
  have hLL {a b : ℝ} (hb : 0 ≤ b) (h : a ≤ L * b) : a ≤ |L| * b :=
    h.trans (mul_le_mul_of_nonneg_right (le_abs_self L) hb)
  rw [mul_assoc, ENNReal.ofReal_mul hM]
  refine le_trans ?_ (mul_le_mul_right (hC x hx t) _)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_mem_frontier] with y hy
  rw [← ENNReal.ofReal_mul hM, Real.eNorm_eq_ofReal_abs, ← hdim]
  refine ENNReal.ofReal_le_ofReal (abs_doubleLayerKernel_add_sub_le (abs_nonneg L)
    (hΩ.norm_outerUnitNormal hx) (hΩ.norm_outerUnitNormal hy)
    (hLL (by positivity) (hL x hx y hy).1) (hLL (by positivity) ?_) ?_ ?_)
  · rw [← neg_sub, inner_neg_right, abs_neg, norm_neg]
    exact (hL y hy x hx).1
  · rw [norm_sub_rev]
    exact hLL (by positivity) (hL x hx y hy).2
  · refine (sq_le_sq₀ (by positivity) (by positivity)).1 ?_
    nlinarith [hdist x hx y hy t ht, sq_nonneg t, sq_nonneg ‖x + t • Ω.outerUnitNormal x - y‖]

end Boundary

end TauCeti

namespace Set.IsC2Domain

open TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Ω : Set (WithLp 2 (ℝ × E))}

/-- **The normal derivative of the single-layer potential plus the double-layer potential has no
jump**, in every dimension. Let `Ω ⊆ ℝ × E` be a `C²` domain with compact boundary, with surface
measure `σ` and outer unit normal `ν`. There are constants `C` and `δ > 0` such that for every
essentially bounded density `φ`, every point `x` and all `|t| ≤ δ`, with `z = x + t ν(x)`,
`∫ ∂Φ(z - y)/∂ν(x) φ y dσ(y) + D φ (z)` differs from `K' φ (x) + K φ (x)` by at most
`C |t| ‖φ‖_∞`. The first integral is the normal derivative of the single-layer potential at `z`
(`TauCeti.inner_gradient_singleLayerPotential`); for `x` off the boundary `ν(x) = 0`. -/
theorem exists_abs_adjointDoubleLayer_add_doubleLayerPotential_sub_le (hΩ : Ω.IsC2Domain)
    (hc : IsCompact (frontier Ω)) :
    ∃ C δ : ℝ, 0 < δ ∧ ∀ φ : WithLp 2 (ℝ × E) → ℝ, MemLp φ ∞ (boundaryMeasure Ω) →
      ∀ (x : WithLp 2 (ℝ × E)) (t : ℝ), |t| ≤ δ →
        |adjointDoubleLayer (boundaryMeasure Ω) (fun _ ↦ Ω.outerUnitNormal x) φ
              (x + t • Ω.outerUnitNormal x) +
            doubleLayerPotential (boundaryMeasure Ω) Ω.outerUnitNormal φ
              (x + t • Ω.outerUnitNormal x) -
            (adjointDoubleLayer (boundaryMeasure Ω) Ω.outerUnitNormal φ x +
              doubleLayerPotential (boundaryMeasure Ω) Ω.outerUnitNormal φ x)| ≤
          C * |t| * lpNorm φ ∞ (boundaryMeasure Ω) := by
  obtain ⟨C, δ₁, hC0, hδ₁, hC⟩ := exists_lintegral_enorm_doubleLayerKernel_add_sub_le hΩ hc
  obtain ⟨δ₂, hδ₂, hdist⟩ :=
    hΩ.exists_norm_sq_div_two_add_sq_le_norm_add_smul_outerUnitNormal_sub_sq hc
  refine ⟨C, min δ₁ δ₂, lt_min hδ₁ hδ₂, fun φ hφ x t ht ↦ ?_⟩
  have hself : adjointDoubleLayer (boundaryMeasure Ω) (fun _ ↦ Ω.outerUnitNormal x) φ x =
      adjointDoubleLayer (boundaryMeasure Ω) Ω.outerUnitNormal φ x := by
    simp only [adjointDoubleLayer_def, doubleLayerKernel_def]
  -- For `x` off the boundary, or `t = 0`, the two sums are equal.
  by_cases h0 : t • Ω.outerUnitNormal x = 0
  · rw [h0, add_zero, hself, sub_self, abs_zero]
    exact mul_nonneg (by positivity) lpNorm_nonneg
  have ht0 : 0 < |t| := abs_pos.2 (left_ne_zero_of_smul h0)
  have hx : x ∈ frontier Ω := by
    by_contra hx
    exact right_ne_zero_of_smul h0 (outerUnitNormal_eq_zero_of_notMem_frontier hx)
  set z := x + t • Ω.outerUnitNormal x
  have hz (y) (hy : y ∈ frontier Ω) : |t| ≤ ‖z - y‖ := by
    refine (sq_le_sq₀ (abs_nonneg t) (norm_nonneg _)).1 ?_
    rw [sq_abs]
    linarith [hdist x hx y hy t (ht.trans (min_le_right _ _)), sq_nonneg ‖x - y‖]
  obtain ⟨h1, h2⟩ := integrable_doubleLayerKernel_of_le_norm_sub hΩ hc ht0 hz (Ω.outerUnitNormal x)
  obtain ⟨h3, h4⟩ := integrable_doubleLayerKernel_of_mem_frontier hΩ hc hx
  simp only [adjointDoubleLayer_def, doubleLayerPotential_def]
  exact abs_integral_add_sub_le h1 h2 h3 h4 hφ (by positivity)
    (hC x hx t (ht.trans (min_le_left _ _)))

variable {φ : WithLp 2 (ℝ × E) → ℝ}

/-- **The normal derivative of the single-layer potential plus the double-layer potential has no
jump**, in the plane and in space. Let `Ω ⊆ ℝ × E` be a `C²` domain with compact boundary and outer
unit normal `ν`. There are constants `C` and `δ > 0` such that
`|⟪ν(x), ∇ S φ (x + t ν(x))⟫ + D φ (x + t ν(x)) - (K' φ (x) + K φ (x))| ≤ C |t| ‖φ‖_∞`
for every essentially bounded density `φ`, every point `x` and all `0 < |t| ≤ δ`. At `t = 0` the
single-layer potential need not be differentiable. -/
theorem exists_abs_inner_gradient_singleLayerPotential_add_doubleLayerPotential_sub_le
    (hΩ : Ω.IsC2Domain) (hc : IsCompact (frontier Ω))
    (hdim : finrank ℝ E = 1 ∨ finrank ℝ E = 2) :
    ∃ C δ : ℝ, 0 < δ ∧ ∀ φ : WithLp 2 (ℝ × E) → ℝ, MemLp φ ∞ (boundaryMeasure Ω) →
      ∀ (x : WithLp 2 (ℝ × E)) (t : ℝ), t ≠ 0 → |t| ≤ δ →
        |⟪Ω.outerUnitNormal x,
              ∇ (singleLayerPotential (boundaryMeasure Ω) φ) (x + t • Ω.outerUnitNormal x)⟫ +
            doubleLayerPotential (boundaryMeasure Ω) Ω.outerUnitNormal φ
              (x + t • Ω.outerUnitNormal x) -
            (adjointDoubleLayer (boundaryMeasure Ω) Ω.outerUnitNormal φ x +
              doubleLayerPotential (boundaryMeasure Ω) Ω.outerUnitNormal φ x)| ≤
          C * |t| * lpNorm φ ∞ (boundaryMeasure Ω) := by
  obtain ⟨C, δ₁, hδ₁, hC⟩ :=
    hΩ.exists_abs_adjointDoubleLayer_add_doubleLayerPotential_sub_le hc
  obtain ⟨δ₂, hδ₂, hdist⟩ :=
    hΩ.exists_norm_sq_div_two_add_sq_le_norm_add_smul_outerUnitNormal_sub_sq hc
  have := isFiniteMeasure_boundaryMeasure hΩ hc
  have hF : finrank ℝ (WithLp 2 (ℝ × E)) = 2 ∨ finrank ℝ (WithLp 2 (ℝ × E)) = 3 := by
    have : finrank ℝ (WithLp 2 (ℝ × E)) = finrank ℝ E + 1 := by simp [Nat.add_comm]
    omega
  refine ⟨C, min δ₁ δ₂, lt_min hδ₁ hδ₂, fun φ hφ x t ht0 ht ↦ ?_⟩
  -- The normal derivative is the integral in the previous theorem.
  have hgrad : ⟪Ω.outerUnitNormal x,
      ∇ (singleLayerPotential (boundaryMeasure Ω) φ) (x + t • Ω.outerUnitNormal x)⟫ =
      adjointDoubleLayer (boundaryMeasure Ω) (fun _ ↦ Ω.outerUnitNormal x) φ
        (x + t • Ω.outerUnitNormal x) := by
    by_cases hx : x ∈ frontier Ω
    · refine inner_gradient_singleLayerPotential hF hc (boundaryMeasure_compl_frontier Ω)
        (hφ.integrable le_top) (fun hz ↦ ?_) _
      have h := hdist x hx _ hz t (ht.trans (min_le_right _ _))
      rw [sub_self, norm_zero] at h
      nlinarith [sq_pos_of_ne_zero ht0, sq_nonneg ‖x - (x + t • Ω.outerUnitNormal x)‖]
    · simp [outerUnitNormal_eq_zero_of_notMem_frontier hx, adjointDoubleLayer_def,
        doubleLayerKernel_def]
  rw [hgrad]
  exact hC φ hφ x t (ht.trans (min_le_left _ _))

/-- **Uniform convergence of the sum.** On a `C²` domain with compact boundary, in the plane and in
space, `⟪ν(x), ∇ S φ (x + t ν(x))⟫ + D φ (x + t ν(x))` converges to `K' φ (x) + K φ (x)` as
`t → 0`, `t ≠ 0`, uniformly in `x`, for every essentially bounded density `φ`. -/
theorem tendstoUniformly_inner_gradient_singleLayerPotential_add_doubleLayerPotential
    (hΩ : Ω.IsC2Domain) (hc : IsCompact (frontier Ω))
    (hdim : finrank ℝ E = 1 ∨ finrank ℝ E = 2) (hφ : MemLp φ ∞ (boundaryMeasure Ω)) :
    TendstoUniformly (fun (t : ℝ) x ↦
        ⟪Ω.outerUnitNormal x,
          ∇ (singleLayerPotential (boundaryMeasure Ω) φ) (x + t • Ω.outerUnitNormal x)⟫ +
        doubleLayerPotential (boundaryMeasure Ω) Ω.outerUnitNormal φ (x + t • Ω.outerUnitNormal x))
      (fun x ↦ adjointDoubleLayer (boundaryMeasure Ω) Ω.outerUnitNormal φ x +
        doubleLayerPotential (boundaryMeasure Ω) Ω.outerUnitNormal φ x) (𝓝[≠] 0) := by
  obtain ⟨C, δ, hδ, hC⟩ :=
    hΩ.exists_abs_inner_gradient_singleLayerPotential_add_doubleLayerPotential_sub_le hc hdim
  have hlim : Tendsto (fun t : ℝ ↦ C * |t| * lpNorm φ ∞ (boundaryMeasure Ω)) (𝓝[≠] 0) (𝓝 0) :=
    ((by fun_prop : Continuous fun t : ℝ ↦ C * |t| * lpNorm φ ∞ (boundaryMeasure Ω)).tendsto' 0 0
      (by simp)).mono_left nhdsWithin_le_nhds
  have hsmall : ∀ᶠ t : ℝ in 𝓝[≠] 0, |t| ≤ δ :=
    nhdsWithin_le_nhds ((continuous_abs.tendsto' 0 0 abs_zero).eventually_le_const hδ)
  refine Metric.tendstoUniformly_iff.2 fun ε hε ↦ ?_
  filter_upwards [hlim.eventually_lt_const hε, hsmall, self_mem_nhdsWithin] with t ht htδ ht0 x
  rw [dist_comm, Real.dist_eq]
  exact (hC φ hφ x t ht0 htδ).trans_lt ht

/-- **The jump relations of the two potentials are equivalent**, uniformly on a set `s`. On a `C²`
domain with compact boundary, in the plane and in space, and for an essentially bounded density
`φ`, the normal derivative `⟪ν(x), ∇ S φ (x + t ν(x))⟫` converges to `K' φ (x) + g x` if and only if
`D φ (x + t ν(x))` converges to `K φ (x) - g x`, uniformly for `x ∈ s`. Here `t` tends to `0`
along any filter that avoids `0`, for instance from one side. -/
theorem tendstoUniformlyOn_inner_gradient_singleLayerPotential_iff
    (hΩ : Ω.IsC2Domain) (hc : IsCompact (frontier Ω))
    (hdim : finrank ℝ E = 1 ∨ finrank ℝ E = 2) (hφ : MemLp φ ∞ (boundaryMeasure Ω))
    {l : Filter ℝ} (hl : l ≤ 𝓝[≠] 0) {g : WithLp 2 (ℝ × E) → ℝ} {s : Set (WithLp 2 (ℝ × E))} :
    TendstoUniformlyOn (fun (t : ℝ) x ↦ ⟪Ω.outerUnitNormal x,
          ∇ (singleLayerPotential (boundaryMeasure Ω) φ) (x + t • Ω.outerUnitNormal x)⟫)
        (fun x ↦ adjointDoubleLayer (boundaryMeasure Ω) Ω.outerUnitNormal φ x + g x) l s ↔
      TendstoUniformlyOn (fun (t : ℝ) x ↦
          doubleLayerPotential (boundaryMeasure Ω) Ω.outerUnitNormal φ
            (x + t • Ω.outerUnitNormal x))
        (fun x ↦ doubleLayerPotential (boundaryMeasure Ω) Ω.outerUnitNormal φ x - g x) l s := by
  have h : TendstoUniformlyOn _ _ l s := fun u hu ↦ hl <|
    (hΩ.tendstoUniformly_inner_gradient_singleLayerPotential_add_doubleLayerPotential hc hdim
      hφ).tendstoUniformlyOn u hu
  constructor <;> intro h'
  · refine ((h.sub h').congr (.of_forall fun t x _ ↦ ?_)).congr_right fun x _ ↦ ?_
    · simp
    · simp only [Pi.sub_apply]
      ring
  · refine ((h.sub h').congr (.of_forall fun t x _ ↦ ?_)).congr_right fun x _ ↦ ?_
    · simp
    · simp only [Pi.sub_apply]
      ring

/-- **The jump relations of the two potentials are equivalent** at a point `x`: on a `C²` domain
with compact boundary, in the plane and in space, and for an essentially bounded density `φ`, the
normal derivative `⟪ν(x), ∇ S φ (x + t ν(x))⟫` converges to `K' φ (x) + c` if and only if
`D φ (x + t ν(x))` converges to `K φ (x) - c`. Here `t` tends to `0` along any filter that avoids
`0`, for instance from one side. -/
theorem tendsto_inner_gradient_singleLayerPotential_iff
    (hΩ : Ω.IsC2Domain) (hc : IsCompact (frontier Ω))
    (hdim : finrank ℝ E = 1 ∨ finrank ℝ E = 2) (hφ : MemLp φ ∞ (boundaryMeasure Ω))
    {l : Filter ℝ} (hl : l ≤ 𝓝[≠] 0) {c : ℝ} {x : WithLp 2 (ℝ × E)} :
    Tendsto (fun t : ℝ ↦ ⟪Ω.outerUnitNormal x,
          ∇ (singleLayerPotential (boundaryMeasure Ω) φ) (x + t • Ω.outerUnitNormal x)⟫) l
        (𝓝 (adjointDoubleLayer (boundaryMeasure Ω) Ω.outerUnitNormal φ x + c)) ↔
      Tendsto (fun t : ℝ ↦ doubleLayerPotential (boundaryMeasure Ω) Ω.outerUnitNormal φ
          (x + t • Ω.outerUnitNormal x)) l
        (𝓝 (doubleLayerPotential (boundaryMeasure Ω) Ω.outerUnitNormal φ x - c)) := by
  simpa only [tendstoUniformlyOn_singleton_iff_tendsto] using
    hΩ.tendstoUniformlyOn_inner_gradient_singleLayerPotential_iff hc hdim hφ hl (g := fun _ ↦ c)
      (s := {x})

end Set.IsC2Domain
