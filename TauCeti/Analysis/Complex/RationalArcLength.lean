/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.EMetricSpace.BoundedVariation
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import TauCeti.Algebra.Polynomial.Star
import TauCeti.Analysis.Calculus.MetricVariation
import TauCeti.Geometry.Euclidean.IntegralGeometry.Crofton
import TauCeti.Topology.EMetricSpace.CurveLength

/-!
# Spijker's lemma: the arc length of a rational function on a circle

Let `r = p / q` be a rational function of order `N`, that is, a quotient of polynomials of degree
at most `N`, without poles on a circle. Then the image of the circle under `r` has arc length at
most `2πN` times the maximum modulus of `r` on the circle. The constant is attained by `r(z) = zᴺ`
on the unit circle. The lemma is the source of the constant `e N` in the Kreiss matrix theorem.

The proof is by integral geometry. Fix a direction `w`. On the unit circle `conj z = z⁻¹`, so the
points where the projection `Re (conj w · r(z))` takes a given value `c` are zeros of a polynomial
of degree at most `2N`; unless the projection is constant there are at most `2N` of them. If
`|r| ≤ M` on the circle the projection takes values in `[-M, M]`, and Banach's indicatrix formula
bounds its variation by `2N · 2M`. By Crofton's formula the length is `π / 2` times the mean of
these variations over all directions, hence at most `2πNM`. Replacing the intersection count with
great circles of the Riemann sphere by the count with lines of the plane suffices here.

## Main results

* `TauCeti.eVariationOn_eval_div_eval_circleMap_le`: **Spijker's lemma** for the variation, on an
  arbitrary circle.
* `TauCeti.integral_norm_deriv_eval_div_eval_circleMap_le`: Spijker's lemma for the integral of
  the speed, on an arbitrary circle.
* `TauCeti.integral_norm_deriv_rational_le`: the same on the unit circle, parametrized by
  `θ ↦ exp (θ I)`.

## References

* M. N. Spijker, *On a conjecture by LeVeque and Trefethen related to the Kreiss matrix theorem*,
  BIT **31** (1991), 551–555.
* L. N. Trefethen and M. Embree, *Spectra and Pseudospectra*, Princeton University Press, 2005,
  Theorem 18.2, p. 180, and pp. 182–183.
-/

public section

open MeasureTheory Metric Polynomial Set TauCeti.Probability
open scoped ComplexConjugate ENNReal Real RealInnerProductSpace

namespace TauCeti

/-- The polynomial whose zeros on the unit circle are the points where the projection of `p / q`
to the direction `w` takes the value `c`. -/
private noncomputable def levelPolynomial (p q : ℂ[X]) (N : ℕ) (w : ℂ) (c : ℝ) : ℂ[X] :=
  C (conj w) * p * (q.map (starRingEnd ℂ)).reflect N +
    C w * (p.map (starRingEnd ℂ)).reflect N * q -
      C (2 * c : ℂ) * q * (q.map (starRingEnd ℂ)).reflect N

private theorem natDegree_levelPolynomial_le {p q : ℂ[X]} {N : ℕ} (hp : p.natDegree ≤ N)
    (hq : q.natDegree ≤ N) (w : ℂ) (c : ℝ) :
    (levelPolynomial p q N w c).natDegree ≤ 2 * N := by
  have hr {f : ℂ[X]} (hf : f.natDegree ≤ N) :
      ((f.map (starRingEnd ℂ)).reflect N).natDegree ≤ N :=
    natDegree_reflect_le.trans (max_le le_rfl (natDegree_map_le.trans hf))
  have hC {f : ℂ[X]} (a : ℂ) (hf : f.natDegree ≤ N) : (C a * f).natDegree ≤ N :=
    (natDegree_C_mul_le a f).trans hf
  rw [levelPolynomial, two_mul N, ← max_self (N + N)]
  exact natDegree_sub_le_of_le (natDegree_add_le_of_degree_le
    (natDegree_mul_le_of_le (hC _ hp) (hr hq)) (natDegree_mul_le_of_le (hC _ (hr hp)) hq))
    (natDegree_mul_le_of_le (hC _ hq) (hr hq))

private theorem eval_levelPolynomial_eq_zero_iff {p q : ℂ[X]} {N : ℕ} (hp : p.natDegree ≤ N)
    (hq : q.natDegree ≤ N) (w : ℂ) (c : ℝ) {z : ℂ} (hz : ‖z‖ = 1) (hqz : q.eval z ≠ 0) :
    (levelPolynomial p q N w c).eval z = 0 ↔ ⟪w, p.eval z / q.eval z⟫ = c := by
  have hz0 : z ≠ 0 := norm_ne_zero_iff.1 (by simp [hz])
  have hz1 : z * star z = 1 := by simp [Complex.mul_conj', hz]
  have hqz' : conj (q.eval z) ≠ 0 := (_root_.map_ne_zero _).2 hqz
  have key : (levelPolynomial p q N w c).eval z = z ^ N * (q.eval z * conj (q.eval z)) *
      (2 * ((⟪w, p.eval z / q.eval z⟫ - c : ℝ) : ℂ)) := by
    have h : (2 * (⟪w, p.eval z / q.eval z⟫ : ℝ) : ℂ) =
        conj w * (p.eval z / q.eval z) + w * (conj (p.eval z) / conj (q.eval z)) := by
      rw [Complex.inner, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul, ← Complex.add_conj]
      simp [mul_comm]
    simp only [levelPolynomial, eval_sub, eval_add, eval_mul, eval_C,
      eval_reflect_map_starRingEnd hp hz1, eval_reflect_map_starRingEnd hq hz1,
      ← starRingEnd_apply]
    rw [Complex.ofReal_sub, mul_sub, h]
    field_simp
  have h0 : z ^ N * (q.eval z * conj (q.eval z)) ≠ 0 :=
    mul_ne_zero (pow_ne_zero N hz0) (mul_ne_zero hqz hqz')
  simp only [key, mul_eq_zero_iff_left h0, mul_eq_zero, two_ne_zero, false_or,
    Complex.ofReal_eq_zero, sub_eq_zero]

/-- Away from its value at the base point, the projection of `p / q` to a direction takes every
value at most `2N` times on the unit circle. -/
private theorem encard_inner_eval_div_eval_le {p q : ℂ[X]} {N : ℕ} (hp : p.natDegree ≤ N)
    (hq : q.natDegree ≤ N) (hq0 : ∀ θ : ℝ, q.eval (circleMap 0 1 θ) ≠ 0) (w : ℂ) {c : ℝ}
    (hc : ⟪w, p.eval (circleMap 0 1 0) / q.eval (circleMap 0 1 0)⟫ ≠ c) :
    (Icc 0 (2 * π) ∩ (fun θ : ℝ ↦
      ⟪w, p.eval (circleMap 0 1 θ) / q.eval (circleMap 0 1 θ)⟫) ⁻¹' {c}).encard ≤ (2 * N : ℕ) := by
  have hz (θ : ℝ) : ‖circleMap 0 1 θ‖ = 1 := by simp
  have hP : levelPolynomial p q N w c ≠ 0 := fun h ↦
    hc ((eval_levelPolynomial_eq_zero_iff hp hq w c (hz 0) (hq0 0)).1 (by simp [h]))
  have hinj : InjOn (circleMap 0 1) (Ico 0 (2 * π)) :=
    injOn_circleMap_of_abs_sub_le' one_ne_zero (by simp)
  have hsub : Icc 0 (2 * π) ∩ (fun θ : ℝ ↦
      ⟪w, p.eval (circleMap 0 1 θ) / q.eval (circleMap 0 1 θ)⟫) ⁻¹' {c} ⊆ Ico 0 (2 * π) := by
    rintro θ ⟨hθ, hθc⟩
    refine ⟨hθ.1, hθ.2.lt_of_ne ?_⟩
    rintro rfl
    exact hc (by simpa [circleMap] using hθc)
  calc _ ≤ ((levelPolynomial p q N w c).roots.toFinset : Set ℂ).encard :=
        encard_le_encard_of_injOn (f := circleMap 0 1) (fun θ hθ ↦ by
          simpa [hP] using (eval_levelPolynomial_eq_zero_iff hp hq w c (hz θ) (hq0 θ)).2 hθ.2)
          (hinj.mono hsub)
    _ ≤ (2 * N : ℕ) := by
        rw [encard_coe_eq_coe_finsetCard]
        exact_mod_cast (Multiset.toFinset_card_le _).trans
          ((card_roots' _).trans (natDegree_levelPolynomial_le hp hq w c))

/-- The projection of `p / q` to a unit direction has variation at most `4NM` on the unit
circle. -/
private theorem eVariationOn_inner_eval_div_eval_le {p q : ℂ[X]} {N : ℕ} (hp : p.natDegree ≤ N)
    (hq : q.natDegree ≤ N) (hq0 : ∀ θ : ℝ, q.eval (circleMap 0 1 θ) ≠ 0) {M : ℝ}
    (hM : ∀ θ : ℝ, ‖p.eval (circleMap 0 1 θ) / q.eval (circleMap 0 1 θ)‖ ≤ M)
    {w : ℂ} (hw : ‖w‖ = 1) :
    eVariationOn (fun θ : ℝ ↦ ⟪w, p.eval (circleMap 0 1 θ) / q.eval (circleMap 0 1 θ)⟫)
      (Icc 0 (2 * π)) ≤ ENNReal.ofReal (4 * N * M) := by
  set h : ℝ → ℝ := fun θ ↦ ⟪w, p.eval (circleMap 0 1 θ) / q.eval (circleMap 0 1 θ)⟫
  have hcont : Continuous h := by
    have h₁ (f : ℂ[X]) : Continuous fun θ : ℝ ↦ f.eval (circleMap 0 1 θ) :=
      f.continuous.comp (continuous_circleMap 0 1)
    exact continuous_const.inner ((h₁ p).div (h₁ q) hq0)
  have hbound (θ : ℝ) : h θ ∈ Icc (-M) M := abs_le.1 <|
    (abs_real_inner_le_norm _ _).trans (by simpa [hw] using hM θ)
  rw [hcont.continuousOn.eVariationOn_eq_lintegral_encard, hausdorffMeasure_real]
  calc ∫⁻ y, ((Icc 0 (2 * π) ∩ h ⁻¹' {y}).encard : ℝ≥0∞)
      ≤ ∫⁻ y, (Icc (-M) M).indicator (fun _ ↦ ((2 * N : ℕ) : ℝ≥0∞)) y := by
        refine lintegral_mono_ae ?_
        filter_upwards [Measure.ae_ne volume (h 0)] with y hy
        by_cases hyM : y ∈ Icc (-M) M
        · rw [indicator_of_mem hyM]
          exact_mod_cast ENat.toENNReal_le.2
            (encard_inner_eval_div_eval_le hp hq hq0 w hy.symm)
        · have : Icc 0 (2 * π) ∩ h ⁻¹' {y} = ∅ :=
            eq_empty_of_forall_notMem fun θ hθ ↦ hyM (hθ.2 ▸ hbound θ)
          simp [this]
    _ = ENNReal.ofReal (4 * N * M) := by
        rw [lintegral_indicator_const measurableSet_Icc, Real.volume_Icc,
          ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        congr 1
        push_cast
        ring

/-- **Spijker's lemma** for the variation. If `p` and `q` are polynomials of degree at most `N`,
`q` has no zero on the circle of centre `c` and radius `R`, and `|p / q| ≤ M` on this circle, then
the image of the circle under `p / q`, traversed once, has length at most `2πNM`. -/
theorem eVariationOn_eval_div_eval_circleMap_le {p q : ℂ[X]} {N : ℕ} (hp : p.natDegree ≤ N)
    (hq : q.natDegree ≤ N) {c : ℂ} {R : ℝ} (hq0 : ∀ θ : ℝ, q.eval (circleMap c R θ) ≠ 0) {M : ℝ}
    (hM : ∀ θ : ℝ, ‖p.eval (circleMap c R θ) / q.eval (circleMap c R θ)‖ ≤ M) :
    eVariationOn (fun θ : ℝ ↦ p.eval (circleMap c R θ) / q.eval (circleMap c R θ))
      (Icc 0 (2 * π)) ≤ ENNReal.ofReal (2 * π * N * M) := by
  -- An affine substitution reduces to the unit circle.
  have hdeg {f : ℂ[X]} (hf : f.natDegree ≤ N) : (f.comp (C (R : ℂ) * X + C c)).natDegree ≤ N :=
    natDegree_comp_le.trans <| (Nat.mul_le_mul hf natDegree_linear_le).trans (mul_one N).le
  have heval (f : ℂ[X]) (θ : ℝ) :
      f.eval (circleMap c R θ) = (f.comp (C (R : ℂ) * X + C c)).eval (circleMap 0 1 θ) := by
    simp [circleMap, add_comm]
  simp only [heval] at hq0 hM ⊢
  have hcrofton := ofReal_mul_eVariationOn_eq_lintegral
    (fun θ : ℝ ↦ (p.comp (C (R : ℂ) * X + C c)).eval (circleMap 0 1 θ) /
      (q.comp (C (R : ℂ) * X + C c)).eval (circleMap 0 1 θ)) (Icc 0 (2 * π))
  have hle := hcrofton.trans_le <| lintegral_mono fun u ↦
    eVariationOn_inner_eval_div_eval_le (hdeg hp) (hdeg hq) hq0 hM
      (mem_sphere_zero_iff_norm.1 u.property)
  rw [lintegral_const, measure_univ, mul_one, Complex.finrank_real_complex, sphereAbsMean_two]
    at hle
  have hπ : ENNReal.ofReal (π / 2) * ENNReal.ofReal (2 / π) = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one]
    congr 1
    field_simp
  rw [← one_mul (eVariationOn _ _), ← hπ, mul_assoc]
  refine (mul_le_mul_right hle _).trans_eq ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

/-- **Spijker's lemma.** If `p` and `q` are polynomials of degree at most `N`, `q` has no zero on
the circle of centre `c` and radius `R`, and `|p / q| ≤ M` on this circle, then the integral over
one turn of the speed of `θ ↦ (p / q) (c + R exp (θ I))` is at most `2πNM`. -/
theorem integral_norm_deriv_eval_div_eval_circleMap_le {p q : ℂ[X]} {N : ℕ}
    (hp : p.natDegree ≤ N) (hq : q.natDegree ≤ N) {c : ℂ} {R : ℝ}
    (hq0 : ∀ θ : ℝ, q.eval (circleMap c R θ) ≠ 0) {M : ℝ}
    (hM : ∀ θ : ℝ, ‖p.eval (circleMap c R θ) / q.eval (circleMap c R θ)‖ ≤ M) :
    ∫ θ in (0 : ℝ)..(2 * π),
      ‖deriv (fun s : ℝ ↦ p.eval (circleMap c R s) / q.eval (circleMap c R s)) θ‖ ≤
        2 * π * N * M := by
  set γ : ℝ → ℂ := fun s ↦ p.eval (circleMap c R s) / q.eval (circleMap c R s)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hsmooth : ContDiff ℝ 1 γ := by
    have h₁ (f : ℂ[X]) : ContDiff ℝ 1 fun θ : ℝ ↦ f.eval (circleMap c R θ) :=
      ((f.contDiff_aeval (𝕜 := ℂ) 1).restrict_scalars ℝ).comp (contDiff_circleMap c R)
    simp only [γ, div_eq_mul_inv]
    exact (h₁ p).mul ((h₁ q).inv hq0)
  have hlen := eVariationOn_eval_div_eval_circleMap_le hp hq hq0 hM
  rw [eVariationOn_eq_lintegral_enorm_derivWithin hsmooth.contDiffOn,
    ← restrict_Ioo_eq_restrict_Icc, setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ by
      rw [derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)]] at hlen
  rw [intervalIntegral.integral_of_le Real.two_pi_pos.le, integral_Ioc_eq_integral_Ioo,
    integral_norm_eq_lintegral_eNorm
      (hsmooth.continuous_deriv le_rfl).aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) hlen

/-- **Spijker's lemma** on the unit circle. If `p` and `q` are polynomials of degree at most `N`,
`q` has no zero on the unit circle, and `|p / q| ≤ M` there, then the image of the unit circle under
`p / q` has arc length at most `2πNM`. Equality holds for `p = X ^ N`, `q = 1`, `M = 1`. -/
theorem integral_norm_deriv_rational_le (p q : ℂ[X]) {N : ℕ} (hp : p.natDegree ≤ N)
    (hq : q.natDegree ≤ N) (hq0 : ∀ θ : ℝ, q.eval (Complex.exp (θ * Complex.I)) ≠ 0) {M : ℝ}
    (hM : ∀ θ : ℝ,
      ‖p.eval (Complex.exp (θ * Complex.I)) / q.eval (Complex.exp (θ * Complex.I))‖ ≤ M) :
    ∫ θ in (0 : ℝ)..(2 * π),
        ‖deriv (fun s : ℝ ↦ p.eval (Complex.exp (s * Complex.I)) /
          q.eval (Complex.exp (s * Complex.I))) θ‖ ≤ 2 * π * N * M := by
  have h (θ : ℝ) : Complex.exp (θ * Complex.I) = circleMap 0 1 θ := by simp [circleMap]
  simp only [h] at hq0 hM ⊢
  exact integral_norm_deriv_eval_div_eval_circleMap_le hp hq hq0 hM

end TauCeti
