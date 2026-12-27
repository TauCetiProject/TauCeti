/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Vortex.Flux.Moment
public import TauCeti.Analysis.PDE.Vortex.ModulusBound
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import TauCeti.Analysis.Complex.Polynomial.ProdSub
import TauCeti.Analysis.Normed.Ring.Multiset
import TauCeti.Analysis.SpecialFunctions.Exp.Bounds
import TauCeti.Analysis.SpecialFunctions.Exp.Shift
import TauCeti.MeasureTheory.Integral.Exp.Decay
import TauCeti.MeasureTheory.Measure.NewtonMoments

/-!
# The Newton variance of dilated plane vortices

Let `x` be a smooth framed degree-`m` plane vortex with zero divisor `D`. Its normalized flux
density `μ = (1 - |α|²) / (16π) dw` is a nonnegative measure of mass `m`
(`TauCeti.Vortex.integral_one_sub_normSq_eq_mul_card`) whose holomorphic moments are those of the
counting measure of `D` (`TauCeti.Vortex.integral_one_sub_normSq_smul_eval_eq`). Dilate it by a
factor `ε`, `W = ε w`. In Taubes's analysis of Seiberg–Witten solutions near a pseudoholomorphic
curve, `ε = h / a` is the ratio of the vortex scale `h = (2r)^(-1/2)` to the size `a` of the zero
set in the normal direction, and the dilated flux density models a normal slice `μ_z` of the
normalized curvature current, with its zeros in a disc of fixed radius `R` in the coordinate `W`.

The moments `M_k = ∫ Wᵏ dμ_ε` of the dilated density are the power sums of the dilated divisor
`ε D`, so the Newton polynomial `P` of degree `m` of these moments is `∏_{a ∈ D} (W - ε a)`
(`TauCeti.Vortex.newtonPolynomial_integral_one_sub_normSq_smul_mul_pow`). This file proves that the
**Newton variance** `∫ |P(W)|² dμ_ε(W)` is at most `C ε²`, with a constant `C` depending only on
the degree `m` and the radius `R`
(`TauCeti.Vortex.exists_integral_norm_eval_newtonPolynomial_sq_mul_le`). The constant does not
depend on the configuration of the zeros: collisions and every intermediate separation scale of the
zeros are included. Since the density is nonnegative, the negative mass vanishes, and the variance
tends to zero as `ε → 0` uniformly over all such vortices. These supply the small-variance and
small-negative-mass hypotheses of the compact moment lemma, which compares a measure with the
counting measure of the roots of its Newton polynomial.

**Closeness to the counting measure.** The dilated density is positive everywhere, so it is not
carried by a disc, but its tails are small. More generally, let `0 ≤ R₀ < R` and `ε |a| ≤ R₀` for
every zero `a`. The points `w` whose dilate `ε w` lies outside the disc of radius `R` have
`|w| > R / ε` and lie at distance at least `8 b |w|` from every zero, where `8 b R ≤ R - R₀`, so the
absolute moments of order at most `m` there are `O(exp (-b R / 2ε)) = O(ε)` uniformly over the
vortices (`TauCeti.Vortex.integrable_and_integral_norm_smul_indicator_compl_pow_le`). Here this is
used with the radii `R` and `R + 1`. The compact moment lemma with small tails
(`TauCeti.exists_forall_abs_integral_sub_sum_roots_le_of_setIntegral_compl_le`) therefore applies,
and the roots of `P` are `ε D`. So the dilated flux density is uniformly close to the counting
measure of `ε D` in the bounded-Lipschitz distance as `ε → 0`
(`TauCeti.Vortex.exists_forall_abs_integral_mul_sub_sum_le`), with a threshold depending only on
`m`, `R` and the accuracy, collisions and every separation scale of the zeros included.

The proof is pointwise (`TauCeti.Vortex.exists_integral_norm_prod_sq_mul_one_sub_normSq_le`). At a
point `w` at distance `d` from the nearest zero `a₀`, the factor `W - ε a₀` of `P(ε w)` has norm
`ε d`, and every factor has norm at most `d + 2R`, so `|P(ε w)|² ≤ ε² (d + 2R)^(2m)`. The modulus
defect `1 - |α(w)|²` is at most `K exp (-d / 4)` with `K` depending only on `m`
(`TauCeti.Vortex.exists_one_sub_normSq_le_mul_exp_of_forall_le_norm_sub`), which absorbs the
polynomial factor into `exp (-d / 8)`, and `exp (-d / 8)` is at most the sum over the zeros `a` of
`exp (-|w - a| / 8)`, whose integral is `m` times a constant.

## Main results

* `TauCeti.Vortex.exists_integral_norm_prod_sq_mul_one_sub_normSq_le`:
  `∫ |∏_{a ∈ D} (ε w - ε a)|² (1 - |α(w)|²) dw ≤ C ε²`, uniformly over smooth framed degree-`m`
  vortices whose zeros satisfy `ε |a| ≤ R`.
* `TauCeti.Vortex.exists_integral_norm_eval_newtonPolynomial_sq_mul_le`: the Newton variance of the
  dilated flux density is at most `C ε²`.
* `TauCeti.Vortex.exists_forall_abs_integral_mul_sub_sum_le`: the dilated flux density is within
  any prescribed `η` of the counting measure of `ε D` in the bounded-Lipschitz distance once `ε` is
  small enough, uniformly over the vortices.

## References

* C. H. Taubes, *Arbitrary N-vortex solutions to the first order Ginzburg–Landau equations*,
  Comm. Math. Phys. 72 (1980), 277–292.
* C. H. Taubes, *Gr ⇒ SW: from pseudo-holomorphic curves to Seiberg–Witten solutions*,
  J. Differential Geom. 51 (1999), 203–334.
-/

public section

open Complex Filter Metric MeasureTheory Polynomial Topology
open scoped ContDiff Real

namespace TauCeti.Vortex

/-! ### The polynomial factor -/

/-- At a point `w` and a zero `a₀ ∈ D`, if `ε ∈ [0, 1]` and `ε |a| ≤ R` for every `a ∈ D`, then
`|∏_{a ∈ D} (ε w - ε a)| ≤ ε (|w - a₀| + 2R)^(deg D)`: the factor at `a₀` has norm
`ε |w - a₀|`, and every factor has norm at most `|w - a₀| + 2R`. -/
private theorem norm_prod_smul_sub_le {D : Multiset ℂ} {R ε : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1)
    (hR : ∀ a ∈ D, ε * ‖a‖ ≤ R) {a₀ : ℂ} (ha₀ : a₀ ∈ D) (w : ℂ) :
    ‖(D.map fun a ↦ (ε : ℂ) * w - ε * a).prod‖ ≤
      ε * (‖w - a₀‖ + 2 * R) ^ Multiset.card D := by
  have hR₀ : 0 ≤ R := (by positivity : 0 ≤ ε * ‖a₀‖).trans (hR a₀ ha₀)
  have hfac (a : ℂ) : ‖(ε : ℂ) * w - ε * a‖ = ε * ‖w - a‖ := by
    rw [← mul_sub, norm_mul, Complex.norm_of_nonneg hε₀]
  -- Every factor has norm at most `|w - a₀| + 2R`.
  have hle (a : ℂ) (ha : a ∈ D) : ‖(ε : ℂ) * w - ε * a‖ ≤ ‖w - a₀‖ + 2 * R := by
    have htri : ‖w - a‖ ≤ ‖w - a₀‖ + ‖a₀‖ + ‖a‖ := by
      calc ‖w - a‖ = ‖(w - a₀) + a₀ - a‖ := by rw [sub_add_cancel]
        _ ≤ ‖w - a₀‖ + ‖a₀‖ + ‖a‖ := (norm_sub_le _ _).trans (by gcongr; exact norm_add_le _ _)
    rw [hfac]
    nlinarith [hR a ha, hR a₀ ha₀, norm_nonneg (w - a₀), norm_nonneg (w - a)]
  -- Bound the product over the dilated points `ε D` by its factor at `ε a₀`.
  have hD : (D.map fun a ↦ (ε : ℂ) * w - ε * a) =
      ((D.map fun a ↦ (ε : ℂ) * a).map fun b ↦ (ε : ℂ) * w - b) := by
    simp [Multiset.map_map]
  rw [hD]
  refine (norm_prod_sub_le_norm_sub_mul_pow (Multiset.mem_map_of_mem _ ha₀)
    (B := ‖w - a₀‖ + 2 * R) (Multiset.forall_mem_map_iff.2 hle)).trans ?_
  rw [Multiset.card_map, hfac, mul_assoc,
    ← mul_pow_sub_one (Multiset.card_pos_iff_exists_mem.2 ⟨a₀, ha₀⟩).ne']
  have hd : ‖w - a₀‖ ≤ ‖w - a₀‖ + 2 * R := by linarith
  gcongr

/-- **Pointwise domination.** Let `D` be a multiset of `m` points with `ε |a| ≤ R` for every
`a ∈ D`, where `0 ≤ ε ≤ 1`, and let `u ≥ 0` be at most `K exp (-ρ / 4)` whenever `w` is at distance
at least `ρ` from every point of `D`. Then
`|∏_{a ∈ D} (ε w - ε a)|² u ≤ ε² A ∑_{a ∈ D} exp (-|w - a| / 8)`, with
`A = K (2m)! 8^(2m) exp (R / 4)`, the sum running over the points of `D` with multiplicity. -/
private theorem norm_prod_sq_mul_le_sum {D : Multiset ℂ} {m : ℕ} (hm : Multiset.card D = m)
    {R ε K u : ℝ} (hK₀ : 0 ≤ K) (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1) (hR : ∀ a ∈ D, ε * ‖a‖ ≤ R)
    {w : ℂ} (hu₀ : 0 ≤ u)
    (hu : ∀ ρ, (∀ a ∈ D, ρ ≤ ‖w - a‖) → u ≤ K * Real.exp (-(1 / 4 * ρ))) :
    ‖(D.map fun a ↦ (ε : ℂ) * w - ε * a).prod‖ ^ 2 * u ≤
      ε ^ 2 * (K * ((2 * m).factorial / (1 / 8) ^ (2 * m) * Real.exp (R / 4))) *
        (D.map fun a ↦ Real.exp (-(1 / 8 * ‖w - a‖))).sum := by
  classical
  rcases D.empty_or_exists_mem with rfl | ⟨b, hb⟩
  · -- Without points `u` vanishes, being at most `K exp (-ρ / 4)` for every `ρ`.
    simpa using nonpos_of_forall_le_mul_exp (by norm_num : (0 : ℝ) < 1 / 4) fun ρ ↦ hu ρ (by simp)
  -- Otherwise compare with the nearest point `a₀`, at distance `d`.
  obtain ⟨a₀, ha₀, hmin⟩ := D.toFinset.exists_min_image (fun a ↦ ‖w - a‖)
    ⟨b, Multiset.mem_toFinset.2 hb⟩
  rw [Multiset.mem_toFinset] at ha₀
  set d := ‖w - a₀‖
  have hR₀ : 0 ≤ R := (by positivity : 0 ≤ ε * ‖a₀‖).trans (hR a₀ ha₀)
  have hd : 0 ≤ d + 2 * R := by positivity
  have hprod : ‖(D.map fun a ↦ (ε : ℂ) * w - ε * a).prod‖ ^ 2 ≤
      ε ^ 2 * (d + 2 * R) ^ (2 * m) := by
    rw [pow_mul', ← mul_pow, ← hm]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_prod_smul_sub_le hε₀ hε₁ hR ha₀ w) 2
  -- Half of the decay rate absorbs the polynomial factor `(d + 2R)^(2m)`.
  have hpoly : (d + 2 * R) ^ (2 * m) * Real.exp (-(1 / 4 * d)) ≤
      (2 * m).factorial / (1 / 8) ^ (2 * m) * Real.exp (R / 4) * Real.exp (-(1 / 8 * d)) := by
    have hsplit : Real.exp (-(1 / 4 * d)) =
        Real.exp (-(1 / 8) * (d + 2 * R)) * (Real.exp (R / 4) * Real.exp (-(1 / 8 * d))) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    rw [hsplit, ← mul_assoc, mul_assoc _ (Real.exp (R / 4))]
    exact mul_le_mul_of_nonneg_right (pow_mul_exp_neg_mul_le (by norm_num) hd _) (by positivity)
  have hsum : Real.exp (-(1 / 8 * d)) ≤ (D.map fun a ↦ Real.exp (-(1 / 8 * ‖w - a‖))).sum := by
    refine Multiset.single_le_sum (fun y hy ↦ ?_) _ (Multiset.mem_map_of_mem _ ha₀)
    obtain ⟨a, -, rfl⟩ := Multiset.mem_map.1 hy
    positivity
  calc ‖(D.map fun a ↦ (ε : ℂ) * w - ε * a).prod‖ ^ 2 * u
      ≤ ε ^ 2 * (d + 2 * R) ^ (2 * m) * (K * Real.exp (-(1 / 4 * d))) :=
        mul_le_mul hprod (hu d fun a ha ↦ hmin a (Multiset.mem_toFinset.2 ha)) hu₀
          (by positivity)
    _ = ε ^ 2 * K * ((d + 2 * R) ^ (2 * m) * Real.exp (-(1 / 4 * d))) := by ring
    _ ≤ ε ^ 2 * K * ((2 * m).factorial / (1 / 8) ^ (2 * m) * Real.exp (R / 4) *
          Real.exp (-(1 / 8 * d))) := mul_le_mul_of_nonneg_left hpoly (by positivity)
    _ = ε ^ 2 * (K * ((2 * m).factorial / (1 / 8) ^ (2 * m) * Real.exp (R / 4))) *
          Real.exp (-(1 / 8 * d)) := by ring
    _ ≤ _ := by gcongr

/-- **Domination of the variance integrand.** For every degree `m` and radius `R` there is
`A ≥ 0` with the following property. Let `x` be a smooth plane vortex with the degree-`m` end
framing and zero divisor `D`, and let `0 ≤ ε ≤ 1` with `ε |a| ≤ R` for every zero `a`. Then
`|∏_{a ∈ D} (ε w - ε a)|² (1 - |α(w)|²)` is nonnegative and at most the integrable function
`ε² A ∑_{a ∈ D} exp (-|w - a| / 8)`. -/
private theorem exists_norm_prod_sq_mul_one_sub_normSq_le_sum (m : ℕ) (R : ℝ) :
    ∃ A, 0 ≤ A ∧ ∀ (x : ℂ → EuclideanSpace ℝ (Fin 4)) (D : Multiset ℂ), ContDiff ℝ ∞ x →
      (∀ z, equation x z = 0) →
      Tendsto (fun z ↦ sectionValue x z * ((z / (‖z‖ : ℂ)) ^ m)⁻¹) (cocompact ℂ) (𝓝 1) →
      IsZeroMultiplicity (sectionValue x) (fun z ↦ D.count z) →
      ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 → (∀ a ∈ D, ε * ‖a‖ ≤ R) →
        (Integrable fun w ↦ ε ^ 2 * A * (D.map fun a ↦ Real.exp (-(1 / 8 * ‖w - a‖))).sum) ∧
        ∀ w, 0 ≤ ‖(D.map fun a ↦ (ε : ℂ) * w - ε * a).prod‖ ^ 2 *
            (1 - 4 * (x w 2 ^ 2 + x w 3 ^ 2)) ∧
          ‖(D.map fun a ↦ (ε : ℂ) * w - ε * a).prod‖ ^ 2 * (1 - 4 * (x w 2 ^ 2 + x w 3 ^ 2)) ≤
            ε ^ 2 * A * (D.map fun a ↦ Real.exp (-(1 / 8 * ‖w - a‖))).sum := by
  obtain ⟨K, hK₀, hK⟩ := exists_one_sub_normSq_le_mul_exp_of_forall_le_norm_sub m
    (c := 1 / 4) (by norm_num) (by norm_num)
  refine ⟨K * ((2 * m).factorial / (1 / 8) ^ (2 * m) * Real.exp (R / 4)), by positivity,
    fun x D hx hsol hframe hD ε hε₀ hε₁ hR ↦
      ⟨(integrable_sum_map_exp_neg_mul_norm_sub volume (by norm_num) D).const_mul _, fun w ↦ ?_⟩⟩
  classical
  have hu₀ := sub_nonneg.2
    (normSq_le_one_of_tendsto_sectionValue_mul_inv_pow (hx.of_le (by simp)) hsol hframe w)
  exact ⟨mul_nonneg (by positivity) hu₀,
    norm_prod_sq_mul_le_sum (hD.card_eq_of_tendsto_mul_inv_pow hframe) hK₀ hε₀ hε₁ hR hu₀
      fun ρ hρ ↦ hK x D hx hsol hframe hD w ρ hρ⟩

/-! ### The variance bound -/

/-- **The variance of the zero polynomial against a dilated plane vortex.** For every degree `m`
and radius `R` there is a constant `C ≥ 0` with the following property. Let `x` be a smooth plane
vortex with the degree-`m` end framing and zero divisor `D`, and let `0 ≤ ε ≤ 1` with
`ε |a| ≤ R` for every zero `a`. Then

`∫ |∏_{a ∈ D} (ε w - ε a)|² (1 - |α(w)|²) dw ≤ C ε²`.

The constant depends only on `m` and `R`, not on the vortex or on the configuration of its zeros,
so collisions and every separation scale of the zeros are included. -/
theorem exists_integral_norm_prod_sq_mul_one_sub_normSq_le (m : ℕ) (R : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ (x : ℂ → EuclideanSpace ℝ (Fin 4)) (D : Multiset ℂ), ContDiff ℝ ∞ x →
      (∀ z, equation x z = 0) →
      Tendsto (fun z ↦ sectionValue x z * ((z / (‖z‖ : ℂ)) ^ m)⁻¹) (cocompact ℂ) (𝓝 1) →
      IsZeroMultiplicity (sectionValue x) (fun z ↦ D.count z) →
      ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 → (∀ a ∈ D, ε * ‖a‖ ≤ R) →
        ∫ w, ‖(D.map fun a ↦ (ε : ℂ) * w - ε * a).prod‖ ^ 2 *
          (1 - 4 * (x w 2 ^ 2 + x w 3 ^ 2)) ≤ C * ε ^ 2 := by
  obtain ⟨A, hA, hdom⟩ := exists_norm_prod_sq_mul_one_sub_normSq_le_sum m R
  set I := ∫ w : ℂ, Real.exp (-(1 / 8 * ‖w‖))
  have hI : 0 ≤ I := integral_nonneg fun _ ↦ (Real.exp_pos _).le
  refine ⟨A * m * I, mul_nonneg (mul_nonneg hA m.cast_nonneg) hI,
    fun x D hx hsol hframe hD ε hε₀ hε₁ hR ↦ ?_⟩
  -- The integrand is dominated by `ε² A ∑_{a ∈ D} exp (-|w - a| / 8)`, of integral at most
  -- `ε² A m I`.
  obtain ⟨hGint, hF⟩ := hdom x D hx hsol hframe hD ε hε₀ hε₁ hR
  refine (integral_mono_of_nonneg (.of_forall fun w ↦ (hF w).1) hGint
    (.of_forall fun w ↦ (hF w).2)).trans ?_
  rw [integral_const_mul, integral_sum_map_exp_neg_mul_norm_sub volume (by norm_num) D,
    hD.card_eq_of_tendsto_mul_inv_pow hframe]
  exact (by ring : ε ^ 2 * A * (m * I) = A * m * I * ε ^ 2).le

/-- **The Newton variance of a dilated plane vortex.** For every degree `m` and radius `R` there is
a constant `C ≥ 0` with the following property. Let `x` be a smooth plane vortex with the degree-`m`
end framing and zero divisor `D`, and let `0 ≤ ε ≤ 1` with `ε |a| ≤ R` for every zero `a`. Let
`μ_ε` be the flux density `(1 - |α(w)|²) / (16π) dw` dilated by `ε`, a nonnegative measure of mass
`m`, and `P` the Newton polynomial of degree `m` of its moments `M_k = ∫ Wᵏ dμ_ε(W)`. Then the
Newton variance satisfies

`∫ |P(W)|² dμ_ε(W) = ∫ |P(ε w)|² (1 - |α(w)|²) / (16π) dw ≤ C ε²`.

The constant depends only on `m` and `R`, not on the vortex or on the configuration of its
zeros. -/
theorem exists_integral_norm_eval_newtonPolynomial_sq_mul_le (m : ℕ) (R : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ (x : ℂ → EuclideanSpace ℝ (Fin 4)) (D : Multiset ℂ), ContDiff ℝ ∞ x →
      (∀ z, equation x z = 0) →
      Tendsto (fun z ↦ sectionValue x z * ((z / (‖z‖ : ℂ)) ^ m)⁻¹) (cocompact ℂ) (𝓝 1) →
      IsZeroMultiplicity (sectionValue x) (fun z ↦ D.count z) →
      ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 → (∀ a ∈ D, ε * ‖a‖ ≤ R) →
        ∫ w, ‖(newtonPolynomial (fun k ↦ (16 * π : ℂ)⁻¹ *
            ∫ w, (1 - 4 * (x w 2 ^ 2 + x w 3 ^ 2)) • ((ε : ℂ) * w) ^ k) m).eval ((ε : ℂ) * w)‖ ^ 2 *
          ((1 - 4 * (x w 2 ^ 2 + x w 3 ^ 2)) / (16 * π)) ≤ C * ε ^ 2 := by
  obtain ⟨C₀, hC₀, hC⟩ := exists_integral_norm_prod_sq_mul_one_sub_normSq_le m R
  refine ⟨C₀ / (16 * π), by positivity, fun x D hx hsol hframe hD ε hε₀ hε₁ hR ↦ ?_⟩
  have hm : Multiset.card D = m := hD.card_eq_of_tendsto_mul_inv_pow hframe
  have hxi (i : Fin 4) : ContDiff ℝ 2 fun w ↦ x w i := ((contDiff_piLp 2).1 hx i).of_le (by simp)
  have hP := newtonPolynomial_integral_one_sub_normSq_smul_mul_pow (hxi 0) (hxi 1) (hxi 2) (hxi 3)
    hsol (tendsto_normSq_of_tendsto_sectionValue_mul_inv_pow hframe) hD (ε : ℂ)
  rw [hm] at hP
  -- The Newton polynomial evaluates at `ε w` to `∏_{a ∈ D} (ε w - ε a)`.
  have heval (w : ℂ) : (newtonPolynomial (fun k ↦ (16 * π : ℂ)⁻¹ *
      ∫ w, (1 - 4 * (x w 2 ^ 2 + x w 3 ^ 2)) • ((ε : ℂ) * w) ^ k) m).eval ((ε : ℂ) * w) =
      (D.map fun a ↦ (ε : ℂ) * w - ε * a).prod := by
    rw [hP, eval_multiset_prod, Multiset.map_map]
    simp
  simp_rw [heval, mul_div_assoc', integral_div]
  rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right (by positivity)]
  exact hC x D hx hsol hframe hD ε hε₀ hε₁ hR

/-! ### Closeness to the counting measure of the dilated zeros -/

/-- **Pointwise domination of the tail.** Let `0 ≤ R₀`, `0 < R` and `0 < b` with
`8 b R ≤ R - R₀`, let `0 < ε ≤ 1` with `ε |a| ≤ R₀` for every `a ∈ D`, and let `u ≥ 0` be at most
`K exp (-ρ / 4)` whenever `w` is at distance at least `ρ` from every point of `D`. Then for
`k ≤ m`, cutting off `(ε w)ᵏ` to `|ε w| > R` gives
`u |ε w|ᵏ ≤ K (1 + m! / bᵐ) exp (-b R / 2ε) exp (-b |w| / 2)`. -/
private theorem norm_smul_indicator_compl_le {D : Multiset ℂ} {R₀ R ε b K u : ℝ} (hR₀ : 0 ≤ R₀)
    (hR0 : 0 < R) (hb : 0 < b) (hbR : 8 * b * R ≤ R - R₀) (hε₀ : 0 < ε) (hε₁ : ε ≤ 1)
    (hRD : ∀ a ∈ D, ε * ‖a‖ ≤ R₀) {w : ℂ} (hu₀ : 0 ≤ u)
    (hu : ∀ ρ, (∀ a ∈ D, ρ ≤ ‖w - a‖) → u ≤ K * Real.exp (-(1 / 4 * ρ))) {k m : ℕ}
    (hk : k ≤ m) :
    ‖u • (closedBall (0 : ℂ) R)ᶜ.indicator (fun W ↦ W ^ k) ((ε : ℂ) * w)‖ ≤
      K * (1 + m.factorial / b ^ m) * Real.exp (-(b * R / (2 * ε))) *
        Real.exp (-(b / 2 * ‖w‖)) := by
  have hK : 0 ≤ K :=
    nonneg_of_mul_nonneg_left (hu₀.trans (hu 0 fun a _ ↦ norm_nonneg _)) (Real.exp_pos _)
  have hεw : ‖(ε : ℂ) * w‖ = ε * ‖w‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hε₀.le]
  by_cases hw : (ε : ℂ) * w ∈ closedBall (0 : ℂ) R
  · rw [Set.indicator_of_notMem (by simp [hw]), smul_zero, norm_zero]
    positivity
  have hRw : R < ε * ‖w‖ := by
    rwa [mem_closedBall, dist_zero_right, not_le, hεw] at hw
  rw [Set.indicator_of_mem hw, norm_smul, Real.norm_of_nonneg hu₀, norm_pow, hεw]
  -- Every zero is at distance at least `8 b |w|` from `w`.
  have h8b : 0 ≤ 1 - 8 * b := sub_nonneg.2 (by nlinarith)
  have hdist : ∀ a ∈ D, 8 * b * ‖w‖ ≤ ‖w - a‖ := fun a ha ↦ by
    have h₁ : ε * ‖a‖ + ε * (8 * b * ‖w‖) ≤ ε * ‖w‖ := by
      nlinarith [hRD a ha, mul_le_mul_of_nonneg_left hRw.le h8b]
    have h₂ : ‖a‖ + 8 * b * ‖w‖ ≤ ‖w‖ := by
      rw [← mul_add] at h₁
      exact le_of_mul_le_mul_left h₁ hε₀
    linarith [norm_sub_norm_le w a]
  have hu' := hu _ hdist
  have hpow : (ε * ‖w‖) ^ k ≤ 1 + ‖w‖ ^ m := by
    rcases le_or_gt ‖w‖ 1 with h | h
    · nlinarith [pow_le_one₀ (by positivity) ((mul_le_of_le_one_left (norm_nonneg w) hε₁).trans h)
        (n := k),
        pow_nonneg (norm_nonneg w) m]
    · nlinarith [pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left (norm_nonneg w) hε₁) k,
        pow_le_pow_right₀ h.le hk]
  have hpoly : (1 + ‖w‖ ^ m) * Real.exp (-b * ‖w‖) ≤ 1 + m.factorial / b ^ m := by
    have h₁ := pow_mul_exp_neg_mul_le hb (norm_nonneg w) m
    have h₂ : Real.exp (-b * ‖w‖) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [norm_nonneg w])
    nlinarith
  have hexp : Real.exp (-(b / 2 * ‖w‖)) ≤ Real.exp (-(b * R / (2 * ε))) := by
    refine Real.exp_le_exp.2 (neg_le_neg ?_)
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hsplit : Real.exp (-(1 / 4 * (8 * b * ‖w‖))) =
      Real.exp (-b * ‖w‖) * Real.exp (-(b / 2 * ‖w‖)) * Real.exp (-(b / 2 * ‖w‖)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    ring_nf
  calc u * (ε * ‖w‖) ^ k ≤ K * Real.exp (-(1 / 4 * (8 * b * ‖w‖))) * (1 + ‖w‖ ^ m) :=
        mul_le_mul hu' hpow (by positivity) (by positivity)
    _ = K * ((1 + ‖w‖ ^ m) * Real.exp (-b * ‖w‖)) * Real.exp (-(b / 2 * ‖w‖)) *
          Real.exp (-(b / 2 * ‖w‖)) := by rw [hsplit]; ring
    _ ≤ K * (1 + m.factorial / b ^ m) * Real.exp (-(b * R / (2 * ε))) *
          Real.exp (-(b / 2 * ‖w‖)) := by
        gcongr

/-- **The tails of the moments of a dilated density.** Let `0 ≤ R₀ < R` and `0 < b` with
`8 b R ≤ R - R₀`, and let `u ≥ 0` be measurable and at most `K exp (-ρ / 4)` at distance at least
`ρ` from every point of `D`, where `0 < ε ≤ 1` and `ε |a| ≤ R₀` for `a ∈ D`. For `k ≤ m`, the
`k`-th moment of the density `u / 16π` dilated by `ε`, cut off to the outside of the closed disc
of radius `R`, is integrable, and its absolute value has integral at most `A ε`, where
`A = K (1 + m! / bᵐ) I / (8 π b R)` and `I = ∫ exp (-b |w| / 2) dw` do not depend on `ε` or `D`. -/
theorem integrable_and_integral_norm_smul_indicator_compl_pow_le {D : Multiset ℂ} {u : ℂ → ℝ}
    {R₀ R ε b K : ℝ} (hR₀ : 0 ≤ R₀) (hR : R₀ < R) (hb : 0 < b) (hbR : 8 * b * R ≤ R - R₀)
    (hε₀ : 0 < ε) (hε₁ : ε ≤ 1) (hRD : ∀ a ∈ D, ε * ‖a‖ ≤ R₀) (hu₀ : ∀ w, 0 ≤ u w)
    (hu : ∀ w ρ, (∀ a ∈ D, ρ ≤ ‖w - a‖) → u w ≤ K * Real.exp (-(1 / 4 * ρ)))
    (hum : Measurable u) {k m : ℕ} (hk : k ≤ m) :
    Integrable (fun w ↦ (u w / (16 * π)) •
        (closedBall (0 : ℂ) R)ᶜ.indicator (fun W ↦ W ^ k) ((ε : ℂ) * w)) ∧
      ∫ w, ‖(u w / (16 * π)) • (closedBall (0 : ℂ) R)ᶜ.indicator (fun W ↦ W ^ k) ((ε : ℂ) * w)‖ ≤
        (16 * π)⁻¹ * (K * (1 + m.factorial / b ^ m)) * (∫ w : ℂ, Real.exp (-(b / 2 * ‖w‖))) /
          (b * R / 2) * ε := by
  have hR0 : 0 < R := hR₀.trans_lt hR
  set L := K * (1 + m.factorial / b ^ m) * Real.exp (-(b * R / (2 * ε)))
  have hGint : Integrable fun w : ℂ ↦ (16 * π)⁻¹ * (L * Real.exp (-(b / 2 * ‖w‖))) :=
    ((integrable_exp_neg_mul_norm volume (by positivity)).const_mul L).const_mul _
  have hbound (w : ℂ) : ‖(u w / (16 * π)) •
      (closedBall (0 : ℂ) R)ᶜ.indicator (fun W ↦ W ^ k) ((ε : ℂ) * w)‖ ≤
        (16 * π)⁻¹ * (L * Real.exp (-(b / 2 * ‖w‖))) := by
    rw [div_eq_inv_mul, mul_smul, norm_smul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (norm_smul_indicator_compl_le hR₀ hR0 hb hbR hε₀ hε₁ hRD
      (hu₀ w) (hu w) hk) (by positivity)
  have hmeas : AEStronglyMeasurable (fun w ↦ (u w / (16 * π)) •
      (closedBall (0 : ℂ) R)ᶜ.indicator (fun W ↦ W ^ k) ((ε : ℂ) * w)) volume :=
    ((hum.div_const _).smul (((continuous_pow k).measurable.indicator
      measurableSet_closedBall.compl).comp (measurable_const_mul _))).aestronglyMeasurable
  refine ⟨hGint.mono' hmeas (.of_forall hbound), (integral_mono_of_nonneg
    (.of_forall fun _ ↦ norm_nonneg _) hGint (.of_forall hbound)).trans ?_⟩
  -- `exp (-c / ε) ≤ ε / c` for `c = b R / 2`.
  have hc : 0 < b * R / 2 := by positivity
  have hexp : Real.exp (-(b * R / (2 * ε))) ≤ ε / (b * R / 2) := by
    have h := exp_neg_le_factorial_div_pow (div_pos hc hε₀) 1
    rw [Nat.factorial_one, Nat.cast_one, pow_one, one_div_div] at h
    rwa [(by ring : b * R / (2 * ε) = b * R / 2 / ε)]
  have hK₀ : 0 ≤ K :=
    nonneg_of_mul_nonneg_left ((hu₀ 0).trans (hu 0 0 fun a _ ↦ norm_nonneg _)) (Real.exp_pos _)
  rw [integral_const_mul, integral_const_mul]
  calc (16 * π)⁻¹ * (L * ∫ w : ℂ, Real.exp (-(b / 2 * ‖w‖)))
      ≤ (16 * π)⁻¹ * (K * (1 + m.factorial / b ^ m) * (ε / (b * R / 2)) *
          ∫ w : ℂ, Real.exp (-(b / 2 * ‖w‖))) := by
        gcongr
        exact mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = _ := by field_simp

/-- The variance integrand `|∏_{a ∈ D} (ε w - ε a)|² (1 - |α(w)|²)` of a smooth framed degree-`m`
plane vortex with zero divisor `D` is integrable, for `0 ≤ ε ≤ 1`. -/
theorem integrable_norm_prod_sq_mul_one_sub_normSq {m : ℕ}
    {x : ℂ → EuclideanSpace ℝ (Fin 4)} {D : Multiset ℂ} (hx : ContDiff ℝ ∞ x)
    (hsol : ∀ z, equation x z = 0)
    (hframe : Tendsto (fun z ↦ sectionValue x z * ((z / (‖z‖ : ℂ)) ^ m)⁻¹) (cocompact ℂ) (𝓝 1))
    (hD : IsZeroMultiplicity (sectionValue x) (fun z ↦ D.count z)) {R ε : ℝ} (hε₀ : 0 ≤ ε)
    (hε₁ : ε ≤ 1) (hR : ∀ a ∈ D, ε * ‖a‖ ≤ R) :
    Integrable fun w ↦ ‖(D.map fun a ↦ (ε : ℂ) * w - ε * a).prod‖ ^ 2 *
      (1 - 4 * (x w 2 ^ 2 + x w 3 ^ 2)) := by
  obtain ⟨A, -, hdom⟩ := exists_norm_prod_sq_mul_one_sub_normSq_le_sum m R
  obtain ⟨hGint, hF⟩ := hdom x D hx hsol hframe hD ε hε₀ hε₁ hR
  have hcont : Continuous fun w ↦ ‖(D.map fun a ↦ (ε : ℂ) * w - ε * a).prod‖ ^ 2 *
      (1 - 4 * (x w 2 ^ 2 + x w 3 ^ 2)) := by
    have hxi (i : Fin 4) : Continuous fun w ↦ x w i := ((contDiff_piLp _).1 hx i).continuous
    have : Continuous fun w : ℂ ↦ (D.map fun a ↦ (ε : ℂ) * w - ε * a).prod :=
      continuous_multiset_prod _ fun _ _ ↦ by fun_prop
    have := hxi 2
    have := hxi 3
    fun_prop
  exact hGint.mono' hcont.aestronglyMeasurable
    (.of_forall fun w ↦ (Real.norm_of_nonneg (hF w).1).trans_le (hF w).2)

/-- **The variance over a disc of a dilated density.** If the variance integral
`∫ |∏_{a ∈ D} (ε w - ε a)|² u(w) dw` of an integrable product with `u ≥ 0` is at most `16 π δ`,
then the Newton variance of the density `u / (16π)` dilated by `ε` over any closed disc, against
the polynomial `∏_{a ∈ D} (W - ε a)`, is at most `δ`. -/
theorem integral_smul_indicator_norm_eval_sq_le {D : Multiset ℂ} {u : ℂ → ℝ} {ε δ r : ℝ}
    (hu₀ : ∀ w, 0 ≤ u w)
    (hint : Integrable fun w ↦ ‖(D.map fun a ↦ (ε : ℂ) * w - ε * a).prod‖ ^ 2 * u w)
    (hvar : ∫ w, ‖(D.map fun a ↦ (ε : ℂ) * w - ε * a).prod‖ ^ 2 * u w ≤ 16 * π * δ) :
    ∫ w, (u w / (16 * π)) • (closedBall (0 : ℂ) r).indicator
      (fun W ↦ ‖(((D.map ((ε : ℂ) * ·)).map fun t ↦ X - C t).prod).eval W‖ ^ 2) ((ε : ℂ) * w) ≤
      δ := by
  have hρ₀ (w : ℂ) : 0 ≤ u w / (16 * π) := div_nonneg (hu₀ w) (by positivity)
  calc _ ≤ ∫ w, ‖(D.map fun a ↦ (ε : ℂ) * w - ε * a).prod‖ ^ 2 * u w / (16 * π) := by
        refine integral_mono_of_nonneg (.of_forall fun w ↦ smul_nonneg (hρ₀ w)
          (Set.indicator_nonneg (fun _ _ ↦ by positivity) _)) (hint.div_const _)
          (.of_forall fun w ↦ ?_)
        dsimp only
        have hev : (((D.map ((ε : ℂ) * ·)).map fun t ↦ X - C t).prod).eval ((ε : ℂ) * w) =
            (D.map fun a ↦ (ε : ℂ) * w - ε * a).prod := by
          simp [eval_multiset_prod, Multiset.map_map]
        refine (smul_le_smul_of_nonneg_left (Set.indicator_le_self' (fun _ _ ↦ by positivity) _)
          (hρ₀ w)).trans_eq ?_
        rw [hev, smul_eq_mul]
        ring
    _ ≤ δ := by
        rw [integral_div, div_le_iff₀ (by positivity)]
        linarith

/-- The flux density `(1 - |α(w)|²) / (16π) dw` of the field `x`, dilated by `ε`: the image of
`ofReal ((1 - |α|²) / (16π))` times Lebesgue measure under `w ↦ ε w`. -/
private noncomputable def dilatedFlux (x : ℂ → EuclideanSpace ℝ (Fin 4)) (ε : ℝ) : Measure ℂ :=
  (volume.withDensity fun w ↦ ENNReal.ofReal ((1 - 4 * (x w 2 ^ 2 + x w 3 ^ 2)) / (16 * π))).map
    fun w ↦ (ε : ℂ) * w

section DilatedFlux

variable {x : ℂ → EuclideanSpace ℝ (Fin 4)}

/-- The density `ofReal ((1 - |α|²) / (16π))` of the flux measure of a field with continuous
components is measurable. -/
private theorem measurable_ofReal_one_sub_normSq_div (hp : Continuous fun w ↦ x w 2)
    (hq : Continuous fun w ↦ x w 3) :
    Measurable fun w ↦ ENNReal.ofReal ((1 - 4 * (x w 2 ^ 2 + x w 3 ^ 2)) / (16 * π)) :=
  ENNReal.measurable_ofReal.comp
    ((continuous_const.sub (continuous_const.mul ((hp.pow 2).add (hq.pow 2)))).div_const
      _).measurable

/-- Integrals against the dilated flux density, for a field with `|α| ≤ 1` and continuous
components: `∫ g dμ_ε = ∫ (1 - |α(w)|²) / (16π) • g(ε w) dw`. -/
private theorem integral_dilatedFlux (hp : Continuous fun w ↦ x w 2)
    (hq : Continuous fun w ↦ x w 3) (hu₀ : ∀ w, 0 ≤ 1 - 4 * (x w 2 ^ 2 + x w 3 ^ 2)) (ε : ℝ)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : ℂ → E}
    (hg : StronglyMeasurable g) :
    ∫ W, g W ∂dilatedFlux x ε =
      ∫ w, ((1 - 4 * (x w 2 ^ 2 + x w 3 ^ 2)) / (16 * π)) • g ((ε : ℂ) * w) := by
  have hdens := measurable_ofReal_one_sub_normSq_div hp hq
  have hφ : Measurable fun w : ℂ ↦ (ε : ℂ) * w := measurable_id.const_mul _
  rw [dilatedFlux, integral_map hφ.aemeasurable hg.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul hdens (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (div_nonneg (hu₀ _) (by positivity : (0 : ℝ) ≤ 16 * π))]

variable (hb₁ : ContDiff ℝ 2 (fun w ↦ x w 0)) (hb₂ : ContDiff ℝ 2 (fun w ↦ x w 1))
  (hp : ContDiff ℝ 2 (fun w ↦ x w 2)) (hq : ContDiff ℝ 2 (fun w ↦ x w 3))
  (hsol : ∀ z, equation x z = 0)
  (hlim : Tendsto (fun z ↦ 4 * (x z 2 ^ 2 + x z 3 ^ 2)) (cocompact ℂ) (𝓝 1))
include hp hq hsol hlim

/-- The dilated flux density of a vortex with `|α| → 1` at infinity is a finite measure. -/
private theorem isFiniteMeasure_dilatedFlux (ε : ℝ) : IsFiniteMeasure (dilatedFlux x ε) := by
  have := isFiniteMeasure_withDensity_ofReal
    ((integrable_one_sub_normSq volume hp hq hsol hlim).div_const (16 * π)).hasFiniteIntegral
  rw [dilatedFlux]
  infer_instance

/-- The moment integrand `(1 - |α(w)|²) (ε w)ᵏ` of the flux density of a vortex with `|α| → 1`
at infinity, dilated by any `ε`, is integrable. -/
theorem integrable_one_sub_normSq_smul_mul_pow (ε : ℝ) (k : ℕ) :
    Integrable fun w : ℂ ↦ (1 - 4 * (x w 2 ^ 2 + x w 3 ^ 2)) • ((ε : ℂ) * w) ^ k := by
  have hO : (fun w : ℂ ↦ ((ε : ℂ) * w) ^ k) =O[cocompact ℂ] fun w ↦ ‖w‖ ^ k :=
    Asymptotics.IsBigO.of_bound (‖(ε : ℂ)‖ ^ k) (.of_forall fun w ↦ by
      rw [norm_pow, norm_mul, mul_pow, norm_pow, norm_norm])
  exact integrable_one_sub_normSq_smul_of_isBigO volume hp hq hsol hlim (by fun_prop) hO

/-- Every moment `∫ Wᵏ dμ_ε` of the dilated flux density of a vortex with `|α| → 1` at infinity is
integrable. -/
private theorem integrable_pow_dilatedFlux (ε : ℝ) (k : ℕ) :
    Integrable (fun W : ℂ ↦ W ^ k) (dilatedFlux x ε) := by
  have hu₀ w := sub_nonneg.2 (normSq_le_one_of_tendsto hp hq hsol hlim w)
  have hφ : Measurable fun w : ℂ ↦ (ε : ℂ) * w := measurable_id.const_mul _
  have hdens := measurable_ofReal_one_sub_normSq_div hp.continuous hq.continuous
  rw [dilatedFlux, integrable_map_measure (continuous_pow k).aestronglyMeasurable hφ.aemeasurable,
    integrable_withDensity_iff_integrable_smul₀' hdens.aemeasurable
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine ((integrable_one_sub_normSq_smul_mul_pow hp hq hsol hlim ε k).smul
    ((16 * π)⁻¹ : ℝ)).congr (.of_forall fun w ↦ ?_)
  simp only [Function.comp_apply, Pi.smul_apply, smul_smul, div_eq_inv_mul]
  rw [ENNReal.toReal_ofReal (mul_nonneg (by positivity) (hu₀ w))]

include hb₁ hb₂ in
/-- The Newton polynomial of degree `deg D` of the moments of the dilated flux density of a vortex
with zero divisor `D` is `∏_{a ∈ D} (W - ε a)`. -/
private theorem newtonPolynomial_dilatedFlux {D : Multiset ℂ}
    (hD : IsZeroMultiplicity (sectionValue x) (D.count ·)) (ε : ℝ) :
    newtonPolynomial (fun k ↦ ∫ W, W ^ k ∂dilatedFlux x ε - ∫ W, W ^ k ∂(0 : Measure ℂ))
      (Multiset.card D) = ((D.map ((ε : ℂ) * ·)).map fun t ↦ X - C t).prod := by
  have hu₀ w := sub_nonneg.2 (normSq_le_one_of_tendsto hp hq hsol hlim w)
  have hM : (fun k ↦ ∫ W, W ^ k ∂dilatedFlux x ε - ∫ W, W ^ k ∂(0 : Measure ℂ)) =
      fun k ↦ (16 * π : ℂ)⁻¹ * ∫ w, (1 - 4 * (x w 2 ^ 2 + x w 3 ^ 2)) • ((ε : ℂ) * w) ^ k := by
    funext k
    rw [integral_zero_measure, sub_zero, integral_dilatedFlux hp.continuous hq.continuous hu₀ ε
      (continuous_pow k).stronglyMeasurable, ← integral_const_mul]
    congr 1
    funext w
    rw [Complex.real_smul, Complex.real_smul]
    push_cast
    ring
  rw [hM, Multiset.map_map]
  exact newtonPolynomial_integral_one_sub_normSq_smul_mul_pow hb₁ hb₂ hp hq hsol hlim hD _

include hb₁ hb₂ in
/-- The dilated flux density of a vortex with `|α| → 1` at infinity and zero divisor `D` has mass
`deg D`. -/
private theorem measureReal_univ_dilatedFlux {D : Multiset ℂ}
    (hD : IsZeroMultiplicity (sectionValue x) (D.count ·)) (ε : ℝ) :
    (dilatedFlux x ε).real Set.univ = Multiset.card D := by
  have hu₀ w := sub_nonneg.2 (normSq_le_one_of_tendsto hp hq hsol hlim w)
  have := isFiniteMeasure_dilatedFlux hp hq hsol hlim ε
  have h := integral_dilatedFlux hp.continuous hq.continuous hu₀ ε (g := fun _ ↦ (1 : ℝ))
    stronglyMeasurable_const
  simp only [integral_const, smul_eq_mul, mul_one] at h
  rw [h, integral_div, integral_one_sub_normSq_eq_mul_card hb₁ hb₂ hp hq hsol hlim hD]
  field_simp

end DilatedFlux

/-- **One dilated vortex against the moment lemma with small tails.** Let `δ > 0` be a tolerance of
`TauCeti.exists_forall_abs_integral_sub_sum_roots_le_of_setIntegral_compl_le` for degree `m`,
radius `R + 1` and accuracy `η`, with `R ≥ 0`. Let `x` be a smooth framed degree-`m` plane vortex
with zero divisor `D`, with `1 - |α|² ≤ K exp (-ρ / 4)` at distance at least `ρ` from the zeros,
and let `0 < ε ≤ 1` with `ε |a| ≤ R` for every zero `a`. Let `0 < b` with `8 b (R + 1) ≤ 1`. If
the tail bound `A ε` of `TauCeti.Vortex.integrable_and_integral_norm_smul_indicator_compl_pow_le`
outside the disc of radius `R + 1` is at most `δ`, and
`∫ |∏_{a ∈ D} (ε w - ε a)|² (1 - |α(w)|²) dw ≤ 16 π δ`, then the flux density dilated by `ε` is
within `η` of the counting measure of `ε D` against every `1`-Lipschitz function bounded by `1`. -/
private theorem abs_integral_mul_sub_sum_le_of_le {m : ℕ} {R δ η K b : ℝ} (hR₀ : 0 ≤ R)
    (hδ : 0 < δ)
    (hmom : ∀ (μ ν : Measure ℂ) [IsFiniteMeasure μ] [IsFiniteMeasure ν],
      (∀ k ≤ m, Integrable (fun w : ℂ => w ^ k) μ) →
      (∀ k ≤ m, ∫ w in (closedBall 0 (R + 1))ᶜ, ‖w‖ ^ k ∂μ ≤ δ) →
      ν (closedBall 0 (R + 1))ᶜ = 0 → μ.real Set.univ - ν.real Set.univ = m →
      ν.real Set.univ ≤ δ →
      ∫ w in closedBall 0 (R + 1),
        ‖(newtonPolynomial (fun k => ∫ w, w ^ k ∂μ - ∫ w, w ^ k ∂ν) m).eval w‖ ^ 2 ∂μ ≤ δ →
      ∀ f : ℂ → ℝ, LipschitzWith 1 f → (∀ w, |f w| ≤ 1) →
        |∫ w, f w ∂μ - ∫ w, f w ∂ν -
          ((newtonPolynomial (fun k => ∫ w, w ^ k ∂μ - ∫ w, w ^ k ∂ν) m).roots.map f).sum| ≤ η)
    (hb : 0 < b) (hbR : 8 * b * (R + 1) ≤ R + 1 - R) {x : ℂ → EuclideanSpace ℝ (Fin 4)}
    {D : Multiset ℂ} (hx : ContDiff ℝ ∞ x) (hsol : ∀ z, equation x z = 0)
    (hframe : Tendsto (fun z ↦ sectionValue x z * ((z / (‖z‖ : ℂ)) ^ m)⁻¹) (cocompact ℂ) (𝓝 1))
    (hD : IsZeroMultiplicity (sectionValue x) (fun z ↦ D.count z))
    (hK : ∀ w ρ, (∀ a ∈ D, ρ ≤ ‖w - a‖) →
      1 - 4 * (x w 2 ^ 2 + x w 3 ^ 2) ≤ K * Real.exp (-(1 / 4 * ρ)))
    {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε ≤ 1) (hR : ∀ a ∈ D, ε * ‖a‖ ≤ R)
    (htail : (16 * π)⁻¹ * (K * (1 + m.factorial / b ^ m)) *
        (∫ w : ℂ, Real.exp (-(b / 2 * ‖w‖))) / (b * (R + 1) / 2) * ε ≤ δ)
    (hvar : ∫ w, ‖(D.map fun a ↦ (ε : ℂ) * w - ε * a).prod‖ ^ 2 *
        (1 - 4 * (x w 2 ^ 2 + x w 3 ^ 2)) ≤ 16 * π * δ)
    {f : ℂ → ℝ} (hfL : LipschitzWith 1 f) (hfb : ∀ w, |f w| ≤ 1) :
    |(∫ w, f ((ε : ℂ) * w) * ((1 - 4 * (x w 2 ^ 2 + x w 3 ^ 2)) / (16 * π))) -
      (D.map fun a ↦ f ((ε : ℂ) * a)).sum| ≤ η := by
  have hm : Multiset.card D = m := hD.card_eq_of_tendsto_mul_inv_pow hframe
  have hlim := tendsto_normSq_of_tendsto_sectionValue_mul_inv_pow hframe
  have hxi (i : Fin 4) : ContDiff ℝ 2 fun w ↦ x w i := ((contDiff_piLp _).1 hx i).of_le (by simp)
  have hu₀ w := sub_nonneg.2
    (normSq_le_one_of_tendsto_sectionValue_mul_inv_pow (hx.of_le (by simp)) hsol hframe w)
  have hum : Measurable fun w ↦ 1 - 4 * (x w 2 ^ 2 + x w 3 ^ 2) := by
    have := (hxi 2).continuous
    have := (hxi 3).continuous
    exact (by fun_prop : Continuous fun w ↦ 1 - 4 * (x w 2 ^ 2 + x w 3 ^ 2)).measurable
  have := isFiniteMeasure_dilatedFlux (hxi 2) (hxi 3) hsol hlim ε
  have htr {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : ℂ → E}
      (hg : StronglyMeasurable g) :=
    integral_dilatedFlux (hxi 2).continuous (hxi 3).continuous hu₀ ε hg
  have hP := newtonPolynomial_dilatedFlux (hxi 0) (hxi 1) (hxi 2) (hxi 3) hsol hlim hD ε
  rw [hm] at hP
  -- Apply the moment lemma with small tails to the dilated flux density and `ν = 0`.
  have h := hmom (dilatedFlux x ε) 0
    (fun k _ ↦ integrable_pow_dilatedFlux (hxi 2) (hxi 3) hsol hlim ε k)
    (fun k hk ↦ by
      rw [← integral_indicator measurableSet_closedBall.compl]
      refine (htr (Measurable.indicator (by fun_prop)
        measurableSet_closedBall.compl).stronglyMeasurable).trans_le (le_of_eq_of_le ?_
        ((integrable_and_integral_norm_smul_indicator_compl_pow_le hR₀ (lt_add_one R) hb hbR
          hε₀ hε₁ hR hu₀ hK hum hk).2.trans htail))
      refine integral_congr_ae (.of_forall fun w ↦ ?_)
      dsimp only
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg (hu₀ w) (by positivity)),
        norm_indicator_eq_indicator_norm, smul_eq_mul]
      simp only [norm_pow])
    (by simp)
    (by rw [measureReal_univ_dilatedFlux (hxi 0) (hxi 1) (hxi 2) (hxi 3) hsol hlim hD, hm]; simp)
    (by simp [hδ.le])
    (by
      rw [hP, ← integral_indicator measurableSet_closedBall]
      exact (htr (Measurable.indicator ((Polynomial.continuous _).norm.pow 2).measurable
        measurableSet_closedBall).stronglyMeasurable).trans_le
        (integral_smul_indicator_norm_eval_sq_le hu₀
          (integrable_norm_prod_sq_mul_one_sub_normSq hx hsol hframe hD hε₀.le hε₁ hR) hvar))
    f hfL hfb
  rw [hP, roots_multiset_prod_X_sub_C, Multiset.map_map, integral_zero_measure, sub_zero,
    htr hfL.continuous.measurable.stronglyMeasurable] at h
  have hI : ∫ w, f ((ε : ℂ) * w) * ((1 - 4 * (x w 2 ^ 2 + x w 3 ^ 2)) / (16 * π)) =
      ∫ w, ((1 - 4 * (x w 2 ^ 2 + x w 3 ^ 2)) / (16 * π)) • f ((ε : ℂ) * w) :=
    integral_congr_ae (.of_forall fun w ↦ by simp only [smul_eq_mul]; ring)
  rw [← hI] at h
  exact h

/-- **Dilated plane vortices are close to the counting measures of their dilated zeros.** For
every degree `m`, radius `R` and accuracy `η > 0` there is `ε₀ > 0` with the following property.
Let `x` be a smooth plane vortex with the degree-`m` end framing and zero divisor `D`, and let
`0 < ε ≤ ε₀` with `ε |a| ≤ R` for every zero `a`. Then for every `1`-Lipschitz `f : ℂ → ℝ` bounded
by `1`,

`|∫ f(ε w) (1 - |α(w)|²) / (16π) dw - ∑_{a ∈ D} f(ε a)| ≤ η`,

the sum running over the zeros with multiplicity. That is, the flux density dilated by `ε` is
within `η` of the counting measure of the dilated zero divisor `ε D` in the bounded-Lipschitz
distance. The threshold `ε₀` depends only on `m`, `R` and `η`, not on the vortex or on the
configuration of its zeros: collisions and every intermediate separation scale of the zeros are
included. -/
theorem exists_forall_abs_integral_mul_sub_sum_le (m : ℕ) (R : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ ε₀ > 0, ∀ (x : ℂ → EuclideanSpace ℝ (Fin 4)) (D : Multiset ℂ), ContDiff ℝ ∞ x →
      (∀ z, equation x z = 0) →
      Tendsto (fun z ↦ sectionValue x z * ((z / (‖z‖ : ℂ)) ^ m)⁻¹) (cocompact ℂ) (𝓝 1) →
      IsZeroMultiplicity (sectionValue x) (fun z ↦ D.count z) →
      ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → (∀ a ∈ D, ε * ‖a‖ ≤ R) →
      ∀ f : ℂ → ℝ, LipschitzWith 1 f → (∀ w, |f w| ≤ 1) →
        |(∫ w, f ((ε : ℂ) * w) * ((1 - 4 * (x w 2 ^ 2 + x w 3 ^ 2)) / (16 * π))) -
          (D.map fun a ↦ f ((ε : ℂ) * a)).sum| ≤ η := by
  set R₀ := max R 0
  have hR₀ : 0 ≤ R₀ := le_max_right R 0
  obtain ⟨δ, hδ, hmom⟩ :=
    exists_forall_abs_integral_sub_sum_roots_le_of_setIntegral_compl_le m (R₀ + 1) hη
  obtain ⟨C, hC₀, hC⟩ := exists_integral_norm_prod_sq_mul_one_sub_normSq_le m R₀
  obtain ⟨K, hK₀, hK⟩ := exists_one_sub_normSq_le_mul_exp_of_forall_le_norm_sub m
    (c := 1 / 4) (by norm_num) (by norm_num)
  -- Outside the disc of radius `R₀ + 1`, the zeros are at distance at least `8 b |w|` from `w`,
  -- and the tails of the moments are at most `A ε`.
  set b : ℝ := 1 / (8 * (R₀ + 1))
  have hb : 0 < b := by positivity
  set A := (16 * π)⁻¹ * (K * (1 + m.factorial / b ^ m)) *
    (∫ w : ℂ, Real.exp (-(b / 2 * ‖w‖))) / (b * (R₀ + 1) / 2)
  refine ⟨min 1 (min (δ / (A + 1)) (16 * π * δ / (C + 1))), by positivity,
    fun x D hx hsol hframe hD ε hε₀ hε hR f hfL hfb ↦ ?_⟩
  have hε₁ : ε ≤ 1 := hε.trans (min_le_left _ _)
  have hR' : ∀ a ∈ D, ε * ‖a‖ ≤ R₀ := fun a ha ↦ (hR a ha).trans (le_max_left _ _)
  have hAε : A * ε ≤ δ := by
    have h₁ : ε ≤ δ / (A + 1) := hε.trans ((min_le_right _ _).trans (min_le_left _ _))
    rw [le_div_iff₀ (by positivity)] at h₁
    nlinarith
  -- The variance is at most `C ε² ≤ C ε ≤ 16 π δ`.
  have hvar := hC x D hx hsol hframe hD ε hε₀.le hε₁ hR'
  have hCε : C * ε ^ 2 ≤ 16 * π * δ := by
    have h₁ : ε ≤ 16 * π * δ / (C + 1) := hε.trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ (by positivity)] at h₁
    nlinarith [mul_le_mul_of_nonneg_left (pow_le_of_le_one hε₀.le hε₁ two_ne_zero) hC₀]
  exact abs_integral_mul_sub_sum_le_of_le hR₀ hδ hmom hb
    (le_of_eq (by simp only [b]; field_simp; ring)) hx hsol hframe hD (hK x D hx hsol hframe hD)
    hε₀ hε₁ hR' hAε (hvar.trans hCε) hfL hfb

end TauCeti.Vortex
