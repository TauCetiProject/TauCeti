/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.FieldTheory.Minpoly.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import TauCeti.Analysis.Normed.Algebra.Kreiss.Basic
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.LinearAlgebra.Charpoly.Basic
import TauCeti.Algebra.Algebra.Resolvent
import TauCeti.Analysis.Complex.RationalArcLength
import TauCeti.Analysis.Normed.Algebra.HolomorphicFunctionalCalculus.Cycle
import TauCeti.FieldTheory.Minpoly.Spectrum

/-!
# The Kreiss matrix theorem

For an operator `T` on a complex normed space of finite dimension `N`, the Kreiss constant
`𝒦(T) = sup_{|z| > 1} (|z| - 1) ‖(z - T)⁻¹‖` and the power bound `sup_k ‖Tᵏ‖` satisfy

`𝒦(T) ≤ sup_k ‖Tᵏ‖ ≤ e N 𝒦(T)`.

The first inequality is `TauCeti.kreissConstant_le_powerBound`. This file proves the second, with
Spijker's constant `e N`. It holds more generally for an element `a` of a complex Banach algebra
that is integral over `ℂ`, with `N` the degree of the minimal polynomial of `a`; for an operator
this degree is at most the dimension.

The proof writes `aᵏ` as the contour integral `(2πi (k + 1))⁻¹ ∮ zᵏ⁺¹ (z1 - a)⁻² dz` over the
circle `|z| = 1 + 1 / (k + 1)`. For a unit functional `g`, the function `z ↦ g ((z1 - a)⁻¹)` is
rational of order `N` with derivative `-g ((z1 - a)⁻²)`, and it is at most `(k + 1) 𝒦(a)` on the
circle, so Spijker's lemma bounds the integral.

Consequently a family of operators on spaces of bounded dimension is uniformly power bounded
exactly when it satisfies a uniform Kreiss resolvent condition.

## Main results

* `TauCeti.powerBound_le_exp_one_mul_natDegree_minpoly_mul_kreissConstant`: the hard half of the
  Kreiss matrix theorem for an integral element of a complex Banach algebra.
* `TauCeti.powerBound_le_exp_one_mul_finrank_mul_kreissConstant`: the hard half of the **Kreiss
  matrix theorem** for an operator on a finite-dimensional space.
* `TauCeti.exists_forall_powerBound_le_iff_exists_forall_kreissConstant_le`: the Kreiss matrix
  theorem for families of operators.

## References

* L. N. Trefethen and M. Embree, *Spectra and Pseudospectra*, Princeton University Press, 2005,
  Theorem 18.1, p. 177, and pp. 178–180.
* M. N. Spijker, *On a conjecture by LeVeque and Trefethen related to the Kreiss matrix theorem*,
  BIT **31** (1991), 551–555.
* B. Gustafsson, H.-O. Kreiss and J. Oliger, *Time-Dependent Problems and Difference Methods*,
  2nd ed., Wiley, 2013, Theorem 4.2.8, p. 137 (families).
-/

public section

open MeasureTheory Metric Module Polynomial Set
open scoped ENNReal NNReal Real

namespace TauCeti

section Algebra

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] {a : A}

/-- A functional of the resolvent of an integral element is a rational function whose order is the
degree of the minimal polynomial. -/
private theorem exists_forall_apply_resolvent_eq_div (ha : IsIntegral ℂ a) (g : A →ₗ[ℂ] ℂ) :
    ∃ p : ℂ[X], p.natDegree ≤ (minpoly ℂ a).natDegree ∧ ∀ z ∈ resolventSet ℂ a,
      g (resolvent a z) = p.eval z / (minpoly ℂ a).eval z := by
  refine ⟨∑ i ∈ Finset.range (minpoly ℂ a).natDegree,
    C (g (aeval a (divX^[i + 1] (minpoly ℂ a)))) * X ^ i,
    natDegree_sum_le_of_forall_le _ _ fun i hi ↦
      (natDegree_C_mul_X_pow_le _ _).trans (Finset.mem_range.1 hi).le, fun z hz ↦ ?_⟩
  have h := congrArg g (spectrum.eval_smul_resolvent hz (le_refl (minpoly ℂ a).natDegree))
  rw [minpoly.aeval, zero_mul, zero_add, map_smul, map_sum, smul_eq_mul] at h
  rw [eq_div_iff (mt ha.mem_spectrum_iff_isRoot_minpoly.2 (not_not.2 hz)), mul_comm, h,
    eval_finsetSum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [map_smul, smul_eq_mul, eval_C_mul, eval_X_pow, mul_comm]

variable [CompleteSpace A]

/-- The contour integral of `zᵏ⁺¹ (z1 - a)⁻²` bounds a functional of `aᵏ` by the arc length of the
image of the circle under the same functional of the resolvent. -/
private theorem norm_apply_pow_le_integral_norm_deriv {R : ℝ} (hR : 0 < R)
    (hσ : spectrum ℂ a ⊆ ball 0 R) (g : StrongDual ℂ A) (k : ℕ) :
    2 * π * (k + 1) * ‖g (a ^ k)‖ ≤ R ^ (k + 1) * ∫ θ in (0 : ℝ)..(2 * π),
      ‖deriv (fun s : ℝ ↦ g (resolvent a (circleMap 0 R s))) θ‖ := by
  have hres (θ : ℝ) : circleMap 0 R θ ∈ resolventSet ℂ a :=
    spectrum.sphere_subset_resolventSet hσ le_rfl (circleMap_mem_sphere 0 hR.le θ)
  have hderiv (θ : ℝ) : deriv (fun s : ℝ ↦ g (resolvent a (circleMap 0 R s))) θ =
      -(deriv (circleMap 0 R) θ * g (resolvent a (circleMap 0 R θ) ^ 2)) := by
    have h₁ : HasDerivAt (fun s : ℝ ↦ resolvent a (circleMap 0 R s))
        ((circleMap 0 R θ * Complex.I) • -resolvent a (circleMap 0 R θ) ^ 2) θ :=
      (hasDerivAt_resolvent_const_left (hres θ)).scomp θ (hasDerivAt_circleMap 0 R θ)
    have h := (g.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt θ h₁
    simpa [Function.comp_def] using h.deriv
  have hcont : Continuous fun θ : ℝ ↦ resolvent a (circleMap 0 R θ) :=
    (spectrum.differentiableOn_resolvent a).continuousOn.comp_continuous
      (continuous_circleMap 0 R) hres
  have hint : Continuous fun θ : ℝ ↦ deriv (circleMap 0 R) θ •
      (circleMap 0 R θ ^ (k + 1) • resolvent a (circleMap 0 R θ) ^ 2) := by
    simp only [deriv_circleMap]
    fun_prop
  have h := congrArg (‖g ·‖) (circleIntegral_pow_succ_smul_resolvent_sq hσ k)
  simp only [circleIntegral, map_smul, norm_smul] at h
  rw [← g.intervalIntegral_comp_comm (hint.intervalIntegrable _ _)] at h
  have hc : ‖(2 * π * Complex.I * (k + 1) : ℂ)‖ = 2 * π * (k + 1) := by
    have : ‖(k + 1 : ℂ)‖ = k + 1 := by exact_mod_cast Complex.norm_natCast (k + 1)
    simp [this, abs_of_pos Real.pi_pos]
  rw [← hc, ← h, ← intervalIntegral.integral_const_mul]
  refine (intervalIntegral.norm_integral_le_integral_norm Real.two_pi_pos.le).trans_eq
    (intervalIntegral.integral_congr fun θ _ ↦ ?_)
  simp only [hderiv, map_smul, smul_eq_mul, norm_mul, norm_neg, norm_pow, norm_circleMap_zero,
    abs_of_pos hR]
  ring

/-- The Kreiss resolvent condition with constant `C` bounds the powers of an integral element by
`e N C`, with `N` the degree of its minimal polynomial. -/
private theorem norm_pow_le_of_kreissConstant_le (ha : IsIntegral ℂ a) {C : ℝ≥0}
    (hC : kreissConstant a ≤ C) (k : ℕ) :
    ‖a ^ k‖ ≤ Real.exp 1 * (minpoly ℂ a).natDegree * C := by
  have hk : (0 : ℝ) < k + 1 := by positivity
  set R : ℝ := 1 + (k + 1 : ℝ)⁻¹ with hR
  have hR1 : 1 < R := lt_add_of_pos_right 1 (inv_pos.2 hk)
  have hσ : spectrum ℂ a ⊆ ball 0 R :=
    (spectrum_subset_closedBall_of_kreissConstant_ne_top
      (ne_top_of_le_ne_top ENNReal.coe_ne_top hC)).trans (closedBall_subset_ball hR1)
  have hnorm (θ : ℝ) : ‖circleMap 0 R θ‖ = R := by simp [abs_of_pos (one_pos.trans hR1)]
  have hkreiss (θ : ℝ) := kreissConstant_le_coe_iff.1 hC (circleMap 0 R θ) (by rwa [hnorm])
  obtain ⟨g, hg, hgk⟩ := exists_dual_vector'' ℂ (a ^ k)
  obtain ⟨p, hp, hpq⟩ := exists_forall_apply_resolvent_eq_div ha (g : A →ₗ[ℂ] ℂ)
  have hpq' (θ : ℝ) : g (resolvent a (circleMap 0 R θ)) =
      p.eval (circleMap 0 R θ) / (minpoly ℂ a).eval (circleMap 0 R θ) := hpq _ (hkreiss θ).1
  -- On the circle the functional of the resolvent is at most `(k + 1) C`.
  have hbound (θ : ℝ) :
      ‖p.eval (circleMap 0 R θ) / (minpoly ℂ a).eval (circleMap 0 R θ)‖ ≤ (k + 1) * C := by
    have h := (hkreiss θ).2
    rw [hnorm, hR, add_sub_cancel_left, inv_mul_le_iff₀ hk] at h
    rw [← hpq']
    exact (g.le_of_opNorm_le hg _).trans (by rwa [one_mul])
  have hlen := integral_norm_deriv_eval_div_eval_circleMap_le hp le_rfl
    (fun θ ↦ mt ha.mem_spectrum_iff_isRoot_minpoly.2 (not_not.2 (hkreiss θ).1)) hbound
  have h := norm_apply_pow_le_integral_norm_deriv (one_pos.trans hR1) hσ g k
  simp only [hpq', hgk, RCLike.norm_ofReal, abs_norm] at h
  have hexp : R ^ (k + 1) ≤ Real.exp 1 := by
    simpa [hR] using Real.one_add_inv_pow_le_exp (n := k + 1)
  have hfinal : 2 * π * (k + 1) * ‖a ^ k‖ ≤
      2 * π * (k + 1) * (Real.exp 1 * (minpoly ℂ a).natDegree * C) :=
    calc _ ≤ _ := h
      _ ≤ Real.exp 1 * (2 * π * (minpoly ℂ a).natDegree * ((k + 1) * C)) :=
        mul_le_mul hexp hlen (intervalIntegral.integral_nonneg Real.two_pi_pos.le
          fun _ _ ↦ norm_nonneg _) (Real.exp_pos 1).le
      _ = _ := by ring
  exact le_of_mul_le_mul_left hfinal (by positivity)

/-- **The hard half of the Kreiss matrix theorem**, for an integral element `a` of a complex
Banach algebra: the power bound of `a` is at most `e N` times its Kreiss constant, where `N` is the
degree of the minimal polynomial of `a`. -/
theorem powerBound_le_exp_one_mul_natDegree_minpoly_mul_kreissConstant (ha : IsIntegral ℂ a) :
    powerBound a ≤
      ENNReal.ofReal (Real.exp 1) * (minpoly ℂ a).natDegree * kreissConstant a := by
  rcases eq_or_ne (kreissConstant a) ⊤ with h | h
  · rcases subsingleton_or_nontrivial A with hA | hA
    · have : powerBound a ≤ (0 : ℝ≥0) :=
        powerBound_le_coe_iff.2 fun k ↦ by simp [Subsingleton.elim (a ^ k) 0]
      exact this.trans (by simp)
    · have hN : ((minpoly ℂ a).natDegree : ℝ≥0∞) ≠ 0 :=
        Nat.cast_ne_zero.2 (minpoly.natDegree_pos ha).ne'
      rw [h, ENNReal.mul_top (mul_ne_zero (by simp [Real.exp_pos]) hN)]
      exact le_top
  · lift kreissConstant a to ℝ≥0 using h with C hC
    have := powerBound_le_coe_iff (C := (Real.exp 1).toNNReal * (minpoly ℂ a).natDegree * C).2
      fun k ↦ by
        simpa [(Real.exp_pos 1).le] using norm_pow_le_of_kreissConstant_le ha hC.ge k
    simpa [ENNReal.ofReal] using this

end Algebra

/-- **The Kreiss matrix theorem** with Spijker's constant: in any norm on a complex space of
dimension `N`, the power bound of an operator is at most `e N` times its Kreiss constant. Together
with `TauCeti.kreissConstant_le_powerBound` this shows that the powers are bounded exactly when the
Kreiss constant is finite. -/
theorem powerBound_le_exp_one_mul_finrank_mul_kreissConstant {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] (T : E →L[ℂ] E) :
    powerBound T ≤ ENNReal.ofReal (Real.exp 1) * finrank ℂ E * kreissConstant T := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
  let e := Module.End.toContinuousLinearMap (𝕜 := ℂ) E
  have hint : IsIntegral ℂ T := by
    simpa [e] using (Algebra.IsIntegral.isIntegral (R := ℂ) (e.symm T)).map e
  have hdeg : (minpoly ℂ T).natDegree ≤ finrank ℂ E := by
    rw [← minpoly.algEquiv_eq e.symm T, ← LinearMap.charpoly_natDegree (e.symm T)]
    exact natDegree_le_of_dvd (LinearMap.minpoly_dvd_charpoly _)
      (LinearMap.charpoly_monic _).ne_zero
  refine (powerBound_le_exp_one_mul_natDegree_minpoly_mul_kreissConstant hint).trans ?_
  gcongr

/-- **The Kreiss matrix theorem for families.** A family of operators on complex normed spaces of
dimension at most `N` is uniformly power bounded exactly when its Kreiss constants are uniformly
bounded. -/
theorem exists_forall_powerBound_le_iff_exists_forall_kreissConstant_le {ι : Type*}
    {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℂ (E i)]
    [∀ i, FiniteDimensional ℂ (E i)] {N : ℕ} (hN : ∀ i, finrank ℂ (E i) ≤ N)
    (T : ∀ i, E i →L[ℂ] E i) :
    (∃ C : ℝ≥0, ∀ i, powerBound (T i) ≤ C) ↔ ∃ C : ℝ≥0, ∀ i, kreissConstant (T i) ≤ C := by
  constructor
  · rintro ⟨C, hC⟩
    refine ⟨C, fun i ↦ ?_⟩
    have : CompleteSpace (E i) := FiniteDimensional.completeSpace ℂ (E i)
    exact (kreissConstant_le_powerBound (T i)).trans (hC i)
  · rintro ⟨C, hC⟩
    refine ⟨(Real.exp 1).toNNReal * N * C, fun i ↦ ?_⟩
    refine (powerBound_le_exp_one_mul_finrank_mul_kreissConstant (T i)).trans ?_
    push_cast
    rw [← ENNReal.ofReal]
    gcongr
    · exact hN i
    · exact hC i

end TauCeti
