/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.CondVar
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import TauCeti.Probability.Distributions.Gaussian.Conditional.Process

/-!
# The conditional autoregression property on a lattice

Let `X` be a centred Gaussian field on an additive group `T`, for instance the lattice `ℤ^d`, and
let `c` be finitely supported coefficients with `c 0 = 0`. The *conditional residual* at `t` is
`e_t = X_t - ∑ u, c u * X_{t + u}`. If `e_t` is uncorrelated with `X_s` for every `s ≠ t`, and has
covariance `σ²` with `X_t`, then `X` is a conditional autoregression: given all the other variables
`X_s`, `s ≠ t`, infinitely many if `T` is infinite, the variable `X_t` has conditional mean
`∑ u, c u * X_{t + u}` and conditional variance `σ²`.

If the covariance is stationary, `Cov(X_s, X_t) = r (s - t)`, the condition on the residuals is the
difference equation `r h - ∑ u, c u * r (h + u) = σ² 1_{h = 0}` for the covariance function.

## Main results

* `TauCeti.condExp_condVar_car_of_covariance_residual`: the conditional mean and variance at a site
  from the covariances of the residual at that site with the field.
* `TauCeti.condExp_condVar_car_of_covariance_eq`: the conditional mean and variance at every site
  from the difference equation for the covariance function of a stationary field.

No sign condition on `σ²` is needed, since `σ²` is the variance of the residual.

## References

* C. Gaetan and X. Guyon, *Spatial Statistics and Modeling*, Springer, 2010, §1.7.3, p. 30.
* N. A. C. Cressie, *Statistics for Spatial Data*, revised ed., Wiley, 1993, (6.3.12) and (6.3.15),
  pp. 407–408 (a finite lattice).
-/

public section

open MeasureTheory ProbabilityTheory

namespace TauCeti

variable {T Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : T → Ω → ℝ} {c : T →₀ ℝ}
  {σ2 : ℝ}

/-- For square integrable variables on a finite measure, if the conditional residual at `t` is
uncorrelated with every `X s`, `s ≠ t`, then its variance is its covariance with `X t`. -/
private theorem variance_residual [AddLeftCancelMonoid T] [IsFiniteMeasure P]
    (hL2 : ∀ s, MemLp (X s) 2 P) (hc0 : c 0 = 0) (t : T)
    (hcov : ∀ s, s ≠ t → cov[fun ω ↦ X t ω - c.sum fun u a ↦ a * X (t + u) ω, X s; P] = 0) :
    Var[fun ω ↦ X t ω - c.sum fun u a ↦ a * X (t + u) ω; P] =
      cov[fun ω ↦ X t ω - c.sum fun u a ↦ a * X (t + u) ω, X t; P] := by
  have hY2 : MemLp (fun ω ↦ c.sum fun u a ↦ a * X (t + u) ω) 2 P :=
    memLp_finsetSum _ fun u _ ↦ (hL2 _).const_mul _
  have he : MemLp (fun ω ↦ X t ω - c.sum fun u a ↦ a * X (t + u) ω) 2 P := (hL2 t).sub hY2
  rw [← covariance_self he.aemeasurable, covariance_fun_sub_right he (hL2 t) hY2,
    sub_eq_self]
  simp only [Finsupp.sum] at he hcov ⊢
  rw [covariance_fun_sum_right' (fun u _ ↦ (hL2 _).const_mul _) he]
  refine Finset.sum_eq_zero fun u hu ↦ ?_
  rw [covariance_const_mul_right, hcov _ fun h ↦ Finsupp.mem_support_iff.1 hu ?_, mul_zero]
  rw [add_eq_left.1 h, hc0]

/-- **The conditional autoregression property.** Let `X` be a centred Gaussian field and let `c` be
finitely supported coefficients with `c 0 = 0`. If the residual `X t - ∑ u, c u * X (t + u)` at the
site `t` has covariance `σ²` with `X t` and is uncorrelated with every `X s`, `s ≠ t`, then given
all the `X s` with `s ≠ t` the conditional mean of `X t` is `∑ u, c u * X (t + u)` and its
conditional variance is `σ²`. -/
theorem condExp_condVar_car_of_covariance_residual [AddLeftCancelMonoid T]
    (hG : IsGaussianProcess X P) (hmean : ∀ t, ∫ ω, X t ω ∂P = 0) (hc0 : c 0 = 0) (t : T)
    (hX : ∀ s, s ≠ t → Measurable (X s))
    (hcov : ∀ s, s ≠ t → cov[fun ω ↦ X t ω - c.sum fun u a ↦ a * X (t + u) ω, X s; P] = 0)
    (hσ : cov[fun ω ↦ X t ω - c.sum fun u a ↦ a * X (t + u) ω, X t; P] = σ2) :
    let m := MeasurableSpace.comap (fun ω (s : {s // s ≠ t}) ↦ X s ω) inferInstance
    P[X t | m] =ᵐ[P] (fun ω ↦ c.sum fun u a ↦ a * X (t + u) ω) ∧
      Var[X t; P | m] =ᵐ[P] fun _ ↦ σ2 := by
  classical
  have := hG.isProbabilityMeasure
  have hsum (ω : Ω) : (c.mapDomain (t + ·)).sum (fun s a ↦ a * X s ω) =
      c.sum fun u a ↦ a * X (t + u) ω :=
    Finsupp.sum_mapDomain_index (by simp) (by intros; ring)
  have hsupp : (↑(c.mapDomain (t + ·)).support : Set T) ⊆ {s | s ≠ t} := fun s hs ↦ by
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hs)
    exact fun h ↦ Finsupp.mem_support_iff.1 hu (by rw [add_eq_left.1 h, hc0])
  have key := hG.condExp_condVar_ae_eq t (S := {s | s ≠ t}) hX hsupp
    fun s hs ↦ by simpa only [hsum] using hcov s hs
  have hint (s : T) : Integrable (X s) P := (hG.hasGaussianLaw_eval s).integrable
  have hmean0 : ∫ ω, (X t ω - c.sum fun u a ↦ a * X (t + u) ω) ∂P = 0 := by
    simp only [Finsupp.sum]
    rw [integral_sub (hint t) (integrable_finsetSum _ fun u _ ↦ (hint _).const_mul _), hmean,
      integral_finsetSum _ fun u _ ↦ (hint _).const_mul _]
    simp [integral_const_mul, hmean]
  simp only [hsum, hmean0, hσ, add_zero,
    variance_residual (fun s ↦ (hG.hasGaussianLaw_eval s).memLp_two) hc0 t hcov] at key
  exact key

/-- **The conditional autoregression property of a stationary Gaussian field.** Let `X` be a centred
Gaussian field with covariance `Cov(X s, X t) = r (s - t)`, and let `c` be finitely supported
coefficients with `c 0 = 0`. If `r h - ∑ u, c u * r (h + u)` is `σ²` for `h = 0` and `0` for
`h ≠ 0`, then at every site `t`, given all the `X s` with `s ≠ t`, the conditional mean of `X t` is
`∑ u, c u * X (t + u)` and its conditional variance is `σ²`. -/
theorem condExp_condVar_car_of_covariance_eq [AddCommGroup T] (hG : IsGaussianProcess X P)
    (hX : ∀ t, Measurable (X t)) (hmean : ∀ t, ∫ ω, X t ω ∂P = 0) {r : T → ℝ}
    (hr : ∀ s t, cov[X s, X t; P] = r (s - t)) (hc0 : c 0 = 0)
    (h0 : r 0 - (c.sum fun u a ↦ a * r u) = σ2)
    (hne : ∀ h, h ≠ 0 → r h - (c.sum fun u a ↦ a * r (h + u)) = 0) (t : T) :
    let m := MeasurableSpace.comap (fun ω (s : {s // s ≠ t}) ↦ X s ω) inferInstance
    P[X t | m] =ᵐ[P] (fun ω ↦ c.sum fun u a ↦ a * X (t + u) ω) ∧
      Var[X t; P | m] =ᵐ[P] fun _ ↦ σ2 := by
  have := hG.isProbabilityMeasure
  have hL2 (s : T) : MemLp (X s) 2 P := (hG.hasGaussianLaw_eval s).memLp_two
  have hcov (s : T) : cov[fun ω ↦ X t ω - c.sum fun u a ↦ a * X (t + u) ω, X s; P] =
      r (t - s) - c.sum fun u a ↦ a * r (t - s + u) := by
    simp only [Finsupp.sum]
    rw [covariance_fun_sub_left (hL2 t) (memLp_finsetSum _ fun u _ ↦ (hL2 _).const_mul _) (hL2 s),
      covariance_fun_sum_left' (fun u _ ↦ (hL2 _).const_mul _) (hL2 s), hr]
    simp only [covariance_const_mul_left, hr, add_sub_right_comm]
  refine condExp_condVar_car_of_covariance_residual hG hmean hc0 t (fun s _ ↦ hX s)
    (fun s hs ↦ ?_) ?_
  · rw [hcov, hne _ (sub_ne_zero.2 hs.symm)]
  · simp only [hcov, sub_self, zero_add, h0]

end TauCeti
