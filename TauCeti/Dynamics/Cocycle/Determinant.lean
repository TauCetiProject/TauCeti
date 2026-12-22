/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.BirkhoffSum.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Invariants
public import TauCeti.Dynamics.Cocycle.LyapunovExponent
import TauCeti.Probability.Ergodic.PointwiseErgodic

/-!
# The sum of the Lyapunov exponents

Let `A : Ω → E →L[ℝ] E` be a linear generator over `T : Ω → Ω` on a finite-dimensional real
inner product space, with cocycle `A_n(x) = A(T^{n-1} x) ∘ ⋯ ∘ A(x)`. Along an orbit of
invertible operators the determinant is multiplicative, so `log |det A_n(x)|` is the Birkhoff
sum of `log |det A|`. Since `‖⋀ᵈ B‖ = |det B|` in the top degree `d = dim E`, the sum
`lyapunovSum A T d` of all the Lyapunov exponents is the limit of the Birkhoff averages of
`log |det A|`. Birkhoff's pointwise ergodic theorem then identifies it almost everywhere with the
conditional expectation of `log |det A|` on the σ-algebra of `T`-invariant sets.

## Main results

* `TauCeti.log_abs_det_cocycle_eq_birkhoffSum`: `log |det A_n(x)|` is the `n`-th Birkhoff sum of
  `log |det A|` along an orbit of units.
* `MeasureTheory.MeasurePreserving.sum_range_lyapunovExponent_ae_eq_condExp`: the sum of the
  Lyapunov exponents is almost everywhere `E[log |det A| | invariant σ-algebra]`.

## References

* M. Viana, *Lectures on Lyapunov Exponents*, Cambridge Studies in Advanced Mathematics 145,
  Cambridge University Press, 2014, (4.40), p. 56.
* L. Barreira, *Lyapunov Exponents*, Birkhäuser, 2017, Theorem 10.1.8, pp. 207–208.
-/

public section

open Filter MeasureTheory Module Topology ContinuousLinearMap

variable {Ω : Type*} {T : Ω → Ω}

namespace TauCeti

/-- If the factors along the orbit of `x` are invertible, then `log |det A_n(x)|` is the `n`-th
Birkhoff sum of `log |det A|`. -/
theorem log_abs_det_cocycle_eq_birkhoffSum {F : Type*} [AddCommGroup F] [Module ℝ F]
    [TopologicalSpace F] [ContinuousAdd F] {A : Ω → F →L[ℝ] F} {n : ℕ} {x : Ω}
    (hx : ∀ j < n, IsUnit (A (T^[j] x))) :
    Real.log |LinearMap.det ((cocycle A T n x : F →L[ℝ] F) : F →ₗ[ℝ] F)| =
      birkhoffSum T (fun y ↦ Real.log |LinearMap.det (A y : F →ₗ[ℝ] F)|) n x := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hdet {B : F →L[ℝ] F} (hB : IsUnit B) : |LinearMap.det (B : F →ₗ[ℝ] F)| ≠ 0 := by
      have h := (hB.map (toLinearMapRingHom : (F →L[ℝ] F) →+* F →ₗ[ℝ] F)).map LinearMap.det
      rw [toLinearMapRingHom_apply] at h
      exact abs_ne_zero.2 h.ne_zero
    rw [cocycle_succ, birkhoffSum_succ_apply, toLinearMap_mul, map_mul, abs_mul,
      Real.log_mul (hdet (hx n n.lt_succ_self)) (hdet (isUnit_cocycle fun j hj ↦ hx j
        (hj.trans n.lt_succ_self))), ih fun j hj ↦ hx j (hj.trans n.lt_succ_self), add_comm]

end TauCeti

open TauCeti

namespace MeasureTheory.MeasurePreserving

variable [MeasurableSpace Ω] {μ : Measure Ω} {E : Type*} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {A : Ω → E →L[ℝ] E}

/-- **The sum of the Lyapunov exponents.** Let `T` preserve a finite measure and let the
generator `A` be almost everywhere invertible with `log |det A|` integrable. Then the sum of the
`dim E` Lyapunov exponents is almost everywhere the conditional expectation of `log |det A|` on
the σ-algebra of `T`-invariant sets. The integrability holds under the hypotheses of the
Furstenberg–Kesten theorem: since `|det A| = ‖⋀ᵈ A‖` for `d = dim E`, it is the case `k = d`,
`n = 1` of `MeasureTheory.MeasurePreserving.integrable_log_wedgeNorm_cocycle`. -/
theorem sum_range_lyapunovExponent_ae_eq_condExp [IsFiniteMeasure μ]
    (hT : MeasurePreserving T μ μ) (hinv : ∀ᵐ x ∂μ, IsUnit (A x))
    (hdet : Integrable (fun x ↦ Real.log |LinearMap.det (A x : E →ₗ[ℝ] E)|) μ) :
    (fun x ↦ ∑ i ∈ Finset.range (finrank ℝ E), lyapunovExponent A T i x) =ᵐ[μ]
      μ[fun x ↦ Real.log |LinearMap.det (A x : E →ₗ[ℝ] E)| | MeasurableSpace.invariants T] := by
  filter_upwards [hT.ae_tendsto_birkhoffAverage_condExp hdet,
    ae_all_iff.2 fun j ↦ (hT.quasiMeasurePreserving.iterate j).ae hinv] with x hx hunit
  rw [sum_range_lyapunovExponent]
  refine lyapunovSum_eq_of_tendsto (hx.congr fun n ↦ ?_)
  rw [birkhoffAverage, ← log_abs_det_cocycle_eq_birkhoffSum fun j _ ↦ hunit j, wedgeNorm_finrank,
    smul_eq_mul]

end MeasureTheory.MeasurePreserving
