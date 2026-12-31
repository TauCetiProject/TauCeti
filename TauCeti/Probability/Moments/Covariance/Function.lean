/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lp.Operator.Integral.Kernel.Basic
public import TauCeti.Probability.Moments.CenteredCovariance
import TauCeti.LinearAlgebra.Matrix.PosSemidef
import TauCeti.MeasureTheory.Function.Lp.Curry
import TauCeti.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Integral.Bochner.Lp
import TauCeti.Probability.Moments.Covariance.InfiniteMeasure

/-!
# The covariance function of a random field

The covariance function of a real random field `U : Ω → T → ℝ` is
`c(x, y) = E[(U(x) - m(x)) (U(y) - m(y))]` with `m(x) = E U(x)`, that is, the covariance of the
random variables `U(x)` and `U(y)`.

Let `μT` be an s-finite measure on `T`, let the sample measure be finite, and let the field be
jointly almost everywhere strongly measurable and represent a random element `u` of `L²(μT)` with
finite second moment. Then `c` is square integrable on `T × T`, and the covariance operator of `u`
(`TauCeti.centeredCovariance`) is the integral operator with kernel `c`:
`⟪C f, g⟫ = ∫ g(x) ∫ c(x, y) f(y) dy dx`. Separability of `L²(μT)` is not needed.

## Main definitions

* `TauCeti.covarianceFunction P U`: the covariance function of the field `U` under `P`.

## Main results

* `TauCeti.covarianceFunction_def`, `TauCeti.covarianceFunction_eq_integral`: the covariance
  function as a covariance and as an integral.
* `TauCeti.covarianceFunction_comm`, `TauCeti.covarianceFunction_self`,
  `TauCeti.covarianceFunction_const`, `TauCeti.posSemidef_covarianceFunction`: symmetry, the
  variance on the diagonal, the value zero for a deterministic field, and positive semidefiniteness.
* `TauCeti.memLp_covarianceFunction`: the covariance function of a field that represents a
  square-integrable random element of `L²(μT)` is in `L²(μT ⊗ μT)`, for every s-finite sample
  measure.
* `TauCeti.isKernelOperatorL2_centeredCovariance`: the covariance operator is the integral operator
  of the covariance function; `TauCeti.inner_centeredCovariance_eq_integral_covarianceFunction` is
  the bilinear form.

## Implementation notes

The centered field `W(ω, x) = U(ω, x) - m(x)` is square integrable on `Ω × T`. Its integral operator
`L²(μT) → L²(P)` sends `f` to `⟪f, u - E u⟫`, and the integral operator `L²(P) → L²(μT)` of the
transposed kernel sends `h` to `E h (u - E u)`. The covariance operator is their composition, whose
kernel is `∫ W(ω, x) W(ω, y) dP(ω) = c(x, y)`.

The Bochner mean of `u` in `L²(μT)` agrees with the pointwise mean `m` almost everywhere, by
`MeasureTheory.Integrable.coeFn_integral_Lp`.

## References

* G. J. Lord, C. E. Powell and T. Shardlow, *An Introduction to Computational Stochastic PDEs*,
  Cambridge University Press, 2014, proof of Theorem 5.28, p. 202, and (7.40), p. 293.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace TauCeti

variable {Ω T : Type*} [MeasurableSpace Ω]

/-- The **covariance function** `c(x, y) = cov(U(x), U(y))` of a real random field `U` on `T`. -/
def covarianceFunction (P : Measure Ω) (U : Ω → T → ℝ) (x y : T) : ℝ :=
  cov[fun ω ↦ U ω x, fun ω ↦ U ω y; P]

theorem covarianceFunction_def (P : Measure Ω) (U : Ω → T → ℝ) (x y : T) :
    covarianceFunction P U x y = cov[fun ω ↦ U ω x, fun ω ↦ U ω y; P] :=
  (rfl)

/-- The covariance function as an integral, `c(x, y) = E[(U(x) - E U(x)) (U(y) - E U(y))]`. -/
theorem covarianceFunction_eq_integral (P : Measure Ω) (U : Ω → T → ℝ) (x y : T) :
    covarianceFunction P U x y =
      ∫ ω, (U ω x - ∫ ω', U ω' x ∂P) * (U ω y - ∫ ω', U ω' y ∂P) ∂P := by
  rw [covarianceFunction_def, covariance]

/-- The covariance function is symmetric. -/
theorem covarianceFunction_comm (P : Measure Ω) (U : Ω → T → ℝ) (x y : T) :
    covarianceFunction P U x y = covarianceFunction P U y x := by
  rw [covarianceFunction_def, covarianceFunction_def, covariance_comm]

/-- On the diagonal the covariance function is the variance. -/
theorem covarianceFunction_self {P : Measure Ω} {U : Ω → T → ℝ} {x : T}
    (hU : AEMeasurable (fun ω ↦ U ω x) P) :
    covarianceFunction P U x x = Var[fun ω ↦ U ω x; P] := by
  rw [covarianceFunction_def, covariance_self hU]

/-- The covariance function of a deterministic field under a probability measure is zero. -/
@[simp]
theorem covarianceFunction_const (P : Measure Ω) [IsProbabilityMeasure P] (m : T → ℝ) :
    covarianceFunction P (fun _ ↦ m) = 0 := by
  ext x y
  simp [covarianceFunction_def]

/-- The covariance function of a field with square-integrable values is positive semidefinite. -/
theorem posSemidef_covarianceFunction {P : Measure Ω} [IsFiniteMeasure P] {U : Ω → T → ℝ}
    (hU : ∀ x, MemLp (fun ω ↦ U ω x) 2 P) : Matrix.PosSemidef (covarianceFunction P U) :=
  Matrix.posSemidef_iff_forall_posSemidef_submatrix.2 fun _ v ↦
    posSemidef_covariance fun i ↦ hU (v i)

variable [MeasurableSpace T] {P : Measure Ω} {μT : Measure T} [SFinite μT]
  {U : Ω → T → ℝ} {u : Ω → Lp ℝ 2 μT}

/-- The class `u - E u` is represented by the field `U(x) - E U(x)`. -/
private theorem ae_coeFn_sub_integral_ae_eq [SFinite P]
    (hU : AEStronglyMeasurable (Function.uncurry U) (P.prod μT)) (hu : Integrable u P)
    (hUu : ∀ᵐ ω ∂P, u ω =ᵐ[μT] U ω) :
    ∀ᵐ ω ∂P, ⇑(u ω - ∫ ω', u ω' ∂P) =ᵐ[μT] fun x ↦ U ω x - ∫ ω', U ω' x ∂P := by
  filter_upwards [hUu] with ω hω
  filter_upwards [Lp.coeFn_sub (u ω) (∫ ω', u ω' ∂P), hω, hu.coeFn_integral_Lp hU hUu]
    with x h₁ h₂ h₃
  rw [h₁, Pi.sub_apply, h₂, h₃]

/-- The centered field is square integrable on `Ω × T`. -/
private theorem memLp_sub_integral_prod [IsFiniteMeasure P]
    (hU : AEStronglyMeasurable (Function.uncurry U) (P.prod μT)) (hu : MemLp u 2 P)
    (hUu : ∀ᵐ ω ∂P, u ω =ᵐ[μT] U ω) :
    MemLp (fun p : Ω × T ↦ U p.1 p.2 - ∫ ω, U ω p.2 ∂P) 2 (P.prod μT) :=
  hu.sub_integral.memLp_prod_of_ae_ae_eq (hU.sub hU.prod_swap.integral_prod_right'.comp_snd)
    (ae_coeFn_sub_integral_ae_eq hU (hu.integrable one_le_two) hUu)

/-- **The covariance function is square integrable.** If the field `U` represents a
square-integrable random element `u` of `L²(μT)`, then its covariance function is in
`L²(μT ⊗ μT)`. This holds for every s-finite measure `P`. -/
theorem memLp_covarianceFunction [SFinite P]
    (hU : AEStronglyMeasurable (Function.uncurry U) (P.prod μT)) (hu : MemLp u 2 P)
    (hUu : ∀ᵐ ω ∂P, u ω =ᵐ[μT] U ω) :
    MemLp (Function.uncurry (covarianceFunction P U)) 2 (μT.prod μT) := by
  have hc : Function.uncurry (covarianceFunction P U) = fun p : T × T ↦
      ∫ ω, (U ω p.1 - ∫ ω', U ω' p.1 ∂P) * (U ω p.2 - ∫ ω', U ω' p.2 ∂P) ∂P :=
    funext fun p ↦ covarianceFunction_eq_integral P U p.1 p.2
  have hswap := Measure.measurePreserving_swap (μ := μT) (ν := P)
  by_cases hP : IsFiniteMeasure P
  · have hW := memLp_sub_integral_prod hU hu hUu
    rw [hc]
    exact memLp_integral_mul_kernel (hW.comp_measurePreserving hswap) hW
  have hV := hu.memLp_prod_of_ae_ae_eq hU hUu
  have hV' := hV.comp_measurePreserving hswap
  have hW := hU.sub hU.prod_swap.integral_prod_right'.comp_snd
  refine (memLp_integral_mul_kernel hV' hV).mono ?_ ?_
  · rw [hc]
    exact aestronglyMeasurable_integral_mul_kernel (hW.comp_measurePreserving hswap) hW
  · filter_upwards [Measure.quasiMeasurePreserving_fst.ae hV'.ae_memLp_prod_right,
      Measure.quasiMeasurePreserving_snd.ae hV'.ae_memLp_prod_right] with p h₁ h₂
    exact abs_covariance_le_abs_integral_mul_of_not_isFiniteMeasure hP h₁ h₂

variable [IsFiniteMeasure P] [MeasurableSpace (Lp ℝ 2 μT)] [BorelSpace (Lp ℝ 2 μT)]

/-- **The covariance operator is an integral operator.** If the field `U` represents a
square-integrable random element `u` of `L²(μT)`, then the covariance operator of `u` is the
integral operator whose kernel is the covariance function of `U`. -/
theorem isKernelOperatorL2_centeredCovariance
    (hU : AEStronglyMeasurable (Function.uncurry U) (P.prod μT)) (hu : MemLp u 2 P)
    (hUu : ∀ᵐ ω ∂P, u ω =ᵐ[μT] U ω) :
    IsKernelOperatorL2 (centeredCovariance P u) (Function.uncurry (covarianceFunction P U)) := by
  have hW := memLp_sub_integral_prod hU hu hUu
  have hW' := hW.comp_measurePreserving (Measure.measurePreserving_swap (μ := μT) (ν := P))
  have hu₁ := hu.integrable one_le_two
  have hv := ae_coeFn_sub_integral_ae_eq hU hu₁ hUu
  convert isKernelOperatorL2_integralOperatorL2_toLp_comp hW' hW using 1
  · ext1 f
    refine Lp.ext ?_
    -- the inner operator sends `f` to `ω ↦ ⟪f, u ω - E u⟫`
    have hinner : ∀ᵐ ω ∂P, integralOperatorL2 P μT (hW.toLp _) f ω =
        ⟪f, u ω - ∫ ω', u ω' ∂P⟫ := by
      filter_upwards
        [isKernelOperatorL2_def.1 (isKernelOperatorL2_integralOperatorL2_toLp hW) f, hv]
        with ω h₁ h₂
      rw [h₁, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [h₂] with y hy
      rw [hy, real_inner_eq_re_inner, RCLike.inner_apply]
      simp
    have hv₂ := hu.sub_integral
    have hm := hv₂.aestronglyMeasurable
    have hint : Integrable (fun ω ↦ ⟪f, u ω - ∫ ω', u ω' ∂P⟫ • (u ω - ∫ ω', u ω' ∂P)) P :=
      memLp_one_iff_integrable.1 ((hv₂.const_inner (𝕜 := ℝ) f).smul (p := 2) (q := 2) hv₂)
    have hid := hm.aestronglyMeasurable_id_map
    have hid' : AEStronglyMeasurable (fun y ↦ ⟪f, y⟫ • y)
        (P.map fun ω ↦ u ω - ∫ ω', u ω' ∂P) := by
      simpa only [id] using hid.const_inner.fun_smul hid
    rw [centeredCovariance_def, covarianceOperator_apply
        ((memLp_map_measure_iff hid hm.aemeasurable).2 hv₂),
      integral_map hm.aemeasurable hid', ContinuousLinearMap.comp_apply]
    refine (hint.coeFn_integral_Lp
      (X := fun ω x ↦ ⟪f, u ω - ∫ ω', u ω' ∂P⟫ * (U ω x - ∫ ω', U ω' x ∂P)) ?_ ?_).trans ?_
    · exact hm.const_inner.comp_fst.mul hW.aestronglyMeasurable
    · filter_upwards [hv] with ω hω
      filter_upwards [Lp.coeFn_smul ⟪f, u ω - ∫ ω', u ω' ∂P⟫ (u ω - ∫ ω', u ω' ∂P), hω]
        with x h₁ h₂
      rw [h₁, Pi.smul_apply, h₂, smul_eq_mul]
    · refine .trans (.of_forall fun x ↦ ?_)
        (isKernelOperatorL2_def.1 (isKernelOperatorL2_integralOperatorL2_toLp hW') _).symm
      refine integral_congr_ae ?_
      filter_upwards [hinner] with ω hω
      rw [hω, mul_comm]
      simp
  · ext p
    exact covarianceFunction_eq_integral P U p.1 p.2

/-- The bilinear form of the covariance operator in terms of the covariance function,
`⟪C f, g⟫ = ∫ g(x) ∫ c(x, y) f(y) dy dx`. -/
theorem inner_centeredCovariance_eq_integral_covarianceFunction
    (hU : AEStronglyMeasurable (Function.uncurry U) (P.prod μT)) (hu : MemLp u 2 P)
    (hUu : ∀ᵐ ω ∂P, u ω =ᵐ[μT] U ω) (f g : Lp ℝ 2 μT) :
    ⟪centeredCovariance P u f, g⟫ =
      ∫ x, g x * ∫ y, covarianceFunction P U x y * f y ∂μT ∂μT := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [isKernelOperatorL2_def.1 (isKernelOperatorL2_centeredCovariance hU hu hUu) f]
    with x hx
  rw [hx]
  simp

end TauCeti

end
