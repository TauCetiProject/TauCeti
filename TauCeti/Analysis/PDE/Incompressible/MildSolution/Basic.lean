/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.PDE.HeatKernel.OffDiagonal
public import TauCeti.Analysis.PDE.HeatKernel.Semigroup
public import TauCeti.Analysis.PDE.Incompressible.OseenKernel.Convolution
import TauCeti.MeasureTheory.Integral.Bochner.Lp

/-!
# Mild solutions of the Navier–Stokes equations

On a finite-dimensional real inner product space `E`, a mild solution of the Navier–Stokes
equations with viscosity `ν` and initial datum `u₀` is a solution of the integral equation

`u(t) = e^{νtΔ} u₀ - ∫₀ᵗ e^{ν(t-s)Δ} ℙ div (u ⊗ u)(s) ds`.

The operator `e^{tΔ} ℙ div` is convolution with the Oseen kernel
(`TauCeti.oseenConvolutionL`), and `u ⊗ u` is the matrix field with
`(u ⊗ u)(x) h = ⟪u(x), h⟫ u(x)`. For `u(s) ∈ Lʳ`, Hölder's inequality puts this field in `Lᵖ`,
where `1/p = 2/r`. This file defines the tensor product, the bilinear Duhamel term and mild
solutions with values in `Lʳ`.

## Main declarations

* `TauCeti.tensorLpL`: the tensor product `(u, v) ↦ u ⊗ v` from `Lʳ × Lʳ` to `Lᵖ`.
* `TauCeti.oseenDuhamel`: the bilinear Duhamel term
  `∫₀ᵗ e^{ν(t-s)Δ} ℙ div (u(s) ⊗ v(s)) ds` as a Bochner integral in `L^q`.
* `TauCeti.oseenDuhamel_ae_eq`: the Duhamel terms computed in two exponents agree.
* `TauCeti.IsNavierStokesMildSolution`: mild solutions on `[0, T]` with values in `Lʳ`.
* `TauCeti.isNavierStokesMildSolution_iff_eq_sub_oseenDuhamel`: if `ν > 0` and the exponent of the
  datum is at most `r`, the integral equation is an equation in `Lʳ`.

## References

* P. G. Lemarié-Rieusset, *The Navier–Stokes Problem in the 21st Century*, 2nd ed., CRC Press,
  2023, Theorem 7.5.
-/

public section

noncomputable section

namespace TauCeti

open InnerProductSpace MeasureTheory Set
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {p q q' r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
  [Fact (1 ≤ q')] [Fact (1 ≤ r)] [ENNReal.HolderTriple r r p]

variable (p) in
/-- The tensor product of two vector fields, `(u ⊗ v)(x) h = ⟪v(x), h⟫ u(x)`, as a continuous
bilinear map from `Lʳ × Lʳ` to `Lᵖ`, where `1/p = 2/r`. -/
def tensorLpL : Lp E r (volume : Measure E) →L[ℝ] Lp E r (volume : Measure E) →L[ℝ]
    Lp (E →L[ℝ] E) p (volume : Measure E) :=
  (rankOne ℝ : E →L[ℝ] E →L[ℝ] E →L[ℝ] E).holderL volume r r p

/-- The tensor product is represented by the pointwise rank-one fields. -/
theorem coeFn_tensorLpL (u v : Lp E r (volume : Measure E)) :
    tensorLpL p u v =ᵐ[volume] fun x ↦ rankOne ℝ (u x) (v x) :=
  ContinuousLinearMap.coeFn_holder _ u v

omit [Fact (1 ≤ p)] in
/-- Hölder's inequality for a bilinear map of norm at most one. The spaces are variables because
instance search does not find the norm on the bilinear maps `E × E → (E →L[ℝ] E)`. -/
private theorem norm_holder_le {X V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (B : X →L[ℝ] X →L[ℝ] V)
    (hB : ∀ x y, ‖B x y‖ ≤ ‖x‖ * ‖y‖) (f g : Lp X r (volume : Measure E)) :
    ‖B.holder p f g‖ ≤ ‖f‖ * ‖g‖ := by
  refine (B.norm_holder_apply_apply_le f g).trans ?_
  gcongr
  exact mul_le_of_le_one_left (norm_nonneg f)
    (B.opNorm_le_bound₂ zero_le_one fun x y ↦ by simpa only [one_mul] using hB x y)

/-- Hölder's inequality for the tensor product: `‖u ⊗ v‖_p ≤ ‖u‖_r ‖v‖_r` with `1/p = 2/r`. -/
theorem norm_tensorLpL_le (u v : Lp E r (volume : Measure E)) :
    ‖tensorLpL p u v‖ ≤ ‖u‖ * ‖v‖ :=
  norm_holder_le (V := E →L[ℝ] E) _ (fun x y ↦ (norm_rankOne x y).le) u v

/-- **The bilinear Duhamel term** `∫₀ᵗ e^{ν(t-s)Δ} ℙ div (u(s) ⊗ v(s)) ds` of two time-dependent
vector fields with values in `Lʳ`. It is a Bochner integral in `L^q`, where `p ≤ q` and
`1/p = 2/r`; it is `0` if the integral does not converge. -/
def oseenDuhamel (hpq : p ≤ q) (ν : ℝ) (u v : ℝ → Lp E r (volume : Measure E)) (t : ℝ) :
    Lp E q (volume : Measure E) :=
  ∫ s in 0..t, oseenConvolutionL hpq (ν * (t - s)) (tensorLpL p (u s) (v s))

/-- The defining formula of the Duhamel term. -/
theorem oseenDuhamel_def (hpq : p ≤ q) (ν : ℝ) (u v : ℝ → Lp E r (volume : Measure E)) (t : ℝ) :
    oseenDuhamel hpq ν u v t =
      ∫ s in 0..t, oseenConvolutionL hpq (ν * (t - s)) (tensorLpL p (u s) (v s)) :=
  (rfl)

/-- The Duhamel term vanishes at time `0`. -/
@[simp]
theorem oseenDuhamel_zero (hpq : p ≤ q) (ν : ℝ) (u v : ℝ → Lp E r (volume : Measure E)) :
    oseenDuhamel hpq ν u v 0 = 0 :=
  intervalIntegral.integral_same

/-- **The Duhamel term does not depend on the exponent.** If the integral defining the Duhamel term
converges in `L^q` and in `L^q'`, then the two integrals agree almost everywhere. -/
theorem oseenDuhamel_ae_eq (hpq : p ≤ q) (hpq' : p ≤ q') {ν t : ℝ} (ht : 0 ≤ t)
    {u v : ℝ → Lp E r (volume : Measure E)}
    (h : IntervalIntegrable (fun s ↦ oseenConvolutionL hpq (ν * (t - s))
      (tensorLpL p (u s) (v s))) volume 0 t)
    (h' : IntervalIntegrable (fun s ↦ oseenConvolutionL hpq' (ν * (t - s))
      (tensorLpL p (u s) (v s))) volume 0 t) :
    oseenDuhamel hpq ν u v t =ᵐ[volume] oseenDuhamel hpq' ν u v t := by
  rw [oseenDuhamel, oseenDuhamel, intervalIntegral.integral_of_le ht,
    intervalIntegral.integral_of_le ht]
  refine h.1.coeFn_integral_Lp_ae_eq h'.1 (.of_forall fun s ↦ ?_)
  rcases lt_or_ge 0 (ν * (t - s)) with hs | hs
  · exact (coeFn_oseenConvolutionL hpq hs _).trans (coeFn_oseenConvolutionL hpq' hs _).symm
  · rw [oseenConvolutionL_of_nonpos hpq hs, oseenConvolutionL_of_nonpos hpq' hs]
    exact (Lp.coeFn_zero E q volume).trans (Lp.coeFn_zero E q' volume).symm

variable {p₀ : ℝ≥0∞} [Fact (1 ≤ p₀)]

variable (p) in
/-- **Mild solutions of the Navier–Stokes equations.** Let `1/p = 2/r` and `p₀ < ∞`. The path
`u` with values in `Lʳ` is a mild solution on `[0, T]` with viscosity `ν` and initial datum
`u₀ ∈ L^p₀` if, for every `t ∈ (0, T]`,
`u(t) = e^{νtΔ} u₀ - ∫₀ᵗ e^{ν(t-s)Δ} ℙ div (u ⊗ u)(s) ds` almost everywhere. The integral is
`TauCeti.oseenDuhamel` in `Lʳ`, where `u ⊗ u` takes values in `Lᵖ`. The exponent `p₀` of the datum
is independent of `p = r/2`: for data in `L^d`, where `d` is the dimension of `E`, the two agree
only if `r = 2d`. Regularity in time, which ensures that the integral converges, is not part of the
definition; each theorem about mild solutions states the class it uses. -/
def IsNavierStokesMildSolution (hp₀ : p₀ ≠ ∞) (ν T : ℝ) (u₀ : Lp E p₀ (volume : Measure E))
    (u : ℝ → Lp E r (volume : Measure E)) : Prop :=
  ∀ t ∈ Ioc 0 T, u t =ᵐ[volume]
    ⇑((heatSemigroup hp₀).realOperator (ν * t) u₀) -
      ⇑(oseenDuhamel (ENNReal.HolderTriple.le r r p) ν u u t)

/-- The defining property of a mild solution. -/
theorem isNavierStokesMildSolution_iff (hp₀ : p₀ ≠ ∞) {ν T : ℝ}
    {u₀ : Lp E p₀ (volume : Measure E)} {u : ℝ → Lp E r (volume : Measure E)} :
    IsNavierStokesMildSolution p hp₀ ν T u₀ u ↔ ∀ t ∈ Ioc 0 T, u t =ᵐ[volume]
      ⇑((heatSemigroup hp₀).realOperator (ν * t) u₀) -
        ⇑(oseenDuhamel (ENNReal.HolderTriple.le r r p) ν u u t) :=
  .rfl

/-- Adding the Duhamel term to a mild solution recovers the heat evolution of its initial datum
as a spatial almost-everywhere identity, for arbitrary initial and solution exponents. -/
theorem IsNavierStokesMildSolution.add_oseenDuhamel_ae_eq {hp₀ : p₀ ≠ ∞} {ν T : ℝ}
    {u₀ : Lp E p₀ (volume : Measure E)} {u : ℝ → Lp E r (volume : Measure E)}
    (hu : IsNavierStokesMildSolution p hp₀ ν T u₀ u) {t : ℝ} (ht : t ∈ Ioc 0 T) :
    ⇑(u t + oseenDuhamel (ENNReal.HolderTriple.le r r p) ν u u t) =ᵐ[volume]
      ⇑((heatSemigroup hp₀).realOperator (ν * t) u₀) := by
  filter_upwards [(isNavierStokesMildSolution_iff hp₀).1 hu t ht,
    Lp.coeFn_add (u t) (oseenDuhamel (ENNReal.HolderTriple.le r r p) ν u u t)] with x hx hsum
  rw [hsum]
  exact eq_sub_iff_add_eq.mp hx

/-- **The integral equation in `Lʳ`.** Let `ν > 0`, `p₀ < ∞` and `p₀ ≤ r`. The heat flow of
`u₀ ∈ L^p₀` then takes values in `Lʳ` at positive times (`TauCeti.heatConvolutionL`), and `u` is a
mild solution if and only if `u(t) = e^{νtΔ} u₀ - ∫₀ᵗ e^{ν(t-s)Δ} ℙ div (u ⊗ u)(s) ds` in `Lʳ` for
every `t ∈ (0, T]`. -/
theorem isNavierStokesMildSolution_iff_eq_sub_oseenDuhamel (hp₀ : p₀ ≠ ∞) (hp₀r : p₀ ≤ r)
    {ν T : ℝ} (hν : 0 < ν) {u₀ : Lp E p₀ (volume : Measure E)}
    {u : ℝ → Lp E r (volume : Measure E)} :
    IsNavierStokesMildSolution p hp₀ ν T u₀ u ↔ ∀ t ∈ Ioc 0 T,
      u t = heatConvolutionL hp₀r (ν * t) u₀ -
        oseenDuhamel (ENNReal.HolderTriple.le r r p) ν u u t := by
  rw [isNavierStokesMildSolution_iff]
  refine forall₂_congr fun t ht ↦ ?_
  have hfree := heatConvolutionL_ae_eq_realOperator hp₀ hp₀r (mul_pos hν ht.1) u₀
  rw [Lp.ext_iff]
  constructor <;> intro h
  · exact h.trans ((hfree.symm.sub .rfl).trans (Lp.coeFn_sub _ _).symm)
  · exact h.trans ((Lp.coeFn_sub _ _).trans (hfree.sub .rfl))

/-- The restriction of a mild solution to a shorter time interval is a mild solution. -/
theorem IsNavierStokesMildSolution.mono {hp₀ : p₀ ≠ ∞} {ν T T' : ℝ}
    {u₀ : Lp E p₀ (volume : Measure E)} {u : ℝ → Lp E r (volume : Measure E)}
    (hu : IsNavierStokesMildSolution p hp₀ ν T u₀ u) (hT : T' ≤ T) :
    IsNavierStokesMildSolution p hp₀ ν T' u₀ u :=
  fun t ht ↦ hu t ⟨ht.1, ht.2.trans hT⟩

end TauCeti
