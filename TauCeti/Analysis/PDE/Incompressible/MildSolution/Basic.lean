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
public import TauCeti.Analysis.PDE.Incompressible.Tensor
import TauCeti.Analysis.ODE.WeaklySingular.Lp
import TauCeti.MeasureTheory.Integral.Bochner.Lp

/-!
# Mild solutions of the Navier–Stokes equations

On a finite-dimensional real inner product space `E`, a mild solution of the Navier–Stokes
equations with viscosity `ν` and initial datum `u₀` is a solution of the integral equation

`u(t) = e^{νtΔ} u₀ - ∫₀ᵗ e^{ν(t-s)Δ} ℙ div (u ⊗ u)(s) ds`.

The operator `e^{tΔ} ℙ div` is convolution with the Oseen kernel
(`TauCeti.oseenConvolutionL`), and `u ⊗ u` is the matrix field with
`(u ⊗ u)(x) h = ⟪u(x), h⟫ u(x)`. For `u(s) ∈ Lʳ`, Hölder's inequality puts this field in `Lᵖ`,
where `1/p = 2/r` (`TauCeti.tensorLpL`). This file defines the bilinear Duhamel term and mild
solutions with values in `Lʳ`.

## Main declarations

* `TauCeti.oseenDuhamel`: the bilinear Duhamel term
  `∫₀ᵗ e^{ν(t-s)Δ} ℙ div (u(s) ⊗ v(s)) ds` as a Bochner integral in `L^q`.
* `TauCeti.oseenDuhamel_ae_eq`: the Duhamel terms computed in two exponents agree; more generally
  `TauCeti.integral_oseenConvolutionL_ae_eq` compares Duhamel integrals of almost everywhere equal
  forces in different spaces.
* `TauCeti.IsNavierStokesMildSolution`: mild solutions on `[0, T]` with values in `Lʳ`.
* `TauCeti.isNavierStokesMildSolution_iff_eq_sub_oseenDuhamel`: if `ν > 0` and the exponent of the
  datum is at most `r`, the integral equation is an equation in `Lʳ`.
* `TauCeti.IsNavierStokesMildSolutionAE`: the same notion with the integral equation imposed at
  almost every time, for classes such as `L^q(0, T; Lʳ)`. It depends only on the class of `u` for
  almost everywhere equality on `(0, T)` (`TauCeti.IsNavierStokesMildSolutionAE.congr_ae`).

## References

* P. G. Lemarié-Rieusset, *The Navier–Stokes Problem in the 21st Century*, 2nd ed., CRC Press,
  2023, Theorem 7.5.
-/

public section

noncomputable section

namespace TauCeti

open Filter InnerProductSpace MeasureTheory Set
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {p q q' r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
  [Fact (1 ≤ q')] [Fact (1 ≤ r)] [ENNReal.HolderTriple r r p]

omit [Fact (1 ≤ r)] [ENNReal.HolderTriple r r p] in
/-- For `ν > 0` and `q < ∞`, the operator `e^{νtΔ} ℙ div` from `Lᵖ` to `L^q` is strongly continuous
in `t > 0`. -/
theorem continuousOn_oseenConvolutionL_mul_apply (hpq : p ≤ q) (hq : q ≠ ∞) {ν : ℝ} (hν : 0 < ν)
    (F : Lp (E →L[ℝ] E) p (volume : Measure E)) :
    ContinuousOn (fun t ↦ oseenConvolutionL hpq (ν * t) F) (Ioi 0) :=
  ((continuousOn_oseenConvolutionL hpq hq).comp (by fun_prop) fun _ ht ↦
    mul_pos hν ht).clm_apply continuousOn_const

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

/-- The Duhamel term at time `t` depends only on the two paths on `[0,t]`. -/
theorem oseenDuhamel_congr (hpq : p ≤ q) {ν t : ℝ} (ht : 0 ≤ t)
    {u u' v v' : ℝ → Lp E r (volume : Measure E)}
    (hu : EqOn u u' (Icc 0 t)) (hv : EqOn v v' (Icc 0 t)) :
    oseenDuhamel hpq ν u v t = oseenDuhamel hpq ν u' v' t := by
  simp only [oseenDuhamel_def]
  exact intervalIntegral.integral_congr fun s hs ↦ by
    rw [hu (uIcc_of_le ht ▸ hs), hv (uIcc_of_le ht ▸ hs)]

/-- The Duhamel term vanishes at time `0`. -/
@[simp]
theorem oseenDuhamel_zero (hpq : p ≤ q) (ν : ℝ) (u v : ℝ → Lp E r (volume : Measure E)) :
    oseenDuhamel hpq ν u v 0 = 0 :=
  intervalIntegral.integral_same

/-- **Duhamel integrals of almost everywhere equal forces agree.** Let `p ≤ q` and `p' ≤ q'`, and
let `F` and `G` be paths in `Lᵖ` and in `L^{p'}` with `F s = G s` almost everywhere in space for
every `s`. If the integrals `∫₀ᵗ e^{ν(t-s)Δ} ℙ div F(s) ds` in `L^q` and
`∫₀ᵗ e^{ν(t-s)Δ} ℙ div G(s) ds` in `L^{q'}` converge, then they agree almost everywhere. -/
theorem integral_oseenConvolutionL_ae_eq {p' : ℝ≥0∞} [Fact (1 ≤ p')] (hpq : p ≤ q)
    (hpq' : p' ≤ q') {ν t : ℝ} (ht : 0 ≤ t) {F : ℝ → Lp (E →L[ℝ] E) p (volume : Measure E)}
    {G : ℝ → Lp (E →L[ℝ] E) p' (volume : Measure E)} (hFG : ∀ s, ⇑(F s) =ᵐ[volume] ⇑(G s))
    (h : IntervalIntegrable (fun s ↦ oseenConvolutionL hpq (ν * (t - s)) (F s)) volume 0 t)
    (h' : IntervalIntegrable (fun s ↦ oseenConvolutionL hpq' (ν * (t - s)) (G s)) volume 0 t) :
    ⇑(∫ s in 0..t, oseenConvolutionL hpq (ν * (t - s)) (F s) : Lp E q (volume : Measure E))
      =ᵐ[volume] ⇑(∫ s in 0..t, oseenConvolutionL hpq' (ν * (t - s)) (G s) :
        Lp E q' (volume : Measure E)) := by
  rw [intervalIntegral.integral_of_le ht, intervalIntegral.integral_of_le ht]
  refine h.1.coeFn_integral_Lp_ae_eq h'.1 (.of_forall fun s ↦ ?_)
  rcases lt_or_ge 0 (ν * (t - s)) with hs | hs
  · refine (coeFn_oseenConvolutionL hpq hs _).trans
      (EventuallyEq.trans (.of_eq ?_) (coeFn_oseenConvolutionL hpq' hs _).symm)
    exact convolution_congr _ .rfl (hFG s)
  · rw [oseenConvolutionL_of_nonpos hpq hs, oseenConvolutionL_of_nonpos hpq' hs]
    exact (Lp.coeFn_zero E q volume).trans (Lp.coeFn_zero E q' volume).symm

/-- **The Duhamel term does not depend on the exponent.** If the integral defining the Duhamel term
converges in `L^q` and in `L^q'`, then the two integrals agree almost everywhere. -/
theorem oseenDuhamel_ae_eq (hpq : p ≤ q) (hpq' : p ≤ q') {ν t : ℝ} (ht : 0 ≤ t)
    {u v : ℝ → Lp E r (volume : Measure E)}
    (h : IntervalIntegrable (fun s ↦ oseenConvolutionL hpq (ν * (t - s))
      (tensorLpL p (u s) (v s))) volume 0 t)
    (h' : IntervalIntegrable (fun s ↦ oseenConvolutionL hpq' (ν * (t - s))
      (tensorLpL p (u s) (v s))) volume 0 t) :
    oseenDuhamel hpq ν u v t =ᵐ[volume] oseenDuhamel hpq' ν u v t :=
  integral_oseenConvolutionL_ae_eq hpq hpq' ht (fun _ ↦ .rfl) h h'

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

/-- For `ν, t > 0` and `p₀ ≤ r`, an element of `Lʳ` agrees almost everywhere with
`e^{νtΔ} u₀ - D` if and only if it is equal to it in `Lʳ`. -/
private theorem ae_eq_realOperator_sub_iff (hp₀ : p₀ ≠ ∞) (hp₀r : p₀ ≤ r) {τ : ℝ} (hτ : 0 < τ)
    {u₀ : Lp E p₀ (volume : Measure E)} {v D : Lp E r (volume : Measure E)} :
    v =ᵐ[volume] ⇑((heatSemigroup hp₀).realOperator τ u₀) - ⇑D ↔
      v = heatConvolutionL hp₀r τ u₀ - D := by
  have hfree := heatConvolutionL_ae_eq_realOperator hp₀ hp₀r hτ u₀
  rw [Lp.ext_iff]
  constructor <;> intro h
  · exact h.trans ((hfree.symm.sub .rfl).trans (Lp.coeFn_sub _ _).symm)
  · exact h.trans ((Lp.coeFn_sub _ _).trans (hfree.sub .rfl))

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
  exact forall₂_congr fun t ht ↦ ae_eq_realOperator_sub_iff hp₀ hp₀r (mul_pos hν ht.1)

/-- When the initial datum and the solution have the same finite exponent, the mild
equation is an equality in that space with the heat semigroup acting on the datum. -/
theorem isNavierStokesMildSolution_iff_eq_realOperator_sub_oseenDuhamel
    {ν T : ℝ} {a : Lp E r (volume : Measure E)}
    {u : ℝ → Lp E r (volume : Measure E)} (hr : r ≠ ∞) (hν : 0 < ν) :
    IsNavierStokesMildSolution p hr ν T a u ↔ ∀ t ∈ Ioc 0 T,
      u t = (heatSemigroup hr).realOperator (ν * t) a -
        oseenDuhamel (ENNReal.HolderTriple.le r r p) ν u u t := by
  rw [isNavierStokesMildSolution_iff_eq_sub_oseenDuhamel hr le_rfl hν]
  refine forall₂_congr fun t ht ↦ ?_
  rw [show heatConvolutionL (le_refl r) (ν * t) a = (heatSemigroup hr).realOperator (ν * t) a from
    Lp.ext (heatConvolutionL_ae_eq_realOperator hr le_rfl (mul_pos hν ht.1) a)]

/-- The restriction of a mild solution to a shorter time interval is a mild solution. -/
theorem IsNavierStokesMildSolution.mono {hp₀ : p₀ ≠ ∞} {ν T T' : ℝ}
    {u₀ : Lp E p₀ (volume : Measure E)} {u : ℝ → Lp E r (volume : Measure E)}
    (hu : IsNavierStokesMildSolution p hp₀ ν T u₀ u) (hT : T' ≤ T) :
    IsNavierStokesMildSolution p hp₀ ν T' u₀ u :=
  fun t ht ↦ hu t ⟨ht.1, ht.2.trans hT⟩

/-! ### Mild solutions at almost every time -/

variable (p) in
/-- **Mild solutions of the Navier–Stokes equations at almost every time.** This is
`TauCeti.IsNavierStokesMildSolution` with the integral equation imposed for almost every
`t ∈ (0, T)`. It suits classes such as `L^q(0, T; Lʳ)`, whose elements are defined only for almost
every time, and in which the Duhamel integral need not converge at every time. The property is
invariant under modification of `u` on a null set of times. -/
def IsNavierStokesMildSolutionAE (hp₀ : p₀ ≠ ∞) (ν T : ℝ) (u₀ : Lp E p₀ (volume : Measure E))
    (u : ℝ → Lp E r (volume : Measure E)) : Prop :=
  ∀ᵐ t ∂volume.restrict (Ioo 0 T), u t =ᵐ[volume]
    ⇑((heatSemigroup hp₀).realOperator (ν * t) u₀) -
      ⇑(oseenDuhamel (ENNReal.HolderTriple.le r r p) ν u u t)

/-- The defining property of a mild solution at almost every time. -/
theorem isNavierStokesMildSolutionAE_iff (hp₀ : p₀ ≠ ∞) {ν T : ℝ}
    {u₀ : Lp E p₀ (volume : Measure E)} {u : ℝ → Lp E r (volume : Measure E)} :
    IsNavierStokesMildSolutionAE p hp₀ ν T u₀ u ↔
      ∀ᵐ t ∂volume.restrict (Ioo 0 T), u t =ᵐ[volume]
        ⇑((heatSemigroup hp₀).realOperator (ν * t) u₀) -
          ⇑(oseenDuhamel (ENNReal.HolderTriple.le r r p) ν u u t) :=
  .rfl

/-- **The integral equation in `Lʳ` at almost every time.** This is
`TauCeti.isNavierStokesMildSolution_iff_eq_sub_oseenDuhamel` for mild solutions at almost every
time. -/
theorem isNavierStokesMildSolutionAE_iff_eq_sub_oseenDuhamel (hp₀ : p₀ ≠ ∞) (hp₀r : p₀ ≤ r)
    {ν T : ℝ} (hν : 0 < ν) {u₀ : Lp E p₀ (volume : Measure E)}
    {u : ℝ → Lp E r (volume : Measure E)} :
    IsNavierStokesMildSolutionAE p hp₀ ν T u₀ u ↔ ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      u t = heatConvolutionL hp₀r (ν * t) u₀ -
        oseenDuhamel (ENNReal.HolderTriple.le r r p) ν u u t := by
  rw [isNavierStokesMildSolutionAE_iff]
  refine eventually_congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  exact ae_eq_realOperator_sub_iff hp₀ hp₀r (mul_pos hν ht.1)

/-- A mild solution is a mild solution at almost every time. -/
theorem IsNavierStokesMildSolution.isNavierStokesMildSolutionAE {hp₀ : p₀ ≠ ∞} {ν T : ℝ}
    {u₀ : Lp E p₀ (volume : Measure E)} {u : ℝ → Lp E r (volume : Measure E)}
    (hu : IsNavierStokesMildSolution p hp₀ ν T u₀ u) :
    IsNavierStokesMildSolutionAE p hp₀ ν T u₀ u :=
  (ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ hu t (Ioo_subset_Ioc_self ht)

/-- The restriction of a mild solution at almost every time to a shorter time interval is again
one. -/
theorem IsNavierStokesMildSolutionAE.mono {hp₀ : p₀ ≠ ∞} {ν T T' : ℝ}
    {u₀ : Lp E p₀ (volume : Measure E)} {u : ℝ → Lp E r (volume : Measure E)}
    (hu : IsNavierStokesMildSolutionAE p hp₀ ν T u₀ u) (hT : T' ≤ T) :
    IsNavierStokesMildSolutionAE p hp₀ ν T' u₀ u :=
  ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right hT) hu

/-- Mild solutions at almost every time are invariant under modification of `u` on a null set of
times in `(0, T)`. -/
theorem IsNavierStokesMildSolutionAE.congr_ae {hp₀ : p₀ ≠ ∞} {ν T : ℝ}
    {u₀ : Lp E p₀ (volume : Measure E)} {u v : ℝ → Lp E r (volume : Measure E)}
    (hu : IsNavierStokesMildSolutionAE p hp₀ ν T u₀ u)
    (huv : u =ᵐ[volume.restrict (Ioo 0 T)] v) :
    IsNavierStokesMildSolutionAE p hp₀ ν T u₀ v := by
  filter_upwards [hu, huv, ae_restrict_mem measurableSet_Ioo] with t ht hut htT
  have h := integral_clm_apply_bilin_congr_ae
    (S := fun τ ↦ oseenConvolutionL (ENNReal.HolderTriple.le r r p) (ν * τ))
    (B := tensorLpL p) huv huv htT
  rw [← hut, oseenDuhamel_def]
  rwa [oseenDuhamel_def, h] at ht

end TauCeti
