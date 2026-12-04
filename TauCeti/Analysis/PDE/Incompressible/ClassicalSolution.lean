/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import TauCeti.Analysis.PDE.Incompressible.WeakSolution
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.PDE.Incompressible.Convective.Basic
import TauCeti.Analysis.PDE.Incompressible.Convective.Form
import TauCeti.Analysis.PDE.Incompressible.Density
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.IntegrationByParts
import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.Deriv
import TauCeti.MeasureTheory.Function.LpSeminorm.ContinuousOn

/-!
# Classical solutions of the Navier–Stokes equations are Leray–Hopf solutions

Let `E` be a real inner product space of dimension `d ∈ {2, 3, 4}`, with Lebesgue measure. A
classical solution `(U, P)` of the Navier–Stokes equations

`∂ₜU + (U·∇)U + ∇P = νΔU + f`, `div U = 0`

on `(a, b) × E`, with `U(t)` of class `C²` and `P(t)` of class `C¹` in space, that has finite
energy and dissipation, is a Leray–Hopf solution, and it satisfies the energy *equality*

`‖U(t)‖² + 2ν ∫ₐᵗ ‖∇U‖² = ‖U(a)‖² + 2 ∫ₐᵗ ⟪f, U⟫`.

Finite energy and dissipation are expressed through a path `u : ℝ → H¹_σ(E)`, continuous on
`[a, b]`, whose values are represented by the fields `U(t)` and whose classes in `L²` have a
time derivative at each time of `(a, b)`. This holds when `U ∈ C¹([a, b]; H¹)`. The momentum
equation is required at almost every point of space, so the force `f(t) ∈ L²` may be any
representative, and it is stated as a pointwise time derivative of `U(·, x)`.

The proof tests the momentum equation against a solenoidal test field `φ` and integrates by parts:
the time derivative of `U` in `L²` is its pointwise derivative
(`TauCeti.ae_eq_of_hasDerivAt_Lp`), `∫ ⟪ΔU, φ⟫ = -∫ ⟪∇U, ∇φ⟫` by Green's first identity,
`∫ ⟪(U·∇)U, φ⟫ = -∫ ⟪U, (U·∇)φ⟫` because `U` is divergence-free, and the pressure drops out
because `φ` is. At each time this is the weak formulation. The difference between its two sides is
a continuous linear functional on `H¹_σ(E)`, so by the density of solenoidal test fields it
vanishes at `U(t)` itself, where the convective term `∫ ⟪(U·∇)U, U⟫` is zero. This is the
identity `½ d/dt ‖U‖² = ⟪f, U⟫ - ν ‖∇U‖²`, whose integral is the energy equality. The dimension
enters through Ladyzhenskaya's inequality, which makes the convective form continuous on `H¹`.

## Main declarations

* `TauCeti.norm_sq_add_two_mul_integral_eq_of_hasDerivAt`: the energy equality of a classical
  solution with finite energy and dissipation.
* `TauCeti.isLerayHopfSolution_of_hasDerivAt`: such a solution is a Leray–Hopf solution.

## References

* R. Temam, *Navier–Stokes Equations: Theory and Numerical Analysis*, AMS Chelsea, 2001,
  Chapter III, §1 (classical solutions are weak solutions).
* J. Leray, *Sur le mouvement d'un liquide visqueux emplissant l'espace*, Acta Math. **63**
  (1934), 193–248.
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory Set Filter Topology TopologicalSpace Module SolenoidalW1p
open scoped ENNReal InnerProductSpace Distributions Gradient Laplacian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {ν a b : ℝ} {f : ℝ → Lp E 2 (volume : Measure E)}
  {u : ℝ → SolenoidalW1p E 2 (volume : Measure E)} {u' : ℝ → Lp E 2 (volume : Measure E)}
  {U : ℝ → E → E} {P : ℝ → E → ℝ}

section Pairings

variable (hd : finrank ℝ E ∈ Icc 2 4) {φ : 𝓓((⊤ : Opens E), E)}
  {φ' : SolenoidalW1p E 2 (volume : Measure E)}
  (h₂ : weakFDerivL E 2 volume φ' =
    TestFunction.ambientToLp ℝ 2 volume (TestFunction.fderivCLM ℝ ⊤ ⊤ φ))
  (v : SolenoidalW1p E 2 (volume : Measure E))
include h₂

/-- The viscous term `∫ ⟪∇v, ∇φ⟫` of the weak formulation is the gradient form. -/
private theorem gradientForm_eq_integral :
    gradientForm volume v φ' =
      ∫ x, (weakFDerivL E 2 volume v x).hilbertSchmidtInner (fderiv ℝ (φ : E → E) x) := by
  rw [gradientForm_apply_apply, h₂]
  refine integral_congr_ae ?_
  filter_upwards [TestFunction.coeFn_ambientToLp_fderivCLM (p := 2) (ν := volume) (k := ⊤) le_top
    φ] with x hx
  rw [hx]

/-- The convective term `∫ ⟪v, (v·∇)φ⟫` of the weak formulation is the convective form
`b(v, φ, v)`. -/
private theorem convectiveForm_eq_integral :
    convectiveForm E hd (subtypeₗᵢ E 2 volume v) (subtypeₗᵢ E 2 volume φ')
        (subtypeₗᵢ E 2 volume v) =
      ∫ x, ⟪(toLpL E 2 volume v : Lp E 2 (volume : Measure E)) x,
        fderiv ℝ (φ : E → E) x ((toLpL E 2 volume v : Lp E 2 (volume : Measure E)) x)⟫_ℝ := by
  have hφ' : ⇑(WeakDerivStep.weakFDeriv _ (subtypeₗᵢ E 2 volume φ')) =
      ⇑(weakFDerivL E 2 volume φ') := by
    rw [weakFDerivL_apply, WeakDerivStep.coeFn_topWeakFDerivL]
  have hv : ⇑(WeakDerivStep.prev _ (subtypeₗᵢ E 2 volume v)) =
      ⇑(toLpL E 2 volume v : Lp E 2 (volume : Measure E)) := by
    rw [coe_toLpL_apply, WeakDerivStep.coeFn_topBaseL, ContinuousLinearMap.id_apply]
  rw [convectiveForm_apply, hφ', hv, h₂]
  refine integral_congr_ae ?_
  filter_upwards [TestFunction.coeFn_ambientToLp_fderivCLM (p := 2) (ν := volume) (k := ⊤) le_top
    φ] with x hx
  rw [hx, real_inner_comm]

end Pairings

section Representative

variable {w : SolenoidalW1p E 2 (volume : Measure E)} {W : E → E} (hW : ContDiff ℝ 2 W)
  (hw : (toLpL E 2 volume w : E → E) =ᵐ[volume] W) (φ : 𝓓((⊤ : Opens E), E))
include hW hw

/-- The weak derivative of a field of `H¹_σ(E)` represented by a `C²` field `W` is `∇W`. -/
private theorem weakFDerivL_ae_eq_fderiv :
    (weakFDerivL E 2 volume w : E → E →L[ℝ] E) =ᵐ[volume] fderiv ℝ W := by
  have h := (hasWeakFDerivOn w).ae_eq ((hW.of_le one_le_two).contDiffOn.hasWeakFDerivOn_fderiv
    |>.congr_ae (ae_restrict_of_ae hw.symm) (Ω := ⊤))
  rwa [Opens.coe_top, Measure.restrict_univ] at h

/-- Green's first identity for a field of `H¹_σ(E)` represented by a `C²` field `W`:
`∫ ⟪ΔW, φ⟫ = -∫ ⟪∇w, ∇φ⟫`. -/
private theorem integral_inner_laplacian_eq :
    ∫ x, ⟪Δ W x, φ x⟫_ℝ =
      -∫ x, (weakFDerivL E 2 volume w x).hilbertSchmidtInner (fderiv ℝ (φ : E → E) x) := by
  have e : ∫ x, (weakFDerivL E 2 volume w x).hilbertSchmidtInner (fderiv ℝ (φ : E → E) x) =
      ∫ x, (fderiv ℝ W x).hilbertSchmidtInner (fderiv ℝ (φ : E → E) x) :=
    integral_congr_ae ((weakFDerivL_ae_eq_fderiv hW hw).mono fun x hx ↦ by simp only [hx])
  rw [e, (hW.contDiffOn (s := ((⊤ : Opens E) : Set E))
      ).integral_hilbertSchmidtInner_fderiv_eq_neg_integral_inner_laplacian (μ := volume) φ,
    neg_neg]

/-- The convective term in divergence form for a field of `H¹_σ(E)` represented by a `C²` field
`W`: `∫ ⟪(W·∇)W, φ⟫ = -∫ ⟪w, (w·∇)φ⟫`, since `W` is divergence-free. -/
private theorem integral_inner_fderiv_apply_eq (hd : finrank ℝ E ∈ Icc 2 4) :
    ∫ x, ⟪fderiv ℝ W x (W x), φ x⟫_ℝ =
      -∫ x, ⟪(toLpL E 2 volume w : Lp E 2 (volume : Measure E)) x,
        fderiv ℝ (φ : E → E) x ((toLpL E 2 volume w : Lp E 2 (volume : Measure E)) x)⟫_ℝ := by
  have hsol : IsSolenoidalOn volume ⊤ W :=
    (mem_solenoidalLp_iff.1 (toLpL E 2 volume w).property).congr_ae (ae_restrict_of_ae hw)
  have hprev : ⇑(WeakDerivStep.prev _ (subtypeₗᵢ E 2 volume w)) =
      ⇑(toLpL E 2 volume w : Lp E 2 (volume : Measure E)) := by
    rw [coe_toLpL_apply, WeakDerivStep.coeFn_topBaseL, ContinuousLinearMap.id_apply]
  have h4 : MemLp W 4 volume := by
    have := WeakDerivStep.memLp_prev_four hd (subtypeₗᵢ E 2 volume w)
    rw [hprev] at this
    exact this.ae_eq hw
  rw [hsol.integral_inner_apply_eq_neg_integral_inner_fderiv_apply
    (hW.of_le one_le_two).contDiffOn.hasWeakFDerivOn_fderiv h4 h4
    ((Lp.memLp (weakFDerivL E 2 volume w)).ae_eq (weakFDerivL_ae_eq_fderiv hW hw)) φ]
  exact congrArg Neg.neg (integral_congr_ae (hw.mono fun x hx ↦ by simp only [hx]))

end Representative

/-- The pressure drops out of the momentum equation tested against a solenoidal test field. -/
private theorem integral_inner_gradient_eq_zero {p : E → ℝ} (hp : ContDiff ℝ 1 p)
    {φ : 𝓓((⊤ : Opens E), E)} (hφ : φ ∈ TestFunction.solenoidalSubmodule (⊤ : Opens E)) :
    ∫ x, ⟪∇ p x, φ x⟫_ℝ = 0 := by
  simp_rw [← InnerProductSpace.toDual_apply_apply, toDual_gradient]
  exact ((TestFunction.mem_solenoidalSubmodule_iff_isSolenoidalOn (μ := volume)).1 hφ)
    |>.integral_fderiv_apply_eq_zero φ.continuous φ.hasCompactSupport hp

variable (hd : finrank ℝ E ∈ Icc 2 4)
  (hu' : ∀ t ∈ Ioo a b,
    HasDerivAt (fun s ↦ (toLpL E 2 volume (u s) : Lp E 2 (volume : Measure E))) (u' t) t)
  (hUu : ∀ t ∈ Ioo a b, (toLpL E 2 volume (u t) : E → E) =ᵐ[volume] U t)
  (hU : ∀ t ∈ Ioo a b, ContDiff ℝ 2 (U t)) (hP : ∀ t ∈ Ioo a b, ContDiff ℝ 1 (P t))
  (heq : ∀ t ∈ Ioo a b, ∀ᵐ x ∂volume,
    HasDerivAt (U · x) (ν • Δ (U t) x + f t x - fderiv ℝ (U t) x (U t x) - ∇ (P t) x) t)
include hd hu' hUu hU hP heq

/-- **The weak formulation at a fixed time.** Testing the momentum equation against a solenoidal
test field `φ` and integrating by parts gives
`⟪∂ₜu, φ⟫ = ∫ ⟪f, φ⟫ - ν ∫ ⟪∇u, ∇φ⟫ + ∫ ⟪u, (u·∇)φ⟫`. -/
private theorem integral_inner_deriv_eq {t : ℝ} (ht : t ∈ Ioo a b) {φ : 𝓓((⊤ : Opens E), E)}
    (hφ : φ ∈ TestFunction.solenoidalSubmodule (⊤ : Opens E)) :
    ∫ x, ⟪u' t x, φ x⟫_ℝ = ∫ x, ⟪f t x, φ x⟫_ℝ ∂volume -
      ν * ∫ x, (weakFDerivL E 2 volume (u t) x).hilbertSchmidtInner
        (fderiv ℝ (φ : E → E) x) ∂volume +
      ∫ x, ⟪(toLpL E 2 volume (u t) : Lp E 2 (volume : Measure E)) x,
        fderiv ℝ (φ : E → E) x
          ((toLpL E 2 volume (u t) : Lp E 2 (volume : Measure E)) x)⟫_ℝ ∂volume := by
  have hUt := hU t ht
  -- The time derivative in `L²` is the pointwise one, given by the momentum equation.
  have hV : u' t =ᵐ[volume] fun x ↦
      ν • Δ (U t) x + f t x - fderiv ℝ (U t) x (U t x) - ∇ (P t) x :=
    ae_eq_of_hasDerivAt_Lp (f := U)
      (f' := fun s x ↦ ν • Δ (U s) x + f s x - fderiv ℝ (U s) x (U s x) - ∇ (P s) x) (hu' t ht)
      (eventually_of_mem (isOpen_Ioo.mem_nhds ht) hUu) (heq t ht)
  -- Each term is integrable against `φ`.
  have hcs {g : E → E} (hg : Continuous g) : Integrable (fun x ↦ ⟪g x, φ x⟫_ℝ) volume :=
    (hg.inner φ.continuous).integrable_of_hasCompactSupport
      (φ.hasCompactSupport.mono fun x hx h ↦ hx (by simp [h]))
  have hiΔ := (hcs hUt.continuous_laplacian).const_mul ν
  have hiC := hcs ((hUt.continuous_fderiv (by norm_num)).clm_apply hUt.continuous)
  have hiP := hcs ((hP t ht).continuous_gradient one_ne_zero)
  have hif : Integrable (fun x ↦ ⟪f t x, φ x⟫_ℝ) volume :=
    (L2.integrable_inner (𝕜 := ℝ) (f t) (TestFunction.ambientToLp ℝ 2 volume φ)).congr
      ((TestFunction.coeFn_ambientToLp (𝕜 := ℝ) (p := 2) (ν := volume) φ).mono fun x hx ↦ by
        simp only [hx])
  calc ∫ x, ⟪u' t x, φ x⟫_ℝ
      = ∫ x, (ν * ⟪Δ (U t) x, φ x⟫_ℝ + ⟪f t x, φ x⟫_ℝ - ⟪fderiv ℝ (U t) x (U t x), φ x⟫_ℝ -
          ⟪∇ (P t) x, φ x⟫_ℝ) :=
        integral_congr_ae (hV.mono fun x hx ↦ by
          simp only [hx, inner_sub_left, inner_add_left, real_inner_smul_left])
    _ = ν * ∫ x, ⟪Δ (U t) x, φ x⟫_ℝ ∂volume + ∫ x, ⟪f t x, φ x⟫_ℝ ∂volume -
          ∫ x, ⟪fderiv ℝ (U t) x (U t x), φ x⟫_ℝ ∂volume - ∫ x, ⟪∇ (P t) x, φ x⟫_ℝ := by
        rw [integral_sub _ hiP, integral_sub _ hiC, integral_add hiΔ hif, integral_const_mul]
        · exact hiΔ.add hif
        · exact (hiΔ.add hif).sub hiC
    _ = _ := by
        rw [integral_inner_laplacian_eq hUt (hUu t ht) φ,
          integral_inner_fderiv_apply_eq hUt (hUu t ht) φ hd,
          integral_inner_gradient_eq_zero (hP t ht) hφ]
        ring

/-- **The energy identity at a fixed time.** Testing the equation against the solution itself
gives `⟪∂ₜu, u⟫ = ⟪f, u⟫ - ν ‖∇u‖²`. The difference of the two sides of the weak formulation is a
continuous linear functional on `H¹_σ(E)` that vanishes on the dense set of solenoidal test fields,
and the convective term `b(u, u, u)` vanishes. -/
private theorem inner_deriv_self_eq {t : ℝ} (ht : t ∈ Ioo a b) :
    ⟪u' t, (toLpL E 2 volume (u t) : Lp E 2 (volume : Measure E))⟫_ℝ =
      ⟪f t, (toLpL E 2 volume (u t) : Lp E 2 (volume : Measure E))⟫_ℝ -
        ν * gradientForm volume (u t) (u t) := by
  -- The functional `v ↦ ⟪∂ₜu - f, v⟫ + ν ∫ ⟪∇u, ∇v⟫ - b(u, v, u)` on `H¹_σ(E)`.
  set Λ : SolenoidalW1p E 2 (volume : Measure E) → ℝ := fun v ↦
    ⟪u' t - f t, (toLpL E 2 volume v : Lp E 2 (volume : Measure E))⟫_ℝ +
      ν * gradientForm volume (u t) v -
      convectiveForm E hd (subtypeₗᵢ E 2 volume (u t)) (subtypeₗᵢ E 2 volume v)
        (subtypeₗᵢ E 2 volume (u t)) with hΛ
  have hΛc : Continuous Λ :=
    ((continuous_const.inner (continuous_subtypeVal.comp (toLpL E 2 volume).continuous)).add
      (continuous_const.mul (gradientForm volume (u t)).continuous)).sub
      (((convectiveForm E hd (subtypeₗᵢ E 2 volume (u t))).continuous.comp
        (subtypeₗᵢ E 2 volume).continuous).clm_apply continuous_const)
  -- It vanishes on the solenoidal test fields, by the weak formulation.
  have hΛ0 : EqOn Λ (fun _ ↦ 0) {v | ∃ φ ∈ TestFunction.solenoidalSubmodule (⊤ : Opens E),
      (toLpL E 2 volume v : Lp E 2 (volume : Measure E)) = TestFunction.ambientToLp ℝ 2 volume φ ∧
      weakFDerivL E 2 volume v =
        TestFunction.ambientToLp ℝ 2 volume (TestFunction.fderivCLM ℝ ⊤ ⊤ φ)} := by
    rintro v ⟨φ, hφ, h₁, h₂⟩
    have hA := integral_inner_deriv_eq hd hu' hUu hU hP heq ht hφ
    simp only [hΛ, h₁, inner_sub_left, TestFunction.inner_ambientToLp,
      gradientForm_eq_integral h₂, convectiveForm_eq_integral hd h₂, hA]
    ring
  have hΛu : Λ (u t) = 0 := congrFun (Continuous.ext_on
    (dense_setOf_exists_mem_solenoidalSubmodule (p := 2) (by norm_num) ENNReal.ofNat_ne_top) hΛc
    continuous_const hΛ0) (u t)
  have hb : convectiveForm E hd (subtypeₗᵢ E 2 volume (u t)) (subtypeₗᵢ E 2 volume (u t))
      (subtypeₗᵢ E 2 volume (u t)) = 0 :=
    convectiveForm_apply_self_eq_zero_of_isSolenoidalOn hd (subtypeₗᵢ E 2 volume (u t))
      (mem_solenoidalW1pSubmodule_iff_isSolenoidalOn.1 (u t).subtypeₗᵢ_mem)
  simp only [hΛ, hb, sub_zero, inner_sub_left] at hΛu
  linarith

omit hd hu' hUu hU hP heq in
/-- The classes in `L²` of a path in `H¹_σ(E)` continuous on a set are continuous on it. -/
private theorem continuousOn_coe_toLpL {s : Set ℝ} (hu : ContinuousOn u s) :
    ContinuousOn (fun t ↦ (toLpL E 2 volume (u t) : Lp E 2 (volume : Measure E))) s :=
  (continuous_subtypeVal.comp (toLpL E 2 volume).continuous).comp_continuousOn hu

/-- **The energy equality for classical solutions.** Let `d ∈ {2, 3, 4}`, and let
`u : ℝ → H¹_σ(E)` be continuous on `[a, b]`, with classes in `L²` that have time derivative `u' t`
at each time of `(a, b)`. Suppose that at each such time `u t` is represented by a field `U t` of
class `C²`, and that `U` solves the Navier–Stokes equations
`∂ₜU + (U·∇)U + ∇P = νΔU + f` at almost every point, for a pressure `P t` of class `C¹`. If
`f ∈ L¹(a, b; L²)`, then for every `t ∈ [a, b]`,
`‖u(t)‖² + 2ν ∫ₐᵗ ‖∇u‖² = ‖u(a)‖² + 2 ∫ₐᵗ ⟪f, u⟫`,
where `‖∇u‖²` is `TauCeti.SolenoidalW1p.gradientForm` on the diagonal. -/
theorem norm_sq_add_two_mul_integral_eq_of_hasDerivAt (hu : ContinuousOn u (Icc a b))
    (hf : IntegrableOn f (Ioo a b)) {t : ℝ} (ht : t ∈ Icc a b) :
    ‖toLpL E 2 volume (u t)‖ ^ 2 + 2 * ν * ∫ s in a..t, gradientForm volume (u s) (u s) =
      ‖toLpL E 2 volume (u a)‖ ^ 2 +
        2 * ∫ s in a..t, ⟪f s, (toLpL E 2 volume (u s) : Lp E 2 (volume : Measure E))⟫_ℝ := by
  have hwc : ContinuousOn (fun s ↦ (toLpL E 2 volume (u s) : Lp E 2 (volume : Measure E)))
      (Icc a b) := continuousOn_coe_toLpL hu
  have hGc : ContinuousOn (fun s ↦ gradientForm volume (u s) (u s)) (Icc a b) :=
    (gradientForm volume).continuous₂.comp_continuousOn (hu.prodMk hu)
  -- Integrability of the two terms of the derivative on `(a, t)`.
  have hIoc {g : ℝ → ℝ} (hg : IntegrableOn g (Ioo a b)) : IntervalIntegrable g volume a t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).2
      (((integrableOn_Ioc_iff_integrableOn_Ioo eNorm_ne_top).2 hg).mono_set
        (Ioc_subset_Ioc_right ht.2))
  have hif : IntervalIntegrable
      (fun s ↦ ⟪f s, (toLpL E 2 volume (u s) : Lp E 2 (volume : Measure E))⟫_ℝ) volume a t :=
    hIoc (memLp_one_iff_integrable.1 ((innerSL ℝ).memLp_of_bilin 1
      (memLp_one_iff_integrable.2 hf)
      (hwc.memLp_top_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo
        Ioo_subset_Icc_self)))
  have hiG : IntervalIntegrable (fun s ↦ gradientForm volume (u s) (u s)) volume a t :=
    (hGc.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
  -- The derivative of `‖u‖²` is `2 ⟪f, u⟫ - 2ν ‖∇u‖²`.
  have hderiv : ∀ s ∈ Ioo a t,
      HasDerivAt (fun s ↦ ‖(toLpL E 2 volume (u s) : Lp E 2 (volume : Measure E))‖ ^ 2)
        (2 * ⟪f s, (toLpL E 2 volume (u s) : Lp E 2 (volume : Measure E))⟫_ℝ -
          2 * ν * gradientForm volume (u s) (u s)) s := fun s hs ↦ by
    have hs' : s ∈ Ioo a b := ⟨hs.1, hs.2.trans_le ht.2⟩
    refine (hu' s hs').norm_sq.congr_deriv ?_
    rw [real_inner_comm (u' s), inner_deriv_self_eq hd hu' hUu hU hP heq hs']
    ring
  have key := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
    ((hwc.mono (Icc_subset_Icc_right ht.2)).norm.pow 2) hderiv
    ((hif.const_mul 2).sub (hiG.const_mul (2 * ν)))
  rw [intervalIntegral.integral_sub (hif.const_mul 2) (hiG.const_mul (2 * ν)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at key
  simp only [Pi.pow_apply, Submodule.norm_coe] at key
  linarith

omit hu' hUu hU hP heq in
/-- The right side of the weak formulation, written with the forms on `H¹_σ(E)`, is integrable in
time: up to the force term it is continuous on `[a, b]`. -/
private theorem integrableOn_inner_sub_gradientForm_add_convectiveForm
    (hu : ContinuousOn u (Icc a b)) (hf : IntegrableOn f (Ioo a b))
    (g : Lp E 2 (volume : Measure E)) (φ' : SolenoidalW1p E 2 (volume : Measure E)) :
    IntegrableOn (fun t ↦ ⟪f t, g⟫_ℝ - ν * gradientForm volume (u t) φ' +
      convectiveForm E hd (subtypeₗᵢ E 2 volume (u t)) (subtypeₗᵢ E 2 volume φ')
        (subtypeₗᵢ E 2 volume (u t))) (Ioo a b) := by
  have hι := (subtypeₗᵢ E 2 (volume : Measure E)).continuous.comp_continuousOn hu
  have hG : ContinuousOn (fun t ↦ gradientForm volume (u t) φ') (Icc a b) :=
    (gradientForm volume).continuous₂.comp_continuousOn (hu.prodMk continuousOn_const)
  have hB : ContinuousOn (fun t ↦ convectiveForm E hd (subtypeₗᵢ E 2 volume (u t))
      (subtypeₗᵢ E 2 volume φ') (subtypeₗᵢ E 2 volume (u t))) (Icc a b) :=
    ((convectiveForm E hd).flip (subtypeₗᵢ E 2 volume φ')).continuous₂.comp_continuousOn
      (hι.prodMk hι)
  exact ((hf.inner_const g).sub
    ((continuousOn_const.mul hG).integrableOn_Icc.mono_set Ioo_subset_Icc_self)).add
    (hB.integrableOn_Icc.mono_set Ioo_subset_Icc_self)

/-- The pairing of a classical solution with a solenoidal test field has the weak time derivative
of the weak formulation. -/
private theorem hasWeakLineDerivOn_integral_inner (hu : ContinuousOn u (Icc a b))
    (hf : IntegrableOn f (Ioo a b)) {φ : 𝓓((⊤ : Opens E), E)}
    (hφ : φ ∈ TestFunction.solenoidalSubmodule (⊤ : Opens E)) :
    HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
      (fun t ↦ ∫ x, ⟪(toLpL E 2 volume (u t) : Lp E 2 (volume : Measure E)) x, φ x⟫_ℝ ∂volume)
      (fun t ↦ ∫ x, ⟪f t x, φ x⟫_ℝ ∂volume -
        ν * ∫ x, (weakFDerivL E 2 volume (u t) x).hilbertSchmidtInner
          (fderiv ℝ (φ : E → E) x) ∂volume +
        ∫ x, ⟪(toLpL E 2 volume (u t) : Lp E 2 (volume : Measure E)) x,
          fderiv ℝ (φ : E → E) x
            ((toLpL E 2 volume (u t) : Lp E 2 (volume : Measure E)) x)⟫_ℝ ∂volume) 1 := by
  -- The test field `φ` is an element `φ'` of `H¹_σ(E)`.
  obtain ⟨φ', -, h₂⟩ := exists_toLpL_eq_and_weakFDerivL_eq (p := 2) (μ := (volume : Measure E))
    (ambientToLp_mem_solenoidalLp_iff.2 hφ)
    (((φ.contDiff.of_le (by simp)).contDiffOn.hasWeakFDerivOn_fderiv).congr_ae
      (ae_restrict_of_ae (TestFunction.coeFn_ambientToLp φ).symm) |>.congr_ae_deriv
      (ae_restrict_of_ae (TestFunction.coeFn_ambientToLp_fderivCLM (k := ⊤) le_top φ).symm))
  set aφ := TestFunction.ambientToLp ℝ 2 (volume : Measure E) φ
  -- In terms of `L²` pairings and the forms on `H¹_σ(E)`, the right side is continuous in time up
  -- to the force term.
  have hderiv : ∀ t ∈ Ioo a b, HasLineDerivAt ℝ
      (fun t ↦ ⟪(toLpL E 2 volume (u t) : Lp E 2 (volume : Measure E)), aφ⟫_ℝ)
      (⟪f t, aφ⟫_ℝ - ν * gradientForm volume (u t) φ' +
        convectiveForm E hd (subtypeₗᵢ E 2 volume (u t)) (subtypeₗᵢ E 2 volume φ')
          (subtypeₗᵢ E 2 volume (u t))) t 1 := fun t ht ↦ by
    have hA := integral_inner_deriv_eq hd hu' hUu hU hP heq ht hφ
    rw [← TestFunction.inner_ambientToLp, ← TestFunction.inner_ambientToLp,
      ← gradientForm_eq_integral h₂ (u t), ← convectiveForm_eq_integral hd h₂ (u t)] at hA
    rw [← hA]
    simpa using ((hu' t ht).inner ℝ (hasDerivAt_const t aφ)).hasFDerivAt.hasLineDerivAt (1 : ℝ)
  have hwc : ContinuousOn (fun t ↦ (toLpL E 2 volume (u t) : Lp E 2 (volume : Measure E)))
      (Icc a b) := continuousOn_coe_toLpL hu
  have hint := integrableOn_inner_sub_gradientForm_add_convectiveForm (ν := ν) hd hu hf aφ φ'
  have h := hasWeakLineDerivOn_of_hasLineDerivAt (μ := volume) (Ω := ⟨Ioo a b, isOpen_Ioo⟩)
    (((hwc.inner continuousOn_const).mono Ioo_subset_Icc_self).locallyIntegrableOn
      measurableSet_Ioo) hint.locallyIntegrableOn hderiv
  refine (h.congr_ae (.of_forall fun t ↦ ?_)).congr_ae_deriv (.of_forall fun t ↦ ?_)
  · exact TestFunction.inner_ambientToLp _ φ
  · simp only [aφ, TestFunction.inner_ambientToLp, gradientForm_eq_integral h₂,
      convectiveForm_eq_integral hd h₂]

omit hd hu' hUu hU hP heq in
/-- The pairing of a path continuous on `[a, b]` with a test field tends to its value at `a`. -/
private theorem tendsto_integral_inner (hab : a < b) (hu : ContinuousOn u (Icc a b))
    (φ : 𝓓((⊤ : Opens E), E)) :
    Tendsto
      (fun t ↦ ∫ x, ⟪(toLpL E 2 volume (u t) : Lp E 2 (volume : Measure E)) x, φ x⟫_ℝ ∂volume)
      (𝓝[>] a ⊓ ae volume)
      (𝓝 (∫ x, ⟪(toLpL E 2 volume (u a) : Lp E 2 (volume : Measure E)) x, φ x⟫_ℝ ∂volume)) := by
  have hwc : ContinuousOn (fun t ↦ (toLpL E 2 volume (u t) : Lp E 2 (volume : Measure E)))
      (Icc a b) := continuousOn_coe_toLpL hu
  simp_rw [← TestFunction.inner_ambientToLp]
  exact (((hwc.inner continuousOn_const) a (left_mem_Icc.2 hab.le)).mono_of_mem_nhdsWithin
    (Icc_mem_nhdsGT hab)).tendsto.mono_left inf_le_left

/-- **Classical solutions are Leray–Hopf solutions.** Let `d ∈ {2, 3, 4}` and `a < b`, and let
`u : ℝ → H¹_σ(E)` be continuous on `[a, b]` with `u(a) = u₀`, with classes in `L²` that have time
derivative `u' t` at each time of `(a, b)`. Suppose that at each such time `u t` is represented by a
field `U t` of class `C²`, and that `U` solves the Navier–Stokes equations
`∂ₜU + (U·∇)U + ∇P = νΔU + f` at almost every point, for a pressure `P t` of class `C¹`. If
`f ∈ L¹(a, b; L²)`, then `u` is a Leray–Hopf solution on `(a, b)`. It satisfies the energy
equality, `TauCeti.norm_sq_add_two_mul_integral_eq_of_hasDerivAt`. -/
theorem isLerayHopfSolution_of_hasDerivAt (hab : a < b) (hu : ContinuousOn u (Icc a b))
    {u₀ : (solenoidalLp E 2 (volume : Measure E)).toSubmodule}
    (hua : toLpL E 2 volume (u a) = u₀) (hf : IntegrableOn f (Ioo a b)) :
    IsLerayHopfSolution ν f u₀ a b u := by
  have : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
    isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
  have hu₀ := tendsto_integral_inner hab hu (u := u)
  rw [hua] at hu₀
  exact
    { memLp := hu.memLp_restrict_of_subset_isCompact (μ := volume) isCompact_Icc
        measurableSet_Ioo Ioo_subset_Icc_self 2
      memLp_top := (continuousOn_coe_toLpL hu).memLp_top_restrict_of_subset_isCompact
        isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self
      hasWeakLineDerivOn := fun _ hφ ↦
        hasWeakLineDerivOn_integral_inner hd hu' hUu hU hP heq hu hf hφ
      tendsto := fun φ _ ↦ hu₀ φ
      energy_le := by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        rw [norm_sq_add_two_mul_integral_eq_of_hasDerivAt hd hu' hUu hU hP heq hu hf
          (Ioo_subset_Icc_self ht), hua] }

end TauCeti
