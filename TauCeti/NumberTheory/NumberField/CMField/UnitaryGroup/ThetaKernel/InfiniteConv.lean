/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Arrow

/-!
# Theta lifts and convolution over the real points

Let `Θ = (ω, θ)` be a theta kernel on `X` for hermitian spaces `S` and `T`, with theta lift
`L_φ y (h) = ∫ θ (ω (g, h) φ) y(g) dν(g)` (`TauCeti.FramedHermitianSpace.ThetaKernel.lift`). A
function `k` on the real points of either group acts on data by the vector integral
`∫ k(z) ω(z) φ dz`, and on functions by right convolution `R(k)`
(`TauCeti.adelicUnitaryGroup.infiniteConv`). This file moves these actions through the lift:

* on the target, `R(k)(L_φ y) = L_ψ y` for `ψ = ∫ k(z) ω(1, z) φ dz`;
* on the source, over `Γ_S \ G(s)`, `L_ψ y = L_φ (R(k') y)` for `ψ = ∫ k(z) ω(z, 1) φ dz` and
  `k'(z) = k(z⁻¹)`.

So a form `y` of type `e` on `S` sees only the projection `∫ e(z⁻¹) ω(z, 1) φ dz` of the datum, and
the lift by a datum which is fixed by `∫ e'(z) ω(1, z) dz` is of type `e'`.

## Main results

* `TauCeti.FramedHermitianSpace.ThetaKernel.integrable_lift`,
  `TauCeti.FramedHermitianSpace.ThetaKernel.lift_integral`: the lift by an integral of data is the
  integral of the lifts.
* `TauCeti.FramedHermitianSpace.ThetaKernel.infiniteConv_lift`: convolution of the lift over the
  real points of the target.
* `TauCeti.FramedHermitianSpace.ThetaKernel.lift_integral_smul_omega_ofInfinite`: the lift by a
  datum averaged over the real points of the source.
* `TauCeti.FramedHermitianSpace.ThetaKernel.lift_integral_smul_omega_ofInfinite_of_mem_formsOfType`:
  the lift of a form of type `e` depends only on the projection of the datum.
* `TauCeti.FramedHermitianSpace.ThetaKernel.isArrow_integral_smul_omega_ofInfinite_iff`: a datum is
  an arrow from `e` to `e'` exactly when its projection is.
* `TauCeti.FramedHermitianSpace.ThetaKernel.mem_formsOfType_of_coe_eq_lift`: the lift by a datum
  fixed by the projection for `e'` is of type `e'`.

## Attribution

Adapted from `New.integral_typeKernel_mul_lift_omega_eq`, `New.lift_piTensor_integratedRep` and
`New.integral_mul_lift_eq_lift_piTensor` in `src/Lib/Weil/Lift.lean` of
leanprover-community/riemann-hypothesis at `bc0e48a9c6`
(https://github.com/leanprover-community/riemann-hypothesis, Apache 2.0), which descends from
grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC). There the
functions on the real points are products of discrete series kernels and the data are tensors of
Fock vectors; here they are arbitrary, and the measures are parameters.
-/

public section

noncomputable section

open MeasureTheory NumberField

namespace TauCeti.FramedHermitianSpace.ThetaKernel

open adelicUnitaryGroup

variable {E ι κ : Type*} [Field E] [NumberField E] [IsCMField E] [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ] {s : ι → ℤˣ} {t : κ → ℤˣ}
  {S : FramedHermitianSpace E s} {T : FramedHermitianSpace E t} {X : Type*}
  [NormedAddCommGroup X] [NormedSpace ℂ X] (Θ : ThetaKernel S T X)
  [MeasurableSpace (adelicUnitaryGroup E s)] {y : adelicUnitaryGroup E s → ℂ}

/-! ### Integrals of data and the target group -/

section Target

variable [OpensMeasurableSpace (adelicUnitaryGroup E s)] (ν : Measure (adelicUnitaryGroup E s))
  [IsFiniteMeasure ν] {Z : Type*} [MeasurableSpace Z] {μ : Measure Z} {ψ : Z → X}

/-- The lifts of a function of rapid decay by an integrable family of data are integrable. -/
theorem integrable_lift (hy : S.HasRapidDecay y) (hym : AEStronglyMeasurable y ν)
    (hψ : Integrable ψ μ) (h : adelicUnitaryGroup E t) :
    Integrable (fun z ↦ Θ.lift ν (ψ z) y h) μ := by
  obtain ⟨L, hL⟩ := Θ.exists_continuousLinearMap_lift ν hy hym
  simpa only [hL] using (L h).integrable_comp hψ

/-- The lift of a function of rapid decay by an integral of data is the integral of the lifts. -/
theorem lift_integral [CompleteSpace X] (hy : S.HasRapidDecay y) (hym : AEStronglyMeasurable y ν)
    (hψ : Integrable ψ μ) (h : adelicUnitaryGroup E t) :
    Θ.lift ν (∫ z, ψ z ∂μ) y h = ∫ z, Θ.lift ν (ψ z) y h ∂μ := by
  obtain ⟨L, hL⟩ := Θ.exists_continuousLinearMap_lift ν hy hym
  simpa only [hL] using ((L h).integral_comp_comm hψ).symm

variable [CompleteSpace X] [MeasurableSpace (infiniteAdelicUnitaryGroup E t)]
  {μt : Measure (infiniteAdelicUnitaryGroup E t)} {k : infiniteAdelicUnitaryGroup E t → ℂ}

/-- **Convolution of the lift over the real points of the target**: for `y` of rapid decay,
`R(k)(L_φ y) = L_ψ y` with `ψ = ∫ k(z) ω(1, z) φ dz`. -/
theorem infiniteConv_lift (hy : S.HasRapidDecay y) (hym : AEStronglyMeasurable y ν) {φ : X}
    (hφ : Integrable (fun z ↦ k z • Θ.ω (1, ofInfinite E t z) φ) μt) :
    infiniteConv μt k (Θ.lift ν φ y) =
      Θ.lift ν (∫ z, k z • Θ.ω (1, ofInfinite E t z) φ ∂μt) y := by
  funext h
  simp only [Θ.lift_integral ν hy hym hφ, infiniteConv_apply, lift_mul_right, lift_smul_datum]

/-- If the datum `φ` is fixed by the projection `∫ e'(z) ω(1, z) dz`, then a bounded automorphic
function on `T` which is the lift `L_φ y` of a function of rapid decay is a form of type `e'`. -/
theorem mem_formsOfType_of_coe_eq_lift [OpensMeasurableSpace (infiniteAdelicUnitaryGroup E t)]
    {e' : infiniteAdelicUnitaryGroup E t → ℂ}
    (hy : S.HasRapidDecay y) (hym : AEStronglyMeasurable y ν) {φ : X}
    (hfix : ∫ z, e' z • Θ.ω (1, ofInfinite E t z) φ ∂μt = φ) {F : T.BoundedAutomorphicFunction}
    (hF : (F : adelicUnitaryGroup E t → ℂ) = Θ.lift ν φ y) : F ∈ T.formsOfType μt e' := by
  -- If the integral diverged it would be `0`, so `φ` would be `0` and the integrand would vanish.
  have hφ : Integrable (fun z ↦ e' z • Θ.ω (1, ofInfinite E t z) φ) μt := by
    by_contra hdiv
    rw [integral_undef hdiv] at hfix
    exact hdiv (by simp [← hfix])
  rw [mem_formsOfType_iff]
  intro _ h
  rw [hF, Θ.infiniteConv_lift ν hy hym hφ, hfix]

end Target

/-! ### The source group -/

section Source

variable [CompleteSpace X] [BorelSpace (adelicUnitaryGroup E s)]
  [MeasurableMul₂ (adelicUnitaryGroup E s)] [Countable S.rationalPoints]
  {μ : Measure (adelicUnitaryGroup E s)} [SFinite μ] [μ.IsMulRightInvariant]
  [SMulInvariantMeasure S.rationalPoints (adelicUnitaryGroup E s) μ]
  [HasOrbitCutoff (Measure.count : Measure S.rationalPoints) (adelicUnitaryGroup E s)]
  [IsFiniteMeasure (S.rationalPoints.cutoffMeasure μ)]
  [MeasurableSpace (infiniteAdelicUnitaryGroup E s)]
  [OpensMeasurableSpace (infiniteAdelicUnitaryGroup E s)]
  [MeasurableInv (infiniteAdelicUnitaryGroup E s)]
  {μs : Measure (infiniteAdelicUnitaryGroup E s)} [SFinite μs] [μs.IsInvInvariant]
  {k : infiniteAdelicUnitaryGroup E s → ℂ}

/-- **The lift by a datum averaged over the real points of the source**: over `Γ_S \ G(s)`, for `y`
left invariant under `Γ_S` and of rapid decay, `L_ψ y = L_φ (R(k') y)` with
`ψ = ∫ k(z) ω(z, 1) φ dz` and `k'(z) = k(z⁻¹)`. -/
theorem lift_integral_smul_omega_ofInfinite (hk : AEStronglyMeasurable k μs)
    (hy : S.HasRapidDecay y) (hym : Measurable y)
    (hyΓ : ∀ γ ∈ S.rationalPoints, ∀ g, y (γ * g) = y g) {φ : X}
    (hφ : Integrable (fun z ↦ k z • Θ.ω (ofInfinite E s z, 1) φ) μs) :
    Θ.lift (S.rationalPoints.cutoffMeasure μ) (∫ z, k z • Θ.ω (ofInfinite E s z, 1) φ ∂μs) y =
      Θ.lift (S.rationalPoints.cutoffMeasure μ) φ (infiniteConv μs (fun z ↦ k z⁻¹) y) := by
  funext h
  set ν := S.rationalPoints.cutoffMeasure μ
  let F (z : infiniteAdelicUnitaryGroup E s) (g : adelicUnitaryGroup E s) : ℂ :=
    k z⁻¹ * (Θ.θ (Θ.ω (g, h) φ) * y (g * ofInfinite E s z))
  -- Moving `z` from `y` to the datum bounds `F z g` by a multiple of `‖k(z⁻¹) ω(z⁻¹, 1) φ‖`,
  -- uniformly in `g`, so the double integral converges absolutely.
  obtain ⟨C, -, A, hC⟩ := Θ.exists_norm_theta_omega_mul_le hy
  have hbound (z : infiniteAdelicUnitaryGroup E s) (g : adelicUnitaryGroup E s) :
      ‖F z g‖ ≤ C * T.height h ^ A * ‖k z⁻¹ • Θ.ω (ofInfinite E s z⁻¹, 1) φ‖ := by
    have hω : Θ.ω (g, h) φ =
        Θ.ω (g * ofInfinite E s z, h) (Θ.ω (ofInfinite E s z⁻¹, 1) φ) := by
      rw [← mul_apply_eq_comp, ← map_mul, Prod.mk_mul_mk, mul_one, mul_assoc, ← map_mul,
        mul_inv_cancel, map_one, mul_one]
    calc ‖F z g‖ = ‖k z⁻¹‖ * ‖Θ.θ (Θ.ω (g * ofInfinite E s z, h)
          (Θ.ω (ofInfinite E s z⁻¹, 1) φ)) * y (g * ofInfinite E s z)‖ := by
          simp only [F, norm_mul, ← hω]
      _ ≤ ‖k z⁻¹‖ * (C * ‖Θ.ω (ofInfinite E s z⁻¹, 1) φ‖ * T.height h ^ A) := by
          gcongr
          exact hC _ _ h
      _ = _ := by rw [norm_smul]; ring
  have hmeas : AEStronglyMeasurable F.uncurry (μs.prod ν) := by
    refine (hk.comp_measurePreserving (Measure.measurePreserving_inv μs)).comp_fst.mul ?_
    refine ((by fun_prop : Continuous fun g ↦ Θ.θ (Θ.ω (g, h) φ)).measurable.comp
      measurable_snd).mul (hym.comp (measurable_snd.mul
        ((continuous_ofInfinite s).measurable.comp measurable_fst))) |>.aestronglyMeasurable
  have hint : Integrable F.uncurry (μs.prod ν) :=
    ((hφ.norm.comp_inv.const_mul (C * T.height h ^ A)).comp_fst ν).mono' hmeas
      (.of_forall fun p ↦ hbound p.1 p.2)
  -- Right translation of `y` by `z` is the action of `z⁻¹` on the datum.
  have hmove (z : infiniteAdelicUnitaryGroup E s) :
      Θ.lift ν (Θ.ω (ofInfinite E s z⁻¹, 1) φ) y h =
        Θ.lift ν φ (fun g ↦ y (g * ofInfinite E s z)) h := by
    have h := Θ.lift_omega_comp_mul_right (μ := μ) (y := fun g ↦ y (g * ofInfinite E s z))
      (hym.comp (measurable_mul_const (ofInfinite E s z)))
      (fun γ hγ g ↦ by rw [mul_assoc, hyΓ γ hγ]) φ (ofInfinite E s z⁻¹) 1 h
    simpa only [mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one] using h
  calc Θ.lift ν (∫ z, k z • Θ.ω (ofInfinite E s z, 1) φ ∂μs) y h
      = ∫ z, k z * Θ.lift ν (Θ.ω (ofInfinite E s z, 1) φ) y h ∂μs := by
        simp only [Θ.lift_integral ν hy hym.aestronglyMeasurable hφ, lift_smul_datum]
    _ = ∫ z, k z⁻¹ * Θ.lift ν (Θ.ω (ofInfinite E s z⁻¹, 1) φ) y h ∂μs :=
        (integral_inv_eq_self (fun z ↦ k z * Θ.lift ν (Θ.ω (ofInfinite E s z, 1) φ) y h) μs).symm
    _ = ∫ z, ∫ g, F z g ∂ν ∂μs := by
        simp only [F, hmove, lift_def, integral_const_mul]
    _ = ∫ g, ∫ z, F z g ∂μs ∂ν := integral_integral_swap hint
    _ = Θ.lift ν φ (infiniteConv μs (fun z ↦ k z⁻¹) y) h := by
        simp only [F, lift_def, infiniteConv_apply, ← integral_const_mul, mul_left_comm (k _)]

variable {e : infiniteAdelicUnitaryGroup E s → ℂ}

/-- **The lift of a form of type `e` sees only the projection of the datum**: over `Γ_S \ G(s)`,
for a form `y` of type `e` and of rapid decay, `L_ψ y = L_φ y` with
`ψ = ∫ e(z⁻¹) ω(z, 1) φ dz`. -/
theorem lift_integral_smul_omega_ofInfinite_of_mem_formsOfType (he : Integrable e μs)
    {y : S.BoundedAutomorphicFunction} (hy : y ∈ S.formsOfType μs e) (hyd : S.HasRapidDecay y)
    {φ : X} (hφ : Integrable (fun z ↦ e z⁻¹ • Θ.ω (ofInfinite E s z, 1) φ) μs) :
    Θ.lift (S.rationalPoints.cutoffMeasure μ)
        (∫ z, e z⁻¹ • Θ.ω (ofInfinite E s z, 1) φ ∂μs) y =
      Θ.lift (S.rationalPoints.cutoffMeasure μ) φ y := by
  rw [Θ.lift_integral_smul_omega_ofInfinite he.comp_inv.aestronglyMeasurable hyd
    y.continuous.measurable (fun _ hγ ↦ y.rationalPoint_mul hγ) hφ]
  simp only [inv_inv]
  rw [funext ((mem_formsOfType_iff y).1 hy he)]

variable [MeasurableSpace (infiniteAdelicUnitaryGroup E t)]
  [OpensMeasurableSpace (infiniteAdelicUnitaryGroup E t)]
  {μt : Measure (infiniteAdelicUnitaryGroup E t)} {e' : infiniteAdelicUnitaryGroup E t → ℂ}

/-- Over `Γ_S \ G(s)`, the projection `∫ e(z⁻¹) ω(z, 1) φ dz` of a datum is an arrow from `e` to
`e'` exactly when `φ` is: both have the same lifts of forms of type `e`. -/
theorem isArrow_integral_smul_omega_ofInfinite_iff (he : Integrable e μs) {φ : X}
    (hφ : Integrable (fun z ↦ e z⁻¹ • Θ.ω (ofInfinite E s z, 1) φ) μs) :
    Θ.IsArrow (S.rationalPoints.cutoffMeasure μ) μs μt e e'
        (∫ z, e z⁻¹ • Θ.ω (ofInfinite E s z, 1) φ ∂μs) ↔
      Θ.IsArrow (S.rationalPoints.cutoffMeasure μ) μs μt e e' φ := by
  rw [isArrow_iff, isArrow_iff]
  refine forall_congr' fun y ↦ and_congr_right fun hy ↦ ?_
  rw [Θ.lift_integral_smul_omega_ofInfinite_of_mem_formsOfType he y.property hy hφ]

end Source

end TauCeti.FramedHermitianSpace.ThetaKernel
