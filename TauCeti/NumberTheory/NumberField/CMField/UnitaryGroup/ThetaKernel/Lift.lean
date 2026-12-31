/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Basic
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AutomorphicFunction.Petersson
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Haar

/-!
# Theta lifts

Let `Θ = (ω, θ)` be a theta kernel for hermitian spaces `S` and `T` with adelic unitary groups
`G(s)` and `G(t)`, and let `ν` be a finite measure on `G(s)`. The *theta lift* of a function `y`
on `G(s)` with datum `φ` is the function

  `L_φ y (h) = ∫ θ (ω (g, h) φ) y(g) dν(g)`

on `G(t)`. As for `TauCeti.adelicUnitaryGroup.petersson`, the measure is a parameter; it is meant
to be the quotient measure of `Γ_S \ G(s)`, the cutoff measure `Γ_S.cutoffMeasure μ` of a Haar
measure `μ`.

The kernel has moderate growth in both variables (`ThetaKernel.exists_norm_theta_omega_le`), so
for `y` of rapid decay the integrand is bounded by `C ‖φ‖ ht_T(h) ^ A`. This makes the lift
converge, depend continuously on `φ`, grow moderately in `h`, and lets Fubini's theorem exchange
the two integrations in `∫ y' · L_φ y`.

## Main definitions

* `TauCeti.FramedHermitianSpace.ThetaKernel.lift Θ ν φ y`: the theta lift `L_φ y` for the measure
  `ν`.

## Main results

* `TauCeti.FramedHermitianSpace.ThetaKernel.lift_add`,
  `TauCeti.FramedHermitianSpace.ThetaKernel.lift_smul`,
  `TauCeti.FramedHermitianSpace.ThetaKernel.lift_add_datum`,
  `TauCeti.FramedHermitianSpace.ThetaKernel.lift_smul_datum`: the lift is linear in the function
  and in the datum, additivity holding for integrable integrands.
* `TauCeti.FramedHermitianSpace.ThetaKernel.integrable_theta_omega_mul`: for `y` of rapid decay,
  the integrand of the lift is integrable.
* `TauCeti.FramedHermitianSpace.ThetaKernel.exists_continuousLinearMap_lift`: the values of the
  lift are continuous linear forms `L_h` of the datum.
* `TauCeti.FramedHermitianSpace.ThetaKernel.integrable_lift`,
  `TauCeti.FramedHermitianSpace.ThetaKernel.lift_integral_datum`: for `y` of rapid decay, the lift
  by an integral of data is the integral of the lifts.
* `TauCeti.FramedHermitianSpace.ThetaKernel.continuous_lift`,
  `TauCeti.FramedHermitianSpace.ThetaKernel.lift_rationalPoints_mul`,
  `TauCeti.FramedHermitianSpace.ThetaKernel.hasModerateGrowth_lift`: the lift is continuous, left
  invariant under `Γ_T`, and of moderate growth.
* `TauCeti.FramedHermitianSpace.ThetaKernel.lift_omega_comp_mul_right`: equivariance,
  `L_{ω (k, k') φ} (g ↦ y (g k)) (h) = L_φ y (h k')` over `Γ_S \ G(s)`.
* `TauCeti.FramedHermitianSpace.ThetaKernel.integrable_mul_theta_omega_mul`: integrability of
  `(z, g) ↦ w(z) F(z) θ (ω (g, c z) φ) y(g)` for a third space, a function `w` of moderate growth
  and a map `c` with `ht_T (c z) ≤ C ht_U(z)`.
* `TauCeti.FramedHermitianSpace.ThetaKernel.integral_mul_lift_comp_eq_of_kernel_eq`: the weighted
  seesaw identity, for two theta kernels that agree up to weights.
* `TauCeti.FramedHermitianSpace.ThetaKernel.integral_mul_lift_eq_integral_mul_swap_lift`:
  transposition, `∫ y' · L_φ y = ∫ y · L^t_φ y'`, where `L^t` is the lift of `Θ.swap`.
* `TauCeti.FramedHermitianSpace.ThetaKernel.petersson_lift`: the Petersson adjoint of the lift is
  the descent `y' ↦ conj (L^t_φ (conj y'))`.

## Attribution

Ported from `New.Space.lift`, `New.Space.ModerateWeight` and from
`New.ThetaKernel.lift_equivariant`, `New.ThetaKernel.integrable_theta_mul`,
`New.ThetaKernel.exists_clm_lift`, `New.ThetaKernel.continuous_lift`,
`New.ThetaKernel.isModerate_lift`,
`New.ThetaKernel.integrable_prod_weightFn`,
`New.ThetaKernel.integral_mul_lift_eq_integral_mul_lift_swap` and
`New.ThetaKernel.petersson_lift_eq_petersson_descent` in
`src/Lib/Weil/DualPair/ThetaLiftConvergence.lean`, of leanprover-community/riemann-hypothesis at
`bc0e48a9c6` (https://github.com/leanprover-community/riemann-hypothesis, Apache 2.0, descended
from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC). Here the measure is a
parameter. The weighted seesaw identity is adapted from
`New.Exchange.integral_kernel_mul_forms_eq_integral_periodPairing` in `src/Lib/Weil/Seesaw.lean` of
the same repository and commit; it goes back to S. Kudla, *Seesaw dual reductive pairs* (1984).
-/

public section

noncomputable section

open MeasureTheory NumberField Set
open scoped ComplexConjugate

namespace TauCeti.FramedHermitianSpace

variable {E ι κ : Type*} [Field E] [NumberField E] [IsCMField E] [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ] {s : ι → ℤˣ} {t : κ → ℤˣ}

namespace ThetaKernel

variable {S : FramedHermitianSpace E s} {T : FramedHermitianSpace E t} {X : Type*}
  [NormedAddCommGroup X] [NormedSpace ℂ X] (Θ : ThetaKernel S T X)

variable [MeasurableSpace (adelicUnitaryGroup E s)] (ν : Measure (adelicUnitaryGroup E s))

/-- The **theta lift** `L_φ y (h) = ∫ θ (ω (g, h) φ) y(g) dν(g)` of a function `y` on `G(s)` with
datum `φ`, for a measure `ν` on `G(s)`. For the quotient measure `ν` of `Γ_S \ G(s)` it is the
theta lift from `S` to `T`. -/
def lift (φ : X) (y : adelicUnitaryGroup E s → ℂ) (h : adelicUnitaryGroup E t) : ℂ :=
  ∫ g, Θ.θ (Θ.ω (g, h) φ) * y g ∂ν

theorem lift_def (φ : X) (y : adelicUnitaryGroup E s → ℂ) (h : adelicUnitaryGroup E t) :
    Θ.lift ν φ y h = ∫ g, Θ.θ (Θ.ω (g, h) φ) * y g ∂ν :=
  (rfl)

/-- The lift of the zero function is zero. -/
@[simp]
theorem lift_zero (φ : X) (h : adelicUnitaryGroup E t) : Θ.lift ν φ 0 h = 0 := by
  simp [lift_def]

/-- The lift is homogeneous in the function. -/
theorem lift_smul (φ : X) (c : ℂ) (y : adelicUnitaryGroup E s → ℂ) (h : adelicUnitaryGroup E t) :
    Θ.lift ν φ (c • y) h = c * Θ.lift ν φ y h := by
  simp only [lift_def, Pi.smul_apply, smul_eq_mul, mul_left_comm _ c, integral_const_mul]

/-- The lift is additive in the function, for integrable integrands. -/
theorem lift_add (φ : X) {y y' : adelicUnitaryGroup E s → ℂ} {h : adelicUnitaryGroup E t}
    (hy : Integrable (fun g ↦ Θ.θ (Θ.ω (g, h) φ) * y g) ν)
    (hy' : Integrable (fun g ↦ Θ.θ (Θ.ω (g, h) φ) * y' g) ν) :
    Θ.lift ν φ (y + y') h = Θ.lift ν φ y h + Θ.lift ν φ y' h := by
  simp only [lift_def, Pi.add_apply, mul_add]
  exact integral_add hy hy'

/-- The lift is homogeneous in the datum. -/
theorem lift_smul_datum (c : ℂ) (φ : X) (y : adelicUnitaryGroup E s → ℂ)
    (h : adelicUnitaryGroup E t) : Θ.lift ν (c • φ) y h = c * Θ.lift ν φ y h := by
  simp only [lift_def, map_smul, smul_eq_mul, mul_assoc, integral_const_mul]

/-- The lift is additive in the datum, for integrable integrands. -/
theorem lift_add_datum {φ φ' : X} {y : adelicUnitaryGroup E s → ℂ} {h : adelicUnitaryGroup E t}
    (hφ : Integrable (fun g ↦ Θ.θ (Θ.ω (g, h) φ) * y g) ν)
    (hφ' : Integrable (fun g ↦ Θ.θ (Θ.ω (g, h) φ') * y g) ν) :
    Θ.lift ν (φ + φ') y h = Θ.lift ν φ y h + Θ.lift ν φ' y h := by
  simp only [lift_def, map_add, add_mul]
  exact integral_add hφ hφ'

/-- Right translation of the argument of the lift by `k` is the lift with datum `ω (1, k) φ`. -/
theorem lift_mul_right (φ : X) (y : adelicUnitaryGroup E s → ℂ) (h k : adelicUnitaryGroup E t) :
    Θ.lift ν φ y (h * k) = Θ.lift ν (Θ.ω (1, k) φ) y h := by
  have hω (g : adelicUnitaryGroup E s) : Θ.ω (g, h * k) φ = Θ.ω (g, h) (Θ.ω (1, k) φ) := by
    rw [← mul_apply_eq_comp, ← map_mul, Prod.mk_mul_mk, mul_one]
  simp only [lift_def, hω]

/-- The lift is left invariant under the rational points of `T`. -/
theorem lift_rationalPoints_mul (φ : X) (y : adelicUnitaryGroup E s → ℂ)
    {γ : adelicUnitaryGroup E t} (hγ : γ ∈ T.rationalPoints) (h : adelicUnitaryGroup E t) :
    Θ.lift ν φ y (γ * h) = Θ.lift ν φ y h := by
  have hθ (g : adelicUnitaryGroup E s) : Θ.θ (Θ.ω (g, γ * h) φ) = Θ.θ (Θ.ω (g, h) φ) := by
    simpa using Θ.theta_rationalPoints_mul 1 (one_mem _) γ hγ g h φ
  simp only [lift_def, hθ]

section Finite

variable [OpensMeasurableSpace (adelicUnitaryGroup E s)] [IsFiniteMeasure ν]
  {y : adelicUnitaryGroup E s → ℂ}

/-- For `y` of rapid decay and a finite measure `ν`, the integrand `g ↦ θ (ω (g, h) φ) y(g)` of
the lift is integrable. -/
theorem integrable_theta_omega_mul (hy : S.HasRapidDecay y) (hym : AEStronglyMeasurable y ν)
    (φ : X) (h : adelicUnitaryGroup E t) :
    Integrable (fun g ↦ Θ.θ (Θ.ω (g, h) φ) * y g) ν := by
  obtain ⟨C, -, A, hC⟩ := Θ.exists_norm_theta_omega_mul_le hy
  exact .of_bound ((by fun_prop : Continuous fun g ↦ Θ.θ (Θ.ω (g, h) φ)).aestronglyMeasurable.mul
    hym) _ (.of_forall fun g ↦ hC φ g h)

omit [OpensMeasurableSpace (adelicUnitaryGroup E s)] in
/-- For `y` of rapid decay, the lift is bounded by `C ‖φ‖ ht_T(h) ^ A`. -/
theorem exists_norm_lift_le (hy : S.HasRapidDecay y) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ A : ℕ, ∀ (φ : X) h, ‖Θ.lift ν φ y h‖ ≤ C * ‖φ‖ * T.height h ^ A := by
  obtain ⟨C, hC₀, A, hC⟩ := Θ.exists_norm_theta_omega_mul_le hy
  refine ⟨ν.real univ * C, by positivity, A, fun φ h ↦ ?_⟩
  exact (norm_integral_le_of_norm_le_const (.of_forall fun g ↦ hC φ g h)).trans_eq (by ring)

/-- For `y` of rapid decay, the values of the lift are continuous linear forms of the datum: there
are `L_h` with `L_φ y (h) = L_h φ`. -/
theorem exists_continuousLinearMap_lift (hy : S.HasRapidDecay y)
    (hym : AEStronglyMeasurable y ν) :
    ∃ L : adelicUnitaryGroup E t → X →L[ℂ] ℂ, ∀ (φ : X) h, Θ.lift ν φ y h = L h φ := by
  obtain ⟨C, -, A, hC⟩ := Θ.exists_norm_lift_le ν hy
  let L (h : adelicUnitaryGroup E t) : X →ₗ[ℂ] ℂ :=
    { toFun φ := Θ.lift ν φ y h
      map_add' φ φ' := Θ.lift_add_datum ν (Θ.integrable_theta_omega_mul ν hy hym φ h)
        (Θ.integrable_theta_omega_mul ν hy hym φ' h)
      map_smul' c φ := Θ.lift_smul_datum ν c φ y h }
  refine ⟨fun h ↦ (L h).mkContinuous (C * T.height h ^ A) fun φ ↦ ?_, fun φ h ↦ ?_⟩
  · exact (hC φ h).trans_eq (by ring)
  · rw [LinearMap.mkContinuous_apply]
    simp [L]

/-- The lifts of a function of rapid decay by an integrable family of data are integrable. -/
theorem integrable_lift {Z : Type*} [MeasurableSpace Z] {μ : Measure Z} {ψ : Z → X}
    (hy : S.HasRapidDecay y) (hym : AEStronglyMeasurable y ν) (hψ : Integrable ψ μ)
    (h : adelicUnitaryGroup E t) : Integrable (fun z ↦ Θ.lift ν (ψ z) y h) μ := by
  obtain ⟨L, hL⟩ := Θ.exists_continuousLinearMap_lift ν hy hym
  simpa only [hL] using (L h).integrable_comp hψ

/-- The lift of a function of rapid decay by the integral of an integrable family of data is the
integral of the lifts. -/
theorem lift_integral_datum [CompleteSpace X] {Z : Type*} [MeasurableSpace Z] {μ : Measure Z}
    {ψ : Z → X} (hy : S.HasRapidDecay y) (hym : AEStronglyMeasurable y ν) (hψ : Integrable ψ μ)
    (h : adelicUnitaryGroup E t) :
    Θ.lift ν (∫ z, ψ z ∂μ) y h = ∫ z, Θ.lift ν (ψ z) y h ∂μ := by
  obtain ⟨L, hL⟩ := Θ.exists_continuousLinearMap_lift ν hy hym
  simpa only [hL] using ((L h).integral_comp_comm hψ).symm

/-- For `y` of rapid decay, the lift is continuous. -/
theorem continuous_lift (hy : S.HasRapidDecay y) (hym : AEStronglyMeasurable y ν) (φ : X) :
    Continuous (Θ.lift ν φ y) := by
  -- `L_φ y (h) = L_1 (ω (1, h) φ)`, a continuous linear form of a continuous orbit map.
  obtain ⟨L, hL⟩ := Θ.exists_continuousLinearMap_lift ν hy hym
  have hlift : Θ.lift ν φ y = fun h ↦ L 1 (Θ.ω (1, h) φ) :=
    funext fun h ↦ by rw [← hL, ← lift_mul_right, one_mul]
  rw [hlift]
  fun_prop

omit [OpensMeasurableSpace (adelicUnitaryGroup E s)] in
/-- For `y` of rapid decay, the lift has moderate growth on `G(t)`. -/
theorem hasModerateGrowth_lift (hy : S.HasRapidDecay y) (φ : X) :
    T.HasModerateGrowth (Θ.lift ν φ y) := by
  obtain ⟨C, -, A, hC⟩ := Θ.exists_norm_lift_le ν hy
  exact T.hasModerateGrowth_iff.2 ⟨C * ‖φ‖, A, hC φ⟩

end Finite

/-- **Equivariance of the lift.** Over `Γ_S \ G(s)`, for the cutoff measure of a right invariant
measure `μ`, and `y` left invariant under `Γ_S`:
`L_{ω (k, k') φ} (g ↦ y (g k)) (h) = L_φ y (h k')`. -/
theorem lift_omega_comp_mul_right [OpensMeasurableSpace (adelicUnitaryGroup E s)]
    [MeasurableMul₂ (adelicUnitaryGroup E s)] [Countable S.rationalPoints]
    {μ : Measure (adelicUnitaryGroup E s)} [SFinite μ] [μ.IsMulRightInvariant]
    [SMulInvariantMeasure S.rationalPoints (adelicUnitaryGroup E s) μ]
    [HasOrbitCutoff (Measure.count : Measure S.rationalPoints) (adelicUnitaryGroup E s)]
    {y : adelicUnitaryGroup E s → ℂ} (hym : Measurable y)
    (hy : ∀ γ ∈ S.rationalPoints, ∀ g, y (γ * g) = y g) (φ : X) (k : adelicUnitaryGroup E s)
    (k' h : adelicUnitaryGroup E t) :
    Θ.lift (S.rationalPoints.cutoffMeasure μ) (Θ.ω (k, k') φ) (fun g ↦ y (g * k)) h =
      Θ.lift (S.rationalPoints.cutoffMeasure μ) φ y (h * k') := by
  have : MeasurableSMul₂ S.rationalPoints (adelicUnitaryGroup E s) :=
    ⟨measurable_fst.subtypeVal.mul measurable_snd⟩
  have hω (g : adelicUnitaryGroup E s) : Θ.ω (g, h) (Θ.ω (k, k') φ) = Θ.ω (g * k, h * k') φ := by
    rw [← mul_apply_eq_comp, ← map_mul, Prod.mk_mul_mk]
  simp only [lift_def, hω]
  -- Right translation by `k` preserves the distribution of a `Γ_S`-invariant function.
  refine (identDistrib_cutoffMeasure_mul_right (F := fun g ↦ Θ.θ (Θ.ω (g, h * k') φ) * y g) k
    ((by fun_prop : Continuous fun g ↦ Θ.θ (Θ.ω (g, h * k') φ)).measurable.mul hym)
    fun γ g ↦ ?_).integral_eq
  simp only [Subgroup.smul_def, smul_eq_mul, Θ.theta_omega_rationalPoints_mul γ.property,
    hy _ γ.property]

section Product

variable [OpensMeasurableSpace (adelicUnitaryGroup E s)] [IsFiniteMeasure ν]
  {y : adelicUnitaryGroup E s → ℂ}

/-- **Integrability against a moderate weight.** Let `U` be a third hermitian space with a finite
measure `ν'` on `G(u)`, `w` of moderate growth and `F` of rapid decay on `G(u)`, and `c` a
measurable map `G(u) → G(t)` with `ht_T(c z) ≤ B ht_U(z)`. For `y` of rapid decay on `G(s)`, the
function `(z, g) ↦ w(z) F(z) θ (ω (g, c z) φ) y(g)` is integrable for `ν' × ν`. -/
theorem integrable_mul_theta_omega_mul {m : Type*} [Fintype m] [DecidableEq m] {u : m → ℤˣ}
    {U : FramedHermitianSpace E u} [MeasurableSpace (adelicUnitaryGroup E u)]
    [MeasurableSpace (adelicUnitaryGroup E t)] [OpensMeasurableSpace (adelicUnitaryGroup E t)]
    (ν' : Measure (adelicUnitaryGroup E u))
    [IsFiniteMeasure ν'] {w F : adelicUnitaryGroup E u → ℂ}
    {c : adelicUnitaryGroup E u → adelicUnitaryGroup E t} (hw : U.HasModerateGrowth w)
    (hwm : AEStronglyMeasurable w ν') (hF : U.HasRapidDecay F) (hFm : AEStronglyMeasurable F ν')
    (hc : Measurable c) (hcB : ∃ B : ℝ, ∀ z, T.height (c z) ≤ B * U.height z)
    (hy : S.HasRapidDecay y) (hym : AEStronglyMeasurable y ν) (φ : X) :
    Integrable (fun p : adelicUnitaryGroup E u × adelicUnitaryGroup E s ↦
      w p.1 * F p.1 * (Θ.θ (Θ.ω (p.2, c p.1) φ) * y p.2)) (ν'.prod ν) := by
  -- The integrand is bounded: the decay of `w F` absorbs `ht_T(c z) ^ A`.
  obtain ⟨C, hC₀, A, hC⟩ := Θ.exists_norm_theta_omega_mul_le hy
  obtain ⟨D, hD⟩ := (hw.mul_hasRapidDecay hF).exists_norm_mul_height_comp_pow_le hcB A
  have hmeas : AEStronglyMeasurable (fun p : adelicUnitaryGroup E u × adelicUnitaryGroup E s ↦
      w p.1 * F p.1 * (Θ.θ (Θ.ω (p.2, c p.1) φ) * y p.2)) (ν'.prod ν) :=
    ((hwm.mul hFm).comp_fst).mul
      (((by fun_prop : Continuous fun q : adelicUnitaryGroup E s × adelicUnitaryGroup E t ↦
        Θ.θ (Θ.ω q φ)).measurable.comp (measurable_snd.prodMk (hc.comp measurable_fst))
        ).aestronglyMeasurable.mul hym.comp_snd)
  refine .of_bound hmeas (C * ‖φ‖ * D) (.of_forall fun ⟨z, g⟩ ↦ ?_)
  calc ‖w z * F z * (Θ.θ (Θ.ω (g, c z) φ) * y g)‖
      ≤ ‖(w * F) z‖ * (C * ‖φ‖ * T.height (c z) ^ A) := by
        rw [norm_mul, Pi.mul_apply]
        gcongr
        exact hC φ g (c z)
    _ = C * ‖φ‖ * (‖(w * F) z‖ * T.height (c z) ^ A) := by ring
    _ ≤ C * ‖φ‖ * D := by gcongr; exact hD z

omit [OpensMeasurableSpace (adelicUnitaryGroup E s)] in
/-- **The weighted seesaw identity.** Suppose that the theta kernels `Θ` for `S`, `T` and `Θ'` for
`S'`, `T'` agree up to weights, `N(g) θ' (ω' (x, n g) φ') = M(x) θ (ω (g, m x) φ)`, where `N` has
moderate growth, `n` is measurable and the height of `n g` is at most a multiple of the height of
`g`. Then `∫ N(g) y(g) L'_{φ'} f (n g) dν = ∫ M(x) f(x) L_φ y (m x) dν'` for `y` and `f` of rapid
decay, if `N`, `y` and `f` are almost everywhere strongly measurable. Nothing else is asked of `M`
and `m`. -/
theorem integral_mul_lift_comp_eq_of_kernel_eq {ι' κ' X' : Type*} [Fintype ι'] [DecidableEq ι']
    [Fintype κ'] [DecidableEq κ'] {s' : ι' → ℤˣ} {t' : κ' → ℤˣ} {S' : FramedHermitianSpace E s'}
    {T' : FramedHermitianSpace E t'} [NormedAddCommGroup X'] [NormedSpace ℂ X']
    [MeasurableSpace (adelicUnitaryGroup E s')] [OpensMeasurableSpace (adelicUnitaryGroup E s')]
    [MeasurableSpace (adelicUnitaryGroup E t')] [OpensMeasurableSpace (adelicUnitaryGroup E t')]
    (ν' : Measure (adelicUnitaryGroup E s')) [IsFiniteMeasure ν'] (Θ' : ThetaKernel S' T' X')
    {N : adelicUnitaryGroup E s → ℂ} {n : adelicUnitaryGroup E s → adelicUnitaryGroup E t'}
    {M f : adelicUnitaryGroup E s' → ℂ} {m : adelicUnitaryGroup E s' → adelicUnitaryGroup E t}
    (hN : S.HasModerateGrowth N) (hNm : AEStronglyMeasurable N ν) (hn : Measurable n)
    (hnB : ∃ B : ℝ, ∀ g, T'.height (n g) ≤ B * S.height g) (hy : S.HasRapidDecay y)
    (hym : AEStronglyMeasurable y ν) (hf : S'.HasRapidDecay f) (hfm : AEStronglyMeasurable f ν')
    {φ : X} {φ' : X'}
    (hker : ∀ g x, N g * Θ'.θ (Θ'.ω (x, n g) φ') = M x * Θ.θ (Θ.ω (g, m x) φ)) :
    ∫ g, N g * y g * Θ'.lift ν' φ' f (n g) ∂ν = ∫ x, M x * f x * Θ.lift ν φ y (m x) ∂ν' := by
  have hint := Θ'.integrable_mul_theta_omega_mul ν' ν hN hNm hy hym hn hnB hf hfm φ'
  calc ∫ g, N g * y g * Θ'.lift ν' φ' f (n g) ∂ν
      = ∫ g, ∫ x, N g * y g * (Θ'.θ (Θ'.ω (x, n g) φ') * f x) ∂ν' ∂ν := by
        simp only [lift_def, integral_const_mul]
    _ = ∫ x, ∫ g, N g * y g * (Θ'.θ (Θ'.ω (x, n g) φ') * f x) ∂ν ∂ν' :=
        integral_integral_swap hint
    _ = ∫ x, M x * f x * Θ.lift ν φ y (m x) ∂ν' := by
        simp only [lift_def, ← integral_const_mul]
        congr 1 with x
        congr 1 with g
        linear_combination y g * f x * hker g x

variable [MeasurableSpace (adelicUnitaryGroup E t)] [OpensMeasurableSpace (adelicUnitaryGroup E t)]
  (ν' : Measure (adelicUnitaryGroup E t)) [IsFiniteMeasure ν'] {y' : adelicUnitaryGroup E t → ℂ}

/-- **Transposition of the lift.** For `y` and `y'` of rapid decay on `G(s)` and `G(t)`,
`∫ y' · L_φ y dν' = ∫ y · L^t_φ y' dν`, where `L^t` is the lift of the kernel `Θ.swap` with the
groups exchanged. -/
theorem integral_mul_lift_eq_integral_mul_swap_lift (hy : S.HasRapidDecay y)
    (hym : AEStronglyMeasurable y ν) (hy' : T.HasRapidDecay y') (hy'm : AEStronglyMeasurable y' ν')
    (φ : X) :
    ∫ h, y' h * Θ.lift ν φ y h ∂ν' = ∫ g, y g * Θ.swap.lift ν' φ y' g ∂ν := by
  -- The seesaw identity for `Θ.swap` and `Θ`, with weights `1` and identity maps.
  simpa using Θ.swap.integral_mul_lift_comp_eq_of_kernel_eq ν' ν Θ (N := fun _ ↦ 1)
    (M := fun _ ↦ 1) (n := id) (m := id) (hasModerateGrowth_const 1) aestronglyMeasurable_const
    measurable_id ⟨1, fun h ↦ (one_mul _).ge⟩ hy' hy'm hy hym (φ := φ) (φ' := φ) fun h g ↦ by simp

/-- **The adjoint of the lift is the descent.** For `y` and `y'` of rapid decay on `G(s)` and
`G(t)`, `⟨y', L_φ y⟩ = ⟨conj (L^t_φ (conj y')), y⟩` for the Petersson products of `ν'` and `ν`. -/
theorem petersson_lift (hy : S.HasRapidDecay y) (hym : AEStronglyMeasurable y ν)
    (hy' : T.HasRapidDecay y') (hy'm : AEStronglyMeasurable y' ν') (φ : X) :
    adelicUnitaryGroup.petersson ν' y' (Θ.lift ν φ y) =
      adelicUnitaryGroup.petersson ν (fun g ↦ conj (Θ.swap.lift ν' φ (fun h ↦ conj (y' h)) g))
        y := by
  rw [adelicUnitaryGroup.petersson_def, adelicUnitaryGroup.petersson_def,
    Θ.integral_mul_lift_eq_integral_mul_swap_lift ν ν' hy hym
      (hy'.of_norm_le fun h ↦ (Complex.norm_conj (y' h)).le)
      (Complex.continuous_conj.comp_aestronglyMeasurable hy'm) φ]
  simp only [Complex.conj_conj, mul_comm]

end Product

end ThetaKernel

end TauCeti.FramedHermitianSpace
