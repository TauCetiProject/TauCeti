/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.BoundaryValue.Sobolev
public import TauCeti.Analysis.Sobolev.GraphStep.Basic
public import TauCeti.Analysis.Sobolev.Strip.Basic
public import TauCeti.MeasureTheory.Function.Lp.Curry
public import TauCeti.MeasureTheory.Function.Lp.Submodule
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import TauCeti.Analysis.Distribution.TestFunction.Lp
import TauCeti.Analysis.Distribution.TestFunction.Prod
import TauCeti.Analysis.Sobolev.Strip.ProductSection
import TauCeti.MeasureTheory.Function.Lp.Basic
import TauCeti.MeasureTheory.Function.Lp.CastMeasure
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Measure.Restrict

/-!
# Sections of `W^{1,2}` of the strip as paths of paths on the segment

Let `X` be a real Banach space and `F₀`, `F₁` two subspaces of `X`. An element
`x = (ξ, ξ_s, ξ_t)` of the Sobolev space `W^{1,2}_F(ℝ × [0, 1], X)` of sections of the strip with
boundary values in `F₀` and `F₁` (`TauCeti.StripSobolev.H1 F₀ F₁`) is a section `ξ` with its two
weak partial derivatives. Reading each slice `ξ(s, ·)` as a path on the segment `[0, 1]` turns `x`
into a path of paths. This file shows that this path lies in
`L²(ℝ, H1 F₀ F₁) ∩ W^{1,2}(ℝ, L²((0, 1], X))`, where `H1 F₀ F₁ = TauCeti.PathSobolev.H1 F₀ F₁` is
the Sobolev space of paths with boundary values in `F₀` and `F₁`. This is the common domain of
Robbin and Salamon on which the linearized Floer operator `∂s + J (∂t - S(s))` along a strip with
Lagrangian boundary conditions is the trajectory operator
`TauCeti.WeakDerivStep.familyDomainTrajectoryOperator` of the boundary value operators
`J (d/dt - S(s))` (`TauCeti.Analysis.ODE.BoundaryValue.Strip`), and on which its index is a spectral
flow. Slicing is the map through which a strip operator on `W^{1,2}_F(ℝ × [0, 1], X)` is compared
with that trajectory operator; this file constructs it and shows that it is bounded below. Slicing
intertwines the two realizations of a strip operator
(`TauCeti.StripSobolev.familyDomainTrajectoryOperator_sliceH1L_ae_eq`, in
`TauCeti.Analysis.Sobolev.Strip.Slicing.TrajectoryOperator`), and it is onto at transverse
Lagrangian boundary conditions (`TauCeti.StripSobolev.surjective_sliceH1L`, in
`TauCeti.Geometry.Symplectic.Floer.Sobolev.Strip.Slice`).

* **Slices.** By Fubini's theorem for Bochner spaces (`MeasureTheory.Lp.curryEquiv`), sending a
  section `f` of the strip to the path `s ↦ f(s, ·)` of its slices is a linear isometric
  equivalence `Lᵖ(ℝ × [0, 1], E) ≃ Lᵖ(ℝ, Lᵖ((0, 1], E))` for `1 ≤ p < ∞`
  (`TauCeti.StripSobolev.sliceLpₗᵢ`, with the slice formula
  `TauCeti.StripSobolev.ae_ae_sliceLpₗᵢ_apply`).
* **Boundary conditions.** For a test section `ξ` each slice `t ↦ ξ(s, t)` is a `C¹` path with
  boundary values in `F₀` and `F₁`, whose jet is the slice of `(ξ, ξ_t)`. Since the paths in
  `L²(ℝ, L²((0, 1], X × X))` that take values in the closed subspace `PathSobolev.H1 F₀ F₁`
  almost everywhere form a closed subspace (`Submodule.isClosed_lp`), the slices of `(ξ, ξ_t)` lie
  in `H1 F₀ F₁` for almost every `s` for every element of `H1 F₀ F₁` of the strip. So the slices of
  the value and of the `t`-derivative are the value and the derivative of a path in `H1 F₀ F₁` of
  the segment.
* **The `s`-derivative.** If `g ∈ Lᵖ(ℝ × [0, 1], X)` is the weak `s`-derivative of `f` on the open
  strip, the path of slices of `g` is the weak derivative of the path of slices of `f`
  (`TauCeti.StripSobolev.hasWeakLineDerivOn_sliceLpₗᵢ`). Pair the defect
  `∫ φ' f(s, ·) + ∫ φ g(s, ·)`, for a test function `φ` of `s`, with a test function `ψ` of `t`
  supported in `(0, 1)`: by Fubini's theorem it is the pairing of `f` and `g` with the product
  test function `φ(s) ψ(t)` of the open strip, which vanishes by the weak derivative identity on
  the strip. By the fundamental lemma of the calculus of variations the defect vanishes. For `x`
  this applies to `ξ` and `ξ_s` (`TauCeti.StripSobolev.hasWeakLineDerivOn_derivSL`).
* **The slicing map.** The two facts assemble into the continuous linear map
  `TauCeti.StripSobolev.sliceH1L` from `W^{1,2}_F(ℝ × [0, 1], X)` to
  `L²(ℝ, H1 F₀ F₁) ∩ W^{1,2}(ℝ, L²((0, 1], X))`, the domain of the trajectory operators of the
  value map `H1 F₀ F₁ → L²((0, 1], X)`. The value of its path is the path of slices of `ξ`
  (`TauCeti.StripSobolev.ae_valueL_prev_sliceH1L`), the derivative of its path on the segment is
  the path of slices of `ξ_t` (`TauCeti.StripSobolev.ae_derivL_prev_sliceH1L`), and its weak
  derivative is the path of slices of `ξ_s`
  (`TauCeti.StripSobolev.ae_weakFDeriv_sliceH1L_apply_one`).
* **Bounded below.** `‖x‖ ≤ 2 ‖sliceH1L F₀ F₁ x‖`
  (`TauCeti.StripSobolev.norm_le_two_mul_norm_sliceH1L`), so slicing is injective with closed
  range (`TauCeti.StripSobolev.injective_sliceH1L`,
  `TauCeti.StripSobolev.isClosed_range_sliceH1L`). When it is moreover onto, it is an isomorphism
  of Banach spaces (`TauCeti.StripSobolev.sliceH1Equiv`, in
  `TauCeti.Analysis.Sobolev.Strip.Slicing.TrajectoryOperator`).

The construction follows the slicing of the cylinder into paths of loops,
`TauCeti.CylinderSobolev.sliceH1L` in `TauCeti.Analysis.Sobolev.Cylinder.Slice.Sobolev`, where
the slices are read through their Fourier coefficients; here the boundary conditions replace the
periodicity and the slices are read directly in `L²((0, 1], X)`.

## Main definitions

* `TauCeti.StripSobolev.sliceLpₗᵢ`: `Lᵖ(ℝ × [0, 1], E) ≃ Lᵖ(ℝ, Lᵖ((0, 1], E))`, by slices.
* `TauCeti.StripSobolev.sliceLpEquiv`: the same isomorphism onto the target of the trajectory
  operators, over `volume.restrict ⊤`.
* `TauCeti.StripSobolev.sliceH1L`: slicing
  `W^{1,2}_F(ℝ × [0, 1], X) → L²(ℝ, H1 F₀ F₁) ∩ W^{1,2}(ℝ, L²((0, 1], X))`.

## Main results

* `TauCeti.StripSobolev.ae_ae_sliceLpₗᵢ_apply`: the slice formula.
* `TauCeti.StripSobolev.hasWeakLineDerivOn_sliceLpₗᵢ`: the slices of a weak `s`-derivative are
  the weak derivative of the slices.
* `TauCeti.StripSobolev.ae_valueL_prev_sliceH1L`,
  `TauCeti.StripSobolev.ae_derivL_prev_sliceH1L`,
  `TauCeti.StripSobolev.ae_weakFDeriv_sliceH1L_apply_one`: the components of `sliceH1L`.
* `TauCeti.StripSobolev.norm_le_two_mul_norm_sliceH1L`: slicing is bounded below.

## References

* J. Robbin and D. Salamon, *The spectral flow and the Maslov index*, Bull. London Math. Soc.
  **27** (1995), 1–33, §§3–5 (the operator `∂s + A(s)` on the common domain
  `W^{1,2}(ℝ, H) ∩ L²(ℝ, W)`, and its application to Cauchy–Riemann operators on the strip with
  Lagrangian boundary conditions).
* A. Floer, *Morse theory for Lagrangian intersections*, J. Differential Geom. **28** (1988),
  513–547 (the linearized operator on strips with Lagrangian boundary conditions).
-/

public section

noncomputable section

open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Distributions ContDiff LineDeriv

namespace TauCeti.StripSobolev

local notation "μ₁" => (volume.restrict (Ioc (0 : ℝ) 1))

local notation "μ₀" => (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))

/-! ### Sections of the strip as paths on the segment -/

section Slice

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The cast `Lᵖ(ℝ, E) ≃ Lᵖ(ℝ, E)` from Lebesgue measure to its restriction to `⊤`. -/
private def castTop : Lp E p (volume : Measure ℝ) ≃ₗᵢ[ℝ] Lp E p μ₀ :=
  castLpₗᵢ (Measure.restrict_coe_opens_top (volume : Measure ℝ)).symm

variable [CompleteSpace E]

/-- **Sections of the strip as paths on the segment.** For `1 ≤ p < ∞`, the linear isometric
equivalence `Lᵖ(ℝ × [0, 1], E) ≃ Lᵖ(ℝ, Lᵖ((0, 1], E))` sending a section `f` to the path
`s ↦ f(s, ·)` of its slices (`TauCeti.StripSobolev.ae_ae_sliceLpₗᵢ_apply`). -/
def sliceLpₗᵢ (hp : p ≠ ⊤) :
    Lp E p stripMeasure ≃ₗᵢ[ℝ] Lp (Lp E p μ₁) p (volume : Measure ℝ) :=
  (castLpₗᵢ stripMeasure_eq_prod_Ioc).trans (Lp.curryEquiv ℝ E volume μ₁ hp)

/-- **The slice formula.** For almost every `s`, the value at `s` of the path of slices of `f` is
represented by the slice `t ↦ f (s, t)`. -/
theorem ae_ae_sliceLpₗᵢ_apply (hp : p ≠ ⊤) (f : Lp E p stripMeasure) :
    ∀ᵐ s, ∀ᵐ t ∂μ₁, sliceLpₗᵢ hp f s t = f (s, t) := by
  have h := Lp.ae_ae_curryₗᵢ_apply ℝ hp (castLpₗᵢ (𝕜 := ℝ) stripMeasure_eq_prod_Ioc f)
  simp only [coeFn_castLpₗᵢ] at h
  simpa only [sliceLpₗᵢ, LinearIsometryEquiv.trans_apply, Lp.curryEquiv_apply] using h

/-- **Slicing onto the trajectory target.** Slicing, as a linear isometric equivalence
`Lᵖ(ℝ × [0, 1], E) ≃ Lᵖ(ℝ, Lᵖ((0, 1], E))` onto the `Lᵖ` space over `volume.restrict ⊤` that is
the target of the trajectory operators `TauCeti.WeakDerivStep.familyDomainTrajectoryOperator` and
carries the weak-derivative graphs. It is `TauCeti.StripSobolev.sliceLpₗᵢ` followed by the change
of measure `volume = volume.restrict ⊤`. -/
def sliceLpEquiv (hp : p ≠ ⊤) : Lp E p stripMeasure ≃ₗᵢ[ℝ] Lp (Lp E p μ₁) p μ₀ :=
  (sliceLpₗᵢ hp).trans castTop

/-- The path `sliceLpEquiv hp f` is the path of slices `sliceLpₗᵢ hp f` of `f`. -/
theorem coeFn_sliceLpEquiv (hp : p ≠ ⊤) (f : Lp E p stripMeasure) (s : ℝ) :
    sliceLpEquiv hp f s = sliceLpₗᵢ hp f s := by
  rw [sliceLpEquiv, LinearIsometryEquiv.trans_apply, castTop, coeFn_castLpₗᵢ]

end Slice

/-! ### The weak `s`-derivative of the path of slices -/

section WeakDeriv

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] {p : ℝ≥0∞}
  [Fact (1 ≤ p)]

/-- Pairing the path of slices of `f`, weighted by `φ(s)`, with a test function `ψ` of `t` is
pairing `f` with the product `φ(s) ψ(t)` over the strip. -/
private theorem lpPairingCLM_integral_smul_sliceLpₗᵢ (hp : p ≠ ⊤) (f : Lp X p stripMeasure)
    {φ : ℝ → ℝ} (hφ : Continuous φ) (hφc : HasCompactSupport φ)
    (ψ : 𝓓(⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩, ℝ)) :
    TestFunction.lpPairingCLM (ContinuousLinearMap.lsmul ℝ ℝ) p μ₁ ψ
        (∫ s, φ s • sliceLpₗᵢ hp f s) =
      ∫ z, (φ z.1 * ψ z.2) • f z ∂stripMeasure := by
  have hint : Integrable (fun s ↦ φ s • sliceLpₗᵢ hp f s) volume :=
    ((Lp.memLp _).locallyIntegrable Fact.out).integrable_smul_left_of_hasCompactSupport hφ hφc
  rw [← (TestFunction.lpPairingCLM (ContinuousLinearMap.lsmul ℝ ℝ) p μ₁ ψ).integral_comp_comm hint,
    integral_mul_smul_eq_integral_smul_slice ((Lp.memLp f).locallyIntegrable Fact.out) hφ hφc
      ψ.continuous]
  refine integral_congr_ae ?_
  filter_upwards [ae_ae_sliceLpₗᵢ_apply hp f] with s hs
  rw [map_smul, TestFunction.lpPairingCLM_apply, integral_Icc_eq_integral_Ioc]
  exact congrArg (φ s • ·) (integral_congr_ae (hs.mono fun t ht ↦ by
    simp only [ht, ContinuousLinearMap.lsmul_apply]))

/-- **The `s`-derivative of the slices.** If `g` is the weak `s`-derivative of `f` on the open
strip, the defect `∫ φ' f(s, ·) + ∫ φ g(s, ·)` of the paths of slices vanishes for every test
function `φ` of `s`. -/
private theorem integral_deriv_smul_add_integral_smul_eq_zero (hp : p ≠ ⊤)
    {f g : Lp X p stripMeasure}
    (h : HasWeakLineDerivOn stripMeasure ⟨univ ×ˢ Ioo 0 1, isOpen_univ.prod isOpen_Ioo⟩ f g (1, 0))
    (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    (∫ s, deriv φ s • sliceLpₗᵢ hp f s) + ∫ s, φ s • sliceLpₗᵢ hp g s = 0 := by
  set A := (∫ s, deriv φ s • sliceLpₗᵢ hp f s) + ∫ s, φ s • sliceLpₗᵢ hp g s with hA
  have hφ : ContDiff ℝ 1 (φ : ℝ → ℝ) := φ.contDiff.of_le (by simp)
  -- Paired with a test function of `t` supported in `(0, 1)`, `A` is the pairing of `f` and `g`
  -- with a product test function of the open strip, which vanishes.
  have hpair : ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ioo 0 1 →
      ∫ t, ψ t • A t ∂μ₁ = 0 := by
    intro ψ hψ hψc hψs
    let ψ' : 𝓓(⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩, ℝ) := ⟨ψ, hψ, hψc, hψs⟩
    have hP := TestFunction.lpPairingCLM_apply (ContinuousLinearMap.lsmul ℝ ℝ) (p := p) (ν := μ₁)
      ψ' A
    simp only [ψ', TestFunction.coe_mk, ContinuousLinearMap.lsmul_apply] at hP
    rw [← hP, hA, map_add,
      lpPairingCLM_integral_smul_sliceLpₗᵢ hp _ (hφ.continuous_deriv le_rfl)
        φ.hasCompactSupport.deriv ψ',
      lpPairingCLM_integral_smul_sliceLpₗᵢ hp _ φ.contDiff.continuous φ.hasCompactSupport ψ']
    have h := h.integral_lineDeriv_smul_eq_neg_integral_smul
      (TestFunction.prodSMulCLM ψ' (by simp) φ)
    have hl (s : ℝ) : ∂_{(1 : ℝ)} φ s = deriv φ s := by
      rw [TestFunction.lineDerivOp_apply_eq_fderiv, fderiv_apply_one_eq_deriv]
    simp only [← TestFunction.lineDerivOp_apply, TestFunction.lineDerivOp_prodSMulCLM,
      LineDeriv.lineDerivOp_left_zero] at h
    simp only [FunLike.coe_add, FunLike.coe_zero, Pi.add_apply, Pi.zero_apply,
      TestFunction.prodSMulCLM_apply, hl, smul_eq_mul, zero_mul, add_zero, mul_comm (ψ' _)] at h
    rw [h, neg_add_cancel]
  have hzero := isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (((Lp.memLp A).locallyIntegrable Fact.out).locallyIntegrableOn _) hpair
  have hIoo : ∀ᵐ t ∂μ₁, t ∈ Ioo (0 : ℝ) 1 := by
    rw [Measure.restrict_congr_set (Ioo_ae_eq_Ioc (a := (0 : ℝ)) (b := 1)).symm]
    exact ae_restrict_mem measurableSet_Ioo
  exact (Lp.eq_zero_iff_ae_eq_zero).2 (by filter_upwards [hzero, hIoo] with t h₁ h₂ using h₁ h₂)

/-- **The slices of a weak `s`-derivative are the weak derivative of the slices.** For
`1 ≤ p < ∞`, if `g ∈ Lᵖ(ℝ × [0, 1], X)` is the weak `s`-derivative of `f` on the open strip, then
the path `s ↦ g(s, ·)` in `Lᵖ((0, 1], X)` is the weak derivative of the path `s ↦ f(s, ·)`. -/
theorem hasWeakLineDerivOn_sliceLpₗᵢ (hp : p ≠ ⊤) {f g : Lp X p stripMeasure}
    (h : HasWeakLineDerivOn stripMeasure ⟨univ ×ˢ Ioo 0 1, isOpen_univ.prod isOpen_Ioo⟩ f g
      (1, 0)) :
    HasWeakLineDerivOn volume ⊤ (sliceLpₗᵢ hp f) (sliceLpₗᵢ hp g) 1 := by
  refine hasWeakLineDerivOn_iff_testFunction.2 ⟨inferInstance,
    ((Lp.memLp _).locallyIntegrable Fact.out).locallyIntegrableOn _,
    ((Lp.memLp _).locallyIntegrable Fact.out).locallyIntegrableOn _, fun φ ↦ ?_⟩
  have hl (s : ℝ) : lineDeriv ℝ (φ : ℝ → ℝ) s 1 = deriv φ s :=
    ((φ.contDiff.differentiable (by simp)) s).lineDeriv_eq_fderiv
  simp_rw [hl]
  exact eq_neg_of_add_eq_zero_left (integral_deriv_smul_add_integral_smul_eq_zero hp h φ)

end WeakDeriv

/-! ### The slicing map -/

section Slicing

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  {F₀ F₁ : Submodule ℝ X}

variable (X) in
/-- The value and the `t`-derivative `(ξ, ξ_s, ξ_t) ↦ (ξ, ξ_t)` of a jet. -/
private def valueDerivT : X × X × X →L[ℝ] X × X :=
  (ContinuousLinearMap.fst ℝ X (X × X)).prod
    ((ContinuousLinearMap.snd ℝ X X).comp (ContinuousLinearMap.snd ℝ X (X × X)))

omit [CompleteSpace X] in
private theorem valueDerivT_apply (v : X × X × X) : valueDerivT X v = (v.1, v.2.2) :=
  (rfl)

variable (F₀ F₁) in
/-- The path of the slices `(ξ(s, ·), ξ_t(s, ·))` of the value and the `t`-derivative of an element
of `W^{1,2}_F(ℝ × [0, 1], X)`. -/
private def slicePairL : H1 F₀ F₁ →L[ℝ] Lp (Lp (X × X) 2 μ₁) 2 (volume : Measure ℝ) :=
  (sliceLpₗᵢ (E := X × X) (p := 2) ENNReal.ofNat_ne_top).toLinearIsometry.toContinuousLinearMap ∘L
    (valueDerivT X).compLpL 2 stripMeasure ∘L (H1 F₀ F₁).subtypeL

private theorem slicePairL_apply (x : H1 F₀ F₁) :
    slicePairL F₀ F₁ x =
      sliceLpₗᵢ ENNReal.ofNat_ne_top
        ((valueDerivT X).compLpL 2 stripMeasure (x : Lp (X × X × X) 2 stripMeasure)) :=
  (rfl)

private theorem ae_ae_slicePairL_apply (x : H1 F₀ F₁) :
    ∀ᵐ s, ∀ᵐ t ∂μ₁, slicePairL F₀ F₁ x s t =
      (((x : Lp (X × X × X) 2 stripMeasure) (s, t)).1,
        ((x : Lp (X × X × X) 2 stripMeasure) (s, t)).2.2) := by
  filter_upwards [ae_ae_sliceLpₗᵢ_apply ENNReal.ofNat_ne_top
      ((valueDerivT X).compLpL 2 stripMeasure (x : Lp (X × X × X) 2 stripMeasure)),
    ae_ae_of_ae_stripMeasure ((valueDerivT X).coeFn_compLpL (p := 2)
      (x : Lp (X × X × X) 2 stripMeasure))] with s h₁ h₂
  filter_upwards [h₁, h₂] with t ht₁ ht₂
  rw [slicePairL_apply, ht₁, ht₂, valueDerivT_apply]

/-- **The slices satisfy the boundary conditions.** For almost every `s`, the slice
`(ξ(s, ·), ξ_t(s, ·))` of an element of `W^{1,2}_F(ℝ × [0, 1], X)` lies in the Sobolev space
`TauCeti.PathSobolev.H1 F₀ F₁` of paths with boundary values in `F₀` and `F₁`. -/
private theorem slicePairL_mem_lp (x : H1 F₀ F₁) :
    slicePairL F₀ F₁ x ∈ (PathSobolev.H1 F₀ F₁).lp 2 volume := by
  refine jetClosure_induction (P := fun x ↦ slicePairL F₀ F₁ x ∈ (PathSobolev.H1 F₀ F₁).lp 2 volume)
    ((Submodule.isClosed_lp _ (Submodule.isClosed_topologicalClosure _)).preimage
      (slicePairL F₀ F₁).continuous) (fun ξ ↦ ?_) x
  obtain ⟨hξ2, hξ₀, hξ₁, -⟩ := mem_testSection_iff.1 ξ.property
  have hξd : Differentiable ℝ (ξ : ℝ × ℝ → X) := hξ2.differentiable (by norm_num)
  -- Along a segment `{s} × ℝ`, the derivative of `ξ` is its partial derivative in `t`.
  have hderiv (s t : ℝ) : deriv (fun t ↦ (ξ : ℝ × ℝ → X) (s, t)) t =
      fderiv ℝ (ξ : ℝ × ℝ → X) (s, t) (0, 1) :=
    ((hξd (s, t)).hasFDerivAt.comp_hasDerivAt (f := fun t : ℝ ↦ (s, t)) t
      (HasDerivAt.prodMk (hasDerivAt_const t s) (hasDerivAt_id' t))).deriv
  rw [Submodule.mem_lp_iff]
  filter_upwards [ae_ae_slicePairL_apply (jetH1 F₀ F₁ ξ),
    ae_ae_of_ae_stripMeasure (coeFn_jetLp 2 ξ)] with s hs hj
  -- The slice at `s` is the jet of the classical path `t ↦ ξ (s, t)`.
  let w : PathSobolev.boundaryPath F₀ F₁ :=
    ⟨fun t ↦ (ξ : ℝ × ℝ → X) (s, t), PathSobolev.mem_boundaryPath_iff.2
      ⟨(hξ2.of_le (by norm_num)).comp (contDiff_const.prodMk contDiff_id), hξ₀ s, hξ₁ s⟩⟩
  have hw : slicePairL F₀ F₁ (jetH1 F₀ F₁ ξ) s = PathSobolev.jetLp F₀ F₁ w := by
    refine Lp.ext ?_
    filter_upwards [hs, hj, MemLp.coeFn_toLp (PathSobolev.memLp_pathJet w)] with t h₁ h₂ h₃
    rw [h₁, PathSobolev.jetLp_apply, h₃, coe_toJetClosure, h₂]
    simp [jet_apply, PathSobolev.pathJet_apply, w, hderiv]
  rw [hw]
  exact Submodule.le_topologicalClosure _ (LinearMap.mem_range_self _ w)

private theorem castTop_slicePairL_mem_lp (x : H1 F₀ F₁) :
    castTop (slicePairL F₀ F₁ x) ∈ (PathSobolev.H1 F₀ F₁).lp 2 μ₀ := by
  rw [Submodule.mem_lp_iff, Measure.ae_restrict_coe_opens_top]
  filter_upwards [((PathSobolev.H1 F₀ F₁).mem_lp_iff _).1 (slicePairL_mem_lp x)] with s hs
  rwa [castTop, coeFn_castLpₗᵢ]

variable (F₀ F₁) in
/-- The path in `TauCeti.PathSobolev.H1 F₀ F₁` attached to `x = (ξ, ξ_s, ξ_t)`: its value and its
derivative are the slices of `ξ` and of `ξ_t`. -/
private def pathL : H1 F₀ F₁ →L[ℝ] Lp (PathSobolev.H1 F₀ F₁) 2 μ₀ :=
  ((PathSobolev.H1 F₀ F₁).lpEquiv 2 μ₀).symm.toLinearIsometry.toContinuousLinearMap ∘L
    ((castTop.toLinearIsometry.toContinuousLinearMap ∘L slicePairL F₀ F₁).codRestrict _
      fun x ↦ by exact castTop_slicePairL_mem_lp x)

private theorem pathL_apply (x : H1 F₀ F₁) :
    pathL F₀ F₁ x = ((PathSobolev.H1 F₀ F₁).lpEquiv 2 μ₀).symm
      ⟨castTop (slicePairL F₀ F₁ x), castTop_slicePairL_mem_lp x⟩ :=
  (rfl)

private theorem ae_coe_pathL (x : H1 F₀ F₁) :
    ∀ᵐ s, ((pathL F₀ F₁ x s : PathSobolev.H1 F₀ F₁) : Lp (X × X) 2 μ₁) = slicePairL F₀ F₁ x s := by
  have h := (PathSobolev.H1 F₀ F₁).coeFn_lpEquiv_symm (p := 2) (μ := μ₀)
    ⟨castTop (slicePairL F₀ F₁ x), castTop_slicePairL_mem_lp x⟩
  rw [Filter.EventuallyEq, Measure.ae_restrict_coe_opens_top] at h
  filter_upwards [h] with s hs
  rw [← coeFn_castLpₗᵢ (𝕜 := ℝ) (Measure.restrict_coe_opens_top (volume : Measure ℝ)).symm]
  exact hs

/-- For almost every `s`, the path attached to `x` at `s` is represented by the slice
`(ξ(s, ·), ξ_t(s, ·))` of the value and the `t`-derivative of `x`. -/
private theorem ae_ae_coe_pathL_apply (x : H1 F₀ F₁) :
    ∀ᵐ s, ∀ᵐ t ∂μ₁, ((pathL F₀ F₁ x s : PathSobolev.H1 F₀ F₁) : Lp (X × X) 2 μ₁) t =
      (((x : Lp (X × X × X) 2 stripMeasure) (s, t)).1,
        ((x : Lp (X × X × X) 2 stripMeasure) (s, t)).2.2) := by
  filter_upwards [ae_coe_pathL x, ae_ae_slicePairL_apply x] with s hp hpair
  rwa [hp]

private theorem norm_pathL (x : H1 F₀ F₁) :
    ‖pathL F₀ F₁ x‖ =
      ‖(valueDerivT X).compLpL 2 stripMeasure (x : Lp (X × X × X) 2 stripMeasure)‖ := by
  rw [pathL_apply, LinearIsometryEquiv.norm_map, ← Submodule.norm_coe, Submodule.coe_mk,
    LinearIsometryEquiv.norm_map, slicePairL_apply, LinearIsometryEquiv.norm_map]

/-- The value of the path attached to `x` is the path of slices of the value `ξ` of `x`. -/
private theorem ae_valueL_pathL (x : H1 F₀ F₁) :
    ∀ᵐ s, PathSobolev.valueL F₀ F₁ (pathL F₀ F₁ x s) =
      sliceLpₗᵢ ENNReal.ofNat_ne_top (valueL F₀ F₁ 2 x) s := by
  filter_upwards [ae_ae_coe_pathL_apply x, ae_ae_sliceLpₗᵢ_apply ENNReal.ofNat_ne_top
    (valueL F₀ F₁ 2 x), ae_ae_of_ae_stripMeasure (coeFn_valueL x)] with s hp hv hcv
  refine Lp.ext ?_
  filter_upwards [PathSobolev.coeFn_valueL (pathL F₀ F₁ x s), hp, hv, hcv] with t h₁ h₂ h₃ h₄
  rw [h₁, h₂, h₃, h₄]

/-- The derivative of the path attached to `x` is the path of slices of the `t`-derivative `ξ_t`
of `x`. -/
private theorem ae_derivL_pathL (x : H1 F₀ F₁) :
    ∀ᵐ s, PathSobolev.derivL F₀ F₁ (pathL F₀ F₁ x s) =
      sliceLpₗᵢ ENNReal.ofNat_ne_top (derivTL F₀ F₁ 2 x) s := by
  filter_upwards [ae_ae_coe_pathL_apply x, ae_ae_sliceLpₗᵢ_apply ENNReal.ofNat_ne_top
    (derivTL F₀ F₁ 2 x), ae_ae_of_ae_stripMeasure (coeFn_derivTL x)] with s hp hv hcv
  refine Lp.ext ?_
  filter_upwards [PathSobolev.coeFn_derivL (pathL F₀ F₁ x s), hp, hv, hcv] with t h₁ h₂ h₃ h₄
  rw [h₁, h₂, h₃, h₄]

private theorem hasWeakLineDerivOn_pathL (x : H1 F₀ F₁) :
    HasWeakLineDerivOn volume ⊤
      ((PathSobolev.valueL F₀ F₁).compLpL 2 μ₀ (pathL F₀ F₁ x))
      (sliceLpEquiv ENNReal.ofNat_ne_top (derivSL F₀ F₁ 2 x)) 1 := by
  refine ((hasWeakLineDerivOn_sliceLpₗᵢ ENNReal.ofNat_ne_top
    (hasWeakLineDerivOn_derivSL x)).congr_ae ?_).congr_ae_deriv
    (Eventually.of_forall fun s ↦ (coeFn_sliceLpEquiv (p := 2) ENNReal.ofNat_ne_top _ s).symm)
  have h := (PathSobolev.valueL F₀ F₁).coeFn_compLpL (p := 2) (μ := μ₀) (pathL F₀ F₁ x)
  rw [Measure.ae_restrict_coe_opens_top volume] at h ⊢
  filter_upwards [h, ae_valueL_pathL x] with s hs hv
  rw [hs, hv]

/-- The path attached to `x`, paired with the path of slices of `ξ_s` as its weak derivative, lies
in the domain of the trajectory operators. -/
private theorem toLp_pathL_mem_weakDerivStep (x : H1 F₀ F₁) :
    WithLp.toLp 2 (pathL F₀ F₁ x,
      (ContinuousLinearMap.toSpanSingletonLIE ℝ
        (Lp X 2 μ₁)).toLinearIsometry.toContinuousLinearMap.compLp
          (sliceLpEquiv ENNReal.ofNat_ne_top (derivSL F₀ F₁ 2 x))) ∈
      WeakDerivStep volume ⊤ 2 ((PathSobolev.valueL F₀ F₁).compLpL 2 μ₀) :=
  (mem_weakDerivStepSubmodule_iff_hasWeakFDerivOn _ _).2
    (hasWeakLineDerivOn_pathL x).hasWeakFDerivOn_toSpanSingletonLIE_compLp

variable (F₀ F₁) in
/-- **Sections of `W^{1,2}` of the strip as paths of paths.** The continuous linear map
`W^{1,2}_F(ℝ × [0, 1], X) → L²(ℝ, H1 F₀ F₁) ∩ W^{1,2}(ℝ, L²((0, 1], X))` sending
`x = (ξ, ξ_s, ξ_t)` to the path `s ↦ ξ(s, ·)` of its slices, read in the Sobolev space
`H1 F₀ F₁ = TauCeti.PathSobolev.H1 F₀ F₁` of paths with boundary values in `F₀` and `F₁`. The value
of the path is the path of slices of `ξ` (`TauCeti.StripSobolev.ae_valueL_prev_sliceH1L`), its
derivative on the segment is the path of slices of `ξ_t`
(`TauCeti.StripSobolev.ae_derivL_prev_sliceH1L`), and its weak derivative in `s` is the path of
slices of `ξ_s` (`TauCeti.StripSobolev.ae_weakFDeriv_sliceH1L_apply_one`). The target is the
domain of the trajectory operators `u ↦ (ι ∘ u)' + A(s) u` of
`TauCeti.WeakDerivStep.familyDomainTrajectoryOperator`, for `ι` the value map
`TauCeti.PathSobolev.valueL F₀ F₁ : H1 F₀ F₁ → L²((0, 1], X)`. -/
def sliceH1L : H1 F₀ F₁ →L[ℝ]
    WeakDerivStep volume ⊤ 2 ((PathSobolev.valueL F₀ F₁).compLpL 2 μ₀) :=
  ContinuousLinearMap.codRestrict
    ((WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.toContinuousLinearMap.comp
      ((pathL F₀ F₁).prod
        (((ContinuousLinearMap.toSpanSingletonLIE ℝ
          (Lp X 2 μ₁)).toLinearIsometry.toContinuousLinearMap.compLpL 2 μ₀).comp
          ((sliceLpEquiv (E := X) (p := 2)
            ENNReal.ofNat_ne_top).toLinearIsometry.toContinuousLinearMap.comp (derivSL F₀ F₁ 2)))))
    _ toLp_pathL_mem_weakDerivStep

private theorem prev_sliceH1L (x : H1 F₀ F₁) :
    WeakDerivStep.prev _ (sliceH1L F₀ F₁ x) = pathL F₀ F₁ x := by
  simp [WeakDerivStep.prev_coe, sliceH1L]

private theorem weakFDeriv_sliceH1L (x : H1 F₀ F₁) :
    WeakDerivStep.weakFDeriv _ (sliceH1L F₀ F₁ x) =
      (ContinuousLinearMap.toSpanSingletonLIE ℝ
        (Lp X 2 μ₁)).toLinearIsometry.toContinuousLinearMap.compLp
          (sliceLpEquiv ENNReal.ofNat_ne_top (derivSL F₀ F₁ 2 x)) := by
  simp [WeakDerivStep.weakFDeriv_coe, sliceH1L]

/-- The value of the path of `sliceH1L F₀ F₁ x` is the path of slices of the value `ξ` of `x`. -/
theorem ae_valueL_prev_sliceH1L (x : H1 F₀ F₁) :
    ∀ᵐ s, PathSobolev.valueL F₀ F₁ (WeakDerivStep.prev _ (sliceH1L F₀ F₁ x) s) =
      sliceLpₗᵢ ENNReal.ofNat_ne_top (valueL F₀ F₁ 2 x) s := by
  simpa only [prev_sliceH1L] using ae_valueL_pathL x

/-- The derivative on the segment of the path of `sliceH1L F₀ F₁ x` is the path of slices of the
`t`-derivative `ξ_t` of `x`. -/
theorem ae_derivL_prev_sliceH1L (x : H1 F₀ F₁) :
    ∀ᵐ s, PathSobolev.derivL F₀ F₁ (WeakDerivStep.prev _ (sliceH1L F₀ F₁ x) s) =
      sliceLpₗᵢ ENNReal.ofNat_ne_top (derivTL F₀ F₁ 2 x) s := by
  simpa only [prev_sliceH1L] using ae_derivL_pathL x

/-- The weak derivative in `s` of the path of `sliceH1L F₀ F₁ x` is the path of slices of the
`s`-derivative `ξ_s` of `x`. -/
theorem ae_weakFDeriv_sliceH1L_apply_one (x : H1 F₀ F₁) :
    ∀ᵐ s, WeakDerivStep.weakFDeriv _ (sliceH1L F₀ F₁ x) s 1 =
      sliceLpₗᵢ ENNReal.ofNat_ne_top (derivSL F₀ F₁ 2 x) s := by
  have h := ContinuousLinearMap.coeFn_compLp (ContinuousLinearMap.toSpanSingletonLIE ℝ
    (Lp X 2 μ₁)).toLinearIsometry.toContinuousLinearMap
      (sliceLpEquiv ENNReal.ofNat_ne_top (derivSL F₀ F₁ 2 x))
  rw [Measure.ae_restrict_coe_opens_top volume] at h
  filter_upwards [h] with s hs
  rw [weakFDeriv_sliceH1L, hs, ← coeFn_sliceLpEquiv]
  simp

/-! ### `sliceH1L` is bounded below -/

omit [CompleteSpace X] in
/-- A jet is bounded by its value and `t`-derivative together with its `s`-derivative. -/
private theorem norm_le_norm_valueDerivT_add_norm (v : X × X × X) :
    ‖v‖ ≤ ‖valueDerivT X v‖ + ‖v.2.1‖ := by
  rw [valueDerivT_apply]
  have h₀ := norm_nonneg v.2.1
  have h₁ := norm_fst_le (v.1, v.2.2)
  have h₂ := norm_snd_le (v.1, v.2.2)
  have h₃ := norm_nonneg (v.1, v.2.2)
  rw [Prod.norm_def v, Prod.norm_def v.2, max_le_iff, max_le_iff]
  exact ⟨by linarith, by linarith, by linarith⟩

/-- **`sliceH1L` is bounded below**: `‖x‖ ≤ 2 ‖sliceH1L F₀ F₁ x‖`. -/
theorem norm_le_two_mul_norm_sliceH1L (x : H1 F₀ F₁) :
    ‖x‖ ≤ 2 * ‖sliceH1L F₀ F₁ x‖ := by
  have hx : ‖x‖ ≤
      1 * ‖(valueDerivT X).compLpL 2 stripMeasure (x : Lp (X × X × X) 2 stripMeasure)‖ +
        1 * ‖derivSL F₀ F₁ 2 x‖ := by
    rw [← Submodule.norm_coe]
    refine Lp.norm_le_add_of_ae_norm_le zero_le_one zero_le_one ?_
    filter_upwards [(valueDerivT X).coeFn_compLpL (p := 2) (x : Lp (X × X × X) 2 stripMeasure),
      coeFn_derivSL x] with z h₁ h₂
    rw [h₁, h₂, one_mul, one_mul]
    exact norm_le_norm_valueDerivT_add_norm _
  have h₁ := WeakDerivStep.norm_prev_le _ (sliceH1L F₀ F₁ x)
  have h₂ := WeakDerivStep.norm_weakFDeriv_le _ (sliceH1L F₀ F₁ x)
  rw [prev_sliceH1L, norm_pathL] at h₁
  rw [weakFDeriv_sliceH1L, LinearIsometry.toContinuousLinearMap_compLp, LinearIsometry.norm_map,
    LinearIsometryEquiv.norm_map] at h₂
  linarith

/-- `sliceH1L` is antilipschitz with constant `2`. -/
theorem antilipschitzWith_sliceH1L : AntilipschitzWith 2 (sliceH1L F₀ F₁) :=
  (sliceH1L F₀ F₁).antilipschitz_of_bound norm_le_two_mul_norm_sliceH1L

/-- `sliceH1L` is injective. -/
theorem injective_sliceH1L : Function.Injective (sliceH1L F₀ F₁) :=
  (antilipschitzWith_sliceH1L (F₀ := F₀) (F₁ := F₁)).injective

/-- `sliceH1L` has closed range. -/
theorem isClosed_range_sliceH1L : IsClosed (Set.range (sliceH1L F₀ F₁)) :=
  (antilipschitzWith_sliceH1L (F₀ := F₀) (F₁ := F₁)).isClosed_range
    (sliceH1L F₀ F₁).uniformContinuous

end Slicing

end TauCeti.StripSobolev
