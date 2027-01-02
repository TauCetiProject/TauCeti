/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.CompressibleEuler.Characteristic.Barotropic
public import TauCeti.Analysis.PDE.CompressibleEuler.Characteristic.Compatibility
public import TauCeti.Analysis.PDE.CompressibleEuler.Characteristic.Development
public import TauCeti.Analysis.PDE.CompressibleEuler.Characteristic.Transport
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.InnerProductSpace.Dual.InnerSL

/-!
# Checks for the inner expression, characteristic data, developments and the transport equations

Unless stated otherwise, the checks are in one space dimension, for the pressure law `p = ρ² / 2`
and the state `ρ = 1`, `v = 0` of sound speed `1`, with the covector `ζ = dt - dx`, whose wave
normal is `-e₁`.

* The symbol is `σ(r, y) = (r - y, y - r)`, and `ℓ = (1, 1)` annihilates it. The sign-reversed
  covector gives `2 (r - y)`.
* In every dimension and for every equation of state, the expanding flow satisfies the inner
  equation for every covector.
* The constant state with the hyperplane `{x = t}` is a characteristic data set. In every dimension
  and for every equation of state, different constants on the two sets violate condition 1.
* For the initial data `(1, a x)` on `x < 0` and the constant state `(1, 0)` on `{x = t}`, all
  conditions hold exactly when `a = 0`: the velocity component of the compatibility condition at the
  edge is `a = 0`. The data are compatible of order `1` exactly then.
* If a solution is equal to the constant state `(1, 0)` on a sound-null hypersurface with conormal
  `dt - dx`, then `α = ∂ₜρ` satisfies `(∂ₜ + ∂ₓ) α = (3 / 2) α²` there. This is the equation of the
  simple waves `∂ₜρ + (3 √ρ - 2) ∂ₓρ = 0`.
* Condition 5 is needed: in the region with the point `(0, 5)` removed, the hypersurface
  `{x = t + 5}` has empty edge, and the constant state on it satisfies nullity and the inner
  equation, while conditions 1 and 4 are vacuous. But the hypersurface does not issue from its edge.
  It carries no characteristic data set for any equation of state.
* The constant state on the whole wedge `{0 ≤ t, x ≤ t}` is a maximal development of the constant
  data on `x < 0` and `{x = t}`, and its characteristic boundary is empty. The half-space `{0 ≤ t}`
  is not the domain of a development of these data, since it contains points with `x > t`.
-/

public section

open Set
open scoped RealInnerProductSpace

namespace TauCeti.CompressibleEuler.Examples.Characteristic

/-- The pressure law `p = ρ² / 2`. -/
noncomputable abbrev halfSquare : BarotropicEquationOfState :=
  .polytropic (1 / 2) 2 one_half_pos two_pos

/-- The unit vector of the line. -/
noncomputable abbrev e₁ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1

/-- The covector `dt - dx`. -/
noncomputable abbrev ζ₁ : (ℝ × EuclideanSpace ℝ (Fin 1)) →L[ℝ] ℝ :=
  ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin 1)) -
    (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin 1)))

private theorem ζ₁_apply (p : ℝ × EuclideanSpace ℝ (Fin 1)) : ζ₁ p = p.1 - p.2 0 := rfl

private theorem soundSpeed_one : halfSquare.soundSpeed 1 = 1 := by
  have h := BarotropicEquationOfState.soundSpeed_polytropic_sq (k := 1 / 2) (γ := 2)
    one_half_pos two_pos one_pos
  have hpos : 0 < halfSquare.soundSpeed 1 := by
    refine halfSquare.soundSpeed_pos ?_
    rw [BarotropicEquationOfState.polytropic_domain]
    exact one_pos
  refine (pow_eq_one_iff_of_nonneg hpos.le two_ne_zero).1 ?_
  rw [h, Real.one_rpow]
  norm_num

private theorem norm_neg_e₁ : ‖-e₁‖ = 1 := by
  rw [norm_neg, PiLp.norm_single, norm_one]

private theorem ζ₁_zero_mk (w : EuclideanSpace ℝ (Fin 1)) : ζ₁ (0, w) = ⟪-e₁, w⟫ := by
  rw [ζ₁_apply, inner_neg_left, EuclideanSpace.inner_single_left, map_one, one_mul, zero_sub]

private theorem waveNormal_ζ₁ : waveNormal ζ₁ = -e₁ := by
  rw [waveNormal_eq_normalize ζ₁_zero_mk,
    NormedSpace.normalize_eq_self_of_norm_eq_one norm_neg_e₁]

private theorem isFutureNullCovector_ζ₁ :
    IsFutureNullCovector (1, (0 : EuclideanSpace ℝ (Fin 1))) ζ₁ := by
  have hnorm := (InnerProductSpace.norm_comp_inr_eq ζ₁_zero_mk).trans norm_neg_e₁
  refine ⟨?_, ?_⟩
  · rw [← norm_ne_zero_iff, hnorm]
    exact one_ne_zero
  · rw [hnorm, ζ₁_apply]
    simp

private theorem isFutureNullCovector_acousticalCone (p : ℝ × EuclideanSpace ℝ (Fin 1)) :
    IsFutureNullCovector
      (halfSquare.toEquationOfState.acousticalCone (fun _ ↦ (1, 0, 0)) p) ζ₁ := by
  rw [EquationOfState.acousticalCone_apply, BarotropicEquationOfState.soundSpeed_toEquationOfState,
    soundSpeed_one]
  exact isFutureNullCovector_ζ₁

/-- The symbol at the state `(1, 0)` and the covector `dt - dx` is
`(r, y) ↦ (r - y, y - r)`. -/
theorem materialSymbol_halfSquare (r y : ℝ) :
    halfSquare.materialSymbol (1, 0) ζ₁ (r, y • e₁) = (r - y, (y - r) • e₁) := by
  have hp : deriv halfSquare.pressure 1 = 1 := by
    have h := halfSquare.soundSpeed_sq (ρ := 1)
      (by rw [BarotropicEquationOfState.polytropic_domain]; exact one_pos)
    rw [← h, soundSpeed_one, one_pow]
  rw [BarotropicEquationOfState.materialSymbol_apply_of_inner_eq _ _ fun w ↦ (ζ₁_zero_mk w).symm]
  refine Prod.ext ?_ ?_
  · simp [real_inner_smul_right, sub_eq_add_neg]
  · simp only [ζ₁_apply, hp, PiLp.zero_apply]
    module

/-- The covector `ℓ = (1, -(ρ / c) N)` is `(1, 1)`, and it annihilates the symbol. -/
theorem soundCovector_halfSquare (r y : ℝ) :
    halfSquare.soundCovector (1, 0) (waveNormal ζ₁) (r, y • e₁) = r + y ∧
      halfSquare.soundCovector (1, 0) (waveNormal ζ₁)
        (halfSquare.materialSymbol (1, 0) ζ₁ (r, y • e₁)) = 0 := by
  have h (a b : ℝ) : halfSquare.soundCovector (1, 0) (waveNormal ζ₁) (a, b • e₁) = a + b := by
    simp only [BarotropicEquationOfState.soundCovector_apply,
      waveNormal_ζ₁, soundSpeed_one, real_inner_smul_right,
      inner_neg_left, real_inner_self_eq_norm_sq, PiLp.norm_single, norm_one]
    ring
  refine ⟨h r y, ?_⟩
  rw [materialSymbol_halfSquare, h]
  ring

/-- The sign-reversed covector `(1, -1)`, that is `(1, (ρ / c) N)`, does not annihilate the symbol:
it gives `2 (r - y)`. -/
theorem soundCovector_halfSquare_neg (r y : ℝ) :
    halfSquare.soundCovector (1, 0) (-waveNormal ζ₁)
      (halfSquare.materialSymbol (1, 0) ζ₁ (r, y • e₁)) = 2 * (r - y) := by
  simp only [materialSymbol_halfSquare, BarotropicEquationOfState.soundCovector_apply,
    waveNormal_ζ₁, soundSpeed_one, neg_neg, real_inner_smul_right,
    real_inner_self_eq_norm_sq, PiLp.norm_single, norm_one]
  ring

/-- The expanding flow `ρ = ρ₀ (1 + t)⁻ⁿ`, `v = x / (1 + t)`, `s = s₀` satisfies the inner equation
for every covector. -/
theorem innerExpression_expandingFlow {n : ℕ} {e : EquationOfState}
    {D : Set (ℝ × EuclideanSpace ℝ (Fin n))} (hD : UniqueDiffOn ℝ D) (ht : ∀ q ∈ D, 1 + q.1 ≠ 0)
    {ρ₀ s₀ : ℝ} (hmem : ∀ q ∈ D, (ρ₀ / (1 + q.1) ^ n, s₀) ∈ e.domain)
    {q : ℝ × EuclideanSpace ℝ (Fin n)} (hq : q ∈ D)
    (ζ : (ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ) :
    e.innerExpression (ρ₀ / (1 + q.1) ^ n, (1 + q.1)⁻¹ • q.2, s₀) ζ
      (fderivWithin ℝ (fun q ↦ (ρ₀ / (1 + q.1) ^ n, (1 + q.1)⁻¹ • q.2, s₀)) D q) = 0 :=
  (EquationOfState.isSolution_expandingFlow hD ht hmem).innerExpression_eq_zero hq ζ

private theorem one_mem_domain : ((1 : ℝ), (0 : ℝ)) ∈ halfSquare.toEquationOfState.domain := by
  rw [BarotropicEquationOfState.toEquationOfState_domain,
    BarotropicEquationOfState.polytropic_domain]
  exact ⟨one_pos, mem_univ _⟩

/-- The constant state `(1, 0)` on `x < 0` and on `{x = t}` is a characteristic data set. -/
theorem isCharacteristicData_halfSquare :
    halfSquare.toEquationOfState.IsCharacteristicData 0 ⊥ univ (fun p ↦ ζ₁ (p - (0, 0)))
      {x | 0 < ζ₁ ((0, x) - (0, 0))} (fun _ ↦ (1, 0, 0)) (fun _ ↦ (1, 0, 0)) := by
  refine EquationOfState.isCharacteristicData_const (U₀ := (1, 0, 0)) one_mem_domain ?_ ?_ 0
  · simpa only [EquationOfState.acousticalCone_apply] using isFutureNullCovector_acousticalCone 0
  · intro l hl
    rw [AddSubgroup.mem_bot.1 hl]
    exact map_zero ζ₁

/-- Two different constant states do not form a characteristic data set if the edge is nonempty:
condition 1 fails. -/
theorem not_isCharacteristicData_of_ne {n : ℕ} {e : EquationOfState} {t₀ : ℝ}
    {Λ : AddSubgroup (EuclideanSpace ℝ (Fin n))} {W : Set (ℝ × EuclideanSpace ℝ (Fin n))}
    {φ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ} {S₀ : Set (EuclideanSpace ℝ (Fin n))}
    {U₀ U₁ : ℝ × EuclideanSpace ℝ (Fin n) × ℝ} (hU : U₀ ≠ U₁)
    (hE : (characteristicEdge t₀ W φ).Nonempty) :
    ¬ e.IsCharacteristicData t₀ Λ W φ S₀ (fun _ ↦ U₀) (fun _ ↦ U₁) := by
  obtain ⟨x, hx⟩ := hE
  exact fun h ↦ hU (h.eq_on_edge x hx)

/-- **Compatibility of order `1` at the edge.** The initial data `(1, a x)` on `x < 0` and the
constant state `(1, 0)` on `{x = t}` are compatible of order `1` exactly when `a = 0`. -/
theorem isCompatible_one_halfSquare_linear_iff (a : ℝ) :
    halfSquare.toEquationOfState.IsCompatible 1 0 univ (fun p ↦ ζ₁ (p - (0, 0)))
      {x | 0 < ζ₁ ((0, x) - (0, 0))} (fun x ↦ (1, a • x, 0)) (fun _ ↦ (1, 0, 0)) ↔ a = 0 := by
  have hdata := isCharacteristicData_halfSquare
  constructor
  · intro h
    have h0 : (0 : EuclideanSpace ℝ (Fin 1)) ∈
        characteristicEdge 0 univ (fun p ↦ ζ₁ (p - (0, 0))) := by
      refine mem_characteristicEdge.2 ⟨mem_univ _, ?_⟩
      rw [sub_self, map_zero]
    have hS := hdata.uniqueDiffOn_initial 0 (.inr h0)
    -- The derivative of the initial data at the edge.
    have hd : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 1) ↦ ((1 : ℝ), a • x, (0 : ℝ)))
        ((0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).prod
          ((a • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))).prod 0)) 0 :=
      (hasFDerivAt_const (1 : ℝ) _).prodMk
        (((hasFDerivAt_id _).const_smul a).prodMk (hasFDerivAt_const (0 : ℝ) _))
    have hw : fderiv ℝ (fun p ↦ ζ₁ (p - (0, 0))) (0, 0) (1, e₁) = 0 := by
      rw [fderiv_comp_sub, ζ₁.fderiv, ζ₁_apply]
      simp
    have hc := (EquationOfState.isCompatible_iff.1 h 0 h0).cauchyJet_eq one_ne_zero
      (mem_union_right _ h0) hS hdata.isOpen_region hdata.contDiffOn_phase h0
      (hdata.fderiv_comp_inr_ne_zero h0) hw
    rw [hd.hasFDerivWithinAt.fderivWithin hS, fderivWithin_const_apply,
      EquationOfState.cauchyJet_apply] at hc
    -- The velocity component of the compatibility condition is `a e₁ = 0`.
    have hv := congrArg (fun Y : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ ↦ Y.2.1 0) hc
    simpa [EquationOfState.residual_apply, EquationOfState.pressureVariation_def] using hv
  · rintro rfl
    simpa only [zero_smul] using hdata.isCompatible_one

/-- Two different constant states are not compatible of any order if the edge is nonempty. -/
theorem not_isCompatible_of_ne {n m : ℕ} {e : EquationOfState} {t₀ : ℝ}
    {W : Set (ℝ × EuclideanSpace ℝ (Fin n))} {φ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
    {S₀ : Set (EuclideanSpace ℝ (Fin n))} {U₀ U₁ : ℝ × EuclideanSpace ℝ (Fin n) × ℝ}
    (hU : U₀ ≠ U₁) (hE : (characteristicEdge t₀ W φ).Nonempty) :
    ¬ e.IsCompatible m t₀ W φ S₀ (fun _ ↦ U₀) (fun _ ↦ U₁) := by
  obtain ⟨x, hx⟩ := hE
  exact fun h ↦ hU (h.eq_on_edge hx)

/-- **The compatibility condition at the edge.** With the constant state `(1, 0)` on `{x = t}` and
the initial data `(1, a x)` on `x < 0`, the data are characteristic data exactly when `a = 0`. -/
theorem isCharacteristicData_halfSquare_linear_iff (a : ℝ) :
    halfSquare.toEquationOfState.IsCharacteristicData 0 ⊥ univ (fun p ↦ ζ₁ (p - (0, 0)))
      {x | 0 < ζ₁ ((0, x) - (0, 0))} (fun x ↦ (1, a • x, 0)) (fun _ ↦ (1, 0, 0)) ↔ a = 0 := by
  constructor
  · exact fun h ↦ (isCompatible_one_halfSquare_linear_iff a).1 h.isCompatible_one
  · rintro rfl
    have hU : (fun x : EuclideanSpace ℝ (Fin 1) ↦ ((1 : ℝ), (0 : ℝ) • x, (0 : ℝ))) =
        fun _ ↦ (1, 0, 0) := by
      funext x
      rw [zero_smul]
    rw [hU]
    exact isCharacteristicData_halfSquare

/-- The sound speed of `p = ρ² / 2` has the derivative `1 / 2` at the density `1`. -/
private theorem hasDerivAt_soundSpeed_halfSquare : HasDerivAt halfSquare.soundSpeed (1 / 2) 1 := by
  have h : halfSquare.soundSpeed =ᶠ[nhds 1] Real.sqrt := by
    filter_upwards [lt_mem_nhds one_pos] with ρ hρ
    have hpos : 0 < halfSquare.soundSpeed ρ := by
      refine halfSquare.soundSpeed_pos ?_
      rw [BarotropicEquationOfState.polytropic_domain]
      exact hρ
    have hsq := BarotropicEquationOfState.soundSpeed_polytropic_sq (k := 1 / 2) (γ := 2)
      one_half_pos two_pos hρ
    rw [← Real.sqrt_sq hpos.le, hsq]
    norm_num
  have hs := Real.hasDerivAt_sqrt one_ne_zero
  rw [Real.sqrt_one, mul_one] at hs
  exact hs.congr_of_eventuallyEq h

/-- The coefficient of the Riccati equation at the state `(1, 0)` and the covector `dt - dx` is
`3 / 2`. -/
theorem riccatiCoefficient_halfSquare :
    halfSquare.toEquationOfState.riccatiCoefficient (1, 0, 0) ζ₁ = 3 / 2 := by
  have hnorm := (InnerProductSpace.norm_comp_inr_eq ζ₁_zero_mk).trans norm_neg_e₁
  simp only [EquationOfState.riccatiCoefficient_def,
    BarotropicEquationOfState.soundSpeed_toEquationOfState]
  rw [hnorm, soundSpeed_one, hasDerivAt_soundSpeed_halfSquare.deriv]
  norm_num

/-- **The Riccati equation next to a constant state.** If a solution is equal to the constant state
`(1, 0)` on a sound-null hypersurface with conormal `dt - dx`, then its time derivative `α = ∂ₜρ`
satisfies `(∂ₜ + ∂ₓ) α = (3 / 2) α²` at every point of the hypersurface at which the solution is
`C²`. -/
theorem riccati_halfSquare {C D : Set (ℝ × EuclideanSpace ℝ (Fin 1))}
    {U : ℝ × EuclideanSpace ℝ (Fin 1) → ℝ × EuclideanSpace ℝ (Fin 1) × ℝ}
    (hsol : halfSquare.toEquationOfState.IsSolution D U)
    (h : halfSquare.toEquationOfState.IsSoundNullHypersurface U C D (fun _ ↦ (1, 0)) fun _ ↦ ζ₁)
    (hUC : EqOn U (fun _ ↦ (1, 0, 0)) C) {p : ℝ × EuclideanSpace ℝ (Fin 1)} (hp : p ∈ C)
    (hU : ContDiffWithinAt ℝ 2 U D p) :
    fderivWithin ℝ (fun q ↦ (lieDerivWithin ℝ U (fun _ ↦ (1, 0)) D q).1) D p (1, e₁) =
      3 / 2 * (lieDerivWithin ℝ U (fun _ ↦ (1, 0)) D p).1 ^ 2 := by
  have hconst : halfSquare.toEquationOfState.IsSolution D fun _ ↦ (1, 0, 0) :=
    EquationOfState.isSolution_const h.uniqueDiffOn 0 one_mem_domain
  have hpD := h.subset hp
  have hdet (q) (hq : q ∈ C) := hconst.fderivWithin_sub_smulRight_eq hsol (h.congr hUC.symm)
    hUC hq
  simp only [fderivWithin_const_apply, lieDerivWithin_const, Pi.zero_apply, Prod.fst_zero,
    zero_smul, ContinuousLinearMap.smulRight_zero, sub_zero] at hdet
  have hL : DifferentiableWithinAt ℝ (lieDerivWithin ℝ U (fun _ ↦ (1, 0)) D) D p :=
    (contDiffWithinAt_lieDerivWithin (m := 1) hU contDiffWithinAt_const h.uniqueDiffOn
      (by norm_num) hpD).differentiableWithinAt one_ne_zero
  have hr : DifferentiableWithinAt ℝ (fun q ↦ halfSquare.toEquationOfState.soundVector (U q)
      (waveNormal ζ₁)) D p :=
    h.differentiableWithinAt_soundVector
      (hsol.contDiffOn.differentiableOn one_ne_zero p (h.subset hp))
      (hsol.mem_domain p (h.subset hp)) hp
  have hric := hsol.riccati h hU (differentiableWithinAt_const _) hp (Z := fun _ ↦ 0)
    hL.fst (differentiableWithinAt_const _)
    (fun q hq ↦ by rw [zero_add]; exact sub_eq_zero.1 (hdet q hq).2) rfl
  rw [(hdet p hp).1, h.innerExpression_fderivWithin_congr (hsol.mem_domain p hpD) hp hr
    (Y := fun _ ↦ halfSquare.toEquationOfState.soundVector (1, 0, 0) (waveNormal ζ₁))
    (differentiableWithinAt_const _) (fun q hq ↦ by rw [hUC hq]), hUC hp] at hric
  have hc : fderiv ℝ halfSquare.toEquationOfState.soundSpeed (1, 0) (0, 0) = 0 := map_zero _
  have hζ₀ : ζ₁ (0, 0) = 0 := map_zero ζ₁
  -- The null generator is `(1, e₁)`, and every derivative of a constant field vanishes.
  simp only [BarotropicEquationOfState.soundSpeed_toEquationOfState, soundSpeed_one, waveNormal_ζ₁,
    smul_neg, one_smul, zero_sub, neg_neg, riccatiCoefficient_halfSquare, fderivWithin_const_apply,
    ContinuousLinearMap.zero_comp, zero_apply, map_zero, Prod.fst_zero, Prod.snd_zero, hc,
    hζ₀] at hric
  linear_combination hric

/-- The plane with the point `(0, 5)` removed. -/
noncomputable abbrev puncturedPlane : Set (ℝ × EuclideanSpace ℝ (Fin 1)) :=
  {((0 : ℝ), (5 : ℝ) • e₁)}ᶜ

/-- The function `t - x + 5`, whose zero set is the line `{x = t + 5}` through `(0, 5)`. -/
noncomputable abbrev shiftedPhase (p : ℝ × EuclideanSpace ℝ (Fin 1)) : ℝ :=
  ζ₁ (p - (0, (5 : ℝ) • e₁))

private theorem shiftedPhase_apply (p : ℝ × EuclideanSpace ℝ (Fin 1)) :
    shiftedPhase p = p.1 - p.2 0 + 5 := by
  simp only [shiftedPhase, ζ₁_apply, Prod.fst_sub, Prod.snd_sub, PiLp.sub_apply, PiLp.smul_apply,
    PiLp.single_eq_same, smul_eq_mul, mul_one]
  ring

/-- In the punctured plane, the line `{x = t + 5}` has empty edge at the time `0`. -/
theorem characteristicEdge_punctured :
    characteristicEdge 0 puncturedPlane shiftedPhase = ∅ := by
  refine eq_empty_iff_forall_notMem.2 fun x hx ↦ ?_
  obtain ⟨hx₁, hx₂⟩ := mem_characteristicEdge.1 hx
  refine hx₁ (mem_singleton_iff.2 (Prod.ext rfl ?_))
  rw [shiftedPhase_apply] at hx₂
  ext i
  rw [Subsingleton.elim i 0]
  simp only [PiLp.smul_apply, PiLp.single_eq_same, smul_eq_mul, mul_one]
  linarith

/-- The part `t ≥ 0` of the line `{x = t + 5}` in the punctured plane is not empty. -/
theorem characteristicHypersurface_punctured_nonempty :
    (characteristicHypersurface 0 puncturedPlane shiftedPhase).Nonempty := by
  refine ⟨(1, (6 : ℝ) • e₁), mem_characteristicHypersurface.2
    ⟨fun h ↦ one_ne_zero (congrArg Prod.fst (mem_singleton_iff.1 h)), zero_le_one, ?_⟩⟩
  rw [shiftedPhase_apply]
  simp only [PiLp.smul_apply, PiLp.single_eq_same, smul_eq_mul, mul_one]
  norm_num

/-- **Condition 5 is needed: the other conditions hold.** The constant state `(1, 0)` on the part
`t ≥ 0` of the line `{x = t + 5}` in the punctured plane satisfies conditions 2 and 3, nullity and
the inner equation. Conditions 1 and 4 only concern the edge, which is empty by
`characteristicEdge_punctured`. -/
theorem isFutureNullCovector_and_innerExpression_eq_zero_punctured
    {p : ℝ × EuclideanSpace ℝ (Fin 1)} :
    IsFutureNullCovector (halfSquare.toEquationOfState.acousticalCone (fun _ ↦ (1, 0, 0)) p)
        (fderiv ℝ shiftedPhase p) ∧
      halfSquare.toEquationOfState.innerExpression (1, 0, 0) (fderiv ℝ shiftedPhase p)
        (fderivWithin ℝ (fun _ ↦ (1, 0, 0))
          (characteristicHypersurface 0 puncturedPlane shiftedPhase) p) = 0 := by
  refine ⟨?_, by rw [fderivWithin_const_apply, map_zero]⟩
  rw [show fderiv ℝ shiftedPhase p = ζ₁ by rw [fderiv_comp_sub, ζ₁.fderiv]]
  exact isFutureNullCovector_acousticalCone p

/-- **Condition 5 is needed: it fails.** No past causal curve in the part `t ≥ 0` of the line
`{x = t + 5}` in the punctured plane starts at the time `0`, for any cone field, in particular for
the acoustical cone of the constant state `(1, 0)`. -/
theorem not_isPastCausalCurve_punctured
    {κ : ℝ × EuclideanSpace ℝ (Fin 1) → ℝ × EuclideanSpace ℝ (Fin 1)}
    {p : ℝ × EuclideanSpace ℝ (Fin 1)} {J : Set ℝ} {x : ℝ → EuclideanSpace ℝ (Fin 1)}
    (h₀ : (0 : ℝ) ∈ J) :
    ¬ IsPastCausalCurve κ (characteristicHypersurface 0 puncturedPlane shiftedPhase) p J x :=
  fun h ↦ eq_empty_iff_forall_notMem.1 characteristicEdge_punctured (x 0)
    (mk_mem_characteristicHypersurface_iff.1 (h.mem 0 h₀))

/-- The part `t ≥ 0` of the line `{x = t + 5}` in the punctured plane is not empty but does not meet
`{t = 0}`, so it is not the hypersurface of a characteristic data set. -/
theorem not_isCharacteristicData_punctured {e : EquationOfState}
    {Λ : AddSubgroup (EuclideanSpace ℝ (Fin 1))} {S₀ : Set (EuclideanSpace ℝ (Fin 1))}
    {Ubar : EuclideanSpace ℝ (Fin 1) → ℝ × EuclideanSpace ℝ (Fin 1) × ℝ}
    {UC : ℝ × EuclideanSpace ℝ (Fin 1) → ℝ × EuclideanSpace ℝ (Fin 1) × ℝ} :
    ¬ e.IsCharacteristicData 0 Λ puncturedPlane shiftedPhase S₀ Ubar UC := fun h ↦
  characteristicHypersurface_punctured_nonempty.ne_empty
    (h.hypersurface_eq_empty characteristicEdge_punctured)

/-- The wedge of the line `{x = t}` is `{0 ≤ t, x ≤ t}`. -/
theorem characteristicWedge_halfSquare :
    characteristicWedge 0 univ (fun p ↦ ζ₁ (p - (0, 0))) =
      {p : ℝ × EuclideanSpace ℝ (Fin 1) | 0 ≤ p.1 ∧ p.2 0 ≤ p.1} := by
  ext p
  simp

/-- **The wedge development of constant data.** The constant state `(1, 0)` on the wedge
`{0 ≤ t, x ≤ t}` is a development of the constant data on `x < 0` and on `{x = t}`. -/
theorem isCharacteristicDevelopment_halfSquare :
    halfSquare.toEquationOfState.IsCharacteristicDevelopment 0 ⊥ univ (fun p ↦ ζ₁ (p - (0, 0)))
      {x | 0 < ζ₁ ((0, x) - (0, 0))} (fun _ ↦ (1, 0, 0)) (fun _ ↦ (1, 0, 0))
      {p | 0 ≤ p.1 ∧ p.2 0 ≤ p.1} (fun _ ↦ (1, 0, 0)) := by
  rw [← characteristicWedge_halfSquare]
  refine EquationOfState.isCharacteristicDevelopment_const (U₀ := (1, 0, 0)) one_mem_domain ?_
    (fun l hl ↦ ?_) 0
  · simpa only [EquationOfState.acousticalCone_apply] using isFutureNullCovector_acousticalCone 0
  · rw [AddSubgroup.mem_bot.1 hl]
    exact map_zero ζ₁

/-- The development of the constant data on the wedge `{0 ≤ t, x ≤ t}` is maximal. -/
theorem isMax_toCharacteristicDevelopment_halfSquare :
    IsMax isCharacteristicDevelopment_halfSquare.toCharacteristicDevelopment :=
  EquationOfState.CharacteristicDevelopment.isMax_of_domain_eq
    (by rw [PartialSolution.domain_ofIndicator, characteristicWedge_halfSquare])

/-- The wedge `{0 ≤ t, x ≤ t}` has empty characteristic boundary: after the time `0` its frontier is
the line `{x = t}` carrying the data. -/
theorem wedgeCharacteristicBoundary_halfSquare :
    wedgeCharacteristicBoundary 0 univ (fun p ↦ ζ₁ (p - (0, 0)))
      {p : ℝ × EuclideanSpace ℝ (Fin 1) | 0 ≤ p.1 ∧ p.2 0 ≤ p.1} = ∅ := by
  rw [← characteristicWedge_halfSquare]
  exact wedgeCharacteristicBoundary_characteristicWedge_univ (by fun_prop)

/-- **The half-space is not a development of the characteristic data**, with any field: it contains
the point `(0, 1)`, which is on the side `x > t` of the line. -/
theorem not_isCharacteristicDevelopment_Ici_prod_univ {e : EquationOfState}
    {Λ : AddSubgroup (EuclideanSpace ℝ (Fin 1))} {S₀ : Set (EuclideanSpace ℝ (Fin 1))}
    {Ubar : EuclideanSpace ℝ (Fin 1) → ℝ × EuclideanSpace ℝ (Fin 1) × ℝ}
    {UC U : ℝ × EuclideanSpace ℝ (Fin 1) → ℝ × EuclideanSpace ℝ (Fin 1) × ℝ} :
    ¬ e.IsCharacteristicDevelopment 0 Λ univ (fun p ↦ ζ₁ (p - (0, 0))) S₀ Ubar UC
      (Ici 0 ×ˢ univ) U := fun h ↦ by
  have hmem := characteristicWedge_halfSquare.subset
    (h.isWedgeDomain.subset (mk_mem_prod self_mem_Ici (mem_univ e₁)))
  have hle : (1 : ℝ) ≤ 0 := by simpa using hmem.2
  exact one_pos.not_ge hle

end TauCeti.CompressibleEuler.Examples.Characteristic
