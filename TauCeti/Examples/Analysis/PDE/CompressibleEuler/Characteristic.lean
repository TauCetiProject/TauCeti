/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.CompressibleEuler.Characteristic.Barotropic
public import TauCeti.Analysis.PDE.CompressibleEuler.Characteristic.Data

/-!
# Checks for the inner expression and for characteristic data

The checks are in one space dimension, for the pressure law `p = ρ² / 2` and the state `ρ = 1`,
`v = 0` of sound speed `1`, with the covector `ζ = dt - dx`, whose wave normal is `-e₁`.

* The symbol is `σ(r, y) = (r - y, y - r)`, and `ℓ = (1, 1)` annihilates it. The sign-reversed
  covector gives `2 (r - y)`.
* The expanding flow satisfies the inner equation for every covector.
* The constant state with the hyperplane `{x = t}` is a characteristic data set. Another constant on
  the hyperplane violates condition 1.
* For the initial data `(1, a x)` on `x < 0` and the constant state `(1, 0)` on `{x = t}`, all
  conditions hold exactly when `a = 0`: the velocity component of the compatibility condition at the
  edge is `a = 0`.
* Condition 5 is needed: in the region with the point `(0, 5)` removed, the hypersurface
  `{x = t + 5}` has empty edge, and carries no characteristic data set.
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

private theorem ζ₁_zero_mk (w : EuclideanSpace ℝ (Fin 1)) : ζ₁ (0, w) = 1 * ⟪-e₁, w⟫ := by
  change 0 - w 0 = _
  rw [inner_neg_left, EuclideanSpace.inner_single_left, map_one]
  ring

private theorem isFutureNullCovector_ζ₁ :
    IsFutureNullCovector (1, (0 : EuclideanSpace ℝ (Fin 1))) ζ₁ := by
  have hnorm := norm_comp_inr_eq zero_le_one norm_neg_e₁ ζ₁_zero_mk
  refine ⟨?_, ?_⟩
  · rw [← norm_ne_zero_iff, hnorm]
    exact one_ne_zero
  · rw [hnorm, ζ₁_apply]
    simp

/-- The symbol at the state `(1, 0)` and the covector `dt - dx` is
`(r, y) ↦ (r - y, y - r)`. -/
theorem materialSymbol_halfSquare (r y : ℝ) :
    halfSquare.materialSymbol (1, 0) ζ₁ (r, y • e₁) = (r - y, (y - r) • e₁) := by
  have hp : deriv halfSquare.pressure 1 = 1 := by
    have h := halfSquare.soundSpeed_sq (ρ := 1)
      (by rw [BarotropicEquationOfState.polytropic_domain]; exact one_pos)
    rw [← h, soundSpeed_one, one_pow]
  rw [BarotropicEquationOfState.materialSymbol_apply, BarotropicEquationOfState.residual_apply]
  refine Prod.ext ?_ ?_
  · simp [sub_eq_add_neg]
  · simp only [ContinuousLinearMap.smulRight_apply, ζ₁_apply, Finset.univ_unique,
      Finset.sum_singleton, Prod.smul_fst, Prod.smul_snd, hp, Fin.default_eq_zero,
      PiLp.single_eq_same, PiLp.zero_apply, smul_eq_mul]
    module

/-- The covector `ℓ = (1, -(ρ / c) N)` is `(1, 1)`, and it annihilates the symbol. -/
theorem soundCovector_halfSquare (r y : ℝ) :
    halfSquare.soundCovector (1, 0) (waveNormal ζ₁) (r, y • e₁) = r + y ∧
      halfSquare.soundCovector (1, 0) (waveNormal ζ₁)
        (halfSquare.materialSymbol (1, 0) ζ₁ (r, y • e₁)) = 0 := by
  have h (a b : ℝ) : halfSquare.soundCovector (1, 0) (waveNormal ζ₁) (a, b • e₁) = a + b := by
    simp only [BarotropicEquationOfState.soundCovector_apply,
      waveNormal_eq one_pos norm_neg_e₁ ζ₁_zero_mk, soundSpeed_one, real_inner_smul_right,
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
    waveNormal_eq one_pos norm_neg_e₁ ζ₁_zero_mk, soundSpeed_one, neg_neg, real_inner_smul_right,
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

/-- The constant state `(1, 0)` on `x < 0` and on `{x = t}` is a characteristic data set. -/
theorem isCharacteristicData_halfSquare :
    halfSquare.toEquationOfState.IsCharacteristicData 0 ⊥ univ (fun p ↦ ζ₁ (p - (0, 0)))
      {x | 0 < ζ₁ ((0, x) - (0, 0))} (fun _ ↦ (1, 0, 0)) (fun _ ↦ (1, 0, 0)) := by
  refine EquationOfState.isCharacteristicData_const (U₀ := (1, 0, 0)) ?_ ?_ ?_ 0
  · rw [BarotropicEquationOfState.toEquationOfState_domain,
      BarotropicEquationOfState.polytropic_domain]
    exact ⟨one_pos, mem_univ _⟩
  · rw [BarotropicEquationOfState.soundSpeed_toEquationOfState]
    change IsFutureNullCovector (halfSquare.soundSpeed 1, 0) ζ₁
    rw [soundSpeed_one]
    exact isFutureNullCovector_ζ₁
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

/-- **The compatibility condition at the edge.** With the constant state `(1, 0)` on `{x = t}` and
the initial data `(1, a x)` on `x < 0`, the data are characteristic data exactly when `a = 0`. -/
theorem isCharacteristicData_halfSquare_linear_iff (a : ℝ) :
    halfSquare.toEquationOfState.IsCharacteristicData 0 ⊥ univ (fun p ↦ ζ₁ (p - (0, 0)))
      {x | 0 < ζ₁ ((0, x) - (0, 0))} (fun x ↦ (1, a • x, 0)) (fun _ ↦ (1, 0, 0)) ↔ a = 0 := by
  constructor
  · intro h
    have h0 : (0 : EuclideanSpace ℝ (Fin 1)) ∈
        characteristicEdge 0 univ (fun p ↦ ζ₁ (p - (0, 0))) := by
      refine ⟨mem_univ _, ?_⟩
      change ζ₁ (((0 : ℝ), (0 : EuclideanSpace ℝ (Fin 1))) - (0, 0)) = 0
      rw [sub_self, map_zero]
    -- The derivative of the initial data at the edge.
    have hd : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 1) ↦ ((1 : ℝ), a • x, (0 : ℝ)))
        ((0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).prod
          ((a • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))).prod 0)) 0 :=
      (hasFDerivAt_const (1 : ℝ) _).prodMk
        (((hasFDerivAt_id _).const_smul a).prodMk (hasFDerivAt_const (0 : ℝ) _))
    have hd' := hd.hasFDerivWithinAt.fderivWithin (h.uniqueDiffOn_initial 0 (.inr h0))
    have hw : fderiv ℝ (fun p ↦ ζ₁ (p - (0, 0))) (0, 0) (1, e₁) = 0 := by
      rw [fderiv_comp_sub, ζ₁.fderiv, ζ₁_apply]
      simp
    have hc := h.cauchyJet_eq 0 h0 (1, e₁) hw
    rw [hd', fderivWithin_const_apply, EquationOfState.cauchyJet_apply] at hc
    -- The velocity component of the compatibility condition is `a e₁ = 0`.
    have hv := congrArg (fun Y : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ ↦ Y.2.1 0) hc
    simpa [EquationOfState.residual_apply, EquationOfState.pressureVariation_def] using hv
  · rintro rfl
    have hU : (fun x : EuclideanSpace ℝ (Fin 1) ↦ ((1 : ℝ), (0 : ℝ) • x, (0 : ℝ))) =
        fun _ ↦ (1, 0, 0) := by
      funext x
      rw [zero_smul]
    rw [hU]
    exact isCharacteristicData_halfSquare

/-- **Condition 5 is needed.** Remove the point `(0, 5)` from the plane. The part `t ≥ 0` of the
characteristic line `{x = t + 5}` is not empty but does not meet `{t = 0}`, so it is not the
hypersurface of a characteristic data set. -/
theorem not_isCharacteristicData_punctured {e : EquationOfState}
    {Λ : AddSubgroup (EuclideanSpace ℝ (Fin 1))} {S₀ : Set (EuclideanSpace ℝ (Fin 1))}
    {Ubar : EuclideanSpace ℝ (Fin 1) → ℝ × EuclideanSpace ℝ (Fin 1) × ℝ}
    {UC : ℝ × EuclideanSpace ℝ (Fin 1) → ℝ × EuclideanSpace ℝ (Fin 1) × ℝ} :
    ¬ e.IsCharacteristicData 0 Λ {((0 : ℝ), (5 : ℝ) • e₁)}ᶜ
      (fun p ↦ ζ₁ (p - (0, (5 : ℝ) • e₁))) S₀ Ubar UC := by
  intro h
  have hE : characteristicEdge 0 {((0 : ℝ), (5 : ℝ) • e₁)}ᶜ
      (fun p ↦ ζ₁ (p - (0, (5 : ℝ) • e₁))) = ∅ := by
    refine eq_empty_iff_forall_notMem.2 fun x hx ↦ hx.1 ?_
    have hx₀ : ζ₁ (((0 : ℝ), x) - (0, (5 : ℝ) • e₁)) = 0 := hx.2
    rw [ζ₁_apply] at hx₀
    simp only [Prod.fst_sub, Prod.snd_sub, PiLp.sub_apply, PiLp.smul_apply, PiLp.single_eq_same,
      smul_eq_mul, mul_one] at hx₀
    have hx₅ : x = (5 : ℝ) • e₁ := by
      ext i
      rw [Subsingleton.elim i 0]
      simp only [PiLp.smul_apply, PiLp.single_eq_same, smul_eq_mul, mul_one]
      linarith
    rw [hx₅]
    exact mem_singleton _
  have hC : ((1 : ℝ), (6 : ℝ) • e₁) ∈ characteristicHypersurface 0 {((0 : ℝ), (5 : ℝ) • e₁)}ᶜ
      (fun p ↦ ζ₁ (p - (0, (5 : ℝ) • e₁))) := by
    refine ⟨fun h₁ ↦ one_ne_zero (congrArg Prod.fst (mem_singleton_iff.1 h₁)), zero_le_one, ?_⟩
    change ζ₁ (((1 : ℝ), (6 : ℝ) • e₁) - (0, (5 : ℝ) • e₁)) = 0
    rw [ζ₁_apply]
    simp only [Prod.fst_sub, Prod.snd_sub, PiLp.sub_apply, PiLp.smul_apply, PiLp.single_eq_same,
      smul_eq_mul, mul_one]
    norm_num
  rw [h.hypersurface_eq_empty hE] at hC
  exact hC

end TauCeti.CompressibleEuler.Examples.Characteristic
