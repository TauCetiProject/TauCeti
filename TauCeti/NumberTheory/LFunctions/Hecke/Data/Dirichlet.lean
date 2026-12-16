/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.DirichletCharacter.Primitive.RayClass
public import TauCeti.NumberTheory.LFunctions.Dirichlet.Basic
public import TauCeti.NumberTheory.LFunctions.Hecke.Data.Basic

/-!
# Primitive Hecke cards over the rationals

Under the primitive ray class dictionary over `ℚ`, the Hecke card is the corresponding
Dirichlet card with its completion put in meromorphic normal form. This matters only for
the principal character, since the other completions are entire. In particular the root
number extracted from two completed values agrees with Mathlib's Gauss-sum root number.

The comparison uses `AnalyticLFunctionData.ofSeries_eq_normalized` and the functional
equation of `dirichletData`, with the conductor power included on both sides.
-/

public section

open NumberField NumberField.InfinitePlace

namespace TauCeti.LFunctions

open PrimitiveDirichletCharacter

variable (χ : PrimitiveDirichletCharacter)

open scoped Classical in
/-- The unique real shift of a rational Hecke card is the Dirichlet parity. -/
theorem heckeData_gammaR_toPrimitiveRayClassCharacter :
    (heckeData ℚ (toPrimitiveRayClassCharacter χ)).gammaR =
      {if χ.character.Even then 0 else 1} := by
  have hcard := nrRealPlaces_eq_one_of_finrank_eq_one (Module.finrank_self ℚ)
  obtain ⟨w, hw⟩ := Fintype.card_eq_one_iff.mp hcard
  have he : w ∈ (toPrimitiveRayClassCharacter χ).conductor.infinitePart ↔ ¬χ.character.Even := by
    rw [← infinitePart_conductor_toPrimitiveRayClassCharacter_eq_empty_iff,
      Finset.eq_empty_iff_forall_notMem]
    exact ⟨fun h hn ↦ hn w h, fun hn ↦ by
      by_contra h
      exact hn fun v ↦ (hw v).symm ▸ h⟩
  rw [heckeData_gammaR, univ_eq_singleton_of_card_one w hcard]
  simp [he]

/-- For every primitive Dirichlet character the corresponding Hecke card is the Dirichlet
card with the completed function put in meromorphic normal form. -/
theorem heckeData_toPrimitiveRayClassCharacter :
    heckeData ℚ (toPrimitiveRayClassCharacter χ) =
      { dirichletData χ.character χ.isPrimitive with
        completed := toMeromorphicNFOn (dirichletData χ.character χ.isPrimitive).completed
          Set.univ } := by
  classical
  let d := dirichletData χ.character χ.isPrimitive
  let ψ := toPrimitiveRayClassCharacter χ
  have ha : (heckeData ℚ ψ).coeff = d.coeff := by
    funext n
    by_cases hn : n = 0
    · simp [hn, d]
    rw [heckeData_coeff, normCoeff_toPrimitiveRayClassCharacter χ hn,
      dirichletData_coeff_of_ne_zero _ _ hn]
  have hN : (heckeData ℚ ψ).conductor = d.conductor := by
    apply PNat.eq
    rw [heckeData_conductor, discr_rat, absNorm_conductor_finitePart_toPrimitiveRayClassCharacter,
      dirichletData_conductor]
    simp
  have hR : (heckeData ℚ ψ).gammaR = d.gammaR :=
    (heckeData_gammaR_toPrimitiveRayClassCharacter χ).trans (dirichletData_gammaR _ _).symm
  have hC : (heckeData ℚ ψ).gammaC = d.gammaC := by
    simp [d]
  have hp : (heckeData ℚ ψ).polarOrder = d.polarOrder := by
    simp only [ψ, d, heckeData_polarOrder, dirichletData_polarOrder, ← χ.isPrimitive.eq_one_iff,
      character_eq_one_iff, toPrimitiveRayClassCharacter_eq_one_iff]
  rw [heckeData_eq_ofSeries, ha, hN, hR, hC, hp]
  apply AnalyticLFunctionData.ofSeries_eq_normalized
    (dirichletData_hasDirichletAgreement χ.character χ.isPrimitive)
    (dirichletData_hasMeromorphicContinuation χ.character χ.isPrimitive)
    (dirichletData_hasFunctionalEquation χ.character χ.isPrimitive)
  · intro s hs
    have h₀ : s ≠ 0 := by rintro rfl; norm_num at hs
    have h₁ : s ≠ 1 := by rintro rfl; norm_num at hs
    rw [dirichletData_polarOrder]
    split <;> simp [Ne.symm h₀, Ne.symm h₁]
  · rw [dirichletData_completed]
    exact mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (.inl (by exact_mod_cast χ.level.ne_zero)))
      (χ.character.completedLFunction_ne_zero_of_one_le_re (.inr (by norm_num)) (by norm_num))

/-- For a nonprincipal primitive character even the total completed functions agree.
Both cards also have coefficient zero at index zero. -/
theorem heckeData_eq_dirichletData (hχ : χ ≠ 1) :
    heckeData ℚ (toPrimitiveRayClassCharacter χ) = dirichletData χ.character χ.isPrimitive := by
  have ha : AnalyticOnNhd ℂ (dirichletData χ.character χ.isPrimitive).completed Set.univ :=
    fun s _ ↦ (dirichletData_hasMeromorphicContinuation χ.character χ.isPrimitive).analyticAt s
      (by rw [dirichletData_polarOrder_eq_zero _ _ (χ.character_eq_one_iff.not.mpr hχ)]; simp)
  rw [heckeData_toPrimitiveRayClassCharacter, toMeromorphicNFOn_eq_self.mpr ha.meromorphicNFOn]

end TauCeti.LFunctions
