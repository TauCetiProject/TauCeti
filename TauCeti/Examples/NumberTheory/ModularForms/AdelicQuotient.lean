/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.NumberTheory.ModularForms.AdelicLevelSpace
public import TauCeti.NumberTheory.ModularForms.AdelicComponentGroup.Level.AdelicQuotient

/-!
# Checks for the double quotient `GL₂(ℚ)\GL₂(𝔸)/ℝ^×SO(2)U`

These are checks of the homeomorphism between `GL₂(ℚ)\GL₂(𝔸)/K_∞U`, for `K_∞ = ℝ^× SO(2)`, and the
level space `X_U` (`TauCeti.AdelicExamples.GL2.adelicQuotientHomeomorph`).

* For `U = GL₂(Ô)` the quotient is `SL₂(ℤ)\ℍ`.
* For `U = K(3)` it is the disjoint union of two copies of `Γ(3)\ℍ`.
* The class of `(diag(1,-1), 1)`, whose real component sends `i` to `-i`, goes to the class of
  `(i, diag(1,-1))`: orientation reduction acts on the finite component as well.
-/

public section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing Matrix MulAction
open TauCeti.AdelicExamples.GL2 TauCeti.AdelicGL2
open scoped MatrixGroups UpperHalfPlane

namespace TauCeti.Examples.AdelicQuotient

/-- For `U = GL₂(Ô)` the quotient `GL₂(ℚ)\GL₂(𝔸)/K_∞U` is `SL₂(ℤ)\ℍ`, through
`[g i] ↦ [(g, 1)]` for `g ∈ GL₂(ℝ)` of positive determinant. -/
theorem exists_homeomorph_adelicQuotient_integralGL :
    ∃ e : orbitRel.Quotient (SpecialLinearGroup.mapGL (n := Fin 2) (R := ℤ) ℝ).range ℍ ≃ₜ
        AdelicQuotient (integralGL ℚ (Fin 2) (R := ℤ)).range,
      ∀ g : GL (Fin 2) ℝ, 0 < g.det.val →
        e (Quotient.mk _ (g • UpperHalfPlane.I)) = DoubleCoset.mk _ _ (ofReal g) := by
  obtain ⟨e, he⟩ := AdelicLevelSpace.exists_homeomorph_levelSpace_integralGL
  refine ⟨e.trans (adelicQuotientHomeomorph _).symm, fun g hg ↦ ?_⟩
  rw [Homeomorph.trans_apply, he, adelicQuotientHomeomorph_symm_mk_smul_I hg]
  exact congrArg _ (glEquiv.symm_apply_eq.2 (glEquiv_ofReal g).symm)

/-- For `U = K(3)` the quotient `GL₂(ℚ)\GL₂(𝔸)/K_∞U` is the disjoint union of two copies of
`Γ(3)\ℍ`, through `[g i] ↦ [(g, a)]` for two representatives `a` in `GL₂(Ô)`. -/
theorem exists_homeomorph_adelicQuotient_principalLevel_three :
    ∃ rep : Fin 2 → GL (Fin 2) (FiniteAdeleRing ℤ ℚ),
      (∀ c, rep c ∈ (integralGL ℚ (Fin 2) (R := ℤ)).range) ∧
      ∃ e : (Σ _ : Fin 2, orbitRel.Quotient ((CongruenceSubgroup.Gamma 3).map
            (SpecialLinearGroup.mapGL (n := Fin 2) (R := ℤ) ℝ)) ℍ) ≃ₜ
          AdelicQuotient (principalLevel ℚ (Fin 2) (Ideal.span {((3 : ℕ) : ℤ)})),
        ∀ c (g : GL (Fin 2) ℝ), 0 < g.det.val →
          e ⟨c, Quotient.mk _ (g • UpperHalfPlane.I)⟩ =
            DoubleCoset.mk _ _ (glEquiv.symm (g, rep c)) := by
  obtain ⟨rep, hrep, -, e, he⟩ := AdelicLevelSpace.exists_homeomorph_levelSpace_principalLevel 3
  have hcard := AdelicLevelSpace.card_components_principalLevel_three
  have : Finite (Components (principalLevel ℚ (Fin 2) (Ideal.span {((3 : ℕ) : ℤ)}))) :=
    Nat.finite_of_card_ne_zero (hcard.trans_ne two_ne_zero)
  let f := (Finite.equivFinOfCardEq hcard).symm
  let X := orbitRel.Quotient ((CongruenceSubgroup.Gamma 3).map
    (SpecialLinearGroup.mapGL (n := Fin 2) (R := ℤ) ℝ)) ℍ
  -- Renumber the two components by `Fin 2`.
  have hf : IsHomeomorph (Sigma.map (β₂ := fun _ ↦ X) f fun _ ↦ (id : X → X)) :=
    .sigmaMap (X := fun _ ↦ X) (Y := fun _ ↦ X) f.bijective fun _ ↦ .id
  refine ⟨rep ∘ f, fun c ↦ hrep _, (hf.homeomorph.trans e).trans
    (adelicQuotientHomeomorph _).symm, fun c g hg ↦ ?_⟩
  rw [Homeomorph.trans_apply, Homeomorph.trans_apply]
  exact (congrArg _ (he (f c) _)).trans (adelicQuotientHomeomorph_symm_mk_smul_I hg _)

/-- The rational reflection `diag(1,-1)`. -/
def reflection : GL (Fin 2) ℚ := GeneralLinearGroup.diagonal ![1, -1]

/-- The real matrix `diag(1,-1)` sends `i` to `-i` in `ℂ ∖ ℝ`. -/
theorem coe_reflection_smul_I :
    ((GeneralLinearGroup.map (algebraMap ℚ ℝ) reflection • UpperLowerHalfPlane.I :
      UpperLowerHalfPlane) : ℂ) = -Complex.I := by
  simp [UpperLowerHalfPlane.coe_smul, UpperHalfPlane.num, UpperHalfPlane.denom, reflection, div_neg]

/-- **Orientation reduction acts on the finite component as well.** The element of `GL₂(𝔸)` with
real component `diag(1,-1)` and trivial finite component represents the raw pair `(-i, 1)`, and its
class goes to the class of `(i, diag(1,-1))`. -/
theorem adelicQuotientHomeomorph_reflection (U : Subgroup (GL (Fin 2) (FiniteAdeleRing ℤ ℚ))) :
    adelicQuotientHomeomorph U (DoubleCoset.mk _ _
        (ofReal (GeneralLinearGroup.map (algebraMap ℚ ℝ) reflection))) =
      Quotient.mk (levelSetoid U) (UpperHalfPlane.I,
        GeneralLinearGroup.map (algebraMap ℚ (FiniteAdeleRing ℤ ℚ)) reflection) := by
  have h : GeneralLinearGroup.map (algebraMap ℚ ℝ) reflection *
      GeneralLinearGroup.map (algebraMap ℚ ℝ) reflection = 1 := by
    rw [← map_mul]
    convert map_one (GeneralLinearGroup.map (algebraMap ℚ ℝ))
    ext i j
    fin_cases i <;> fin_cases j <;> simp [reflection]
  rw [adelicQuotientHomeomorph_mk_of_rat reflection (by simp [h])]
  simp [h]

end TauCeti.Examples.AdelicQuotient
