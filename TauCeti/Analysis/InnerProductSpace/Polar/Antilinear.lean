/-
Copyright (c) 2026 Bora Basa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bora Basa
-/
module

public import TauCeti.Analysis.InnerProductSpace.Polar.Bounded
import TauCeti.Algebra.Star.Basic
import TauCeti.Analysis.Normed.Operator.ComplexSmulI
import TauCeti.Analysis.Normed.Operator.LinearIsometryEquiv.OfMapSMul

/-!
# The real polar factor of an antilinear operator

The real polar factor of a complex antilinear operator is antilinear. For an
injective antilinear operator `A` with dense range, `ContinuousLinearMap.polarAntiunitary` is
the unique antiunitary `U` satisfying `U |A| = A`. If `A` is injective and self-adjoint
over the reals, `ContinuousLinearMap.polarConjugation` is involutive.

The underlying real isometry is `ContinuousLinearMap.polarIsometryEquiv`, characterized by
`ContinuousLinearMap.eq_polarIsometryEquiv_iff`. The real Hilbert space and complex normed
space structures share the same norm. For a standard real subspace `K`, the polar conjugation
of the difference of the projections onto `K` and `iK` gives its modular conjugation.

## References

* M. A. Rieffel and A. van Daele, *A bounded operator approach to Tomita–Takesaki theory*,
  Pacific J. Math. 69 (1977), 187–221, Proposition 3.1.
-/

public section

namespace ContinuousLinearMap

open Complex
open scoped ComplexConjugate

variable {H F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [NormedSpace ℂ F] [CompleteSpace F]

/-- The polar factor of a real operator anticommuting with `i` is complex antilinear. -/
theorem polarFactor_map_smul_eq_conj_smul_of_map_I_smul {A : H →L[ℝ] F}
    (h : ∀ x, A (I • x) = -(I • A x))
    (c : ℂ) (x : H) : A.polarFactor (c • x) = conj c • A.polarFactor x := by
  let u := smulILinearIsometryEquiv H
  let v := (smulILinearIsometryEquiv F).symm
  have e : (v : F →L[ℝ] F) ∘L A ∘L (u.symm : H →L[ℝ] H) = A := by
    ext y
    simp [v, u, h, smul_smul]
  have hi (y : H) : A.polarFactor (I • y) = -(I • A.polarFactor y) := by
    have he := polarFactor_conj v u A
    rw [e] at he
    simpa [v, u, smul_smul] using DFunLike.congr_fun he (u y)
  exact A.polarFactor.toLinearMap.map_smul_eq_conj_smul_of_map_I_smul hi c x

section Antiunitary

variable {A : H →L[ℝ] F} (hi : Function.Injective A) (hd : DenseRange A)
  (ha : ∀ x, A (I • x) = -(I • A x))

/-- The antiunitary polar factor of an injective antilinear operator with dense range. -/
noncomputable def polarAntiunitary : H ≃ₗᵢ⋆[ℂ] F :=
  (A.polarIsometryEquiv hi hd).toSemilinearIsometryEquivOfMapSMul (by
    intro c x
    rw [coe_polarIsometryEquiv]
    exact polarFactor_map_smul_eq_conj_smul_of_map_I_smul ha c x)

/-- The underlying function of the antiunitary is the real polar factor of `A`. -/
theorem coe_polarAntiunitary : ⇑(polarAntiunitary hi hd ha) = A.polarFactor := by
  simp only [polarAntiunitary, LinearIsometryEquiv.coe_toSemilinearIsometryEquivOfMapSMul,
    coe_polarIsometryEquiv]

/-- The antiunitary factor applied after the modulus recovers the operator. -/
@[simp]
theorem polarAntiunitary_modulus_apply (x : H) : polarAntiunitary hi hd ha (A.modulus x) = A x := by
  rw [coe_polarAntiunitary, polarFactor_modulus_apply]

/-- The inverse antiunitary acts by the real adjoint of the polar factor. -/
theorem coe_polarAntiunitary_symm :
    ⇑(polarAntiunitary hi hd ha).symm = adjoint A.polarFactor := by
  funext y
  rw [LinearIsometryEquiv.symm_apply_eq, coe_polarAntiunitary,
    ← coe_polarIsometryEquiv_symm A hi hd, ← coe_polarIsometryEquiv A hi hd,
    LinearIsometryEquiv.apply_symm_apply]

/-- The antiunitary polar factor is characterized by its action on the range of the modulus. -/
theorem eq_polarAntiunitary_iff {e : H ≃ₗᵢ⋆[ℂ] F} :
    e = polarAntiunitary hi hd ha ↔ ∀ x, e (A.modulus x) = A x := by
  constructor
  · rintro rfl
    exact polarAntiunitary_modulus_apply hi hd ha
  · intro h
    have hr := (LinearEquiv.coe_restrictScalarsₛₗ ℝ e.toLinearEquiv).trans
      (LinearIsometryEquiv.coe_toLinearEquiv e)
    let u : H ≃ₗᵢ[ℝ] F := ⟨e.toLinearEquiv.restrictScalarsₛₗ ℝ, by rw [hr]; exact e.norm_map⟩
    have hu : ⇑u = e := hr
    have he : u = A.polarIsometryEquiv hi hd := by
      rw [eq_polarIsometryEquiv_iff]
      ext x
      rw [comp_apply, LinearIsometryEquiv.coe_coe'', hu, h]
    apply DFunLike.coe_injective
    rw [← hu, he, coe_polarIsometryEquiv, coe_polarAntiunitary]

end Antiunitary

variable {A : H →L[ℝ] H} (h : IsSelfAdjoint A) (hi : Function.Injective A)
  (ha : ∀ x, A (I • x) = -(I • A x))

/-- The polar conjugation of an injective antilinear operator self-adjoint over the reals. -/
noncomputable def polarConjugation : H ≃ₗᵢ⋆[ℂ] H :=
  polarAntiunitary hi (by rw [← adjoint_injective_iff_denseRange, h.adjoint_eq]; exact hi) ha

/-- The underlying function of the conjugation is the real polar factor of `A`. -/
theorem coe_polarConjugation : ⇑(polarConjugation h hi ha) = A.polarFactor := by
  rw [polarConjugation, coe_polarAntiunitary]

/-- The involutive factor applied after the modulus recovers the operator. -/
@[simp]
theorem polarConjugation_modulus_apply (x : H) : polarConjugation h hi ha (A.modulus x) = A x := by
  rw [polarConjugation, polarAntiunitary_modulus_apply]

/-- The polar conjugation is characterized by its action on the range of the modulus. -/
theorem eq_polarConjugation_iff {e : H ≃ₗᵢ⋆[ℂ] H} :
    e = polarConjugation h hi ha ↔ ∀ x, e (A.modulus x) = A x := by
  rw [polarConjugation, eq_polarAntiunitary_iff]

/-- The polar conjugation is an involution. -/
theorem involutive_polarConjugation : Function.Involutive (polarConjugation h hi ha) := by
  rw [coe_polarConjugation]
  exact involutive_polarFactor h hi

@[simp↓]
theorem polarConjugation_polarConjugation (x : H) :
    polarConjugation h hi ha (polarConjugation h hi ha x) = x :=
  involutive_polarConjugation h hi ha x

@[simp]
theorem polarConjugation_symm : (polarConjugation h hi ha).symm = polarConjugation h hi ha := by
  apply DFunLike.coe_injective
  rw [polarConjugation, coe_polarAntiunitary_symm, coe_polarAntiunitary, h.polarFactor.adjoint_eq]

end ContinuousLinearMap
