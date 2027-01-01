/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ModularForms.Discriminant
public import Mathlib.NumberTheory.ModularForms.EisensteinSeries.Basic
public import TauCeti.NumberTheory.ModularForms.Adelization.Cusp
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.QExpansion

/-!
# Checks for cuspidality of the adelization

* An adelic lift of the normalized Eisenstein series `E_k` of even weight `k ≥ 4`, for the level
  `GL₂(Ô)`, has constant term `y^{k/2}` at the real matrix taking `i` to `x + iy`. So it is not
  cuspidal.
* An adelic lift of the discriminant `Δ` has zero constant term.
-/

public section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing Matrix Matrix.SpecialLinearGroup NumberField
  TauCeti.AdelicGL2 UpperHalfPlane
open scoped MatrixGroups ModularForm

namespace TauCeti.Examples.Adelization

private theorem isOpen_ker_one (J : Subgroup (GL (Fin 2) (FiniteAdeleRing ℤ ℚ))) :
    IsOpen ((1 : J →* ℂˣ).ker : Set J) := by
  simp [MonoidHom.ker_one]

/-- For even `k`, the constant term of an adelic lift of `E_k`, of level `GL₂(Ô)`, is `y^{k/2}` at
the real matrix taking `i` to `τ = x + iy`. -/
theorem constantTerm_E {k : ℕ} (hk : 3 ≤ k) (hk2 : Even k)
    {φ : GL (Fin 2) (AdeleRing ℤ ℚ) → ℂ}
    (h : IsAdelicLift (integralGL ℚ (Fin 2) (R := ℤ)).range 1 k (ModularForm.E hk) φ) (τ : ℍ) :
    constantTerm φ (ofReal (mapGL ℝ τ.toSL2R)) = ((√τ.im : ℝ) : ℂ) ^ k := by
  have h1 : valueAtInfty (ModularForm.E hk) = 1 :=
    (EisensteinSeries.tendsto_E_atImInfty hk hk2).limUnder_eq
  rw [h.constantTerm_ofReal_toSL2R (isOpenEmbedding_integralGL ℚ (Fin 2)).isOpen_range
    (isOpen_ker_one _) (ModularForm.E hk).holo'
    (ModularFormClass.bdd_at_infty _), h1, mul_one, zpow_natCast]

/-- For even `k`, an adelic lift of `E_k`, of level `GL₂(Ô)`, is not cuspidal: its constant term is
not zero. -/
theorem constantTerm_E_ne_zero {k : ℕ} (hk : 3 ≤ k) (hk2 : Even k)
    {φ : GL (Fin 2) (AdeleRing ℤ ℚ) → ℂ}
    (h : IsAdelicLift (integralGL ℚ (Fin 2) (R := ℤ)).range 1 k (ModularForm.E hk) φ) :
    constantTerm φ ≠ 0 := fun h0 ↦ by
  have H := constantTerm_E hk hk2 h UpperHalfPlane.I
  rw [h0, Pi.zero_apply, I_im, Real.sqrt_one, Complex.ofReal_one, one_pow] at H
  exact zero_ne_one H

/-- An adelic lift of `Δ`, of level `GL₂(Ô)`, is cuspidal: its constant term is zero. -/
theorem constantTerm_discriminant {φ : GL (Fin 2) (AdeleRing ℤ ℚ) → ℂ}
    (h : IsAdelicLift (integralGL ℚ (Fin 2) (R := ℤ)).range 1 12 CuspForm.discriminant φ) :
    constantTerm φ = 0 :=
  h.constantTerm_eq_zero (isOpenEmbedding_integralGL ℚ (Fin 2)).isOpen_range
    (map_det_range_integralGL ℚ (Fin 2)).ge (isOpen_ker_one _) CuspForm.discriminant.holo'
    fun δ ↦ (OnePoint.isZeroAt_iff rfl).mp
      (CuspForm.discriminant.zero_at_cusps' (isCusp_SL2Z_iff'.mpr ⟨δ, rfl⟩))

end TauCeti.Examples.Adelization
