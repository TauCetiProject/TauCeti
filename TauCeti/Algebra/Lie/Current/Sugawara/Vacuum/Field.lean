/-
Copyright (c) 2026 Leonardo Rastelli, Fedor K. Popov and the Tau Ceti contributors.
All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo Rastelli, Fedor K. Popov, jcguu95
-/
module

public import TauCeti.Algebra.Lie.Current.Sugawara.Field
public import TauCeti.Algebra.Lie.Current.Sugawara.Vacuum.Basic
public import TauCeti.Algebra.Lie.Current.Vacuum.Mode.Basic
public import TauCeti.Algebra.Lie.Killing.Basic

/-!
# The vertex field of the quadratic Sugawara state

For the affine vacuum vertex algebra, the field of the quadratic Sugawara state
is the Killing-Casimir contraction of normally ordered current fields. Its
coefficient [[n+1]] acts by the completed Sugawara mode S_n, so these completed
operators are coefficients of a vertex-algebra field.
The modes of the state in the completed enveloping algebra
(`TauCeti.CurrentAlgebra.vacuumMode`) are the Sugawara modes themselves.

## References

* E. Frenkel, D. Ben-Zvi, *Vertex Algebras and Algebraic Curves*, 2nd ed., §2.5.10.
* V. G. Kac, *Vertex Algebras for Beginners*, 2nd ed., §2.3 and §5.7.
* E. Frenkel, *Langlands Correspondence for Loop Groups*, §3.1.
* F. K. Popov and L. Rastelli, [Lean_VOA](https://github.com/Fedor-Popov/Lean_VOA),
  VOA/Examples/HeisenbergConformal.lean, Y_omega_eq_sugawara and
  Lvir_eq_mode_Y_omega,
  revision faedf8eb9e3fe275d3ac09e645aac694e496e965.
-/

public section
noncomputable section

open scoped VertexOperator
open VertexOperator

namespace TauCeti.CurrentAlgebra

-- Nondegeneracy already supplies finiteness; keep this instance local to this file.
attribute [local instance] TauCeti.finite_of_isKilling

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
  [LieAlgebra.IsKilling K L]
  (Φ : LinearMap.BilinForm K L) (hΦ : Φ.lieInvariant L) (hΦs : Φ.IsSymm) (a : K)
  [HasUniqueDiv (VacuumModule Φ hΦ hΦs a)]

local notation "J" => currentField
  (envelopingAction (M := VacuumModule Φ hΦ hΦs a) Φ hΦ hΦs a)
  (Iff.mpr (isSmooth_envelopingAction_iff Φ hΦ hΦs a)
    (smoothModules_quotient_orderLeftIdeal Φ hΦ hΦs a 0))

local notation "V" => VacuumModule Φ hΦ hΦs a
local notation "hV" => smoothModules_natCast_vacuumModule Φ hΦ hΦs a

/-- The quadratic state's field is the current normal ordering contracted with the Casimir. -/
theorem vacuumFormalVertexAxioms_field_sugawaraVacuum :
    (vacuumFormalVertexAxioms Φ hΦ hΦs a).field (sugawaraVacuum Φ hΦ hΦs a) =
      TensorProduct.lift (normalOrderₗ.compl₁₂ J J) (killingForm K L).casimir := by
  let b := Module.finBasis K L
  rw [sugawaraVacuum_eq_sum b, map_sum, casimir_killingForm_eq_sum b, map_sum]
  simp only [TensorProduct.lift.tmul, LinearMap.compl₁₂_apply, normalOrderₗ_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h := (vacuumFormalVertexAxioms Φ hΦ hΦs a).field_ncoeff_neg_one_apply
    (((J (b i))[[-1]]) (vacuum Φ hΦ hΦs a))
    (((J (killingDualBasis b i))[[-1]]) (vacuum Φ hΦ hΦs a))
  rw [vacuumFormalVertexAxioms_field_ncoeff_currentField_vacuum,
    vacuumFormalVertexAxioms_field_ncoeff_currentField_vacuum] at h
  simpa only [ncoeff_currentField, envelopingAction_apply, mul_smul] using h

/-- The reconstructed quadratic field acts by the existing completed Sugawara modes. -/
theorem ncoeff_vacuumFormalVertexAxioms_field_sugawaraVacuum_apply_eq_limSmul
    (n : ℤ) (v : V) :
    (((vacuumFormalVertexAxioms Φ hΦ hΦs a).field
      (sugawaraVacuum Φ hΦ hΦs a))[[n + 1]]) v =
        ModuleTower.limSmul hV (sugawaraMode Φ hΦ hΦs a n) v := by
  rw [vacuumFormalVertexAxioms_field_sugawaraVacuum Φ hΦ hΦs a]
  exact ncoeff_normalOrder_currentField_casimir_apply_eq_limSmul Φ hΦ hΦs a hV n v

omit [HasUniqueDiv (VacuumModule Φ hΦ hΦs a)] in
/-- **The modes of the quadratic Sugawara state in `Û` are the Sugawara modes**, shifted by one:
`(S₋₂|0⟩)₍ₙ₊₁₎ = Sₙ`. -/
theorem vacuumMode_sugawaraVacuum (n : ℤ) :
    vacuumMode (n + 1) (sugawaraVacuum Φ hΦ hΦs a) = sugawaraMode Φ hΦ hΦs a n := by
  let b := Module.finBasis K L
  rw [sugawaraVacuum_eq_sum b, sugawaraMode_eq_sum b, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← vacuumMode_ncoeff_currentField_ncoeff_currentField_vacuum]
  simp only [ncoeff_currentField, envelopingAction_apply, mul_smul]

end TauCeti.CurrentAlgebra
