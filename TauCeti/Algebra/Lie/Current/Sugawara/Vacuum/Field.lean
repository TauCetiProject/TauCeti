/-
Copyright (c) 2026 Leonardo Rastelli, Fedor K. Popov and the Tau Ceti contributors.
All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo Rastelli, Fedor K. Popov, jcguu95
-/
module

public import TauCeti.Algebra.Lie.Current.NormalOrder.Field
public import TauCeti.Algebra.Lie.Current.Sugawara.Vacuum.Basic
public import TauCeti.Algebra.Lie.Current.Vacuum.VertexAlgebra
public import TauCeti.Algebra.Vertex.StateFieldProduct
public import TauCeti.Algebra.Lie.Killing.Basic

/-!
# The vertex field of the quadratic Sugawara state

The quadratic state's vertex field contracts the normally ordered current fields
against the canonical Killing Casimir tensor. This is the state-field bridge required before
the existing completed-enveloping Sugawara operators can supply a conformal structure.

The proof follows the field-identification step of Popov and Rastelli's
`Y_omega_eq_sugawara` in `VOA/Examples/HeisenbergConformal.lean`, at
faedf8eb9e3fe275d3ac09e645aac694e496e965. The destination already supplies the general
Killing-dual-basis quadratic state and current reconstruction, so the rank-one
polynomial calculation is replaced by their canonical state-field product theorem.
No normalized conformal structure or noncritical-level result is claimed here.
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
theorem vacuumFormalVertexAxioms_field_sugawaraVacuum_ncoeff_apply
    (n : ℤ) (v : V) :
    (((vacuumFormalVertexAxioms Φ hΦ hΦs a).field
      (sugawaraVacuum Φ hΦ hΦs a))[[n + 1]]) v =
        ModuleTower.limSmul hV (sugawaraMode Φ hΦ hΦs a n) v := by
  let b := Module.finBasis K L
  rw [vacuumFormalVertexAxioms_field_sugawaraVacuum Φ hΦ hΦs a,
    casimir_killingForm_eq_sum b, map_sum]
  simp only [TensorProduct.lift.tmul, LinearMap.compl₁₂_apply, normalOrderₗ_apply]
  simp only [map_sum, Finset.sum_apply, LinearMap.sum_apply]
  obtain ⟨N, hv⟩ := smoothModules_iff.1 hV v
  rw [limSmul_sugawaraMode hV b n hv]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simpa only using normalOrder_currentField_ncoeff_eq_sum Φ hΦ hΦs a hV
    n (b i) (killingDualBasis b i) hv

end TauCeti.CurrentAlgebra
