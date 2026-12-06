/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: jcguu95
-/
module

public import TauCeti.Algebra.Lie.Current.Vacuum.VertexAlgebra
public import TauCeti.Algebra.Vertex.Subalgebra
public import Mathlib.Algebra.Group.Hom.Defs

/-!
# Level comparison of affine vacuum vertex algebras

If `Ψ = k • Φ`, the identity on currents identifies the vacuum vertex algebra for `Ψ`
at central value one with the vacuum vertex algebra for `Φ` at central value `k`.
This includes `k = 0`. The underlying map descends the existing enveloping-algebra level
comparison through the nonnegative-current left ideals. Current generation then proves
that the map preserves every state product.

The vacuum quotient and current-generation argument follow the affine vacuum construction
formalized by Fedor K. Popov, with Leonardo Rastelli's mathematical contribution, in
`VOA/Foundations/AffineLie.lean` at revision
`faedf8eb9e3fe275d3ac09e645aac694e496e965`. The relative level equivalence is a derived
extension of the native enveloping-algebra comparison. Popov's source also includes the
loop-degree derivation; no equivalence with that additional source carrier is asserted.
With the native convention `Φ = -κ`, the parameter `k` scales the affine level form `κ`.
-/

public section
noncomputable section

open scoped LaurentSeries VertexOperator
open LieAlgebra.ofTwoCocycle (centralElement envelopingι)
open TauCeti.FormalVertexAxioms.VertexSubalgebra
open TauCeti.UniversalEnvelopingAlgebra

namespace TauCeti.CurrentAlgebra

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
  {Φ Ψ : LinearMap.BilinForm R L} (hΦ : Φ.lieInvariant L) (hΦs : Φ.IsSymm)
  (hΨ : Ψ.lieInvariant L) (hΨs : Ψ.IsSymm) {k : R}

local notation "cΦ" => twoCocycleOfBilinear R L Φ hΦ hΦs
local notation "cΨ" => twoCocycleOfBilinear R L Ψ hΨ hΨs
local notation "UΦ" => CentralQuotient R (centralElement cΦ) k
local notation "UΨ" => CentralQuotient R (centralElement cΨ) 1
local notation "IΦ" => orderLeftIdeal Φ hΦ hΦs k 0
local notation "IΨ" => orderLeftIdeal Ψ hΨ hΨs 1 0

private theorem map_orderLeftIdeal_levelEnvelopingEquiv (h : Ψ = k • Φ) :
    ((IΨ).restrictScalars R).map
      (levelEnvelopingEquiv hΦ hΦs hΨ hΨs h).toLinearMap = (IΦ).restrictScalars R := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact (levelEnvelopingEquiv_mem_orderLeftIdeal_iff h).2 hy
  · intro hx
    refine ⟨(levelEnvelopingEquiv hΦ hΦs hΨ hΨs h).symm x, ?_, ?_⟩
    · apply (levelEnvelopingEquiv_mem_orderLeftIdeal_iff h).1
      simpa using hx
    · exact (levelEnvelopingEquiv hΦ hΦs hΨ hΨs h).apply_symm_apply x

/-- The vacuum quotients for `Ψ` at central value one and `Φ` at central value `k` are
linearly equivalent when `Ψ = k • Φ`. -/
def levelVacuumEquiv (h : Ψ = k • Φ) :
    VacuumModule Ψ hΨ hΨs 1 ≃ₗ[R] VacuumModule Φ hΦ hΦs k :=
  (Submodule.Quotient.restrictScalarsEquiv R IΨ).symm.trans
    ((Submodule.Quotient.equiv ((IΨ).restrictScalars R) ((IΦ).restrictScalars R)
      (levelEnvelopingEquiv hΦ hΦs hΨ hΨs h).toLinearEquiv
      (map_orderLeftIdeal_levelEnvelopingEquiv hΦ hΦs hΨ hΨs h)).trans
      (Submodule.Quotient.restrictScalarsEquiv R IΦ))

/-- Level comparison sends the class of an enveloping-algebra element to the class of its
image under the enveloping-algebra level comparison. -/
theorem levelVacuumEquiv_mk (h : Ψ = k • Φ) (u : UΨ) :
    levelVacuumEquiv hΦ hΦs hΨ hΨs h (Submodule.Quotient.mk u) =
      Submodule.Quotient.mk (levelEnvelopingEquiv hΦ hΦs hΨ hΨs h u) := by
  rfl

/-- The vacuum comparison intertwines the enveloping actions along the level comparison. -/
@[simp]
theorem levelVacuumEquiv_smul (h : Ψ = k • Φ) (u : UΨ)
    (v : VacuumModule Ψ hΨ hΨs 1) :
    levelVacuumEquiv hΦ hΦs hΨ hΨs h (u • v) =
      levelEnvelopingEquiv hΦ hΦs hΨ hΨs h u • levelVacuumEquiv hΦ hΦs hΨ hΨs h v := by
  refine Submodule.Quotient.induction_on _ v fun x ↦ ?_
  simp only [← Submodule.Quotient.mk_smul, smul_eq_mul, levelVacuumEquiv_mk, map_mul]

/-- Level comparison preserves the vacuum vector. -/
@[simp]
theorem levelVacuumEquiv_vacuum (h : Ψ = k • Φ) :
    levelVacuumEquiv hΦ hΦs hΨ hΨs h (vacuum Ψ hΨ hΨs 1) = vacuum Φ hΦ hΦs k := by
  simpa only [mk_eq_smul_vacuum, map_one, one_smul] using
    levelVacuumEquiv_mk hΦ hΦs hΨ hΨs h (1 : UΨ)

local notation "JΦ" => currentField
  (envelopingAction (M := VacuumModule Φ hΦ hΦs k) Φ hΦ hΦs k)
  (Iff.mpr (isSmooth_envelopingAction_iff Φ hΦ hΦs k)
    (smoothModules_quotient_orderLeftIdeal Φ hΦ hΦs k 0))
local notation "JΨ" => currentField
  (envelopingAction (M := VacuumModule Ψ hΨ hΨs 1) Ψ hΨ hΨs 1)
  (Iff.mpr (isSmooth_envelopingAction_iff Ψ hΨ hΨs 1)
    (smoothModules_quotient_orderLeftIdeal Ψ hΨ hΨs 1 0))

/-- Inverse level comparison sends a quotient class to the class of its inverse image. -/
theorem levelVacuumEquiv_symm_mk (h : Ψ = k • Φ) (u : UΦ) :
    (levelVacuumEquiv hΦ hΦs hΨ hΨs h).symm (Submodule.Quotient.mk u) =
      Submodule.Quotient.mk ((levelEnvelopingEquiv hΦ hΦs hΨ hΨs h).symm u) := by
  apply (levelVacuumEquiv hΦ hΦs hΨ hΨs h).injective
  simp only [LinearEquiv.apply_symm_apply, levelVacuumEquiv_mk, AlgEquiv.apply_symm_apply]

/-- Inverse level comparison intertwines the enveloping actions along the inverse algebra map. -/
@[simp]
theorem levelVacuumEquiv_symm_smul (h : Ψ = k • Φ) (u : UΦ)
    (v : VacuumModule Φ hΦ hΦs k) :
    (levelVacuumEquiv hΦ hΦs hΨ hΨs h).symm (u • v) =
      (levelEnvelopingEquiv hΦ hΦs hΨ hΨs h).symm u •
        (levelVacuumEquiv hΦ hΦs hΨ hΨs h).symm v := by
  apply (levelVacuumEquiv hΦ hΦs hΨ hΨs h).injective
  simp only [LinearEquiv.apply_symm_apply, levelVacuumEquiv_smul, AlgEquiv.apply_symm_apply]

/-- Inverse level comparison preserves the vacuum vector. -/
@[simp]
theorem levelVacuumEquiv_symm_vacuum (h : Ψ = k • Φ) :
    (levelVacuumEquiv hΦ hΦs hΨ hΨs h).symm (vacuum Φ hΦ hΦs k) =
      vacuum Ψ hΨ hΨs 1 := by
  apply (levelVacuumEquiv hΦ hΦs hΨ hΨs h).injective
  simp

/-- Every current mode is preserved by level comparison, including negative modes. -/
theorem levelVacuumEquiv_ncoeff_currentField (h : Ψ = k • Φ) (x : L) (n : ℤ)
    (v : VacuumModule Ψ hΨ hΨs 1) :
    levelVacuumEquiv hΦ hΦs hΨ hΨs h (((JΨ x)[[n]]) v) =
      ((JΦ x)[[n]]) (levelVacuumEquiv hΦ hΦs hΨ hΨs h v) := by
  simp only [ncoeff_currentField, envelopingAction_apply]
  rw [levelVacuumEquiv_smul, levelEnvelopingEquiv_envelopingι]

/-- Inverse level comparison preserves every current mode, including negative modes. -/
theorem levelVacuumEquiv_symm_ncoeff_currentField (h : Ψ = k • Φ) (x : L) (n : ℤ)
    (v : VacuumModule Φ hΦ hΦs k) :
    (levelVacuumEquiv hΦ hΦs hΨ hΨs h).symm (((JΦ x)[[n]]) v) =
      ((JΨ x)[[n]]) ((levelVacuumEquiv hΦ hΦs hΨ hΨs h).symm v) := by
  apply (levelVacuumEquiv hΦ hΦs hΨ hΨs h).injective
  simp only [LinearEquiv.apply_symm_apply, levelVacuumEquiv_ncoeff_currentField]

section Vertex

variable [HasUniqueDiv (VacuumModule Φ hΦ hΦs k)]

/-- Scaled-form and central-value normalization give equivalent affine vacuum vertex algebras.
The equivalence preserves every state product, not just the generating current fields. -/
def levelVacuumVertexEquiv (h : Ψ = k • Φ) :=
  letI : HasUniqueDiv (VacuumModule Ψ hΨ hΨs 1) :=
    Function.Injective.hasUniqueDiv
        (levelVacuumEquiv hΦ hΦs hΨ hΨs h).toAddMonoidHom
        (levelVacuumEquiv hΦ hΦs hΨ hΨs h).injective
  FormalVertexAxioms.Equiv.ofBijective
    (FormalVertexAxioms.Hom.ofAdjoinEqTop
      (A := vacuumFormalVertexAxioms Ψ hΨ hΨs 1)
      (B := vacuumFormalVertexAxioms Φ hΦ hΦs k)
      (levelVacuumEquiv hΦ hΦs hΨ hΨs h).toLinearMap
      (adjoin_current_vacuum_eq_top Ψ hΨ hΨs 1)
      (by simp)
      (by
        rintro a ⟨x, rfl⟩ n v
        simp only [LinearEquiv.coe_toLinearMap,
          vacuumFormalVertexAxioms_field_ncoeff_currentField_vacuum,
          levelVacuumEquiv_ncoeff_currentField, levelVacuumEquiv_vacuum]))
    (by simpa using
      (levelVacuumEquiv hΦ hΦs hΨ hΨs h).bijective)

/-- The vertex equivalence has the underlying quotient level-comparison map. -/
@[simp]
theorem coe_levelVacuumVertexEquiv (h : Ψ = k • Φ) :
    ⇑(levelVacuumVertexEquiv hΦ hΦs hΨ hΨs h) = levelVacuumEquiv hΦ hΦs hΨ hΨs h := by
  simp [levelVacuumVertexEquiv]

end Vertex

end TauCeti.CurrentAlgebra
