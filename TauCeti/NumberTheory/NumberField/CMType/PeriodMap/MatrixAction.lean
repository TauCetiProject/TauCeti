/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMType.PeriodMap
public import TauCeti.LinearAlgebra.Complex.Module

/-!
# Matrices between period maps

Let `Q` and `Q'` be period maps for `J` and `J'` from `Φ → n → ℂ` onto complex vector spaces `V`
and `V'`. A matrix `z ∈ GL_n(E)` with `φ₀(z) J φ₀(z)⁻¹ = J'` intertwines the period structures of
`J` and `J'`, so the real linear map `Q y ↦ Q' (z y)` is complex linear
(`TauCeti.CMType.IsPeriodMap.matrixMap`), and it is the only map with this property. Any map
`F` with `F (Q y) = Q' (z y)`, for a matrix `z` over `E`, commutes with multiplication by `E`
(`TauCeti.CMType.IsPeriodMap.map_scalarAction`).

For period maps uniformising complex tori, these maps lift the homomorphisms between the tori that
are given by matrices over `E`.

## Main results

* `TauCeti.CMType.IsPeriodMap.matrixMap`: the complex linear map `Q y ↦ Q' (z y)`.
* `TauCeti.CMType.IsPeriodMap.matrixMap_apply`, `TauCeti.CMType.IsPeriodMap.eq_matrixMap`: its
  defining property, which determines it.
* `TauCeti.CMType.IsPeriodMap.map_scalarAction`: maps given by matrices over `E` commute with
  multiplication by `E`.

## References

The private `New.ThetaObject.TorusModel.exists_continuousLinearMap_of_isPeriodMap` and the proof
of `New.ThetaObject.TorusModel.exists_isIsogenyOfMatrix` in
`src/Lib/Shimura/Uniformisation/TorusModel.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0).
-/

public section

open Complex Matrix

namespace TauCeti.CMType

variable {E : Type*} [CommRing E] {Φ : CMType E} {φ₀ : Φ} {n : Type*} [Fintype n] [DecidableEq n]
  {V V' : Type*} [AddCommGroup V] [Module ℝ V] [Module ℂ V] [IsScalarTower ℝ ℂ V]
  [AddCommGroup V'] [Module ℝ V'] [Module ℂ V'] [IsScalarTower ℝ ℂ V'] {J J' : Matrix n n ℂ}
  {Q : (Φ → n → ℂ) ≃ₗ[ℝ] V} {Q' : (Φ → n → ℂ) ≃ₗ[ℝ] V'}

/-- **The linear map of a matrix between period maps.** For period maps `Q` for `J` and `Q'` for
`J'`, and `z ∈ GL_n(E)` with `φ₀(z) J φ₀(z)⁻¹ = J'`, the complex linear map `Q y ↦ Q' (z y)`: the
matrix `z` carries the period structure of `J` to that of `J'`
(`TauCeti.CMType.matrixAction_periodStructure`). -/
noncomputable def IsPeriodMap.matrixMap (hQ : IsPeriodMap Φ φ₀ J Q) (hQ' : IsPeriodMap Φ φ₀ J' Q')
    (z : GL n E)
    (hz : ConjAct.toConjAct (GeneralLinearGroup.map (φ₀ : E →+* ℂ) z) • J = J') :
    V →ₗ[ℂ] V' :=
  LinearMap.complexOfMapISmul
    (Q'.toLinearMap ∘ₗ (Φ.matrixAction z).restrictScalars ℝ ∘ₗ Q.symm.toLinearMap) fun v ↦ by
      obtain ⟨y, rfl⟩ := Q.surjective v
      simp [← hQ.map_periodStructure, ← hQ'.map_periodStructure, matrixAction_periodStructure,
        hz]

/-- The linear map of `z` sends `Q y` to `Q' (z y)`. -/
@[simp]
theorem IsPeriodMap.matrixMap_apply (hQ : IsPeriodMap Φ φ₀ J Q) (hQ' : IsPeriodMap Φ φ₀ J' Q')
    (z : GL n E) (hz : ConjAct.toConjAct (GeneralLinearGroup.map (φ₀ : E →+* ℂ) z) • J = J')
    (y : Φ → n → ℂ) : hQ.matrixMap hQ' z hz (Q y) = Q' (Φ.matrixAction z y) := by
  simp [IsPeriodMap.matrixMap]

/-- **The linear map of `z` is the only map with `F (Q y) = Q' (z y)`.** -/
theorem IsPeriodMap.eq_matrixMap (hQ : IsPeriodMap Φ φ₀ J Q) (hQ' : IsPeriodMap Φ φ₀ J' Q')
    {z : GL n E} (hz : ConjAct.toConjAct (GeneralLinearGroup.map (φ₀ : E →+* ℂ) z) • J = J')
    {F : V → V'} (hF : ∀ y, F (Q y) = Q' (Φ.matrixAction z y)) :
    F = hQ.matrixMap hQ' z hz := by
  funext v
  obtain ⟨y, rfl⟩ := Q.surjective v
  rw [hF, matrixMap_apply]

/-- **Maps given by matrices commute with `E`.** A map `F` with `F (Q y) = Q' (z y)`, for a
matrix `z` over `E`, commutes with multiplication by every `c ∈ E`. -/
theorem IsPeriodMap.map_scalarAction (hQ : IsPeriodMap Φ φ₀ J Q) (hQ' : IsPeriodMap Φ φ₀ J' Q')
    {z : Matrix n n E} {F : V → V'} (hF : ∀ y, F (Q y) = Q' (Φ.matrixAction z y)) (c : E)
    (v : V) : F (hQ.scalarAction c v) = hQ'.scalarAction c (F v) := by
  obtain ⟨y, rfl⟩ := Q.surjective v
  rw [hQ.scalarAction_apply, hF, hF, hQ'.scalarAction_apply, ← matrixAction_mul_apply,
    ← matrixAction_mul_apply, (scalar_commute c (fun _ ↦ Commute.all _ _) z).eq]

end TauCeti.CMType
