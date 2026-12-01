/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.RepresentationTheory.Basic
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.SchurMatrix

/-!
# The Schur matrices of the unitary group

The Schur matrices `TauCeti.DualWeylModule.schurMatrix μ u` of the unitary `N × N` matrices `u`
form a representation `TauCeti.DualWeylModule.unitarySchurRep μ N` of the unitary group `U(N)` on
`ℂ^{B(μ)}`, `B(μ)` the semistandard tableaux of shape `μ` in the letters `0, …, N - 1`. Its orbit
maps `u ↦ schurMatrix μ u *ᵥ v` are continuous, the entries of a Schur matrix being polynomials in
the entries of the matrix; this is what averaging over the compact group `U(N)` needs. Schur's
lemma and irreducibility for this representation are in
`TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Irreducible`.

## Main definitions

* `TauCeti.DualWeylModule.unitarySchurRep μ N`: the Schur matrices of the unitary matrices, as a
  representation of `U(N)` on `ℂ^{B(μ)}`.

## Main results

* `TauCeti.DualWeylModule.unitarySchurRep_apply`: `u` acts by the linear map of the matrix
  `schurMatrix μ u`.
* `TauCeti.DualWeylModule.continuous_unitarySchurRep_apply`: the orbit maps are continuous.
-/

public section

noncomputable section

open Matrix

namespace TauCeti.DualWeylModule

variable (μ : YoungDiagram)

/-- The Schur matrices of the unitary matrices, as a representation of the unitary group `U(N)`
on `ℂ^{B(μ)}`, `B(μ)` the semistandard tableaux of shape `μ` in the letters `0, …, N - 1`. -/
def unitarySchurRep (N : ℕ) [DecidableEq (BoundedSSYT N μ)] :
    Representation ℂ (unitaryGroup (Fin N) ℂ) (BoundedSSYT N μ → ℂ) :=
  toLinAlgEquiv'.toAlgHom.toMonoidHom.comp
    ((schurMatrixHom μ).comp (unitaryGroup (Fin N) ℂ).subtype)

@[simp]
theorem unitarySchurRep_apply {N : ℕ} [DecidableEq (BoundedSSYT N μ)]
    (u : unitaryGroup (Fin N) ℂ) :
    unitarySchurRep μ N u = toLin' (schurMatrix μ (u : Matrix (Fin N) (Fin N) ℂ)) := by
  refine LinearMap.ext fun v => ?_
  simp [unitarySchurRep]

/-- **The orbit maps are continuous.** For every vector `v`, the map
`u ↦ schurMatrix μ u *ᵥ v` on the unitary group is continuous. -/
theorem continuous_unitarySchurRep_apply {N : ℕ} [DecidableEq (BoundedSSYT N μ)]
    (v : BoundedSSYT N μ → ℂ) : Continuous fun u => unitarySchurRep μ N u v := by
  simp only [unitarySchurRep_apply, toLin'_apply]
  exact ((continuous_schurMatrix μ).comp continuous_subtypeVal).matrix_mulVec continuous_const

end TauCeti.DualWeylModule
