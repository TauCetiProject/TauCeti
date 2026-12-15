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
