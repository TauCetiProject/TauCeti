/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Gauge
public import TauCeti.Algebra.AlgebraicGroup.ProjectiveGeneralLinear.Tangent.Basic

/-!
# The gauge action of the projective general linear group on connection matrices

A connection `D + A` on the trivial `GLₙ`-torsor over a differential ring `B` is given by a matrix
`A`, and `g ∈ GLₙ(B)` transforms it to `g A g⁻¹ - (Dg) g⁻¹` (`Derivation.matrixGauge`). Connections
on the trivial `PGLₙ`-torsor, that is, tangent vectors of `PGLₙ` at the identity with values in `B`,
are given by the same matrices modulo scalars (`TauCeti.ProjectiveGeneralLinear.tangentOfMatrix`),
and an invertible matrix `g` gives a point of `PGLₙ(B)`
(`TauCeti.ProjectiveGeneralLinear.pointOfMatrix`). This file proves that the intrinsic gauge action
`Derivation.pointGauge` of `PGLₙ(B)` is the gauge action of matrices.

So a gauge transformation between `PGLₙ`-connections can be given, and checked, by matrices over `B`
modulo scalars, over every coefficient ring `B`. Not every point of `PGLₙ(B)` need come from a
matrix; it does when `B` is local
(`TauCeti.ProjectiveGeneralLinear.mapPointsFunctor_conjugationMap_app_surjective`).

## Main results

* `TauCeti.ProjectiveGeneralLinear.pointGauge_pointOfMatrix_tangentOfMatrix`: the gauge action in
  terms of matrices.
-/

public section

open Matrix WithConv

namespace TauCeti.ProjectiveGeneralLinear

universe u v

attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

variable (n : ℕ) {R : Type u} [CommRing R] {B : Type v} [CommRing B] [Algebra R B]

/-- **The gauge action of `PGLₙ` in terms of matrices.** The gauge transform of the connection given
by `A` by the point given by `g` is the connection given by `g A g⁻¹ - (Dg) g⁻¹`. -/
@[simp]
theorem pointGauge_pointOfMatrix_tangentOfMatrix (D : Derivation R B B) (g : GL (Fin n) B)
    (A : Matrix (Fin n) (Fin n) B) :
    D.pointGauge (pointOfMatrix n g) (tangentOfMatrix n A) =
      tangentOfMatrix n (D.matrixGauge g A) := by
  obtain ⟨g, rfl⟩ := (GeneralLinear.pointsMulEquiv (R := R) (A := B) n).surjective g
  obtain ⟨d, rfl⟩ := (GeneralLinear.tangentLinearEquivMatrix (R := R) (B := B) n).surjective A
  rw [GeneralLinear.tangentLinearEquivMatrix_apply, pointOfMatrix_pointsMulEquiv,
    ← GeneralLinear.tangentMatrix_pointGauge, tangentOfMatrix_tangentMatrix,
    tangentOfMatrix_tangentMatrix, Derivation.derivationComp_pointGauge]

end

end TauCeti.ProjectiveGeneralLinear
