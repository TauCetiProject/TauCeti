/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Derivative
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Gauge
public import TauCeti.Algebra.AlgebraicGroup.ProjectiveGeneralLinear.Tangent.Basic
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Gauge.Groupoid
import TauCeti.Algebra.AlgebraicGroup.LoopGroup.RegularConnection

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

As an application, all connections on the trivial `PGLₙ`-torsor over the formal disc over a
`ℚ`-algebra are isomorphic, as for every affine group
(`TauCeti.HopfAlgebra.positiveLoopEvalZero_bijective_of_pointGauge_eq`).

## Main results

* `TauCeti.ProjectiveGeneralLinear.pointGauge_pointOfMatrix_tangentOfMatrix`: the gauge action in
  terms of matrices.
* `TauCeti.ProjectiveGeneralLinear.isIsomorphic_objEquiv_powerSeries`: any two `PGLₙ`-connections
  on the formal disc over a `ℚ`-algebra are isomorphic.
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

open scoped PowerSeries in
/-- **Any two `PGLₙ`-connections on the formal disc are isomorphic**, over a `ℚ`-algebra
`R`. -/
theorem isIsomorphic_objEquiv_powerSeries [Algebra ℚ R]
    (d d' : Derivation R (coordinateHopfAlgebra n R)
      (Bialgebra.CounitAlgebra R (coordinateHopfAlgebra n R) R⟦X⟧)) :
    CategoryTheory.IsIsomorphic
      (Derivation.GaugeGroupoid.objEquiv (d⁄dX : Derivation R R⟦X⟧ R⟦X⟧) d)
      (Derivation.GaugeGroupoid.objEquiv (d⁄dX : Derivation R R⟦X⟧ R⟦X⟧) d') := by
  obtain ⟨⟨g, hg⟩, -⟩ :=
    (HopfAlgebra.positiveLoopEvalZero_bijective_of_pointGauge_eq d d').surjective 1
  have hD : (d⁄dX.restrictScalars R : Derivation R R⟦X⟧ R⟦X⟧) = d⁄dX :=
    Derivation.ext fun f ↦ Derivation.restrictScalars_apply R d⁄dX f
  exact Derivation.GaugeGroupoid.isIsomorphic_objEquiv_iff.mpr ⟨g, hD ▸ hg⟩

end

end TauCeti.ProjectiveGeneralLinear
