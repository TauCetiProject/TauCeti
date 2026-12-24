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
public import TauCeti.RingTheory.LaurentSeries.Derivative
import Mathlib.Algebra.Module.Rat
import TauCeti.Algebra.AlgebraicGroup.LoopGroup.GaugeGroupoid
import TauCeti.RingTheory.HahnSeries.PowerSeries
import TauCeti.RingTheory.PowerSeries.Matrix.Gauge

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
`ℚ`-algebra are isomorphic, because this holds for connection matrices
(`PowerSeries.matrixGauge_constantCoeff_bijective`). So their restrictions to the punctured formal
disc are isomorphic too.

## Main results

* `TauCeti.ProjectiveGeneralLinear.pointGauge_pointOfMatrix_tangentOfMatrix`: the gauge action in
  terms of matrices.
* `TauCeti.ProjectiveGeneralLinear.isIsomorphic_objEquiv_powerSeries`: any two `PGLₙ`-connections
  on the formal disc over a `ℚ`-algebra are isomorphic.
* `TauCeti.ProjectiveGeneralLinear.isIsomorphic_objEquiv_mapValue_ofPowerSeriesAlg`: so are their
  restrictions to the punctured formal disc.
* `TauCeti.ProjectiveGeneralLinear.nonempty_mulEquiv_aut_mapValue_ofPowerSeriesAlg`: the
  automorphism group of such a restriction is isomorphic to `PGLₙ` of the coefficients.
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
  obtain ⟨A, rfl⟩ := tangentOfMatrix_surjective n d
  obtain ⟨A', rfl⟩ := tangentOfMatrix_surjective n d'
  obtain ⟨⟨g, hg⟩, -⟩ := (PowerSeries.matrixGauge_constantCoeff_bijective A A').surjective 1
  exact Derivation.GaugeGroupoid.isIsomorphic_objEquiv_iff.mpr
    ⟨pointOfMatrix n g, by rw [pointGauge_pointOfMatrix_tangentOfMatrix, hg]⟩

-- The coefficientwise algebra structure on Laurent series, as in `CommAlgCat.laurentSeries`.
attribute [local instance 1100] HahnSeries.instAlgebra

section Punctured

open CategoryTheory Derivation
open scoped PowerSeries

variable {S : Type*} [CommRing S] [Algebra R S] [Algebra ℚ S]

/-- The restrictions to the punctured formal disc of any two `PGLₙ`-connections on the formal disc
over a `ℚ`-algebra `S` are isomorphic. -/
theorem isIsomorphic_objEquiv_mapValue_ofPowerSeriesAlg
    (d d' : Derivation R (coordinateHopfAlgebra n R)
      (Bialgebra.CounitAlgebra R (coordinateHopfAlgebra n R) S⟦X⟧)) :
    IsIsomorphic
      (GaugeGroupoid.objEquiv (relativeLaurentSeriesDerivation R S)
        (mapValue (HahnSeries.ofPowerSeriesAlg ℤ R) d))
      (GaugeGroupoid.objEquiv (relativeLaurentSeriesDerivation R S)
        (mapValue (HahnSeries.ofPowerSeriesAlg ℤ R) d')) := by
  obtain ⟨A, rfl⟩ := tangentOfMatrix_surjective n d
  obtain ⟨A', rfl⟩ := tangentOfMatrix_surjective n d'
  obtain ⟨⟨g, hg⟩, -⟩ := (PowerSeries.matrixGauge_constantCoeff_bijective A A').surjective 1
  refine GaugeGroupoid.isIsomorphic_objEquiv_iff.mpr
    ⟨pointOfMatrix n (g.map (HahnSeries.ofPowerSeries ℤ S)), ?_⟩
  rw [mapValue_tangentOfMatrix, mapValue_tangentOfMatrix, pointGauge_pointOfMatrix_tangentOfMatrix,
    HahnSeries.coe_ofPowerSeriesAlg, ← hg, map_matrixGauge _ (relativeLaurentSeriesDerivation R S)]
  intro f
  rw [relativeLaurentSeriesDerivation_apply, PowerSeries.coe_derivative]

/-- **The automorphisms of a `PGLₙ`-connection on the punctured formal disc which extends to the
disc**, over a `ℚ`-algebra `S`, form a group isomorphic to `PGLₙ(S)`: the connection is isomorphic
to the trivial one, whose automorphisms are the constant loops. The isomorphism depends on the
choice of such a trivialization. -/
theorem nonempty_mulEquiv_aut_mapValue_ofPowerSeriesAlg
    (d : Derivation R (coordinateHopfAlgebra n R)
      (Bialgebra.CounitAlgebra R (coordinateHopfAlgebra n R) S⟦X⟧)) :
    Nonempty (WithConv (coordinateHopfAlgebra n R →ₐ[R] S) ≃*
      Aut (GaugeGroupoid.objEquiv (relativeLaurentSeriesDerivation R S)
        (mapValue (HahnSeries.ofPowerSeriesAlg ℤ R) d))) := by
  have : HasUniqueDiv S := .of_module_rat S
  obtain ⟨i⟩ := isIsomorphic_objEquiv_mapValue_ofPowerSeriesAlg n 0 d
  rw [map_zero] at i
  exact ⟨(HopfAlgebra.constantLoopMulEquivAutZero S).trans (Aut.autMulEquivOfIso i)⟩

end Punctured

end

end TauCeti.ProjectiveGeneralLinear
