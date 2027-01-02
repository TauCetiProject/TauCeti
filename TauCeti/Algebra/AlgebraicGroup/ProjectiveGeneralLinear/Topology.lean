/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import TauCeti.Algebra.AlgebraicGroup.ProjectiveGeneralLinear.Conjugation
public import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.ProjGenLinGroup
public import TauCeti.Topology.Algebra.PointTopology.Group
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Topology
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.ProjGenLinGroup.InnerAut
import TauCeti.Topology.Algebra.PointTopology.HopfIdeal

/-!
# The point topology on `PGL_n` is the quotient topology of `GL_n`

For a commutative ring `k` and a topological commutative `k`-algebra `R`, the points
`WithConv (coordinateHopfAlgebra n k →ₐ[k] R)` of `PGL_n` carry the point topology, the coarsest
topology making every evaluation of a point continuous. If `R` is a local ring, these points are
`PGL(n, R) = GL_n(R) / Z(GL_n(R))`, which carries the quotient topology. If moreover the units of
`R` are open and inversion is continuous on them, for example if `R` is a topological field, then
the two topologies agree.

## Main declarations

* `TauCeti.ProjectiveGeneralLinear.continuous_coe_pointsMulEquiv`: the automorphism of `Mₙ(R)` given
  by a point of `PGL_n` depends continuously on the point.
* `TauCeti.ProjectiveGeneralLinear.pointsContinuousMulEquiv`: the points of `PGL_n` are `PGL(n, R)`
  as a topological group.
* `TauCeti.ProjectiveGeneralLinear.isOpenQuotientMap_pointOfMatrix`: the homomorphism
  `GL_n(R) → PGL_n(R)` is an open quotient map.

## References

* B. Conrad, *Weil and Grothendieck approaches to adelic points*, Enseign. Math. (2) 58 (2012),
  Prop. 2.1, p. 2, and §3, pp. 3–4.
-/

public section

open Topology WithConv TauCeti.PointTopology
open scoped MatrixGroups

namespace TauCeti.ProjectiveGeneralLinear

universe u w

variable {k : Type u} [CommRing k] {R : Type w} [CommRing R] [Algebra k R]
  [TopologicalSpace R] [IsTopologicalRing R] (n : ℕ)

/-- The homomorphism `GL_n(R) → PGL_n(R)` is continuous for the point topology on `PGL_n(R)`. -/
theorem continuous_pointOfMatrix : Continuous (pointOfMatrix (R := k) (B := R) n) :=
  ((BialgHom.continuous_mapDomain (conjugationMap n k).hom).comp
    (GeneralLinear.pointsContinuousMulEquiv (k := k) n).symm.continuous).congr fun g ↦ by
      simpa using
        (pointOfMatrix_pointsMulEquiv n ((GeneralLinear.pointsMulEquiv (R := k) n).symm g)).symm

/-- The automorphism of `Mₙ(R)` given by a point of `PGL_n` depends continuously on the point, as a
map to the space of maps with the topology of pointwise convergence. -/
theorem continuous_coe_pointsMulEquiv :
    Continuous fun q : WithConv (coordinateHopfAlgebra n k →ₐ[k] R) ↦
      ⇑(pointsMulEquiv n k (CommAlgCat.of k R) q) := by
  -- The matrix of the automorphism is the invertible matrix of the point of `GL_{n²}`.
  have h : Continuous fun q : WithConv (coordinateHopfAlgebra n k →ₐ[k] R) ↦
      LinearMap.toMatrix (matrixUnitBasis n R) (matrixUnitBasis n R)
        (pointsMulEquiv n k (CommAlgCat.of k R) q).toLinearMap := by
    refine (Units.continuous_val.comp <| (GeneralLinear.continuous_pointsMulEquiv (n * n)).comp
      (PointTopology.isEmbedding_quotientPointsHom (A := R) _
        (definingHopfIdeal n k)).continuous).congr fun q ↦ ?_
    rw [← coe_autToGeneralLinear]
    exact congrArg Units.val (autToGeneralLinear_pointsMulEquiv n (CommAlgCat.of k R) q).symm
  refine continuous_pi fun X ↦ continuous_matrix fun i j ↦ ?_
  let v : Fin (n * n) → R := (matrixUnitBasis n R).repr X
  refine ((continuous_apply (finProdFinEquiv (i, j))).comp
    (h.matrix_mulVec (continuous_const (y := v)))).congr fun q ↦ ?_
  simp only [Function.comp_apply, v]
  rw [LinearMap.toMatrix_mulVec_repr, matrixUnitBasis_repr_apply, Equiv.symm_apply_apply]
  rfl

variable [IsLocalRing R] [IsOpenUnits R]

variable (k R) in
/-- **The points of `PGL_n` over a local topological ring `R` with open units**, for example over a
topological field, are `PGL(n, R)` as a topological group: the point topology is the quotient
topology of `GL_n(R)`. -/
noncomputable def pointsContinuousMulEquiv :
    WithConv (coordinateHopfAlgebra n k →ₐ[k] R) ≃ₜ* PGL(n, R) where
  toMulEquiv := pointsMulEquivProjGenLinGroup n k R
  continuous_toFun := Matrix.ProjGenLinGroup.isEmbedding_innerAut.continuous_iff.2 <|
    (continuous_coe_pointsMulEquiv n).congr fun q ↦
      congrArg DFunLike.coe (innerAut_pointsMulEquivProjGenLinGroup n q).symm
  continuous_invFun := Matrix.ProjGenLinGroup.isQuotientMap_mk.continuous_iff.2 <|
    (continuous_pointOfMatrix n).congr fun g ↦
      (pointsMulEquivProjGenLinGroup_symm_mk (R := k) n g).symm

/-- The underlying group isomorphism of `pointsContinuousMulEquiv` is
`pointsMulEquivProjGenLinGroup`. -/
@[simp]
theorem coe_pointsContinuousMulEquiv :
    (pointsContinuousMulEquiv k R n :
        WithConv (coordinateHopfAlgebra n k →ₐ[k] R) ≃* PGL(n, R)) =
      pointsMulEquivProjGenLinGroup n k R :=
  (rfl)

/-- The forward map of `pointsContinuousMulEquiv` is `pointsMulEquivProjGenLinGroup`. -/
@[simp]
theorem pointsContinuousMulEquiv_apply (q : WithConv (coordinateHopfAlgebra n k →ₐ[k] R)) :
    pointsContinuousMulEquiv k R n q = pointsMulEquivProjGenLinGroup n k R q :=
  (rfl)

/-- The inverse map of `pointsContinuousMulEquiv` is the inverse of
`pointsMulEquivProjGenLinGroup`. -/
@[simp]
theorem pointsContinuousMulEquiv_symm_apply (x : PGL(n, R)) :
    (pointsContinuousMulEquiv k R n).symm x = (pointsMulEquivProjGenLinGroup n k R).symm x :=
  (rfl)

/-- **The homomorphism `GL_n(R) → PGL_n(R)` is an open quotient map** for the point topology on
`PGL_n(R)`. -/
theorem isOpenQuotientMap_pointOfMatrix :
    IsOpenQuotientMap (pointOfMatrix (R := k) (B := R) n) := by
  have h := (pointsContinuousMulEquiv k R n).symm.toHomeomorph.isOpenQuotientMap.comp
    (Matrix.ProjGenLinGroup.isOpenQuotientMap_mk (n := Fin n) (R := R))
  convert h using 1
  exact funext fun g ↦ (pointsMulEquivProjGenLinGroup_symm_mk (R := k) n g).symm

end TauCeti.ProjectiveGeneralLinear
