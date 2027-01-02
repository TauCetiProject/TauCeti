/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.ConstantGroup.SemidirectProduct.Topology
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.ClosedImmersion
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Coordinate.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.StandardComodule
public import TauCeti.RepresentationTheory.OfGL

/-!
# Faithful tests of a semidirect product by a finite constant group

A closed immersion after extension of scalars gives a matrix representation of pairs
consisting of a point of the normal subgroup and an element of the finite group. The same
immersion is evaluated in every coefficient algebra. This retains the finite-group
action when composing an L-group parameter with a faithful representation.

Over a nonzero algebra, the matrices distinguish pairs. For a disconnected spectrum
pairs need not exhaust all points of the semidirect product scheme. The normal factor
acts through an algebraic representation even over the zero ring.
-/

public section

noncomputable section

open CategoryTheory TauCeti.PointTopology
open scoped SemidirectProduct MatrixGroups

namespace TauCeti.ConstantGroup

universe u

variable {k : Type u} [CommRing k] {H : _root_.CommHopfAlgCat.{u} k}
  {Q : Type u} [Group Q] [Finite Q] (a : Q →* Aut H)

local notation "D" => action a

/-- A faithful matrix test defined over the coefficient ring `K` after base change. -/
abbrev LinearTest (K : Type*) [CommRing K] [Algebra k K] :=
  GeneralLinear.ClosedImmersion K (CommHopfAlgCat.baseChange (K := K) (D).coordinateHopfAlgebra)

variable (R : Type u) [CommRing R] [Algebra k R]

local notation "Pairs" => WithConv (H →ₐ[k] R) ⋊[CommHopfAlgCat.pointsAction a R] Q

namespace LinearTest

variable {a} {K : Type*} [CommRing K] [Algebra k K] (s : LinearTest a K)
  [Algebra K R] [IsScalarTower k K R]

/-- The same closed immersion evaluated on pairs over a coefficient algebra. -/
def realize : Pairs →* Matrix.GeneralLinearGroup (Fin s.dim) R :=
  (s.onPoints R).comp
    ((AlgHom.baseChangePointsMulEquiv (k := k) (K := K)
      (A := (D).coordinateHopfAlgebra) (R := R)).toMonoidHom.comp
        (semidirectPoint a R))

/-- Evaluation first forms a point of the semidirect product and then extends scalars. -/
theorem realize_apply (x : Pairs) :
    s.realize R x = s.onPoints R (AlgHom.baseChangePointsMulEquiv (K := K)
      (semidirectPoint a R x)) := (rfl)

/-- Matrices agree precisely when the corresponding scheme points agree. -/
theorem realize_eq_iff {x y : Pairs} :
    s.realize R x = s.realize R y ↔ semidirectPoint a R x = semidirectPoint a R y := by
  rw [realize_apply, realize_apply, (s.onPoints_injective R).eq_iff, EmbeddingLike.apply_eq_iff_eq]

/-- Both coordinates of the pair are determined by the matrix over a nonzero algebra. -/
theorem realize_injective [Nontrivial R] : Function.Injective (s.realize R) :=
  fun _ _ h ↦ semidirectPoint_injective a ((s.realize_eq_iff R).mp h)

/-- If addition and multiplication by each fixed scalar from `K` are continuous on `R`
and `Q` is discrete, the matrix representation `s.realize R` is continuous on pairs. -/
theorem continuous_realize [TopologicalSpace R] [ContinuousAdd R] [ContinuousConstSMul K R]
    [TopologicalSpace Q] [DiscreteTopology Q] : Continuous (s.realize R) := by
  refine ((GeneralLinear.continuous_pointsMulEquiv s.dim).comp
    ((BialgHom.continuous_mapDomain s.coord).comp
      (continuous_baseChangePointsMulEquiv.comp (continuous_semidirectPoint a R)))).congr
    fun x ↦ ?_
  rw [realize_apply, GeneralLinear.ClosedImmersion.onPoints_eq]
  simp only [Function.comp_apply]

variable {R} in
/-- Change the value algebra of both the pair and its matrix. -/
theorem realize_mapValue {S : Type u} [CommRing S] [Algebra k S] [Algebra K S]
    [IsScalarTower k K S]
    (φ : R →ₐ[K] S) (x : Pairs) :
    s.realize S ⟨AlgHom.mapValue (φ.restrictScalars k) x.left, x.right⟩ =
      Matrix.GeneralLinearGroup.map (φ : R →+* S) (s.realize R x) := by
  rw [realize_apply, realize_apply, ← GeneralLinear.ClosedImmersion.onPoints_mapValue,
    AlgHom.mapValue_baseChangePointsMulEquiv, mapValue_semidirectPoint]

/-- The restriction of the matrix representation to the normal subgroup. -/
def normalRep : Representation R (WithConv (H →ₐ[k] R)) (Fin s.dim → R) :=
  Representation.ofGL ((s.realize R).comp SemidirectProduct.inl)

/-- A point of the normal subgroup acts through the matrix of its inclusion. -/
@[simp]
theorem normalRep_apply (x : WithConv (H →ₐ[k] R)) :
    s.normalRep R x = (s.realize R (SemidirectProduct.inl x)).val.mulVecLin := by
  rw [normalRep, Representation.ofGL_apply, MonoidHom.comp_apply, Matrix.toLin'_apply']

/-- Restricting the faithful action to the normal factor preserves faithfulness. -/
theorem normalRep_injective : Function.Injective (s.normalRep R) := by
  intro g h he
  rw [normalRep_apply, normalRep_apply] at he
  have hm : s.realize R (SemidirectProduct.inl g) = s.realize R (SemidirectProduct.inl h) :=
    Units.ext (Matrix.mulVecLin_injective he)
  exact left_eq_of_semidirectPoint_eq a ((s.realize_eq_iff R).mp hm)

section Normal

open GeneralLinear

variable {E : Type u} [CommRing E] [Algebra k E] [Algebra E R] [IsScalarTower k E R]
  (e : LinearTest a E)

/-- Restriction of the closed immersion to the normal group after extending scalars to
the coefficient algebra. Coordinates go in the direction opposite to points. -/
def normalCoord :
    coordinateHopfAlgebra R e.dim →ₐc[R] CommHopfAlgCat.baseChange (K := R) H :=
  (CommHopfAlgCat.baseChangeMap (K := R) (D).coordinateInl).hom.comp <|
    (CommHopfAlgCat.baseChangeTowerIso (E := E) k R (D).coordinateHopfAlgebra).hom.hom.comp <|
      (CommHopfAlgCat.baseChangeMap (K := R) (_root_.CommHopfAlgCat.ofHom e.coord)).hom.comp
        (coordinateHopfAlgebraBaseChangeIso E R e.dim).inv.hom

/-- Pull back a coordinate function through the base change and the normal inclusion. -/
theorem normalCoord_apply (f : coordinateHopfAlgebra R e.dim) :
    e.normalCoord R f =
      (CommHopfAlgCat.baseChangeMap (K := R) (D).coordinateInl).hom
        ((CommHopfAlgCat.baseChangeTowerIso (E := E) k R (D).coordinateHopfAlgebra).hom.hom
          ((CommHopfAlgCat.baseChangeMap (K := R) (_root_.CommHopfAlgCat.ofHom e.coord)).hom
            ((coordinateHopfAlgebraBaseChangeIso E R e.dim).inv.hom f))) := by
  rw [normalCoord, BialgHom.comp_apply, BialgHom.comp_apply, BialgHom.comp_apply]

/-- The restriction to the normal subgroup is a closed immersion over every test algebra. -/
theorem normalCoord_surjective : Function.Surjective (e.normalCoord R) := by
  have h := _root_.CommHopfAlgCat.baseChangeMap_surjective_of_iso
    (_root_.CommHopfAlgCat.ofHom e.coord) e.surjective
    (coordinateHopfAlgebraBaseChangeIso E R e.dim).symm
    (CommHopfAlgCat.baseChangeTowerIso (E := E) k R (D).coordinateHopfAlgebra)
  simp only [_root_.CommHopfAlgCat.hom_comp, BialgHom.coe_comp, Iso.symm_hom,
    Function.comp_assoc] at h
  rw [normalCoord]
  simp only [BialgHom.coe_comp]
  exact (CommHopfAlgCat.baseChangeMap_surjective (K := R) (D).coordinateInl
    (D).coordinateInl_surjective).comp h

/-- Over every further algebra `S`, the restriction over `R` gives the
matrix of the pair with second coordinate equal to the identity. -/
theorem pointsMulEquiv_mapDomain_normalCoord {S : Type u} [CommRing S]
    [Algebra k S] [Algebra E S] [Algebra R S] [IsScalarTower k R S] [IsScalarTower E R S]
    (x : WithConv (CommHopfAlgCat.baseChange (K := R) H →ₐ[R] S)) :
    let _ : IsScalarTower k E S := IsScalarTower.of_algebraMap_eq fun t ↦ by
      rw [IsScalarTower.algebraMap_apply k R S, IsScalarTower.algebraMap_apply k E R,
        IsScalarTower.algebraMap_apply E R S]
    pointsMulEquiv e.dim ((e.normalCoord R).mapDomain x) =
      e.realize S (SemidirectProduct.inl
        ((AlgHom.baseChangePointsMulEquiv (k := k) (K := R) (A := H) (R := S)).symm x)) := by
  intro hS
  let y := (CommHopfAlgCat.baseChangeTowerIso (E := E) k R
    (D).coordinateHopfAlgebra).hom.hom.mapDomain
    ((CommHopfAlgCat.baseChangeMap (K := R) (D).coordinateInl).hom.mapDomain x)
  rw [realize_apply, semidirectPoint_inl, ClosedImmersion.onPoints_eq,
    ← CommHopfAlgCat.baseChangePointsMulEquiv_symm_mapDomain_baseChangeTowerIso,
    pointsMulEquiv_apply, pointsMulEquiv_apply]
  -- Read the matrix only after absorbing the tower and the normal inclusion into y.
  have h := pointToGeneralLinear_baseChangeMap E R e.dim _
    (_root_.CommHopfAlgCat.ofHom e.coord) y
  rw [_root_.CommHopfAlgCat.hom_comp, _root_.CommHopfAlgCat.hom_ofHom] at h
  simpa only [y, normalCoord, BialgHom.mapDomain_apply, WithConv.ofConv_toConv,
    BialgHom.comp_toAlgHom, AlgHom.comp_assoc, _root_.CommHopfAlgCat.hom_ofHom] using h

attribute [local instance] GeneralLinear.standardComodule in
/-- The rational action attached to the normal factor gives precisely the restriction
of the matrix representation on points. -/
theorem basePointsRepresentation_normalCoord
    (x : WithConv (CommHopfAlgCat.baseChange (K := R) H →ₐ[R] R)) :
    let _ := GeneralLinear.corestrictStandardComodule R e.dim (e.normalCoord R)
    Comodule.basePointsRepresentation (R := R)
        (H := CommHopfAlgCat.baseChange (K := R) H) (Fin e.dim → R) x =
      e.normalRep R ((AlgHom.baseChangePointsMulEquiv
        (k := k) (K := R) (A := H) (R := R)).symm x) := by
  let _ := GeneralLinear.corestrictStandardComodule R e.dim (e.normalCoord R)
  refine LinearMap.ext fun v ↦ ?_
  rw [Comodule.basePointsRepresentation_corestrict (e.normalCoord R) x,
    GeneralLinear.basePointsRepresentation_eq_mulVec, ← GeneralLinear.pointsMulEquiv_apply,
    e.pointsMulEquiv_mapDomain_normalCoord R (S := R) x, normalRep_apply,
    Matrix.mulVecLin_apply]

end Normal

end LinearTest

end TauCeti.ConstantGroup
