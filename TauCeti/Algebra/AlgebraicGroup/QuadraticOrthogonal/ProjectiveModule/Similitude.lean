/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.ProjectiveModule.ProdGm
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.QuadraticOrthogonal.Similitude
public import TauCeti.LinearAlgebra.QuadraticForm.ScalarExtension
public import TauCeti.LinearAlgebra.QuadraticForm.Similitude
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Points.Iso
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.BaseChange
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Order
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.QuotientIso
import TauCeti.AlgebraicGeometry.AffineGroupScheme.BaseChange.Coordinate
import TauCeti.LinearAlgebra.FreeModule.Basic
import TauCeti.LinearAlgebra.QuadraticForm.ScalarExtension.Basis

/-!
# The orthogonal similitude group scheme of a quadratic form on a finite free module

Let `R` be a commutative ring, `V` a finite free `R`-module and `q` a quadratic form on `V`. The
*orthogonal similitude group scheme* `GO(q)` is the closed subgroup scheme of `GL(V) × 𝔾_m` whose
points over a commutative `R`-algebra `A` are the pairs `(g, c)` of an `A`-linear automorphism `g`
of `A ⊗[R] V` and a unit `c` of `A` with `q_A (g x) = c q_A(x)` for all `x`, that is, the group
`QuadraticMap.similitudeGroup q_A` for the extension `q_A` of `q`. The unit is the
*multiplier*. No basis of `V` enters the statement, and nothing assumes `2` invertible or `q`
nondegenerate. The multiplier is part of the data because `g` need not determine it; it does when
`q` is nondegenerate and `V` is nonzero
(`QuadraticForm.IsDiscrNondegenerate.similitudeToLinearEquiv_scalarExtension_injective`).

As for the orthogonal group scheme (`TauCeti.QuadraticOrthogonal.ProjectiveModule.groupScheme`), the
Hopf ideal of `GO(q)` is the image of that of the matrix group
`TauCeti.QuadraticSimilitude.groupScheme` of `q` in a basis, and it is independent of the basis
because its points determine it.

## Main declarations

* `TauCeti.QuadraticSimilitude.ProjectiveModule.definingHopfIdeal`: the Hopf ideal of `GO(q)`, with
  `mem_quotientPointsSubgroup_definingHopfIdeal_iff`: it cuts out the similitudes.
* `TauCeti.QuadraticSimilitude.ProjectiveModule.coordinateHopfAlgebra`,
  `TauCeti.QuadraticSimilitude.ProjectiveModule.groupScheme` and
  `TauCeti.QuadraticSimilitude.ProjectiveModule.inclusion`: the group scheme `GO(q)` and its closed
  immersion into `GL(V) × 𝔾_m`.
* `TauCeti.QuadraticSimilitude.ProjectiveModule.pointsMulEquiv`: the points of `GO(q)` over `A` are
  the similitudes of `q_A`, naturally in `A` (`pointsMulEquiv_mapValue`).
* `TauCeti.QuadraticSimilitude.ProjectiveModule.multiplier`: the multiplier character `GO(q) → 𝔾_m`.
  The three comparisons below preserve it (`groupSchemeIsoOfBasis_hom_comp_multiplier`,
  `groupSchemeCongr_hom_comp_multiplier`, `map_multiplier_comp_groupSchemeBaseChangeIso_hom`).
* `TauCeti.QuadraticSimilitude.ProjectiveModule.isoOfBasis`,
  `TauCeti.QuadraticSimilitude.ProjectiveModule.congr` and
  `TauCeti.QuadraticSimilitude.ProjectiveModule.baseChangeIso`: the comparison with the matrix group
  scheme for a basis, transport along an isometry, and base change along `R → K`.

## References

* B. Conrad, *Reductive group schemes*, Appendix C, §C.1, for the orthogonal similitude group of a
  quadratic space over a ring.
-/

public section

open CategoryTheory TensorProduct WithConv
open scoped LaurentPolynomial

namespace TauCeti.QuadraticSimilitude

universe u v v' v'' w t

variable {R : Type u} [CommRing R] {V : Type v} [AddCommGroup V] [Module R V]
  {V' : Type v'} [AddCommGroup V'] [Module R V']

/-- **Similitudes in a basis**: the pair of an automorphism of `A ⊗[R] V` and a unit attached to a
point of `GLₙ × 𝔾_m` through a basis `b` is a similitude of `q_A` exactly when the pair of the
matrix and the unit of the point is a similitude of the form with the coefficients of `q` in `b`. -/
theorem pointsMulEquivOfBasis_mem_similitudeGroup_iff {n : ℕ} (q : QuadraticForm R V)
    (b : Module.Basis (Fin n) R V) {A : Type w} [CommRing A] [Algebra R A]
    (p : HopfAlgebra.points (R := R) (H := ConstantFormSimilitude.ambientHopfAlgebra R n)
      (CommAlgCat.of R A)) :
    GeneralLinear.ProjectiveModule.ProdGm.pointsMulEquivOfBasis b A p ∈
        (q.scalarExtension A).similitudeGroup ↔
      ConstantFormSimilitude.ambientPointsMulEquiv R n A p ∈
        pointsSubgroup R n (q.basisRepr b) A := by
  rw [QuadraticMap.mem_similitudeGroup_iff, mem_pointsSubgroup_iff,
    (b.baseChange A).equivFun.symm.surjective.forall,
    GeneralLinear.ProjectiveModule.ProdGm.pointsMulEquivOfBasis_fst,
    GeneralLinear.ProjectiveModule.ProdGm.pointsMulEquivOfBasis_snd]
  simp only [Module.Basis.matrixLinearEquiv_equivFun_symm,
    QuadraticForm.scalarExtension_equivFun_symm, smul_eq_mul]

namespace ProjectiveModule

open GeneralLinear.ProjectiveModule (ProdGm.coordinateHopfAlgebra ProdGm.isoOfBasis ProdGm.congr
  ProdGm.pointsMulEquiv ProdGm.baseChangeIso)

variable [Module.Free R V] [Module.Finite R V] [Module.Free R V'] [Module.Finite R V']

/-! ### The Hopf ideal of `GO(q)` -/

/-- **The Hopf ideal of `GO(q)`** in the coordinate Hopf algebra of `GL(V) × 𝔾_m`: the ideal of the
coefficients of `q(g x) - c q(x)`, computed in a basis of `V`. It is the only Hopf ideal cutting out
the similitudes (`eq_definingHopfIdeal_of_forall_mem_iff`), so it does not depend on the basis. -/
noncomputable def definingHopfIdeal (q : QuadraticForm R V) :
    HopfIdeal R (ProdGm.coordinateHopfAlgebra R V) :=
  let b := Module.Free.chooseFinBasis R V
  (QuadraticSimilitude.definingHopfIdeal R _ (q.basisRepr b)).comapOfSurjective
    (ProdGm.isoOfBasis b).symm.hom.hom
    (ConcreteCategory.bijective_of_isIso (ProdGm.isoOfBasis b).symm.hom).2

variable (q : QuadraticForm R V)

/-- **The Hopf ideal of `GO(q)` cuts out the similitudes**: a point of `GL(V) × 𝔾_m` over any
`R`-algebra `A` kills it exactly when its pair `(g, c)` satisfies `q_A (g x) = c q_A(x)`. -/
@[simp↓]
theorem mem_quotientPointsSubgroup_definingHopfIdeal_iff {A : Type w} [CommRing A] [Algebra R A]
    (p : HopfAlgebra.points (R := R) (H := ProdGm.coordinateHopfAlgebra R V)
      (CommAlgCat.of R A)) :
    p ∈ CommHopfAlgCat.quotientPointsSubgroup (ProdGm.coordinateHopfAlgebra R V)
        (definingHopfIdeal q) (CommAlgCat.of R A) ↔
      ProdGm.pointsMulEquiv R V A p ∈ (q.scalarExtension A).similitudeGroup := by
  let b := Module.Free.chooseFinBasis R V
  rw [definingHopfIdeal]
  refine (HopfIdeal.mem_quotientPointsSubgroup_comapOfSurjective_symm_iff
    (ProdGm.isoOfBasis b) _ _ p).trans ?_
  rw [mem_definingPointsSubgroup_iff, ← pointsMulEquivOfBasis_mem_similitudeGroup_iff,
    GeneralLinear.ProjectiveModule.ProdGm.pointsMulEquivOfBasis_comp_isoOfBasis_hom]

variable {q} in
/-- **The Hopf ideal of `GO(q)` is determined by its points**: a Hopf ideal of the coordinate Hopf
algebra of `GL(V) × 𝔾_m` that cuts out the similitudes over every `R`-algebra is the ideal of
`GO(q)`. -/
theorem eq_definingHopfIdeal_of_forall_mem_iff
    {I : HopfIdeal R (ProdGm.coordinateHopfAlgebra R V)}
    (hI : ∀ (A : CommAlgCat.{u} R) (p : HopfAlgebra.points (R := R)
      (H := ProdGm.coordinateHopfAlgebra R V) A),
      p ∈ CommHopfAlgCat.quotientPointsSubgroup _ I A ↔
        ProdGm.pointsMulEquiv R V A p ∈ (q.scalarExtension A).similitudeGroup) :
    I = definingHopfIdeal q :=
  HopfIdeal.eq_of_forall_quotientPointsSubgroup_eq fun A ↦ Subgroup.ext fun p ↦
    (hI A p).trans (mem_quotientPointsSubgroup_definingHopfIdeal_iff q p).symm

/-! ### The group scheme `GO(q)` -/

/-- **The coordinate Hopf algebra of `GO(q)`**: the quotient of that of `GL(V) × 𝔾_m` by the Hopf
ideal of `GO(q)`. -/
noncomputable abbrev coordinateHopfAlgebra : _root_.CommHopfAlgCat.{u} R :=
  CommHopfAlgCat.quotient (ProdGm.coordinateHopfAlgebra R V) (definingHopfIdeal q)

/-- **The orthogonal similitude group scheme `GO(q)`** of a quadratic form `q` on a finite free
module. -/
noncomputable abbrev groupScheme : Grp (Over (AlgebraicGeometry.Spec (CommRingCat.of R))) :=
  CommHopfAlgCat.quotientSpec (ProdGm.coordinateHopfAlgebra R V) (definingHopfIdeal q)

/-- The inclusion of `GO(q)` into `GL(V) × 𝔾_m`. -/
noncomputable def inclusion :
    groupScheme q ⟶ GeneralLinear.ProjectiveModule.ProdGm.groupScheme R V :=
  CommHopfAlgCat.quotientSpecι (ProdGm.coordinateHopfAlgebra R V) (definingHopfIdeal q)

/-- The inclusion of `GO(q)` is the quotient-spectrum inclusion at its Hopf ideal. -/
theorem inclusion_def :
    inclusion q =
      CommHopfAlgCat.quotientSpecι (ProdGm.coordinateHopfAlgebra R V) (definingHopfIdeal q) :=
  (rfl)

/-- **`GO(q)` is a closed subgroup scheme of `GL(V) × 𝔾_m`.** -/
instance isClosedImmersion_inclusion :
    AlgebraicGeometry.IsClosedImmersion (inclusion q).hom.hom.left := by
  rw [inclusion_def]
  infer_instance

/-- The coordinate morphism `O(𝔾_m) ⟶ O(GO(q))` of the multiplier: that of the projection
`GL(V) × 𝔾_m → 𝔾_m`, followed by the quotient morphism. -/
noncomputable def multiplierCoordinateMap :
    _root_.CommHopfAlgCat.of R R[T;T⁻¹] ⟶ coordinateHopfAlgebra q :=
  GeneralLinear.ProjectiveModule.ProdGm.inr R V ≫ CommHopfAlgCat.mkQuotient _ (definingHopfIdeal q)

/-- The multiplier coordinate morphism is that of the projection to `𝔾_m`, followed by the quotient
morphism. -/
theorem multiplierCoordinateMap_def :
    multiplierCoordinateMap q =
      GeneralLinear.ProjectiveModule.ProdGm.inr R V ≫
        CommHopfAlgCat.mkQuotient _ (definingHopfIdeal q) :=
  (rfl)

/-- **The multiplier character** `GO(q) → 𝔾_m` of group schemes over `R`. On points it is
`(g, c) ↦ c` (`multiplicativeGroupPointsMulEquiv_comp_multiplierCoordinateMap`). -/
noncomputable def multiplier :
    groupScheme q ⟶ (AlgebraicGeometry.hopfSpec (CommRingCat.of R)).obj
      (Opposite.op (_root_.CommHopfAlgCat.of R R[T;T⁻¹])) :=
  (AlgebraicGeometry.hopfSpec (CommRingCat.of R)).map (multiplierCoordinateMap q).op

/-- The multiplier character is the spectrum of its coordinate morphism. -/
theorem multiplier_def :
    multiplier q =
      (AlgebraicGeometry.hopfSpec (CommRingCat.of R)).map (multiplierCoordinateMap q).op :=
  (rfl)

/-- **The multiplier character is the inclusion of `GO(q)` into `GL(V) × 𝔾_m` followed by the
projection to `𝔾_m`.** -/
@[reassoc]
theorem inclusion_comp_map_inr :
    inclusion q ≫ (AlgebraicGeometry.hopfSpec (CommRingCat.of R)).map
        (GeneralLinear.ProjectiveModule.ProdGm.inr R V).op =
      multiplier q := by
  rw [inclusion_def, multiplier_def, multiplierCoordinateMap_def, CommHopfAlgCat.quotientSpecι_def,
    ← Functor.map_comp, ← op_comp]

/-! ### Points -/

section Points

/-- **The points of `GO(q)` are the similitudes of `q_A`**: the pairs `(g, c)` of an `A`-linear
automorphism of `A ⊗[R] V` and a unit of `A` with `q_A (g x) = c q_A(x)`. -/
noncomputable def pointsMulEquiv (A : Type w) [CommRing A] [Algebra R A] :
    HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra q) (CommAlgCat.of R A) ≃*
      (q.scalarExtension A).similitudeGroup :=
  CommHopfAlgCat.quotientPointsMulEquivOfMemIff _ (definingHopfIdeal q)
    (ProdGm.pointsMulEquiv R V A) _ (mem_quotientPointsSubgroup_definingHopfIdeal_iff q)

/-- Under the identifications of points, the inclusion of `GO(q)` into `GL(V) × 𝔾_m` is the
inclusion of the similitudes into the pairs `(g, c)`. -/
@[simp]
theorem coe_pointsMulEquiv (A : Type w) [CommRing A] [Algebra R A]
    (p : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra q) (CommAlgCat.of R A)) :
    (pointsMulEquiv q A p : ((A ⊗[R] V) ≃ₗ[A] (A ⊗[R] V)) × Aˣ) =
      ProdGm.pointsMulEquiv R V A
        (CommHopfAlgCat.quotientPointsHom _ (definingHopfIdeal q) (CommAlgCat.of R A) p) :=
  CommHopfAlgCat.coe_quotientPointsMulEquivOfMemIff _ _ _ _ _ p

/-- **The points of `GO(q)` are natural in the value algebra**: the image of a point along
`φ : A →ₐ[R] B` extends its automorphism, and its multiplier is the image of the multiplier. -/
theorem pointsMulEquiv_mapValue {A : Type w} [CommRing A] [Algebra R A] {B : Type*}
    [CommRing B] [Algebra R B] (φ : A →ₐ[R] B)
    (p : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra q) (CommAlgCat.of R A)) :
    (∀ x, (pointsMulEquiv q B (AlgHom.mapValue (H := coordinateHopfAlgebra q) φ p) :
          ((B ⊗[R] V) ≃ₗ[B] (B ⊗[R] V)) × Bˣ).1 (φ.toLinearMap.rTensor V x) =
        φ.toLinearMap.rTensor V
          ((pointsMulEquiv q A p : ((A ⊗[R] V) ≃ₗ[A] (A ⊗[R] V)) × Aˣ).1 x)) ∧
      (pointsMulEquiv q B (AlgHom.mapValue (H := coordinateHopfAlgebra q) φ p) :
          ((B ⊗[R] V) ≃ₗ[B] (B ⊗[R] V)) × Bˣ).2 =
        Units.map (φ : A →* B)
          (pointsMulEquiv q A p : ((A ⊗[R] V) ≃ₗ[A] (A ⊗[R] V)) × Aˣ).2 := by
  rw [coe_pointsMulEquiv, coe_pointsMulEquiv, ← CommHopfAlgCat.mapValue_quotientPointsHom]
  exact GeneralLinear.ProjectiveModule.ProdGm.pointsMulEquiv_mapValue φ _

/-- **The multiplier character is `(g, c) ↦ c` on points.** -/
theorem multiplicativeGroupPointsMulEquiv_comp_multiplierCoordinateMap (A : Type w) [CommRing A]
    [Algebra R A]
    (p : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra q) (CommAlgCat.of R A)) :
    MultiplicativeGroup.pointsMulEquiv (toConv (p.ofConv.comp
        ((multiplierCoordinateMap q).hom : R[T;T⁻¹] →ₐ[R] coordinateHopfAlgebra q))) =
      (q.scalarExtension A).similitudeMultiplier (pointsMulEquiv q A p) := by
  rw [QuadraticMap.similitudeMultiplier_apply, coe_pointsMulEquiv,
    GeneralLinear.ProjectiveModule.ProdGm.pointsMulEquiv_snd,
    CommHopfAlgCat.quotientPointsHom_apply,
    multiplierCoordinateMap_def, CommHopfAlgCat.toConv_comp_comp_hom
      (GeneralLinear.ProjectiveModule.ProdGm.inr R V)
      (CommHopfAlgCat.mkQuotient _ (definingHopfIdeal q)) p]

end Points

/-! ### Comparison with the matrix group of a basis -/

section Basis

variable {n : ℕ} (b : Module.Basis (Fin n) R V)

/-- Through every basis `b` of `V`, the Hopf ideal of `GO(q)` is that of the matrix group of the
form with the coefficients of `q` in `b`. -/
theorem comapOfSurjective_definingHopfIdeal_isoOfBasis :
    (definingHopfIdeal q).comapOfSurjective (ProdGm.isoOfBasis b).hom.hom
        (ConcreteCategory.bijective_of_isIso (ProdGm.isoOfBasis b).hom).2 =
      QuadraticSimilitude.definingHopfIdeal R n (q.basisRepr b) :=
  (HopfIdeal.comapOfSurjective_eq_iff_forall_mem_quotientPointsSubgroup _ _ _).mpr fun A p ↦ by
    rw [mem_definingPointsSubgroup_iff, ← pointsMulEquivOfBasis_mem_similitudeGroup_iff,
      GeneralLinear.ProjectiveModule.ProdGm.pointsMulEquivOfBasis_comp_isoOfBasis_hom,
      ← mem_quotientPointsSubgroup_definingHopfIdeal_iff]

/-- **`GO(q)` in a basis.** For every basis `b` of `V`, the coordinate Hopf algebra of the matrix
group scheme of similitudes of `q.basisRepr b` is isomorphic to that of `GO(q)`, compatibly with the
comparison of `GLₙ × 𝔾_m` with `GL(V) × 𝔾_m` (`mkQuotient_comp_isoOfBasis_hom`). -/
noncomputable def isoOfBasis :
    QuadraticSimilitude.coordinateHopfAlgebra R n (q.basisRepr b) ≅ coordinateHopfAlgebra q :=
  CommHopfAlgCat.quotientIsoOfComapEq (ProdGm.isoOfBasis b) (definingHopfIdeal q)
    (comapOfSurjective_definingHopfIdeal_isoOfBasis q b)

/-- The comparison with the matrix group of a basis is compatible with the coordinate morphisms of
the inclusions into the ambient groups. -/
@[reassoc (attr := simp)]
theorem mkQuotient_comp_isoOfBasis_hom :
    CommHopfAlgCat.mkQuotient (ConstantFormSimilitude.ambientHopfAlgebra R n)
        (QuadraticSimilitude.definingHopfIdeal R n (q.basisRepr b)) ≫ (isoOfBasis q b).hom =
      (ProdGm.isoOfBasis b).hom ≫ CommHopfAlgCat.mkQuotient _ (definingHopfIdeal q) :=
  CommHopfAlgCat.mkQuotient_comp_quotientIsoOfComapEq_hom _ _ _

/-- The comparison with the matrix group of a basis is compatible with the multiplier coordinate
morphisms. -/
@[reassoc (attr := simp)]
theorem multiplierCoordinateMap_comp_isoOfBasis_hom :
    QuadraticSimilitude.multiplierCoordinateMap R n (q.basisRepr b) ≫ (isoOfBasis q b).hom =
      multiplierCoordinateMap q := by
  rw [QuadraticSimilitude.multiplierCoordinateMap_def, coordinateMap_def, Category.assoc,
    mkQuotient_comp_isoOfBasis_hom,
    GeneralLinear.ProjectiveModule.ProdGm.inr_comp_isoOfBasis_hom_assoc,
    multiplierCoordinateMap_def]

/-- **The comparison with the matrix group preserves the action and the multiplier**: a point of
`GO(q)` acts by the matrix of the point that it induces, in the basis `b.baseChange A`, and has the
same multiplier. -/
@[simp]
theorem prodMap_pointsMulEquiv_comp_isoOfBasis_hom (A : Type w) [CommRing A] [Algebra R A]
    (p : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra q) (CommAlgCat.of R A)) :
    Prod.map (b.baseChange A).matrixLinearEquiv id
        (QuadraticSimilitude.pointsMulEquiv R n (q.basisRepr b) (A := A)
          (toConv (p.ofConv.comp ((isoOfBasis q b).hom.hom :
            QuadraticSimilitude.coordinateHopfAlgebra R n (q.basisRepr b) →ₐ[R]
              coordinateHopfAlgebra q))) : GL (Fin n) A × Aˣ) =
      (pointsMulEquiv q A p : ((A ⊗[R] V) ≃ₗ[A] (A ⊗[R] V)) × Aˣ) := by
  rw [← pointsMulEquiv_coe, isoOfBasis,
    CommHopfAlgCat.quotientPointsHom_comp_quotientIsoOfComapEq_hom, coe_pointsMulEquiv,
    ← GeneralLinear.ProjectiveModule.ProdGm.pointsMulEquivOfBasis_comp_isoOfBasis_hom b]
  exact Prod.ext (GeneralLinear.ProjectiveModule.ProdGm.pointsMulEquivOfBasis_fst b _).symm
    (GeneralLinear.ProjectiveModule.ProdGm.pointsMulEquivOfBasis_snd b _).symm

/-- **The point of `GO(q)` induced by a similitude matrix**: through the basis `b`, a point of the
matrix group of `q.basisRepr b` induces the point of `GO(q)` acting by its matrix in the basis
`b.baseChange A`, with the same multiplier. -/
theorem coe_pointsMulEquiv_comp_isoOfBasis_inv (A : Type w) [CommRing A] [Algebra R A]
    (x : HopfAlgebra.points (R := R)
      (H := QuadraticSimilitude.coordinateHopfAlgebra R n (q.basisRepr b)) (CommAlgCat.of R A)) :
    (pointsMulEquiv q A (toConv (x.ofConv.comp ((isoOfBasis q b).inv.hom :
        coordinateHopfAlgebra q →ₐ[R]
          QuadraticSimilitude.coordinateHopfAlgebra R n (q.basisRepr b)))) :
        ((A ⊗[R] V) ≃ₗ[A] (A ⊗[R] V)) × Aˣ) =
      Prod.map (b.baseChange A).matrixLinearEquiv id
        (QuadraticSimilitude.pointsMulEquiv R n (q.basisRepr b) (A := A) x :
          GL (Fin n) A × Aˣ) :=
  (prodMap_pointsMulEquiv_comp_isoOfBasis_hom q b A _).symm.trans <|
    congrArg (fun y ↦ Prod.map (b.baseChange A).matrixLinearEquiv id
      (QuadraticSimilitude.pointsMulEquiv R n (q.basisRepr b) (A := A) y : GL (Fin n) A × Aˣ))
      (CommHopfAlgCat.toConv_comp_inv_comp_hom (isoOfBasis q b) x)

/-- **`GO(q)` is the matrix group scheme of every basis**: for a basis `b` of `V`, the orthogonal
similitude group scheme of `q` is isomorphic to that of the form `q.basisRepr b` on `Rⁿ`. -/
noncomputable def groupSchemeIsoOfBasis :
    groupScheme q ≅ QuadraticSimilitude.groupScheme R n (q.basisRepr b) :=
  (AlgebraicGeometry.hopfSpec (CommRingCat.of R)).mapIso (isoOfBasis q b).op

/-- The comparison of group schemes is the spectrum of the comparison of coordinate algebras. -/
theorem groupSchemeIsoOfBasis_def :
    groupSchemeIsoOfBasis q b =
      (AlgebraicGeometry.hopfSpec (CommRingCat.of R)).mapIso (isoOfBasis q b).op :=
  (rfl)

/-- **The comparison with the matrix group scheme is compatible with the inclusions**: through a
basis `b` of `V`, the inclusion of `GO(q)` into `GL(V) × 𝔾_m` is the inclusion of the matrix group
of `q.basisRepr b` into `GLₙ × 𝔾_m`. -/
@[reassoc]
theorem groupSchemeIsoOfBasis_hom_comp_inclusion :
    (groupSchemeIsoOfBasis q b).hom ≫ QuadraticSimilitude.inclusion R n (q.basisRepr b) =
      inclusion q ≫ (GeneralLinear.ProjectiveModule.ProdGm.groupSchemeIsoOfBasis b).hom := by
  rw [groupSchemeIsoOfBasis_def, GeneralLinear.ProjectiveModule.ProdGm.groupSchemeIsoOfBasis_def,
    inclusion_def, QuadraticSimilitude.inclusion_def, CommHopfAlgCat.quotientSpecι_def,
    CommHopfAlgCat.quotientSpecι_def]
  simp only [Functor.mapIso_hom, Iso.op_hom, ← Functor.map_comp, ← op_comp,
    mkQuotient_comp_isoOfBasis_hom]

/-- **The comparison with the matrix group scheme preserves the multiplier character.** -/
@[reassoc (attr := simp)]
theorem groupSchemeIsoOfBasis_hom_comp_multiplier :
    (groupSchemeIsoOfBasis q b).hom ≫ QuadraticSimilitude.multiplier R n (q.basisRepr b) =
      multiplier q := by
  rw [groupSchemeIsoOfBasis_def, QuadraticSimilitude.multiplier_def, multiplier_def,
    Functor.mapIso_hom, Iso.op_hom, ← Functor.map_comp, ← op_comp,
    multiplierCoordinateMap_comp_isoOfBasis_hom]

end Basis

/-! ### Transport along isometries -/

section Congr

variable {q} {q' : QuadraticForm R V'}
  {V'' : Type v''} [AddCommGroup V''] [Module R V''] [Module.Free R V''] [Module.Finite R V'']
  {q'' : QuadraticForm R V''}

/-- Conjugation by an isometry carries the Hopf ideal of `GO(q')` to that of `GO(q)`. -/
theorem comapOfSurjective_definingHopfIdeal_congr (e : q.IsometryEquiv q') :
    (definingHopfIdeal q').comapOfSurjective (ProdGm.congr e.toLinearEquiv).hom.hom
        (ConcreteCategory.bijective_of_isIso (ProdGm.congr e.toLinearEquiv).hom).2 =
      definingHopfIdeal q :=
  (HopfIdeal.comapOfSurjective_eq_iff_forall_mem_quotientPointsSubgroup _ _ _).mpr fun A p ↦ by
    rw [mem_quotientPointsSubgroup_definingHopfIdeal_iff,
      mem_quotientPointsSubgroup_definingHopfIdeal_iff,
      ← GeneralLinear.ProjectiveModule.ProdGm.prodMap_autCongr_pointsMulEquiv_comp_congr_hom
        e.toLinearEquiv,
      ← QuadraticMap.IsometryEquiv.scalarExtension_toLinearEquiv, Prod.map_apply', id_eq,
      QuadraticMap.IsometryEquiv.autCongr_mem_similitudeGroup_iff, Prod.mk.eta]

/-- **Isometric quadratic modules have isomorphic groups of similitudes**, on coordinate Hopf
algebras. On points it is conjugation by the isometry on the automorphism and the identity on the
multiplier (`similitudeGroupCongr_pointsMulEquiv_comp_congr_hom`). -/
noncomputable def congr (e : q.IsometryEquiv q') :
    coordinateHopfAlgebra q ≅ coordinateHopfAlgebra q' :=
  CommHopfAlgCat.quotientIsoOfComapEq (ProdGm.congr e.toLinearEquiv) (definingHopfIdeal q')
    (comapOfSurjective_definingHopfIdeal_congr e)

/-- Transport along an isometry is compatible with the coordinate morphisms of the inclusions into
the ambient groups. -/
@[reassoc (attr := simp)]
theorem mkQuotient_comp_congr_hom (e : q.IsometryEquiv q') :
    CommHopfAlgCat.mkQuotient _ (definingHopfIdeal q) ≫ (congr e).hom =
      (ProdGm.congr e.toLinearEquiv).hom ≫ CommHopfAlgCat.mkQuotient _ (definingHopfIdeal q') :=
  CommHopfAlgCat.mkQuotient_comp_quotientIsoOfComapEq_hom _ _ _

/-- Transport along an isometry is compatible with the multiplier coordinate morphisms. -/
@[reassoc (attr := simp)]
theorem multiplierCoordinateMap_comp_congr_hom (e : q.IsometryEquiv q') :
    multiplierCoordinateMap q ≫ (congr e).hom = multiplierCoordinateMap q' := by
  rw [multiplierCoordinateMap_def, Category.assoc, mkQuotient_comp_congr_hom,
    GeneralLinear.ProjectiveModule.ProdGm.inr_comp_congr_hom_assoc, multiplierCoordinateMap_def]

/-- **Transport along an isometry is conjugation on points**: a point of `GO(q')` is the transport
along the isometry of the point of `GO(q)` that it induces. -/
@[simp]
theorem similitudeGroupCongr_pointsMulEquiv_comp_congr_hom (e : q.IsometryEquiv q') (A : Type w)
    [CommRing A] [Algebra R A]
    (p : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra q') (CommAlgCat.of R A)) :
    (e.scalarExtension A).similitudeGroupCongr (pointsMulEquiv q A (toConv (p.ofConv.comp
        ((congr e).hom.hom : coordinateHopfAlgebra q →ₐ[R] coordinateHopfAlgebra q')))) =
      pointsMulEquiv q' A p := by
  have h := GeneralLinear.ProjectiveModule.ProdGm.prodMap_autCongr_pointsMulEquiv_comp_congr_hom
    e.toLinearEquiv A
    (CommHopfAlgCat.quotientPointsHom _ (definingHopfIdeal q') (CommAlgCat.of R A) p)
  refine Subtype.ext (Prod.ext ?_ ?_)
  · rw [QuadraticMap.IsometryEquiv.coe_similitudeGroupCongr_fst, coe_pointsMulEquiv,
      coe_pointsMulEquiv, ← h, congr,
      CommHopfAlgCat.quotientPointsHom_comp_quotientIsoOfComapEq_hom,
      QuadraticMap.IsometryEquiv.scalarExtension_toLinearEquiv, Prod.map_fst]
  · rw [QuadraticMap.IsometryEquiv.coe_similitudeGroupCongr_snd, coe_pointsMulEquiv,
      coe_pointsMulEquiv, ← h, congr,
      CommHopfAlgCat.quotientPointsHom_comp_quotientIsoOfComapEq_hom, Prod.map_snd, id_eq]

variable (q) in
/-- Transport along the identity is the identity. -/
@[simp]
theorem congr_refl : congr (.refl q) = Iso.refl (coordinateHopfAlgebra q) :=
  Iso.ext <| CommHopfAlgCat.hom_ext_of_apply_points (fun A ↦ pointsMulEquiv q A)
    (fun A ↦ (pointsMulEquiv q A).injective) fun A p ↦ by
      have h := similitudeGroupCongr_pointsMulEquiv_comp_congr_hom (.refl q) A p
      rw [QuadraticMap.IsometryEquiv.scalarExtension_refl,
        QuadraticMap.IsometryEquiv.similitudeGroupCongr_refl, MulEquiv.refl_apply] at h
      rw [h, Iso.refl_hom, _root_.CommHopfAlgCat.hom_id, AlgHom.comp_id, toConv_ofConv]

/-- Transport respects composition of isometries. -/
@[simp]
theorem congr_trans (e : q.IsometryEquiv q') (e' : q'.IsometryEquiv q'') :
    congr (e.trans e') = congr e ≪≫ congr e' :=
  Iso.ext <| CommHopfAlgCat.hom_ext_of_apply_points
    (fun A x ↦ ((e.trans e').scalarExtension A).similitudeGroupCongr (pointsMulEquiv q A x))
    (fun A ↦ (MulEquiv.injective _).comp (pointsMulEquiv q A).injective) fun A p ↦ by
      have h := similitudeGroupCongr_pointsMulEquiv_comp_congr_hom e A
        (toConv (p.ofConv.comp ((congr e').hom.hom :
          coordinateHopfAlgebra q' →ₐ[R] coordinateHopfAlgebra q'')))
      rw [similitudeGroupCongr_pointsMulEquiv_comp_congr_hom,
        QuadraticMap.IsometryEquiv.scalarExtension_trans,
        QuadraticMap.IsometryEquiv.similitudeGroupCongr_trans, MulEquiv.trans_apply,
        ← similitudeGroupCongr_pointsMulEquiv_comp_congr_hom e' A p, ← h, Iso.trans_hom,
        CommHopfAlgCat.toConv_comp_comp_hom]

/-- The inverse of transport along `e` is transport along `e.symm`. -/
@[simp]
theorem congr_symm (e : q.IsometryEquiv q') : (congr e).symm = congr e.symm :=
  Iso.ext ((Iso.hom_comp_eq_id (congr e)).1 (by
    rw [← Iso.trans_hom, ← congr_trans, QuadraticMap.IsometryEquiv.self_trans_symm, congr_refl,
      Iso.refl_hom])).symm

/-- **Isometric quadratic modules have isomorphic orthogonal similitude group schemes.** -/
noncomputable def groupSchemeCongr (e : q.IsometryEquiv q') : groupScheme q ≅ groupScheme q' :=
  (AlgebraicGeometry.hopfSpec (CommRingCat.of R)).mapIso (congr e).symm.op

/-- The isomorphism of orthogonal similitude group schemes is the spectrum of the one of coordinate
algebras. -/
theorem groupSchemeCongr_def (e : q.IsometryEquiv q') :
    groupSchemeCongr e =
      (AlgebraicGeometry.hopfSpec (CommRingCat.of R)).mapIso (congr e).symm.op :=
  (rfl)

variable (q) in
/-- Transport of group schemes along the identity is the identity. -/
@[simp]
theorem groupSchemeCongr_refl : groupSchemeCongr (.refl q) = Iso.refl (groupScheme q) := by
  rw [groupSchemeCongr_def, congr_refl, Iso.refl_symm, Iso.op_refl, Functor.mapIso_refl]

/-- Transport of group schemes respects composition of isometries. -/
@[simp]
theorem groupSchemeCongr_trans (e : q.IsometryEquiv q') (e' : q'.IsometryEquiv q'') :
    groupSchemeCongr (e.trans e') = groupSchemeCongr e ≪≫ groupSchemeCongr e' := by
  rw [groupSchemeCongr_def, groupSchemeCongr_def, groupSchemeCongr_def, congr_trans,
    Iso.trans_symm, Iso.op_trans, Functor.mapIso_trans]

/-- The inverse of transport of group schemes along `e` is transport along `e.symm`. -/
@[simp]
theorem groupSchemeCongr_symm (e : q.IsometryEquiv q') :
    (groupSchemeCongr e).symm = groupSchemeCongr e.symm := by
  rw [groupSchemeCongr_def, groupSchemeCongr_def, ← congr_symm, ← Functor.mapIso_symm,
    ← Iso.op_symm]

/-- **Transport along an isometry is compatible with the inclusions** of the orthogonal similitude
group schemes into the ambient group schemes `GL(V) × 𝔾_m`. -/
@[reassoc]
theorem groupSchemeCongr_hom_comp_inclusion (e : q.IsometryEquiv q') :
    (groupSchemeCongr e).hom ≫ inclusion q' =
      inclusion q ≫
        (GeneralLinear.ProjectiveModule.ProdGm.groupSchemeCongr e.toLinearEquiv).hom := by
  rw [← Iso.eq_inv_comp, ← Category.assoc, ← Iso.comp_inv_eq, groupSchemeCongr_def,
    GeneralLinear.ProjectiveModule.ProdGm.groupSchemeCongr_def, inclusion_def, inclusion_def,
    CommHopfAlgCat.quotientSpecι_def, CommHopfAlgCat.quotientSpecι_def]
  simp only [Functor.mapIso_inv, Iso.op_inv, Iso.symm_inv, ← Functor.map_comp, ← op_comp,
    mkQuotient_comp_congr_hom]

/-- **Transport along an isometry preserves the multiplier character.** -/
@[reassoc (attr := simp)]
theorem groupSchemeCongr_hom_comp_multiplier (e : q.IsometryEquiv q') :
    (groupSchemeCongr e).hom ≫ multiplier q' = multiplier q := by
  rw [← Iso.eq_inv_comp, groupSchemeCongr_def, multiplier_def, multiplier_def, Functor.mapIso_inv,
    Iso.op_inv, Iso.symm_inv, ← Functor.map_comp, ← op_comp,
    multiplierCoordinateMap_comp_congr_hom]

end Congr

/-! ### Base change -/

section BaseChange

variable (K : Type max u t) [CommRing K] [Algebra R K]

/-- **The Hopf ideal of `GO(q)` is compatible with base change**: the base change of `GL(V) × 𝔾_m`
along `R → K` carries the extension of the ideal of `GO(q)` to the ideal of `GO(q_K)`. -/
theorem map_baseChangeHopfIdeal_definingHopfIdeal :
    (CommHopfAlgCat.baseChangeHopfIdeal (K := K) (definingHopfIdeal q)).map
        (ProdGm.baseChangeIso.{u, v, t} R V K).hom.hom =
      definingHopfIdeal (q.scalarExtension K) :=
  CommHopfAlgCat.map_baseChangeHopfIdeal_eq_of_forall_mem_iff.{u, u, max u t} _ _
    fun A _ _ _ _ p ↦ by
    rw [mem_quotientPointsSubgroup_definingHopfIdeal_iff,
      mem_quotientPointsSubgroup_definingHopfIdeal_iff,
      ← GeneralLinear.ProjectiveModule.ProdGm.baseChangePointsMulEquiv_comp_baseChangeIso_hom R V
        K A p,
      ← Prod.mk.eta (p := GeneralLinear.ProjectiveModule.ProdGm.baseChangePointsMulEquiv R V K A _),
      GeneralLinear.ProjectiveModule.ProdGm.baseChangePointsMulEquiv_fst,
      GeneralLinear.ProjectiveModule.ProdGm.baseChangePointsMulEquiv_snd,
      ← QuadraticForm.cancelScalarExtension_symm_toLinearEquiv K A q,
      QuadraticMap.IsometryEquiv.autCongr_mem_similitudeGroup_iff, Prod.mk.eta]

/-- **Base change of `GO(q)`**: the scalar extension along `R → K` of the coordinate Hopf algebra of
`GO(q)` is that of `GO(q_K)`, for `q_K` the extension of `q` to `K ⊗[R] V`. -/
noncomputable def baseChangeIso :
    CommHopfAlgCat.baseChange (K := K) (coordinateHopfAlgebra q) ≅
      coordinateHopfAlgebra (q.scalarExtension K) :=
  CommHopfAlgCat.quotientBaseChangeIsoOfMapEq (definingHopfIdeal q)
    (definingHopfIdeal (q.scalarExtension K)) (ProdGm.baseChangeIso.{u, v, t} R V K)
    (map_baseChangeHopfIdeal_definingHopfIdeal.{u, v, t} q K)

/-- Base change of `GO(q)` is compatible with the coordinate morphisms of the inclusions into the
ambient groups. -/
@[reassoc (attr := simp)]
theorem baseChangeMap_mkQuotient_comp_baseChangeIso_hom :
    CommHopfAlgCat.baseChangeMap (K := K) (CommHopfAlgCat.mkQuotient _ (definingHopfIdeal q)) ≫
        (baseChangeIso.{u, v, t} q K).hom =
      (ProdGm.baseChangeIso.{u, v, t} R V K).hom ≫
        CommHopfAlgCat.mkQuotient _ (definingHopfIdeal (q.scalarExtension K)) :=
  CommHopfAlgCat.baseChangeMap_mkQuotient_comp_quotientBaseChangeIsoOfMapEq_hom _ _ _ _

/-- Base change of `GO(q)` is compatible with the multiplier coordinate morphisms, through the
identification of `K ⊗[R] R[T;T⁻¹]` with `K[T;T⁻¹]`. -/
@[reassoc (attr := simp)]
theorem baseChangeMap_multiplierCoordinateMap_comp_baseChangeIso_hom :
    CommHopfAlgCat.baseChangeMap (K := K) (multiplierCoordinateMap q) ≫
        (baseChangeIso.{u, v, t} q K).hom =
      (MultiplicativeGroup.coordinateHopfAlgebraBaseChangeIso.{u, t} R K).hom ≫
        multiplierCoordinateMap (q.scalarExtension K) := by
  rw [multiplierCoordinateMap_def, CommHopfAlgCat.baseChangeMap_comp, Category.assoc,
    baseChangeMap_mkQuotient_comp_baseChangeIso_hom,
    GeneralLinear.ProjectiveModule.ProdGm.baseChangeMap_inr_comp_baseChangeIso_hom_assoc,
    multiplierCoordinateMap_def]

/-- **The base-change isomorphism on points**: a point of `GO(q_K)` over a `K`-algebra `A` and the
point of `GO(q)` over `A` that it induces are the same similitude, through the canonical isometry
between the extension of `q_K` to `A` and `q_A`. -/
@[simp]
theorem pointsMulEquiv_comp_baseChangeIso_hom (A : Type w) [CommRing A] [Algebra R A]
    [Algebra K A] [IsScalarTower R K A]
    (p : HopfAlgebra.points (R := K) (H := coordinateHopfAlgebra (q.scalarExtension K))
      (CommAlgCat.of K A)) :
    pointsMulEquiv q A ((AlgHom.baseChangePointsMulEquiv (k := R) (K := K)
        (A := coordinateHopfAlgebra q) (R := A)).symm
        (toConv (p.ofConv.comp ((baseChangeIso.{u, v, t} q K).hom.hom :
          CommHopfAlgCat.baseChange (K := K) (coordinateHopfAlgebra q) →ₐ[K]
            coordinateHopfAlgebra (q.scalarExtension K))))) =
      (QuadraticForm.cancelScalarExtension K A q).similitudeGroupCongr
        (pointsMulEquiv (q.scalarExtension K) A p) := by
  refine Subtype.ext (Prod.ext ?_ ?_)
  · rw [QuadraticMap.IsometryEquiv.coe_similitudeGroupCongr_fst, coe_pointsMulEquiv,
      coe_pointsMulEquiv, baseChangeIso,
      CommHopfAlgCat.quotientPointsHom_comp_quotientBaseChangeIsoOfMapEq_hom,
      ← GeneralLinear.ProjectiveModule.ProdGm.baseChangePointsMulEquiv_comp_baseChangeIso_hom R V
        K A,
      GeneralLinear.ProjectiveModule.ProdGm.baseChangePointsMulEquiv_fst,
      QuadraticForm.cancelScalarExtension_toLinearEquiv, ← LinearEquiv.autCongr_symm,
      MulEquiv.apply_symm_apply]
  · rw [QuadraticMap.IsometryEquiv.coe_similitudeGroupCongr_snd, coe_pointsMulEquiv,
      coe_pointsMulEquiv, baseChangeIso,
      CommHopfAlgCat.quotientPointsHom_comp_quotientBaseChangeIsoOfMapEq_hom,
      ← GeneralLinear.ProjectiveModule.ProdGm.baseChangePointsMulEquiv_comp_baseChangeIso_hom R V
        K A,
      GeneralLinear.ProjectiveModule.ProdGm.baseChangePointsMulEquiv_snd]

/-- **The inverse of the base-change isomorphism on points**: a point of the base change of `GO(q)`
over a `K`-algebra `A` induces the point of `GO(q_K)` with the same similitude, through the
canonical isometry between the extension of `q_K` to `A` and `q_A`. -/
@[simp]
theorem similitudeGroupCongr_pointsMulEquiv_comp_baseChangeIso_inv (A : Type w) [CommRing A]
    [Algebra R A] [Algebra K A] [IsScalarTower R K A]
    (x : HopfAlgebra.points (R := K)
      (H := CommHopfAlgCat.baseChange (K := K) (coordinateHopfAlgebra q)) (CommAlgCat.of K A)) :
    (QuadraticForm.cancelScalarExtension K A q).similitudeGroupCongr
        (pointsMulEquiv (q.scalarExtension K) A
          (toConv (x.ofConv.comp ((baseChangeIso.{u, v, t} q K).inv.hom :
            coordinateHopfAlgebra (q.scalarExtension K) →ₐ[K]
              CommHopfAlgCat.baseChange (K := K) (coordinateHopfAlgebra q))))) =
      pointsMulEquiv q A ((AlgHom.baseChangePointsMulEquiv (k := R) (K := K)
        (A := coordinateHopfAlgebra q) (R := A)).symm x) :=
  (pointsMulEquiv_comp_baseChangeIso_hom q K A _).symm.trans <|
    congrArg (fun y ↦ pointsMulEquiv q A ((AlgHom.baseChangePointsMulEquiv (k := R) (K := K)
      (A := coordinateHopfAlgebra q) (R := A)).symm y))
      (CommHopfAlgCat.toConv_comp_inv_comp_hom (baseChangeIso.{u, v, t} q K) x)

end BaseChange

section GroupSchemeBaseChange

variable (K : Type u) [CommRing K] [Algebra R K]

/-- **Base change of the group scheme `GO(q)`** along `R → K` is `GO(q_K)`. -/
noncomputable def groupSchemeBaseChangeIso :
    (Over.pullback (AlgebraicGeometry.Spec.map
        (CommRingCat.ofHom (algebraMap R K)))).mapGrp.obj (groupScheme q) ≅
      groupScheme (q.scalarExtension K) :=
  AffineGroupSchemeCat.hopfSpecBaseChangeGrpIso (coordinateHopfAlgebra q) ≪≫
    (AlgebraicGeometry.hopfSpec (CommRingCat.of K)).mapIso (baseChangeIso.{u, v, u} q K).symm.op

/-- The base-change isomorphism of group schemes is the comparison of spectra followed by the
spectrum of the base-change isomorphism of coordinate Hopf algebras. -/
theorem groupSchemeBaseChangeIso_def :
    groupSchemeBaseChangeIso q K =
      AffineGroupSchemeCat.hopfSpecBaseChangeGrpIso (coordinateHopfAlgebra q) ≪≫
        (AlgebraicGeometry.hopfSpec (CommRingCat.of K)).mapIso
          (baseChangeIso.{u, v, u} q K).symm.op :=
  (rfl)

/-- **Base change of `GO(q)` is compatible with the inclusions**: the base change of the inclusion
of `GO(q)` into `GL(V) × 𝔾_m` is the inclusion of `GO(q_K)` into `GL(K ⊗[R] V) × 𝔾_m`. -/
@[reassoc]
theorem map_inclusion_comp_groupSchemeBaseChangeIso_hom :
    (Over.pullback (AlgebraicGeometry.Spec.map
        (CommRingCat.ofHom (algebraMap R K)))).mapGrp.map (inclusion q) ≫
        (GeneralLinear.ProjectiveModule.ProdGm.groupSchemeBaseChangeIso R V K).hom =
      (groupSchemeBaseChangeIso q K).hom ≫ inclusion (q.scalarExtension K) := by
  rw [inclusion_def, inclusion_def, CommHopfAlgCat.quotientSpecι_def,
    CommHopfAlgCat.quotientSpecι_def,
    GeneralLinear.ProjectiveModule.ProdGm.groupSchemeBaseChangeIso_def,
    groupSchemeBaseChangeIso_def]
  exact AffineGroupSchemeCat.hopfSpecBaseChangeGrpIso_trans_hom_naturality _ _ _ _
    (baseChangeMap_mkQuotient_comp_baseChangeIso_hom.{u, v, u} q K)

/-- **Base change of `GO(q)` preserves the multiplier character**: the base change of the multiplier
of `GO(q)` is the multiplier of `GO(q_K)`, through the identification of the base change of `𝔾_m`
with `𝔾_m` over `K`. -/
@[reassoc]
theorem map_multiplier_comp_groupSchemeBaseChangeIso_hom :
    (Over.pullback (AlgebraicGeometry.Spec.map
        (CommRingCat.ofHom (algebraMap R K)))).mapGrp.map (multiplier q) ≫
        (MultiplicativeGroup.groupSchemeBaseChangeIso R K).hom =
      (groupSchemeBaseChangeIso q K).hom ≫ multiplier (q.scalarExtension K) := by
  rw [multiplier_def, multiplier_def, MultiplicativeGroup.groupSchemeBaseChangeIso_def,
    groupSchemeBaseChangeIso_def]
  exact AffineGroupSchemeCat.hopfSpecBaseChangeGrpIso_trans_hom_naturality _ _ _ _
    (baseChangeMap_multiplierCoordinateMap_comp_baseChangeIso_hom.{u, v, u} q K)

end GroupSchemeBaseChange

end ProjectiveModule

end TauCeti.QuadraticSimilitude
