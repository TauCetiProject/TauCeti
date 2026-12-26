/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CliffordGroup.VectorAction
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Scheme.Kernel
public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeGroup.Basic
public import TauCeti.LinearAlgebra.CliffordAlgebra.GSpin.Nondegenerate
public import TauCeti.LinearAlgebra.QuadraticForm.DiscrNondegenerate
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.PointsHom
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Kernel
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.QuotientIso

/-!
# The Clifford norm `N : GPin(q) ⟶ 𝔾_m` and the group scheme `Pin(q)`

Let `q` be a nondegenerate quadratic form on `R^n` (`QuadraticForm.IsDiscrNondegenerate`) over any
commutative ring `R`, and let `b` be a basis of its Clifford algebra. For a commutative `R`-algebra
`A` the form `q_A` is nondegenerate, so the Clifford norm `N(g) = star(g) g` of `g ∈ GPin(q_A)` is a
unit of `A` (`QuadraticForm.IsDiscrNondegenerate.cliffordGroupNorm`). This file constructs the
resulting morphism of group schemes `N : GPin(q) ⟶ 𝔾_m` and its kernel `Pin(q)`, whose points are
`CliffordAlgebra.normOnePinGroup` of `q_A`.

## Main declarations

* `TauCeti.GeneralPin.normMap`, `TauCeti.GeneralPin.norm`: the coordinate morphism and the morphism
  of group schemes `N : GPin(q) ⟶ 𝔾_m`.
* `TauCeti.GeneralPin.pointsMulEquiv_toConv_comp_normMap`: on points it is the Clifford norm.
* `TauCeti.GeneralPin.pinGroupScheme`, `TauCeti.GeneralPin.pinInclusion`: the kernel `Pin(q)` of `N`
  and its closed immersion into `GPin(q)`.
* `TauCeti.GeneralPin.pinPointsMulEquiv`: the points of `Pin(q)` with values in `A` are
  `CliffordAlgebra.normOnePinGroup` of `q_A`.

## References

* B. Conrad, *Reductive group schemes*, Appendix C, §C.4, for the Clifford norm of a nondegenerate
  quadratic space as a character of its Clifford group scheme.
-/

public section

open CategoryTheory CliffordAlgebra WithConv
open QuadraticForm (baseChangeForm IsDiscrNondegenerate)
open scoped LaurentPolynomial

namespace QuadraticForm

/-- **The Clifford norm is compatible with a change of the value algebra**: the norm of the image in
`C(q_B)` of `g ∈ GPin(q_A)` along `φ : A → B` is the image of the norm of `g`. -/
theorem cliffordGroupNorm_eq_map_of_eq_map {R n : Type*} [CommRing R] [Fintype n] [LinearOrder n]
    {q : QuadraticForm R (n → R)} {A B : Type*} [CommRing A] [Algebra R A] [CommRing B]
    [Algebra R B] (hA : IsDiscrNondegenerate (baseChangeForm q A))
    (hB : IsDiscrNondegenerate (baseChangeForm q B)) (φ : A →ₐ[R] B)
    {x : cliffordGroup (baseChangeForm q A)} {y : cliffordGroup (baseChangeForm q B)}
    (h : (y : (CliffordAlgebra (baseChangeForm q B))ˣ) =
      Units.map (baseChangeFormMap q φ : CliffordAlgebra (baseChangeForm q A) →*
        CliffordAlgebra (baseChangeForm q B)) x) :
    hB.cliffordGroupNorm y = Units.map (φ : A →* B) (hA.cliffordGroupNorm x) := by
  refine Units.ext (hB.algebraMap_cliffordAlgebra_injective ?_)
  rw [hB.algebraMap_cliffordGroupNorm, h, Units.coe_map, Units.coe_map, MonoidHom.coe_ofClass,
    MonoidHom.coe_ofClass, ← baseChangeFormMap_star, ← map_mul,
    ← hA.algebraMap_cliffordGroupNorm, baseChangeFormMap_algebraMap]

end QuadraticForm

namespace TauCeti.GeneralPin

universe u w w'

variable {R : Type u} [CommRing R] {n N : ℕ} {q : QuadraticForm R (Fin n → R)}
  (hq : IsDiscrNondegenerate q) (b : Module.Basis (Fin N) R (CliffordAlgebra q))

/-- The Clifford norm on Hopf-algebra points. -/
private noncomputable def normPointsHom (A : Type w) [CommRing A] [Algebra R A] :
    HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra b) (CommAlgCat.of R A) →*
      HopfAlgebra.points (R := R) (H := _root_.CommHopfAlgCat.of R R[T;T⁻¹])
        (CommAlgCat.of R A) :=
  (MultiplicativeGroup.pointsMulEquiv (R := R) (A := A)).symm.toMonoidHom.comp
    ((hq.baseChangeForm A).cliffordGroupNorm.comp (pointsMulEquiv b A).toMonoidHom)

private theorem pointsMulEquiv_normPointsHom {A : Type w} [CommRing A] [Algebra R A]
    (p : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra b) (CommAlgCat.of R A)) :
    MultiplicativeGroup.pointsMulEquiv (normPointsHom hq b A p) =
      (hq.baseChangeForm A).cliffordGroupNorm (pointsMulEquiv b A p) :=
  (MultiplicativeGroup.pointsMulEquiv (R := R) (A := A)).apply_symm_apply _

private theorem mapValue_normPointsHom {A : Type w} [CommRing A] [Algebra R A] {B : Type w'}
    [CommRing B] [Algebra R B] (φ : A →ₐ[R] B)
    (p : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra b) (CommAlgCat.of R A)) :
    AlgHom.mapValue (H := R[T;T⁻¹]) φ (normPointsHom hq b A p) =
      normPointsHom hq b B (AlgHom.mapValue (H := coordinateHopfAlgebra b) φ p) := by
  apply (MultiplicativeGroup.pointsMulEquiv (R := R) (A := B)).injective
  rw [MultiplicativeGroup.pointsMulEquiv_mapValue, pointsMulEquiv_normPointsHom,
    pointsMulEquiv_normPointsHom]
  exact (QuadraticForm.cliffordGroupNorm_eq_map_of_eq_map (hq.baseChangeForm A)
    (hq.baseChangeForm B) φ (pointsMulEquiv_mapValue b φ p)).symm

/-- **The coordinate morphism `O(𝔾_m) ⟶ O(GPin(q))`** of the Clifford norm. -/
noncomputable def normMap : _root_.CommHopfAlgCat.of R R[T;T⁻¹] ⟶ coordinateHopfAlgebra b :=
  CommHopfAlgCat.homOfPointsHom (fun A ↦ normPointsHom hq b A) (mapValue_normPointsHom hq b)

/-- **The Clifford norm `N : GPin(q) ⟶ 𝔾_m`** of a nondegenerate form, a morphism of group schemes
over `R`. -/
noncomputable def norm :
    groupScheme b ⟶ (AlgebraicGeometry.hopfSpec (CommRingCat.of R)).obj
      (Opposite.op (_root_.CommHopfAlgCat.of R R[T;T⁻¹])) :=
  (AlgebraicGeometry.hopfSpec (CommRingCat.of R)).map (normMap hq b).op

/-- The Clifford norm is the image under `hopfSpec` of its coordinate morphism. -/
theorem norm_def :
    norm hq b = (AlgebraicGeometry.hopfSpec (CommRingCat.of R)).map (normMap hq b).op := by
  unfold norm
  rfl

/-- **The Clifford norm on points** with values in an `R`-algebra in any universe is the Clifford
norm `N(g) = star(g) g` of `GPin(q_A)`. -/
theorem pointsMulEquiv_toConv_comp_normMap {A : Type w} [CommRing A] [Algebra R A]
    (p : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra b) (CommAlgCat.of R A)) :
    MultiplicativeGroup.pointsMulEquiv
        (toConv (p.ofConv.comp ((normMap hq b).hom : R[T;T⁻¹] →ₐ[R] coordinateHopfAlgebra b))) =
      (hq.baseChangeForm A).cliffordGroupNorm (pointsMulEquiv b A p) := by
  have h := CommHopfAlgCat.toConv_comp_homOfPointsHom (fun A ↦ normPointsHom hq b A)
    (mapValue_normPointsHom hq b) p
  rw [mapValue_normPointsHom, AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_id,
    toConv_ofConv] at h
  rw [← pointsMulEquiv_normPointsHom hq b, ← h, normMap]

/-! ### The group scheme `Pin(q)` -/

/-- The Hopf ideal of `Pin(q)`: the kernel Hopf ideal of the Clifford norm. -/
noncomputable abbrev pinHopfIdeal : HopfIdeal R (coordinateHopfAlgebra b) :=
  CommHopfAlgCat.kernelHopfIdeal (normMap hq b)

/-- The coordinate Hopf algebra of `Pin(q)`. -/
noncomputable abbrev pinCoordinateHopfAlgebra : _root_.CommHopfAlgCat.{u} R :=
  CommHopfAlgCat.quotient (coordinateHopfAlgebra b) (pinHopfIdeal hq b)

/-- **The group scheme `Pin(q)`** of a nondegenerate form: the kernel of the Clifford norm
`N : GPin(q) ⟶ 𝔾_m`. -/
noncomputable abbrev pinGroupScheme :=
  CommHopfAlgCat.kernelSpec (normMap hq b)

/-- The closed-subgroup inclusion of `Pin(q)` into `GPin(q)`. -/
noncomputable def pinInclusion : pinGroupScheme hq b ⟶ groupScheme b :=
  CommHopfAlgCat.kernelSpecι (normMap hq b)

/-- The inclusion of `Pin(q)` is the inclusion of the kernel of the Clifford norm. -/
theorem pinInclusion_def : pinInclusion hq b = CommHopfAlgCat.kernelSpecι (normMap hq b) :=
  (rfl)

/-- The inclusion of `Pin(q)` into `GPin(q)` is a closed immersion. -/
instance isClosedImmersion_pinInclusion :
    AlgebraicGeometry.IsClosedImmersion (pinInclusion hq b).hom.hom.left := by
  rw [pinInclusion_def, CommHopfAlgCat.kernelSpecι_def]
  infer_instance

variable {A : Type w} [CommRing A] [Algebra R A]

/-- **The points of `Pin(q)` among those of `GPin(q)`** are those lying in
`CliffordAlgebra.normOnePinGroup` of `q_A`. -/
theorem mem_quotientPointsSubgroup_pinHopfIdeal_iff
    (p : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra b) (CommAlgCat.of R A)) :
    p ∈ CommHopfAlgCat.quotientPointsSubgroup _ (pinHopfIdeal hq b) (CommAlgCat.of R A) ↔
      (pointsMulEquiv b A p : (CliffordAlgebra (baseChangeForm q A))ˣ) ∈
        normOnePinGroup (baseChangeForm q A) := by
  rw [← CommHopfAlgCat.mapPointsFunctor_app_eq_one_iff,
    ← (hq.baseChangeForm A).cliffordGroupNorm_eq_one_iff, ← pointsMulEquiv_toConv_comp_normMap,
    map_eq_one_iff _ (MulEquiv.injective _)]

variable (A) in
/-- **The points of `Pin(q)`** with values in an `R`-algebra `A` are the group
`CliffordAlgebra.normOnePinGroup` of the scalar extension `q_A`. -/
noncomputable def pinPointsMulEquiv :
    HopfAlgebra.points (R := R) (H := pinCoordinateHopfAlgebra hq b) (CommAlgCat.of R A) ≃*
      normOnePinGroup (baseChangeForm q A) :=
  (CommHopfAlgCat.quotientPointsMulEquivOfMemIff _ _ (pointsMulEquiv b A)
    ((normOnePinGroup (baseChangeForm q A)).subgroupOf (cliffordGroup (baseChangeForm q A)))
    (mem_quotientPointsSubgroup_pinHopfIdeal_iff hq b)).trans
      (Subgroup.subgroupOfEquivOfLe fun _ hx ↦ (mem_normOnePinGroup_iff.mp hx).1)

/-- Under the points identifications, the inclusion of `Pin(q)` into `GPin(q)` is the inclusion of
subgroups of the units of `C(q_A)`. -/
@[simp]
theorem coe_pinPointsMulEquiv
    (p : HopfAlgebra.points (R := R) (H := pinCoordinateHopfAlgebra hq b) (CommAlgCat.of R A)) :
    (pinPointsMulEquiv hq b A p : (CliffordAlgebra (baseChangeForm q A))ˣ) =
      pointsMulEquiv b A
        (CommHopfAlgCat.quotientPointsHom _ (pinHopfIdeal hq b) (CommAlgCat.of R A) p) := by
  rw [pinPointsMulEquiv]
  exact congrArg Subtype.val
    (CommHopfAlgCat.coe_quotientPointsMulEquivOfMemIff _ _ (pointsMulEquiv b A) _
      (mem_quotientPointsSubgroup_pinHopfIdeal_iff hq b) p)

end TauCeti.GeneralPin
