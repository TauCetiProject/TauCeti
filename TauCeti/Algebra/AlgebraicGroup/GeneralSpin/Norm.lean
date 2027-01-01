/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CliffordGroup.Norm
public import TauCeti.Algebra.AlgebraicGroup.GeneralSpin.Basic
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Kernel.Basic
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.QuotientIso

/-!
# The Clifford norm `ν : GSpin(q) ⟶ 𝔾_m` and the group scheme `Spin(q)`

Let `q` be a nondegenerate quadratic form on `R^n` (`QuadraticForm.IsDiscrNondegenerate`) over any
commutative ring `R`, and let `b` be a basis of its Clifford algebra. This file constructs the
Clifford norm `ν : GSpin(q) ⟶ 𝔾_m`, which is `ν(g) = reverse(g) g` on points and is the restriction
of the Clifford norm of `GPin(q)`, and defines the group scheme `Spin(q)` as its kernel. The points
of `Spin(q)` with values in a commutative `R`-algebra `A` are `CliffordAlgebra.normOneSpinGroup` of
`q_A`. In rank `0` this is `μ₂`, and not the trivial group.

## Main declarations

* `TauCeti.GeneralSpin.normMap`, `TauCeti.GeneralSpin.norm`: the coordinate morphism and the
  morphism of group schemes `ν : GSpin(q) ⟶ 𝔾_m`.
* `TauCeti.GeneralSpin.multiplicativeGroup_pointsMulEquiv_toConv_comp_normMap`: on points it is the
  Clifford norm.
* `TauCeti.GeneralSpin.spinGroupScheme`, `TauCeti.GeneralSpin.spinInclusion`: the group scheme
  `Spin(q) = ker ν` and its closed immersion into `GSpin(q)`.
* `TauCeti.GeneralSpin.spinInclusion_comp_hopfSpec_map`: the restriction to `Spin(q)` of a
  homomorphism out of `GSpin(q)`, in coordinates.
* `TauCeti.GeneralSpin.spinPointsMulEquiv`: the points of `Spin(q)` with values in `A` are
  `CliffordAlgebra.normOneSpinGroup` of `q_A`, and a change of `A` acts through
  `CliffordAlgebra.baseChangeFormMap` (`TauCeti.GeneralSpin.coe_spinPointsMulEquiv_mapValue`).

## References

* B. Conrad, *Reductive group schemes*, Appendix C, §C.4, for the Clifford norm of the special
  Clifford group scheme and the spin group scheme of a nondegenerate quadratic space as its kernel.
-/

public section

open CategoryTheory CliffordAlgebra WithConv
open QuadraticForm (baseChangeForm IsDiscrNondegenerate)
open scoped LaurentPolynomial

namespace TauCeti.GeneralSpin

universe u w w'

variable {R : Type u} [CommRing R] {n N : ℕ} {q : QuadraticForm R (Fin n → R)}
  (hq : IsDiscrNondegenerate q) (b : Module.Basis (Fin N) R (CliffordAlgebra q))

/-- **The coordinate morphism `O(𝔾_m) ⟶ O(GSpin(q))`** of the Clifford norm. -/
noncomputable def normMap : _root_.CommHopfAlgCat.of R R[T;T⁻¹] ⟶ coordinateHopfAlgebra b :=
  GeneralPin.normMap hq b ≫ toGeneralPinMap b

/-- The coordinate morphism of the Clifford norm of `GSpin(q)` is that of `GPin(q)` followed by the
restriction to `GSpin(q)`. -/
theorem normMap_def : normMap hq b = GeneralPin.normMap hq b ≫ toGeneralPinMap b := by
  unfold normMap
  rfl

/-- **The Clifford norm `ν : GSpin(q) ⟶ 𝔾_m`** of a nondegenerate form, a morphism of group schemes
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

/-- The Clifford norm of `GSpin(q)` is the restriction of that of `GPin(q)`. -/
@[reassoc (attr := simp)]
theorem toGeneralPin_comp_norm : toGeneralPin b ≫ GeneralPin.norm hq b = norm hq b := by
  rw [toGeneralPin_eq_map_toGeneralPinMap, GeneralPin.norm_def, norm_def, normMap_def, op_comp,
    Functor.map_comp]

/-- **The Clifford norm on points** with values in an `R`-algebra in any universe is the Clifford
norm `ν(g) = reverse(g) g` of `GSpin(q_A)`. -/
theorem multiplicativeGroup_pointsMulEquiv_toConv_comp_normMap {A : Type w} [CommRing A]
    [Algebra R A]
    (p : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra b) (CommAlgCat.of R A)) :
    MultiplicativeGroup.pointsMulEquiv
        (toConv (p.ofConv.comp ((normMap hq b).hom : R[T;T⁻¹] →ₐ[R] coordinateHopfAlgebra b))) =
      (hq.baseChangeForm A).specialCliffordGroupNorm (pointsMulEquiv b A p) := by
  rw [← QuadraticForm.IsDiscrNondegenerate.cliffordGroupNorm_inclusion,
    ← generalPin_pointsMulEquiv_toConv_comp_toGeneralPinMap,
    ← GeneralPin.multiplicativeGroup_pointsMulEquiv_toConv_comp_normMap, normMap_def,
    ← CommHopfAlgCat.Hom.mapPointsFunctor_app_apply,
    CommHopfAlgCat.Hom.mapPointsFunctor_comp_app_apply,
    CommHopfAlgCat.Hom.mapPointsFunctor_app_apply, CommHopfAlgCat.Hom.mapPointsFunctor_app_apply]

/-! ### The group scheme `Spin(q)` -/

/-- The Hopf ideal of `Spin(q)`: the kernel Hopf ideal of the Clifford norm. -/
noncomputable abbrev spinHopfIdeal : HopfIdeal R (coordinateHopfAlgebra b) :=
  CommHopfAlgCat.kernelHopfIdeal (normMap hq b)

/-- The coordinate Hopf algebra of `Spin(q)`. -/
noncomputable abbrev spinCoordinateHopfAlgebra : _root_.CommHopfAlgCat.{u} R :=
  CommHopfAlgCat.quotient (coordinateHopfAlgebra b) (spinHopfIdeal hq b)

/-- **The group scheme `Spin(q)`** of a nondegenerate quadratic form on `Rⁿ`: the kernel of the
Clifford norm `ν : GSpin(q) ⟶ 𝔾_m`. -/
noncomputable abbrev spinGroupScheme :=
  CommHopfAlgCat.kernelSpec (normMap hq b)

/-- The closed-subgroup inclusion of `Spin(q)` into `GSpin(q)`. -/
noncomputable def spinInclusion : spinGroupScheme hq b ⟶ groupScheme b :=
  CommHopfAlgCat.kernelSpecι (normMap hq b)

/-- The inclusion of `Spin(q)` is the inclusion of the kernel of the Clifford norm. -/
theorem spinInclusion_def : spinInclusion hq b = CommHopfAlgCat.kernelSpecι (normMap hq b) :=
  (rfl)

/-- The inclusion of `Spin(q)` into `GSpin(q)` is a closed immersion. -/
instance isClosedImmersion_spinInclusion :
    AlgebraicGeometry.IsClosedImmersion (spinInclusion hq b).hom.hom.left := by
  rw [spinInclusion_def, CommHopfAlgCat.kernelSpecι_def]
  infer_instance

/-- The restriction to `Spin(q)` of a homomorphism out of `GSpin(q)`, in coordinates. -/
theorem spinInclusion_comp_hopfSpec_map {L : _root_.CommHopfAlgCat.{u} R}
    (f : L ⟶ coordinateHopfAlgebra b) :
    spinInclusion hq b ≫ (AlgebraicGeometry.hopfSpec (CommRingCat.of R)).map f.op =
      (AlgebraicGeometry.hopfSpec (CommRingCat.of R)).map
        (f ≫ CommHopfAlgCat.mkQuotient _ (spinHopfIdeal hq b)).op := by
  rw [spinInclusion_def, CommHopfAlgCat.kernelSpecι_def, CommHopfAlgCat.quotientSpecι_def,
    ← Functor.map_comp, ← op_comp]

section Points

variable {A : Type w} [CommRing A] [Algebra R A]

/-- **The points of `Spin(q)` among those of `GSpin(q)`** are those lying in
`CliffordAlgebra.normOneSpinGroup` of `q_A`. -/
theorem mem_quotientPointsSubgroup_spinHopfIdeal_iff
    (p : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra b) (CommAlgCat.of R A)) :
    p ∈ CommHopfAlgCat.quotientPointsSubgroup _ (spinHopfIdeal hq b) (CommAlgCat.of R A) ↔
      (pointsMulEquiv b A p : (CliffordAlgebra (baseChangeForm q A))ˣ) ∈
        normOneSpinGroup (baseChangeForm q A) := by
  rw [← CommHopfAlgCat.mapPointsFunctor_app_eq_one_iff,
    ← (hq.baseChangeForm A).specialCliffordGroupNorm_eq_one_iff,
    ← multiplicativeGroup_pointsMulEquiv_toConv_comp_normMap,
    map_eq_one_iff _ (MulEquiv.injective _)]

variable (A) in
/-- **The points of `Spin(q)`** with values in an `R`-algebra `A` are the group
`CliffordAlgebra.normOneSpinGroup` of the scalar extension `q_A`. -/
noncomputable def spinPointsMulEquiv :
    HopfAlgebra.points (R := R) (H := spinCoordinateHopfAlgebra hq b) (CommAlgCat.of R A) ≃*
      normOneSpinGroup (baseChangeForm q A) :=
  (CommHopfAlgCat.quotientPointsMulEquivOfMemIff _ _ (pointsMulEquiv b A)
    ((normOneSpinGroup (baseChangeForm q A)).subgroupOf (specialCliffordGroup (baseChangeForm q A)))
    fun p ↦ (mem_quotientPointsSubgroup_spinHopfIdeal_iff hq b p).trans
      Subgroup.mem_subgroupOf.symm).trans
      (Subgroup.subgroupOfEquivOfLe fun _ hx ↦ (mem_normOneSpinGroup_iff.mp hx).1)

/-- Under the points identifications, the inclusion of `Spin(q)` into `GSpin(q)` is the inclusion of
subgroups of the units of `C(q_A)`. -/
@[simp]
theorem coe_spinPointsMulEquiv
    (p : HopfAlgebra.points (R := R) (H := spinCoordinateHopfAlgebra hq b) (CommAlgCat.of R A)) :
    (spinPointsMulEquiv hq b A p : (CliffordAlgebra (baseChangeForm q A))ˣ) =
      pointsMulEquiv b A
        (CommHopfAlgCat.quotientPointsHom _ (spinHopfIdeal hq b) (CommAlgCat.of R A) p) := by
  rw [spinPointsMulEquiv, MulEquiv.trans_apply, Subgroup.subgroupOfEquivOfLe_apply_coe,
    CommHopfAlgCat.coe_quotientPointsMulEquivOfMemIff]

/-- **Naturality in the value algebra**: a homomorphism `φ : A → B` acts on the points of `Spin(q)`
through `CliffordAlgebra.baseChangeFormMap`. -/
theorem coe_spinPointsMulEquiv_mapValue {B : Type w'} [CommRing B] [Algebra R B] (φ : A →ₐ[R] B)
    (p : HopfAlgebra.points (R := R) (H := spinCoordinateHopfAlgebra hq b) (CommAlgCat.of R A)) :
    (spinPointsMulEquiv hq b B (AlgHom.mapValue (H := spinCoordinateHopfAlgebra hq b) φ p) :
        (CliffordAlgebra (baseChangeForm q B))ˣ) =
      Units.map (baseChangeFormMap q φ : CliffordAlgebra (baseChangeForm q A) →*
        CliffordAlgebra (baseChangeForm q B)) (spinPointsMulEquiv hq b A p) := by
  rw [coe_spinPointsMulEquiv, coe_spinPointsMulEquiv, ← CommHopfAlgCat.mapValue_quotientPointsHom,
    coe_pointsMulEquiv_mapValue_eq_map_baseChangeFormMap]

end Points

end TauCeti.GeneralSpin
