/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CliffordGroup.Basic
public import TauCeti.Algebra.AlgebraicGroup.QuadraticOrthogonal.Basic
public import TauCeti.LinearAlgebra.CliffordAlgebra.Basic
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.PointsHom

/-!
# The vector action `ρ : GPin(q) ⟶ O(q)` as a morphism of group schemes

Let `q` be a quadratic form on `R^n`, over any commutative ring `R`, and let `b` be a basis of its
Clifford algebra. The group scheme `GPin(q)` (`TauCeti.GeneralPin.groupScheme`) acts on the vectors
by twisted conjugation, `ι(ρ(g) v) = α(g) ι(v) g⁻¹` with `α = CliffordAlgebra.involute`, and this
action preserves `q`. This file constructs the resulting morphism of group schemes
`ρ : GPin(q) ⟶ O(q)` (`TauCeti.GeneralPin.vectorAction`), from the homomorphisms
`CliffordAlgebra.cliffordGroupToOrthogonal` on points. The form `q` is arbitrary.

## Main declarations

* `TauCeti.GeneralPin.vectorActionMap`, `TauCeti.GeneralPin.vectorAction`: the coordinate morphism
  and the morphism of group schemes.
* `TauCeti.GeneralPin.pointsMulEquivOrthogonalGroup_toConv_comp_vectorActionMap`: on points with
  values in any `R`-algebra `A`, it is `CliffordAlgebra.cliffordGroupToOrthogonal` for `q_A`.
* `TauCeti.GeneralPin.ι_mulVec_toConv_comp_vectorActionMap`: the matrix `ρ(g)` satisfies
  `ι(ρ(g) v) = α(g) ι(v) g⁻¹`.

## References

* B. Conrad, *Reductive group schemes*, Appendix C, §C.4, for the Clifford group scheme of a
  quadratic space and its action on the vectors.
-/

public section

open CategoryTheory CliffordAlgebra WithConv Matrix
open QuadraticForm (baseChangeForm)
open scoped TensorProduct

namespace TauCeti

universe u w w'

variable {R : Type u} [CommRing R] {n N : ℕ} {q : QuadraticForm R (Fin n → R)}

namespace GeneralPin

variable (b : Module.Basis (Fin N) R (CliffordAlgebra q))

/-- The vector action on Hopf-algebra points. -/
private noncomputable def vectorActionPointsHom (A : Type w) [CommRing A] [Algebra R A] :
    HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra b) (CommAlgCat.of R A) →*
      HopfAlgebra.points (R := R) (H := QuadraticOrthogonal.coordinateHopfAlgebra R n q)
        (CommAlgCat.of R A) :=
  (QuadraticOrthogonal.pointsMulEquivOrthogonalGroup R n q A).symm.toMonoidHom.comp
    ((cliffordGroupToOrthogonal (baseChangeForm q A) (ι_injective_of_projective _)
      (algebraMap_injective_of_projective _)).comp (pointsMulEquiv b A).toMonoidHom)

private theorem pointsMulEquivOrthogonalGroup_vectorActionPointsHom {A : Type w} [CommRing A]
    [Algebra R A]
    (p : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra b) (CommAlgCat.of R A)) :
    QuadraticOrthogonal.pointsMulEquivOrthogonalGroup R n q A (vectorActionPointsHom b A p) =
      cliffordGroupToOrthogonal (baseChangeForm q A) (ι_injective_of_projective _)
        (algebraMap_injective_of_projective _) (pointsMulEquiv b A p) :=
  (QuadraticOrthogonal.pointsMulEquivOrthogonalGroup R n q A).apply_symm_apply _

private theorem mapValue_vectorActionPointsHom {A : Type w} [CommRing A] [Algebra R A]
    {B : Type w'} [CommRing B] [Algebra R B] (φ : A →ₐ[R] B)
    (p : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra b) (CommAlgCat.of R A)) :
    AlgHom.mapValue (H := QuadraticOrthogonal.coordinateHopfAlgebra R n q) φ
        (vectorActionPointsHom b A p) =
      vectorActionPointsHom b B (AlgHom.mapValue (H := coordinateHopfAlgebra b) φ p) := by
  refine QuadraticOrthogonal.points_ext_of_algHom φ fun x ↦
    ι_injective_of_projective (baseChangeForm q B) ?_
  rw [QuadraticOrthogonal.pointsMulEquivOrthogonalGroup_mapValue_apply,
    pointsMulEquivOrthogonalGroup_vectorActionPointsHom,
    pointsMulEquivOrthogonalGroup_vectorActionPointsHom, ← baseChangeFormMap_ι,
    ι_cliffordGroupToOrthogonal_apply, ι_cliffordGroupToOrthogonal_apply,
    coe_pointsMulEquiv_mapValue_eq_map_baseChangeFormMap, ← map_inv, Units.coe_map,
    Units.coe_map, MonoidHom.coe_ofClass, map_mul, map_mul,
    baseChangeFormMap_involute, baseChangeFormMap_ι]

/-- **The coordinate morphism `O(O(q)) ⟶ O(GPin(q))`** of the vector action. -/
noncomputable def vectorActionMap :
    QuadraticOrthogonal.coordinateHopfAlgebra R n q ⟶ coordinateHopfAlgebra b :=
  CommHopfAlgCat.homOfPointsHom (fun A ↦ vectorActionPointsHom b A)
    (mapValue_vectorActionPointsHom b)

/-- **The vector action `ρ : GPin(q) ⟶ O(q)`**, a morphism of group schemes over `R`. -/
noncomputable def vectorAction : groupScheme b ⟶ QuadraticOrthogonal.groupScheme R n q :=
  (AlgebraicGeometry.hopfSpec (CommRingCat.of R)).map (vectorActionMap b).op

/-- The vector action is the image under `hopfSpec` of its coordinate morphism. -/
theorem vectorAction_def :
    vectorAction b =
      (AlgebraicGeometry.hopfSpec (CommRingCat.of R)).map (vectorActionMap b).op := by
  unfold vectorAction
  rfl

variable {A : Type w} [CommRing A] [Algebra R A]

/-- **The vector action on points** with values in an `R`-algebra in any universe is
`CliffordAlgebra.cliffordGroupToOrthogonal` for the form `q_A`. -/
theorem pointsMulEquivOrthogonalGroup_toConv_comp_vectorActionMap
    (p : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra b) (CommAlgCat.of R A)) :
    QuadraticOrthogonal.pointsMulEquivOrthogonalGroup R n q A
        (toConv (p.ofConv.comp ((vectorActionMap b).hom :
          QuadraticOrthogonal.coordinateHopfAlgebra R n q →ₐ[R] coordinateHopfAlgebra b))) =
      cliffordGroupToOrthogonal (baseChangeForm q A) (ι_injective_of_projective _)
        (algebraMap_injective_of_projective _) (pointsMulEquiv b A p) := by
  rw [vectorActionMap, CommHopfAlgCat.toConv_comp_homOfPointsHom, mapValue_vectorActionPointsHom,
    pointsMulEquivOrthogonalGroup_vectorActionPointsHom, AlgHom.mapValue_apply, ofConv_toConv,
    AlgHom.comp_id, toConv_ofConv]

/-- **The matrix of `ρ(g)` acts by twisted conjugation**: `ι(ρ(g) v) = α(g) ι(v) g⁻¹`. -/
theorem ι_mulVec_toConv_comp_vectorActionMap
    (p : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra b) (CommAlgCat.of R A))
    (v : Fin n → A) :
    ι (baseChangeForm q A)
        (((QuadraticOrthogonal.pointsMulEquiv R n q A
          (toConv (p.ofConv.comp ((vectorActionMap b).hom :
            QuadraticOrthogonal.coordinateHopfAlgebra R n q →ₐ[R] coordinateHopfAlgebra b))) :
              GL (Fin n) A) : Matrix (Fin n) (Fin n) A) *ᵥ v) =
      involute ((pointsMulEquiv b A p : (CliffordAlgebra (baseChangeForm q A))ˣ) :
          CliffordAlgebra (baseChangeForm q A)) * ι (baseChangeForm q A) v *
        ((pointsMulEquiv b A p : (CliffordAlgebra (baseChangeForm q A))ˣ)⁻¹ :
          (CliffordAlgebra (baseChangeForm q A))ˣ) := by
  rw [← QuadraticOrthogonal.pointsMulEquivOrthogonalGroup_apply,
    pointsMulEquivOrthogonalGroup_toConv_comp_vectorActionMap, ι_cliffordGroupToOrthogonal_apply]

end GeneralPin

end TauCeti
