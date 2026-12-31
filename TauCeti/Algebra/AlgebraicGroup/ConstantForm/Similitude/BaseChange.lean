/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.ConstantForm.Similitude
import TauCeti.Algebra.AlgebraicGroup.BaseChange.Naturality
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Points.Iso

/-!
# Base change of the similitude group scheme of a constant form

Let `C` be an `n × n` matrix over a commutative ring `R`, let `K` be a commutative `R`-algebra and
let `C'` be the image of `C` over `K`. The base change to `K` of the group scheme of similitudes of
`C`, the pairs `(h, r)` with `h C hᵀ = r C`, is the group scheme of similitudes of `C'`. Over a
`K`-algebra `A` both have the same points, the similitudes of the image of `C` over `A`, and the
isomorphism of coordinate Hopf algebras is the one that matches them.

The isometry group scheme of `C`, with `r = 1`, is treated in
`TauCeti.Algebra.AlgebraicGroup.ConstantForm.BaseChange`.

## Main declarations

* `TauCeti.ConstantFormSimilitude.pointsSubgroup_eq_of_map_eq`: the similitudes of `C'` and of `C`
  over a `K`-algebra are the same.
* `TauCeti.ConstantFormSimilitude.coordinateHopfAlgebraBaseChangeIso`: base change of the
  coordinate Hopf algebra of the similitude group scheme.
* `TauCeti.ConstantFormSimilitude.coe_pointsMulEquiv_comp_coordinateHopfAlgebraBaseChangeIso_hom`:
  the isomorphism preserves the similitude `(h, r)` of a point.

## References

* J. S. Milne, *Algebraic Groups* (2017), 2.10, for the group-valued functors cut out of `GLₙ` by a
  constant form.
* The Stacks Project, Tag [01JO](https://stacks.math.columbia.edu/tag/01JO), for base change.
-/

public section

open CategoryTheory Matrix WithConv
open scoped TensorProduct

namespace TauCeti.ConstantFormSimilitude

universe u v w

/-! ### Points over an algebra over the new base -/

section Points

variable {R : Type u} [CommRing R] {K : Type v} [CommRing K] [Algebra R K] {n : ℕ}
  {C : Matrix (Fin n) (Fin n) R} {C' : Matrix (Fin n) (Fin n) K}

/-- **The similitudes of a form do not change with the base ring**: over a `K`-algebra `A`, the
similitudes of the image `C'` of `C` over `K` are those of `C`. -/
theorem pointsSubgroup_eq_of_map_eq (hC : C.map (algebraMap R K) = C') (A : Type w) [CommRing A]
    [Algebra R A] [Algebra K A] [IsScalarTower R K A] :
    pointsSubgroup K n C' A = pointsSubgroup R n C A := by
  ext p
  rw [mem_pointsSubgroup_iff, mem_pointsSubgroup_iff, ← hC, Matrix.map_map, ← RingHom.coe_comp,
    ← IsScalarTower.algebraMap_eq]

/-- The points of the base change to `K` of the similitude group scheme of `C`, over a `K`-algebra
`A`, as similitudes of `C'`. -/
private noncomputable def baseChangePointsMulEquiv (hC : C.map (algebraMap R K) = C') (A : Type w)
    [CommRing A] [Algebra R A] [Algebra K A] [IsScalarTower R K A] :
    HopfAlgebra.points (R := K)
        (H := CommHopfAlgCat.baseChange (K := K) (coordinateHopfAlgebra R n C))
        (CommAlgCat.of K A) ≃* pointsSubgroup K n C' A :=
  (AlgHom.baseChangePointsMulEquiv (k := R) (K := K) (A := coordinateHopfAlgebra R n C)
      (R := A)).symm.trans <|
    (pointsMulEquiv R n C (A := A)).trans
      (MulEquiv.subgroupCongr (pointsSubgroup_eq_of_map_eq hC A).symm)

variable {A : Type w} [CommRing A] [Algebra R A] [Algebra K A] [IsScalarTower R K A]

/-- The similitude of a point of the base change is that of its restriction to the original
group. -/
private theorem coe_baseChangePointsMulEquiv (hC : C.map (algebraMap R K) = C')
    (p : HopfAlgebra.points (R := K)
      (H := CommHopfAlgCat.baseChange (K := K) (coordinateHopfAlgebra R n C))
      (CommAlgCat.of K A)) :
    (baseChangePointsMulEquiv hC A p : GL (Fin n) A × Aˣ) =
      pointsMulEquiv R n C (A := A) ((AlgHom.baseChangePointsMulEquiv (k := R) (K := K)
        (A := coordinateHopfAlgebra R n C) (R := A)).symm p) :=
  (rfl)

/-- Points of the similitude group scheme of `C'` and of the base change of that of `C` with the
same similitude still have the same similitude after changing the value algebra. -/
private theorem baseChangePointsMulEquiv_mapValue_congr (hC : C.map (algebraMap R K) = C')
    {B : Type*} [CommRing B] [Algebra R B] [Algebra K B] [IsScalarTower R K B] (φ : A →ₐ[K] B)
    (x : HopfAlgebra.points (R := K) (H := coordinateHopfAlgebra K n C') (CommAlgCat.of K A))
    (y : HopfAlgebra.points (R := K)
      (H := CommHopfAlgCat.baseChange (K := K) (coordinateHopfAlgebra R n C)) (CommAlgCat.of K A))
    (h : pointsMulEquiv K n C' (A := A) x = baseChangePointsMulEquiv hC A y) :
    pointsMulEquiv K n C' (A := B) (AlgHom.mapValue (H := coordinateHopfAlgebra K n C') φ x) =
      baseChangePointsMulEquiv hC B (AlgHom.mapValue
        (H := CommHopfAlgCat.baseChange (K := K) (coordinateHopfAlgebra R n C)) φ y) := by
  apply Subtype.ext
  rw [pointsMulEquiv_mapValue, coe_pointsSubgroupMap, h, coe_baseChangePointsMulEquiv,
    coe_baseChangePointsMulEquiv, AlgHom.baseChangePointsMulEquiv_symm_mapValue,
    pointsMulEquiv_mapValue, coe_pointsSubgroupMap]
  -- Restricting the scalars of `φ` does not change the underlying ring homomorphism.
  rfl

end Points

/-! ### The base-change isomorphism -/

variable {R : Type u} [CommRing R] {K : Type max u v} [CommRing K] [Algebra R K] {n : ℕ}
  {C : Matrix (Fin n) (Fin n) R} {C' : Matrix (Fin n) (Fin n) K}

/-- **Base change of the coordinate Hopf algebra of a similitude group scheme.** If `C` maps to `C'`
over `K`, the scalar extension of the coordinate Hopf algebra of the similitudes of `C` is that of
the similitudes of `C'`. The isomorphism preserves the similitude of a point
(`coe_pointsMulEquiv_comp_coordinateHopfAlgebraBaseChangeIso_hom`). -/
noncomputable def coordinateHopfAlgebraBaseChangeIso (hC : C.map (algebraMap R K) = C') :
    CommHopfAlgCat.baseChange (K := K) (coordinateHopfAlgebra R n C) ≅
      coordinateHopfAlgebra K n C' :=
  CommHopfAlgCat.isoOfPointsTower (S := R)
    (fun A [CommRing A] [Algebra K A] ↦ pointsSubgroup K n C' A)
    (fun A ↦ pointsMulEquiv K n C' (A := A)) (fun A ↦ baseChangePointsMulEquiv hC A)
    (baseChangePointsMulEquiv_mapValue_congr hC)

/-- **The base-change isomorphism preserves similitudes**: a point `p` of the similitude group
scheme of `C'` over a `K`-algebra, and the point `x ↦ p (1 ⊗ x)` of that of `C`, have the same
matrix and the same multiplier. -/
@[simp]
theorem coe_pointsMulEquiv_comp_coordinateHopfAlgebraBaseChangeIso_hom
    (hC : C.map (algebraMap R K) = C') {A : Type w} [CommRing A] [Algebra R A] [Algebra K A]
    [IsScalarTower R K A]
    (p : HopfAlgebra.points (R := K) (H := coordinateHopfAlgebra K n C') (CommAlgCat.of K A)) :
    (pointsMulEquiv R n C (A := A) ((AlgHom.baseChangePointsMulEquiv (k := R) (K := K)
        (A := coordinateHopfAlgebra R n C) (R := A)).symm
          (toConv (p.ofConv.comp ((coordinateHopfAlgebraBaseChangeIso hC).hom.hom :
            CommHopfAlgCat.baseChange (K := K) (coordinateHopfAlgebra R n C) →ₐ[K]
              coordinateHopfAlgebra K n C')))) : GL (Fin n) A × Aˣ) =
      pointsMulEquiv K n C' (A := A) p := by
  rw [← coe_baseChangePointsMulEquiv hC, coordinateHopfAlgebraBaseChangeIso]
  exact congrArg Subtype.val <| CommHopfAlgCat.apply_comp_isoOfPointsTower_hom _ _ _
    (baseChangePointsMulEquiv_mapValue_congr hC) (pointsMulEquiv K n C' (A := A))
    (baseChangePointsMulEquiv hC A) (fun _ ↦ baseChangePointsMulEquiv_mapValue_congr hC) p

end TauCeti.ConstantFormSimilitude
