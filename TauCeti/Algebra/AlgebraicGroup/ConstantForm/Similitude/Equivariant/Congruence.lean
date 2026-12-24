/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Yoneda
public import TauCeti.Algebra.AlgebraicGroup.ConstantForm.Similitude.Equivariant
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.PointsIso
import TauCeti.Algebra.Group.Subgroup.Map
import TauCeti.Algebra.Ring.Action.ConjAct
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map

/-!
# Change of basis for equivariant similitude group schemes

Let `P` be an invertible matrix over `R`, put `C' = Pᵀ C P`, and let `S'` be the set of matrices
`P⁻¹ s P` for `s ∈ S`. Then `(g, r) ↦ (P⁻¹ g P, r)` identifies the equivariant similitudes of
`(C, S)` with those of `(C', S')` over every commutative `R`-algebra
(`TauCeti.EquivariantSimilitude.pointsSubgroupCongr`). These bijections are natural, so they come
from an isomorphism of coordinate Hopf algebras
(`TauCeti.EquivariantSimilitude.coordinateHopfAlgebraCongr`). It preserves the multiplier
(`TauCeti.EquivariantSimilitude.multiplierCoordinateMap_comp_coordinateHopfAlgebraCongr_hom`), so it
induces an isomorphism of the kernels of the multiplier
(`TauCeti.EquivariantSimilitude.multiplierKernelCoordinateHopfAlgebraCongr`). Consequently the
similitude and isometry group schemes attached to a bilinear form and a family of operators on a
finite free module do not depend on the basis used to write them as matrices.
-/

public section

open CategoryTheory Matrix WithConv

namespace TauCeti.EquivariantSimilitude

universe u v w

variable {R : Type u} [CommRing R] {n : ℕ} {C C' : Matrix (Fin n) (Fin n) R}
  {S S' : Set (Matrix (Fin n) (Fin n) R)} (P : GL (Fin n) R)

section Points

variable (A : Type w) [CommRing A] [Algebra R A]

/-- Conjugation by the image of `P`, with the multiplier unchanged. -/
private def conjEquiv : GL (Fin n) A × Aˣ ≃* GL (Fin n) A × Aˣ :=
  MulAut.conj ((GeneralLinearGroup.map (algebraMap R A) P)⁻¹, 1)

private theorem conjEquiv_symm_mem_iff
    (hC : (P : Matrix (Fin n) (Fin n) R)ᵀ * C * P = C')
    (hS : ∀ s, s ∈ S' ↔ (P : Matrix (Fin n) (Fin n) R) * s * (P⁻¹ : GL (Fin n) R) ∈ S)
    (p : GL (Fin n) A × Aˣ) :
    (conjEquiv P A).symm p ∈ pointsSubgroup R n C S A ↔ p ∈ pointsSubgroup R n C' S' A := by
  set Q : GL (Fin n) A := GeneralLinearGroup.map (algebraMap R A) P with hQ
  have hp : (conjEquiv P A).symm p = (Q * p.1 * Q⁻¹, p.2) := by
    simp [conjEquiv, Prod.ext_iff, hQ]
  have hQP : (Q : Matrix (Fin n) (Fin n) A) =
      (P : Matrix (Fin n) (Fin n) R).map (algebraMap R A) :=
    GeneralLinearGroup.val_map_apply _ _
  have hQP' : ((Q⁻¹ : GL (Fin n) A) : Matrix (Fin n) (Fin n) A) =
      ((P⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R).map (algebraMap R A) := by
    rw [hQ, ← map_inv]
    exact GeneralLinearGroup.val_map_apply _ _
  -- Conjugation carries the matrix `s ∈ S'` to `P s P⁻¹ ∈ S`.
  have hconj (s : Matrix (Fin n) (Fin n) R) (g : GL (Fin n) A) :
      Commute (((P : Matrix (Fin n) (Fin n) R) * s * (P⁻¹ : GL (Fin n) R)).map (algebraMap R A))
          ((Q * g * Q⁻¹ : GL (Fin n) A) : Matrix (Fin n) (Fin n) A) ↔
        Commute (s.map (algebraMap R A)) (g : Matrix (Fin n) (Fin n) A) := by
    rw [Matrix.map_mul, Matrix.map_mul, ← hQP, ← hQP', Units.val_mul, Units.val_mul]
    simpa only [Units.conjRingEquiv_apply] using
      commute_map_iff (Units.conjRingEquiv Q).injective
  rw [hp, mem_pointsSubgroup_iff, mem_pointsSubgroup_iff, ← mem_similitudeGroupOf_id_iff,
    ← mem_similitudeGroupOf_transpose_mul_mul_iff, mem_similitudeGroupOf_id_iff, hQP,
    ← Matrix.transpose_map, ← Matrix.map_mul, ← Matrix.map_mul, hC]
  refine and_congr_right fun _ ↦ ⟨fun h s hs ↦ (hconj s p.1).mp (h _ ((hS s).mp hs)),
    fun h s hs ↦ ?_⟩
  have hs' : (P : Matrix (Fin n) (Fin n) R) *
      (((P⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) * s * P) * (P⁻¹ : GL (Fin n) R) = s := by
    simp [Matrix.mul_assoc]
  rw [← hs']
  exact (hconj _ p.1).mpr (h _ ((hS _).mpr (hs'.symm ▸ hs)))

/-- **Change of basis on equivariant similitudes**: `(g, r) ↦ (P⁻¹ g P, r)`. -/
def pointsSubgroupCongr (hC : (P : Matrix (Fin n) (Fin n) R)ᵀ * C * P = C')
    (hS : ∀ s, s ∈ S' ↔ (P : Matrix (Fin n) (Fin n) R) * s * (P⁻¹ : GL (Fin n) R) ∈ S) :
    pointsSubgroup R n C S A ≃* pointsSubgroup R n C' S' A :=
  Subgroup.congrOfMapEq (conjEquiv P A) (Subgroup.ext fun p ↦
    Subgroup.mem_map_equiv.trans (conjEquiv_symm_mem_iff P A hC hS p))

variable {A}

@[simp]
theorem coe_pointsSubgroupCongr (hC : (P : Matrix (Fin n) (Fin n) R)ᵀ * C * P = C')
    (hS : ∀ s, s ∈ S' ↔ (P : Matrix (Fin n) (Fin n) R) * s * (P⁻¹ : GL (Fin n) R) ∈ S)
    (p : pointsSubgroup R n C S A) :
    (pointsSubgroupCongr P A hC hS p : GL (Fin n) A × Aˣ) =
      ((GeneralLinearGroup.map (algebraMap R A) P)⁻¹ * (p : GL (Fin n) A × Aˣ).1 *
        GeneralLinearGroup.map (algebraMap R A) P, (p : GL (Fin n) A × Aˣ).2) := by
  simp [pointsSubgroupCongr, conjEquiv, Prod.ext_iff]

/-- Change of basis is natural in the value algebra. -/
theorem pointsSubgroupCongr_pointsSubgroupMap {B : Type*} [CommRing B] [Algebra R B]
    (hC : (P : Matrix (Fin n) (Fin n) R)ᵀ * C * P = C')
    (hS : ∀ s, s ∈ S' ↔ (P : Matrix (Fin n) (Fin n) R) * s * (P⁻¹ : GL (Fin n) R) ∈ S)
    (φ : A →ₐ[R] B) (p : pointsSubgroup R n C S A) :
    pointsSubgroupCongr P B hC hS (pointsSubgroupMap R n C S φ p) =
      pointsSubgroupMap R n C' S' φ (pointsSubgroupCongr P A hC hS p) := by
  apply Subtype.ext
  simp only [coe_pointsSubgroupCongr, coe_pointsSubgroupMap, Prod.map_apply', map_mul, map_inv,
    GeneralLinearGroup.map_algHom_map_algebraMap φ P]

end Points

/-- Points of the two coordinate Hopf algebras whose equivariant similitudes correspond under the
change of basis still correspond after changing the value algebra. -/
private theorem pointsSubgroupCongr_pointsMulEquiv_mapValue
    (hC : (P : Matrix (Fin n) (Fin n) R)ᵀ * C * P = C')
    (hS : ∀ s, s ∈ S' ↔ (P : Matrix (Fin n) (Fin n) R) * s * (P⁻¹ : GL (Fin n) R) ∈ S)
    {A : CommAlgCat.{w} R} {B : CommAlgCat.{v} R} (φ : A →ₐ[R] B)
    (x : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R n C S) A)
    (y : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R n C' S') A)
    (h : pointsSubgroupCongr P A hC hS (pointsMulEquiv R n C S (A := A) x) =
      pointsMulEquiv R n C' S' (A := A) y) :
    pointsSubgroupCongr P B hC hS (pointsMulEquiv R n C S (A := B)
        (AlgHom.mapValue (H := coordinateHopfAlgebra R n C S) φ x)) =
      pointsMulEquiv R n C' S' (A := B)
        (AlgHom.mapValue (H := coordinateHopfAlgebra R n C' S') φ y) := by
  refine (congrArg _ (pointsMulEquiv_mapValue R n C S φ x)).trans <| Eq.trans ?_
    (pointsMulEquiv_mapValue R n C' S' φ y).symm
  rw [pointsSubgroupCongr_pointsSubgroupMap, h]

/-- **Change of basis for the equivariant similitude group scheme**: if `C' = Pᵀ C P` and `S'`
consists of the matrices `P⁻¹ s P` for `s ∈ S`, the coordinate Hopf algebras of the two group
schemes are isomorphic. On points the isomorphism is `(g, r) ↦ (P⁻¹ g P, r)`
(`pointsMulEquiv_mapPointsFunctor_coordinateHopfAlgebraCongr`). -/
noncomputable def coordinateHopfAlgebraCongr (hC : (P : Matrix (Fin n) (Fin n) R)ᵀ * C * P = C')
    (hS : ∀ s, s ∈ S' ↔ (P : Matrix (Fin n) (Fin n) R) * s * (P⁻¹ : GL (Fin n) R) ∈ S) :
    coordinateHopfAlgebra R n C' S' ≅ coordinateHopfAlgebra R n C S :=
  CommHopfAlgCat.isoOfPoints (fun A ↦ pointsSubgroup R n C' S' A)
    (fun A ↦ (pointsMulEquiv R n C S (A := A)).trans (pointsSubgroupCongr P A hC hS))
    (fun A ↦ pointsMulEquiv R n C' S' (A := A))
    fun φ ↦ pointsSubgroupCongr_pointsMulEquiv_mapValue P hC hS φ.hom

/-- **On points the change of basis is `(g, r) ↦ (P⁻¹ g P, r)`.** -/
theorem pointsMulEquiv_mapPointsFunctor_coordinateHopfAlgebraCongr
    (hC : (P : Matrix (Fin n) (Fin n) R)ᵀ * C * P = C')
    (hS : ∀ s, s ∈ S' ↔ (P : Matrix (Fin n) (Fin n) R) * s * (P⁻¹ : GL (Fin n) R) ∈ S)
    (A : CommAlgCat.{w} R)
    (f : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R n C S) A) :
    pointsMulEquiv R n C' S' (A := A)
        ((CommHopfAlgCat.Hom.mapPointsFunctor (coordinateHopfAlgebraCongr P hC hS).hom).app A f) =
      pointsSubgroupCongr P A hC hS (pointsMulEquiv R n C S (A := A) f) := by
  rw [CommHopfAlgCat.Hom.mapPointsFunctor_app_apply]
  unfold coordinateHopfAlgebraCongr
  exact CommHopfAlgCat.apply_comp_isoOfPoints_hom _ _ _
    (fun φ ↦ pointsSubgroupCongr_pointsMulEquiv_mapValue P hC hS φ.hom)
    (fun x ↦ pointsSubgroupCongr P A hC hS (pointsMulEquiv R n C S (A := A) x))
    (pointsMulEquiv R n C' S' (A := A))
    (fun _ φ ↦ pointsSubgroupCongr_pointsMulEquiv_mapValue P hC hS φ) f

/-- **Change of basis preserves the multiplier.** -/
@[reassoc (attr := simp)]
theorem multiplierCoordinateMap_comp_coordinateHopfAlgebraCongr_hom
    (hC : (P : Matrix (Fin n) (Fin n) R)ᵀ * C * P = C')
    (hS : ∀ s, s ∈ S' ↔ (P : Matrix (Fin n) (Fin n) R) * s * (P⁻¹ : GL (Fin n) R) ∈ S) :
    multiplierCoordinateMap R n C' S' ≫ (coordinateHopfAlgebraCongr P hC hS).hom =
      multiplierCoordinateMap R n C S := by
  -- Compare the multipliers of the universal point of the similitude group scheme of `(C, S)`.
  let u : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R n C S)
    (CommAlgCat.of R (coordinateHopfAlgebra R n C S)) := toConv (AlgHom.id R _)
  have h₁ := congrArg (fun p : pointsSubgroup R n C' S' (coordinateHopfAlgebra R n C S) ↦
      ((p : GL (Fin n) (coordinateHopfAlgebra R n C S) × (coordinateHopfAlgebra R n C S)ˣ).2 :
        coordinateHopfAlgebra R n C S))
    (pointsMulEquiv_mapPointsFunctor_coordinateHopfAlgebraCongr P hC hS _ u)
  simp only [coe_pointsSubgroupCongr] at h₁
  have h₂ := (pointsMulEquiv_snd R n C' S' _).symm.trans (h₁.trans (pointsMulEquiv_snd R n C S u))
  have h : (coordinateHopfAlgebraCongr P hC hS).hom.hom
      ((multiplierCoordinateMap R n C' S').hom (LaurentPolynomial.T 1)) =
        (multiplierCoordinateMap R n C S).hom (LaurentPolynomial.T 1) :=
    (CommHopfAlgCat.Hom.mapPointsFunctor_app_apply_apply _ _ u _).symm.trans h₂
  refine CommHopfAlgCat.hom_ext (BialgHom.coe_toAlgHom_injective (LaurentPolynomial.algHom_ext ?_))
  simpa using h

/-! ### The kernel of the multiplier -/

private theorem comapOfSurjective_multiplierKernelHopfIdeal
    (hC : (P : Matrix (Fin n) (Fin n) R)ᵀ * C * P = C')
    (hS : ∀ s, s ∈ S' ↔ (P : Matrix (Fin n) (Fin n) R) * s * (P⁻¹ : GL (Fin n) R) ∈ S) :
    (multiplierKernelHopfIdeal R n C S).comapOfSurjective
        (coordinateHopfAlgebraCongr P hC hS).hom.hom
        (ConcreteCategory.bijective_of_isIso (coordinateHopfAlgebraCongr P hC hS).hom).2 =
      multiplierKernelHopfIdeal R n C' S' := by
  rw [multiplierKernelHopfIdeal_def, multiplierKernelHopfIdeal_def,
    ← multiplierCoordinateMap_comp_coordinateHopfAlgebraCongr_hom P hC hS,
    CommHopfAlgCat.kernelHopfIdeal_comp, HopfIdeal.comapOfSurjective_map_of_bijective _ _
      (ConcreteCategory.bijective_of_isIso (coordinateHopfAlgebraCongr P hC hS).hom)]

/-- **Change of basis for the equivariant isometry group scheme**: the isomorphism between the
coordinate Hopf algebras of the kernels of the multiplier induced by `coordinateHopfAlgebraCongr`.
On points it is `(g, 1) ↦ (P⁻¹ g P, 1)`
(`multiplierKernelPointsMulEquiv_mapPointsFunctor_multiplierKernelCoordinateHopfAlgebraCongr`). -/
noncomputable def multiplierKernelCoordinateHopfAlgebraCongr
    (hC : (P : Matrix (Fin n) (Fin n) R)ᵀ * C * P = C')
    (hS : ∀ s, s ∈ S' ↔ (P : Matrix (Fin n) (Fin n) R) * s * (P⁻¹ : GL (Fin n) R) ∈ S) :
    multiplierKernelCoordinateHopfAlgebra R n C' S' ≅
      multiplierKernelCoordinateHopfAlgebra R n C S :=
  CommHopfAlgCat.quotientIsoOfComapEq (coordinateHopfAlgebraCongr P hC hS) _
    (comapOfSurjective_multiplierKernelHopfIdeal P hC hS)

/-- The changes of basis for isometries and for similitudes commute with the quotient maps. -/
@[reassoc (attr := simp)]
theorem mkQuotient_comp_multiplierKernelCoordinateHopfAlgebraCongr_hom
    (hC : (P : Matrix (Fin n) (Fin n) R)ᵀ * C * P = C')
    (hS : ∀ s, s ∈ S' ↔ (P : Matrix (Fin n) (Fin n) R) * s * (P⁻¹ : GL (Fin n) R) ∈ S) :
    CommHopfAlgCat.mkQuotient _ (multiplierKernelHopfIdeal R n C' S') ≫
        (multiplierKernelCoordinateHopfAlgebraCongr P hC hS).hom =
      (coordinateHopfAlgebraCongr P hC hS).hom ≫
        CommHopfAlgCat.mkQuotient _ (multiplierKernelHopfIdeal R n C S) :=
  CommHopfAlgCat.mkQuotient_comp_quotientIsoOfComapEq_hom ..

/-- On points, the changes of basis for isometries and for similitudes commute with the inclusion of
the isometries in the similitudes. -/
theorem quotientPointsHom_mapPointsFunctor_multiplierKernelCoordinateHopfAlgebraCongr
    (hC : (P : Matrix (Fin n) (Fin n) R)ᵀ * C * P = C')
    (hS : ∀ s, s ∈ S' ↔ (P : Matrix (Fin n) (Fin n) R) * s * (P⁻¹ : GL (Fin n) R) ∈ S)
    (A : CommAlgCat.{w} R)
    (f : HopfAlgebra.points (R := R) (H := multiplierKernelCoordinateHopfAlgebra R n C S) A) :
    CommHopfAlgCat.quotientPointsHom _ (multiplierKernelHopfIdeal R n C' S') A
        ((CommHopfAlgCat.Hom.mapPointsFunctor
          (multiplierKernelCoordinateHopfAlgebraCongr P hC hS).hom).app A f) =
      (CommHopfAlgCat.Hom.mapPointsFunctor (coordinateHopfAlgebraCongr P hC hS).hom).app A
        (CommHopfAlgCat.quotientPointsHom _ (multiplierKernelHopfIdeal R n C S) A f) :=
  (CommHopfAlgCat.mapPointsFunctor_eq_quotientPointsHom_of_mkQuotient_comp _ _ _
    (mkQuotient_comp_multiplierKernelCoordinateHopfAlgebraCongr_hom P hC hS) A f).symm.trans
    (CommHopfAlgCat.Hom.mapPointsFunctor_comp_app_apply _ _ A f)

/-- **On points the change of basis for isometries is that for similitudes.** -/
theorem multiplierKernelPointsMulEquiv_mapPointsFunctor_multiplierKernelCoordinateHopfAlgebraCongr
    (hC : (P : Matrix (Fin n) (Fin n) R)ᵀ * C * P = C')
    (hS : ∀ s, s ∈ S' ↔ (P : Matrix (Fin n) (Fin n) R) * s * (P⁻¹ : GL (Fin n) R) ∈ S)
    (A : CommAlgCat.{w} R)
    (f : HopfAlgebra.points (R := R) (H := multiplierKernelCoordinateHopfAlgebra R n C S) A) :
    (multiplierKernelPointsMulEquiv R n C' S' (A := A)
        ((CommHopfAlgCat.Hom.mapPointsFunctor
          (multiplierKernelCoordinateHopfAlgebraCongr P hC hS).hom).app A f) :
      pointsSubgroup R n C' S' A) =
      pointsSubgroupCongr P A hC hS (multiplierKernelPointsMulEquiv R n C S (A := A) f) :=
  (coe_multiplierKernelPointsMulEquiv R n C' S' _).trans <|
    (congrArg (pointsMulEquiv R n C' S' (A := A))
      (quotientPointsHom_mapPointsFunctor_multiplierKernelCoordinateHopfAlgebraCongr
        P hC hS A f)).trans <|
    (pointsMulEquiv_mapPointsFunctor_coordinateHopfAlgebraCongr P hC hS A _).trans <|
      congrArg (pointsSubgroupCongr P A hC hS) (coe_multiplierKernelPointsMulEquiv R n C S f).symm

end TauCeti.EquivariantSimilitude
