/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Yoneda
public import TauCeti.Algebra.AlgebraicGroup.ConstantForm.Similitude.Equivariant
import TauCeti.Algebra.Group.Subgroup.Map

/-!
# Change of basis for equivariant similitude group schemes

Let `P` be an invertible matrix over `R`, put `C' = Pᵀ C P`, and let `S'` be the set of matrices
`P⁻¹ s P` for `s ∈ S`. Then `(g, r) ↦ (P⁻¹ g P, r)` identifies the equivariant similitudes of
`(C, S)` with those of `(C', S')` over every commutative `R`-algebra
(`TauCeti.EquivariantSimilitude.pointsSubgroupCongr`). These bijections are natural, so they come
from an isomorphism of coordinate Hopf algebras
(`TauCeti.EquivariantSimilitude.coordinateIso`), which preserves the multiplier. Consequently the
group scheme attached to a bilinear form and a family of operators on a finite free module does
not depend on the basis used to write them as matrices.
-/

public section

open CategoryTheory Matrix WithConv

namespace TauCeti.EquivariantSimilitude

universe u w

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
    Matrix.ext fun i j ↦ GeneralLinearGroup.map_apply (algebraMap R A) i j P
  have hQP' : ((Q⁻¹ : GL (Fin n) A) : Matrix (Fin n) (Fin n) A) =
      ((P⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R).map (algebraMap R A) := by
    rw [hQ, ← map_inv]
    exact Matrix.ext fun i j ↦ GeneralLinearGroup.map_apply (algebraMap R A) i j P⁻¹
  -- Conjugation carries the matrix `s ∈ S'` to `P s P⁻¹ ∈ S`.
  have hconj (s : Matrix (Fin n) (Fin n) R) (g : GL (Fin n) A) :
      Commute (((P : Matrix (Fin n) (Fin n) R) * s * (P⁻¹ : GL (Fin n) R)).map (algebraMap R A))
          ((Q * g * Q⁻¹ : GL (Fin n) A) : Matrix (Fin n) (Fin n) A) ↔
        Commute (s.map (algebraMap R A)) (g : Matrix (Fin n) (Fin n) A) := by
    rw [Matrix.map_mul, Matrix.map_mul, ← hQP, ← hQP', Units.val_mul, Units.val_mul]
    have key (x y : Matrix (Fin n) (Fin n) A) :
        (Q * x * (Q⁻¹ : GL (Fin n) A)) * (Q * y * (Q⁻¹ : GL (Fin n) A)) =
          Q * (x * y) * (Q⁻¹ : GL (Fin n) A) := by
      simp only [mul_assoc, Units.inv_mul_cancel_left]
    rw [commute_iff_eq, commute_iff_eq, key, key, Units.mul_left_inj, Units.mul_right_inj]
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
  have hP : GeneralLinearGroup.map (φ : A →+* B) (GeneralLinearGroup.map (algebraMap R A) P) =
      GeneralLinearGroup.map (algebraMap R B) P := by
    ext i j
    simp
  apply Subtype.ext
  simp only [coe_pointsSubgroupCongr, coe_pointsSubgroupMap, Prod.map_apply', map_mul, map_inv, hP]

end Points

/-- The identification of functors of points underlying `coordinateIso`. -/
private noncomputable def pointsIso (hC : (P : Matrix (Fin n) (Fin n) R)ᵀ * C * P = C')
    (hS : ∀ s, s ∈ S' ↔ (P : Matrix (Fin n) (Fin n) R) * s * (P⁻¹ : GL (Fin n) R) ∈ S) :
    HopfAlgebra.pointsFunctor.{u, u, u} (R := R) (H := coordinateHopfAlgebra R n C S) ≅
      HopfAlgebra.pointsFunctor (R := R) (H := coordinateHopfAlgebra R n C' S') :=
  NatIso.ofComponents
    (fun A ↦ (((pointsMulEquiv R n C S (A := A)).trans (pointsSubgroupCongr P A hC hS)).trans
      (pointsMulEquiv R n C' S' (A := A)).symm).toGrpIso)
    fun {A B} φ ↦ by
      ext f
      apply (pointsMulEquiv R n C' S' (A := B)).injective
      have h₁ := pointsMulEquiv_mapValue R n C S φ.hom f
      have h₂ := pointsMulEquiv_mapValue R n C' S' φ.hom ((pointsMulEquiv R n C' S' (A := A)).symm
        (pointsSubgroupCongr P A hC hS (pointsMulEquiv R n C S (A := A) f)))
      rw [MulEquiv.apply_symm_apply] at h₂
      refine (MulEquiv.apply_symm_apply _ _).trans (Eq.trans ?_ h₂.symm)
      exact (congrArg (pointsSubgroupCongr P B hC hS) h₁).trans
        (pointsSubgroupCongr_pointsSubgroupMap P hC hS φ.hom _)

/-- **Change of basis for the equivariant similitude group scheme**: if `C' = Pᵀ C P` and `S'`
consists of the matrices `P⁻¹ s P` for `s ∈ S`, the coordinate Hopf algebras of the two group
schemes are isomorphic. On points the isomorphism is `(g, r) ↦ (P⁻¹ g P, r)`
(`pointsMulEquiv_mapPointsFunctor_coordinateIso_hom`). -/
noncomputable def coordinateIso (hC : (P : Matrix (Fin n) (Fin n) R)ᵀ * C * P = C')
    (hS : ∀ s, s ∈ S' ↔ (P : Matrix (Fin n) (Fin n) R) * s * (P⁻¹ : GL (Fin n) R) ∈ S) :
    coordinateHopfAlgebra R n C' S' ≅ coordinateHopfAlgebra R n C S :=
  (CommHopfAlgCat.pointsFunctor.preimageIso (pointsIso P hC hS)).unop

/-- **On points the change of basis is `(g, r) ↦ (P⁻¹ g P, r)`.** -/
theorem pointsMulEquiv_mapPointsFunctor_coordinateIso_hom
    (hC : (P : Matrix (Fin n) (Fin n) R)ᵀ * C * P = C')
    (hS : ∀ s, s ∈ S' ↔ (P : Matrix (Fin n) (Fin n) R) * s * (P⁻¹ : GL (Fin n) R) ∈ S)
    (A : CommAlgCat.{u} R)
    (f : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R n C S) A) :
    pointsMulEquiv R n C' S' (A := A)
        ((CommHopfAlgCat.Hom.mapPointsFunctor (coordinateIso P hC hS).hom).app A f) =
      pointsSubgroupCongr P A hC hS (pointsMulEquiv R n C S (A := A) f) := by
  have h : CommHopfAlgCat.Hom.mapPointsFunctor.{u, u, u} (coordinateIso P hC hS).hom =
      (pointsIso P hC hS).hom :=
    -- `mapPointsFunctor` of a coordinate morphism is the map of the functor of points on its
    -- opposite, so this is `map_preimage` for that fully faithful functor.
    CommHopfAlgCat.pointsFunctor.map_preimage (pointsIso P hC hS).hom
  rw [h]
  exact MulEquiv.apply_symm_apply _ _

end TauCeti.EquivariantSimilitude
