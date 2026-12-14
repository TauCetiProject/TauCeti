/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map

/-!
# The common-determinant subgroup of a product of general linear groups

`Matrix.GeneralLinearGroup.commonDeterminantSubgroup` consists of tuples with pairwise equal
determinants. Given a splitting of a coefficient algebra as a nonempty product of copies of
the base ring, `Matrix.GeneralLinearGroup.detScalarMulEquivCommonDeterminant` identifies the
pullback of `Matrix.GeneralLinearGroup.det` along the scalar map with this subgroup.
-/

public section

namespace Matrix.GeneralLinearGroup

open scoped Matrix

/-- The subgroup of tuples of invertible matrices with a common determinant. -/
def commonDeterminantSubgroup (ι : Type*) {R n : Type*}
    [CommRing R] [Fintype n] [DecidableEq n] : Subgroup (ι → GL n R) :=
  ⨅ i, ⨅ j, (det.comp (Pi.evalMonoidHom (fun _ : ι ↦ GL n R) i)).eqLocus
    (det.comp (Pi.evalMonoidHom (fun _ : ι ↦ GL n R) j))

/-- A tuple lies in `commonDeterminantSubgroup` exactly when its determinants agree pairwise. -/
@[simp] theorem mem_commonDeterminantSubgroup_iff {R n ι : Type*}
    [CommRing R] [Fintype n] [DecidableEq n] {g : ι → GL n R} :
    g ∈ commonDeterminantSubgroup ι ↔ ∀ i j, det (g i) = det (g j) :=
  Subgroup.mem_iInf.trans (forall_congr' fun _ ↦ Subgroup.mem_iInf)

variable {K A ι n : Type*} [CommRing K] [CommRing A] [Algebra K A]
  [Fintype n] [DecidableEq n]

/-- The determinant is the image of a scalar unit if and only if it equals that unit in every
factor of the splitting. -/
theorem det_eq_algebraMap_iff_forall (e : A ≃ₐ[K] (ι → K)) (g : GL n A) (t : Kˣ) :
    det g = Units.map (algebraMap K A).toMonoidHom t ↔
      ∀ i, det (piEquiv (fun _ : ι ↦ K) (mapEquiv n e.toRingEquiv g) i) = t := by
  have hscalar (i : ι) :
      Units.map ((Pi.evalRingHom (fun _ : ι ↦ K) i).comp e.toRingHom).toMonoidHom
        (Units.map (algebraMap K A).toMonoidHom t) = t :=
    Units.ext (congrFun (e.commutes (t : K)) i)
  constructor
  · intro h i
    rw [det_piEquiv_mapEquiv (fun _ : ι ↦ K) e.toRingEquiv g i, h, hscalar]
  · intro h
    apply Units.ext
    apply e.injective
    funext i
    exact congrArg Units.val
      (((det_piEquiv_mapEquiv _ _ _ _).symm.trans (h i)).trans (hscalar i).symm)

variable [Nonempty ι] (e : A ≃ₐ[K] (ι → K))

/-- The pullback of `det` along the scalar map identifies with the common-determinant subgroup
of the matrix factors of a nonempty algebra splitting. -/
noncomputable def detScalarMulEquivCommonDeterminant :
    (det.comp (MonoidHom.fst (GL n A) Kˣ)).eqLocus
      ((Units.map (algebraMap K A)).comp (MonoidHom.snd (GL n A) Kˣ)) ≃*
      commonDeterminantSubgroup ι (R := K) (n := n) :=
  let split : GL n A ≃* (ι → GL n K) :=
    (mapEquiv n e.toRingEquiv).trans (piEquiv (fun _ : ι ↦ K))
  let P : Subgroup (GL n A × Kˣ) :=
    (det.comp (MonoidHom.fst _ _)).eqLocus
      ((Units.map (algebraMap K A)).comp (MonoidHom.snd _ _))
  let i₀ : ι := Classical.choice inferInstance
  have forward (x : P) : split x.val.1 ∈ commonDeterminantSubgroup ι := by
    have h := (det_eq_algebraMap_iff_forall e x.val.1 x.val.2).mp x.property
    exact mem_commonDeterminantSubgroup_iff.mpr fun i j ↦ (h i).trans (h j).symm
  have backward (y : commonDeterminantSubgroup ι (R := K) (n := n)) :
      (split.symm y.val, det (y.val i₀)) ∈ P := by
    refine (det_eq_algebraMap_iff_forall e (split.symm y.val) (det (y.val i₀))).mpr ?_
    intro i
    exact (congrArg (fun z : ι → GL n K ↦ det (z i)) (split.apply_symm_apply y.val)).trans
      (mem_commonDeterminantSubgroup_iff.mp y.property i i₀)
  ({
    toFun := fun x ↦ ⟨split x.val.1, forward x⟩
    invFun := fun y ↦ ⟨(split.symm y.val, det (y.val i₀)), backward y⟩
    left_inv := by
      intro x
      have h := (det_eq_algebraMap_iff_forall e x.val.1 x.val.2).mp x.property
      exact Subtype.ext (Prod.ext (split.symm_apply_apply _) (h i₀))
    right_inv := fun y ↦ Subtype.ext (split.apply_symm_apply _)
    map_mul' := fun x y ↦ Subtype.ext (map_mul split x.val.1 y.val.1) } :
    P ≃* commonDeterminantSubgroup ι (R := K) (n := n))

/-- The identification evaluates the matrix coordinate in each factor of the splitting. -/
@[simp] theorem detScalarMulEquivCommonDeterminant_apply
    (x : (det.comp (MonoidHom.fst (GL n A) Kˣ)).eqLocus
      ((Units.map (algebraMap K A)).comp (MonoidHom.snd (GL n A) Kˣ))) (i : ι) :
    (detScalarMulEquivCommonDeterminant (n := n) e x).val i =
      map ((Pi.evalRingHom (fun _ : ι ↦ K) i).comp e.toRingHom) x.val.1 :=
  piEquiv_mapEquiv_apply_eq_map _ _ _ _

/-- The determinant of every image factor recovers the scalar coordinate. -/
@[simp↓]
theorem det_detScalarMulEquivCommonDeterminant_apply
    (x : (det.comp (MonoidHom.fst (GL n A) Kˣ)).eqLocus
      ((Units.map (algebraMap K A)).comp (MonoidHom.snd (GL n A) Kˣ))) (i : ι) :
    det ((detScalarMulEquivCommonDeterminant (n := n) e x).val i) = x.val.2 :=
  (det_eq_algebraMap_iff_forall e x.val.1 x.val.2).mp x.property i

/-- The inverse reassembles the matrix from its factors and transports it back along the
inverse coefficient isomorphism. -/
@[simp] theorem detScalarMulEquivCommonDeterminant_symm_apply_coe_fst
    (y : commonDeterminantSubgroup ι (R := K) (n := n)) :
    ((detScalarMulEquivCommonDeterminant (n := n) e).symm y).val.1 =
      map e.symm.toRingHom ((piEquiv (fun _ : ι ↦ K)).symm y.val) := by
  calc
    -- Reduce only the inverse function of our construction and project its first coordinate.
    _ = ((mapEquiv n e.toRingEquiv).trans (piEquiv (fun _ : ι ↦ K))).symm y.val := rfl
    _ = _ := by
      rw [MulEquiv.symm_trans_apply, symm_mapEquiv]
      ext j k
      simp

/-- The inverse scalar can be computed as the determinant in any factor of the tuple.
Supply the factor `i` explicitly when rewriting from left to right. -/
theorem detScalarMulEquivCommonDeterminant_symm_apply_coe_snd_eq_det
    (y : commonDeterminantSubgroup ι (R := K) (n := n)) (i : ι) :
    ((detScalarMulEquivCommonDeterminant (n := n) e).symm y).val.2 = det (y.val i) := by
  simpa only [MulEquiv.apply_symm_apply] using
    (det_detScalarMulEquivCommonDeterminant_apply e
      ((detScalarMulEquivCommonDeterminant (n := n) e).symm y) i).symm

/-- By default, simplification reads the inverse scalar at the factor selected by
`Nonempty ι`. Use `detScalarMulEquivCommonDeterminant_symm_apply_coe_snd_eq_det` to
choose a different factor. -/
@[simp] theorem detScalarMulEquivCommonDeterminant_symm_apply_coe_snd
    (y : commonDeterminantSubgroup ι (R := K) (n := n)) :
    ((detScalarMulEquivCommonDeterminant (n := n) e).symm y).val.2 =
      det (y.val (Classical.choice ‹Nonempty ι›)) :=
  detScalarMulEquivCommonDeterminant_symm_apply_coe_snd_eq_det e y _

end Matrix.GeneralLinearGroup
