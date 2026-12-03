/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map

/-!
# The real determinant fibre product for the Hilbert group

Given a splitting of the coefficient algebra as a product of copies of `ℝ`,
`TauCeti.ShimuraData.hilbertRealPointsCommonDeterminant` identifies the pullback of
`Matrix.GeneralLinearGroup.det` along the scalar map with the subgroup of tuples
having equal determinants. See Milne, *Introduction to Shimura Varieties*, Example 5.24.
-/

public section

namespace TauCeti.ShimuraData

open scoped Matrix
open Matrix.GeneralLinearGroup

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

/-- Once an `ℝ`-algebra splitting is given, the real points of the Hilbert determinant fibre
product identify with the tuples of matrices with common determinant. The two maps in the fibre
product are `Matrix.GeneralLinearGroup.det` and the scalar embedding of real units. For a totally
real number field, the splitting is the one indexed by its real embeddings. -/
noncomputable def hilbertRealPointsCommonDeterminant {A ι : Type*} [CommRing A] [Algebra ℝ A]
    [Nonempty ι] (e : A ≃ₐ[ℝ] (ι → ℝ)) :
    (det.comp (MonoidHom.fst (GL (Fin 2) A) ℝˣ)).eqLocus
      ((Units.map (algebraMap ℝ A)).comp (MonoidHom.snd (GL (Fin 2) A) ℝˣ)) ≃*
      commonDeterminantSubgroup ι (R := ℝ) (n := Fin 2) :=
  let split : GL (Fin 2) A ≃* (ι → GL (Fin 2) ℝ) :=
    (mapEquiv (Fin 2) e.toRingEquiv).trans (piEquiv (fun _ : ι ↦ ℝ))
  let ev (i : ι) : A →+* ℝ := (Pi.evalRingHom (fun _ : ι ↦ ℝ) i).comp e.toRingHom
  have hdet (g : GL (Fin 2) A) (i : ι) :
      det (split g i) = Units.map (ev i).toMonoidHom (det g) := by
    have hg : split g i = map (ev i) g := by
      exact piEquiv_apply_eq_map_eval _ _ _
    rw [hg]
    exact Matrix.GeneralLinearGroup.map_det (ev i) g
  have hscalar (t : ℝˣ) (i : ι) :
      Units.map (ev i).toMonoidHom (Units.map (algebraMap ℝ A).toMonoidHom t) = t :=
    Units.ext (congrFun (e.commutes (t : ℝ)) i)
  have hcompat (g : GL (Fin 2) A) (t : ℝˣ) :
      det g = Units.map (algebraMap ℝ A).toMonoidHom t ↔ ∀ i, det (split g i) = t := by
    constructor
    · intro h i
      rw [hdet, h, hscalar]
    · intro h
      apply Units.ext
      apply e.injective
      funext i
      exact congrArg Units.val ((hdet g i).symm.trans ((h i).trans (hscalar t i).symm))
  let P : Subgroup (GL (Fin 2) A × ℝˣ) :=
    (det.comp (MonoidHom.fst _ _)).eqLocus
      ((Units.map (algebraMap ℝ A).toMonoidHom).comp (MonoidHom.snd _ _))
  let i₀ : ι := Classical.choice inferInstance
  have forward (x : P) : split x.val.1 ∈ commonDeterminantSubgroup ι (R := ℝ) (n := Fin 2) := by
    have h := (hcompat x.val.1 x.val.2).mp x.property
    exact mem_commonDeterminantSubgroup_iff.mpr fun i j ↦ (h i).trans (h j).symm
  have backward (y : commonDeterminantSubgroup ι (R := ℝ) (n := Fin 2)) :
      (split.symm y.val, det (y.val i₀)) ∈ P := by
    refine (hcompat (split.symm y.val) (det (y.val i₀))).mpr ?_
    intro i
    rw [split.apply_symm_apply]
    exact mem_commonDeterminantSubgroup_iff.mp y.property i i₀
  ({
    toFun := fun x ↦ ⟨split x.val.1, forward x⟩
    invFun := fun y ↦ ⟨(split.symm y.val, det (y.val i₀)), backward y⟩
    left_inv := by
      intro x
      exact Subtype.ext (Prod.ext (split.symm_apply_apply _)
        ((hcompat x.val.1 x.val.2).mp x.property i₀))
    right_inv := fun y ↦ Subtype.ext (split.apply_symm_apply _)
    map_mul' := fun x y ↦ Subtype.ext (map_mul split x.val.1 y.val.1) } :
    P ≃* commonDeterminantSubgroup ι (R := ℝ) (n := Fin 2))

/-- The identification sends a fibre-product point to its matrix evaluated in each factor,
forgetting its scalar coordinate. -/
@[simp] theorem hilbertRealPointsCommonDeterminant_apply {A ι : Type*} [CommRing A] [Algebra ℝ A]
    [Nonempty ι] (e : A ≃ₐ[ℝ] (ι → ℝ))
    (x : (det.comp (MonoidHom.fst (GL (Fin 2) A) ℝˣ)).eqLocus
      ((Units.map (algebraMap ℝ A)).comp (MonoidHom.snd (GL (Fin 2) A) ℝˣ))) (i : ι) :
    (hilbertRealPointsCommonDeterminant e x).val i =
      map ((Pi.evalRingHom (fun _ : ι ↦ ℝ) i).comp e.toRingHom) x.val.1 := by
  exact piEquiv_apply_eq_map_eval _ _ _

/-- The inverse reassembles the matrix from its factors and transports it back along the
inverse coefficient isomorphism. -/
@[simp] theorem hilbertRealPointsCommonDeterminant_symm_apply {A ι : Type*} [CommRing A]
    [Algebra ℝ A] [Nonempty ι] (e : A ≃ₐ[ℝ] (ι → ℝ))
    (y : commonDeterminantSubgroup ι (R := ℝ) (n := Fin 2)) :
    ((hilbertRealPointsCommonDeterminant e).symm y).val.1 =
      map e.symm.toRingEquiv.toRingHom ((piEquiv (fun _ : ι ↦ ℝ)).symm y.val) := by
  rfl

end TauCeti.ShimuraData
