/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.RingTheory.Nilpotent.Defs
public import TauCeti.LinearAlgebra.End.JordanChain.Partition
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.Nilpotent.Lemmas
import TauCeti.LinearAlgebra.End.JordanChain.Shift
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Conjugation
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.RingTheory.Nilpotent.GeomSum

/-!
# Unipotent conjugacy classes in the general linear group

Let `K` be a field. An invertible matrix `u` is unipotent if `u - 1` is nilpotent. The Jordan
partition of `u - 1` is a complete invariant of the conjugacy class of `u`. This file draws three
conclusions.

* There are finitely many unipotent conjugacy classes, over each field and in each characteristic.
* If the natural number `q` is not zero in `K`, then `u` is conjugate to `u ^ q`. Indeed
  `u ^ q - 1 = (u - 1) * s`, where `s = 1 + u + ⋯ + u ^ (q - 1)` is the sum of `q` and a nilpotent
  matrix, hence invertible. So each unipotent matrix is the image of the tame generator `τ` under a
  representation of the group with the relation `F * τ * F⁻¹ = τ ^ q`.
* A unipotent matrix over a field extension of `K` is conjugate to a unipotent matrix with entries
  in `K`. So the unipotent classes over an algebraically closed field have rational representatives.

These are the properties of unipotent classes that the proof of Fargues and Scholze uses for the
dimension of the space of Langlands parameters, in the case of the general linear group.

## Main declarations

* `Matrix.GeneralLinearGroup.isConj_iff_finrank_ker_pow_eq`: the criterion for conjugacy.
* `Matrix.GeneralLinearGroup.finite_setOf_unipotent_conjClasses`: there are finitely many classes.
* `Matrix.GeneralLinearGroup.isConj_pow_of_isNilpotent_sub_one`: `u` is conjugate to `u ^ q`.
* `Matrix.GeneralLinearGroup.exists_isConj_map_of_isNilpotent_sub_one`: rational representatives.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  Lemma VIII.1.4.
-/

public section

open Module

namespace Matrix.GeneralLinearGroup

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]

/-- **Unipotent matrices are conjugate exactly when the kernels of the powers of `u - 1` and `v - 1`
have the same dimensions.** -/
theorem isConj_iff_finrank_ker_pow_eq {u v : GL ι K} (hu : IsNilpotent (u.val - 1))
    (hv : IsNilpotent (v.val - 1)) :
    IsConj u v ↔ ∀ k, finrank K (LinearMap.ker ((u.val - 1) ^ k).mulVecLin) =
      finrank K (LinearMap.ker ((v.val - 1) ^ k).mulVecLin) := by
  rw [isConj_iff_exists_linearEquiv_conj_sub_one, Matrix.toLin'_apply', Matrix.toLin'_apply',
    Module.End.exists_linearEquiv_conj_eq_iff ((isNilpotent_mulVecLin_iff _).mpr hu)
      ((isNilpotent_mulVecLin_iff _).mpr hv)]
  refine forall_congr' fun k ↦ ?_
  rw [mulVecLin_pow, mulVecLin_pow]

/-- **There are finitely many unipotent conjugacy classes** in the general linear group of a field,
in each characteristic. -/
theorem finite_setOf_unipotent_conjClasses (ι K : Type*) [Fintype ι] [DecidableEq ι] [Field K] :
    {c : ConjClasses (GL ι K) | ∃ u : GL ι K, IsNilpotent (u.val - 1) ∧
      ConjClasses.mk u = c}.Finite := by
  let p (u : {u : GL ι K // IsNilpotent (u.val - 1)}) : Nat.Partition (finrank K (ι → K)) :=
    Module.End.jordanPartition (u.val.val - 1).mulVecLin
      ((isNilpotent_mulVecLin_iff _).mpr u.property)
  have hp (u v) (h : p u = p v) : ConjClasses.mk u.val = ConjClasses.mk v.val := by
    rw [ConjClasses.mk_eq_mk_iff_isConj, isConj_iff_exists_linearEquiv_conj_sub_one,
      Matrix.toLin'_apply', Matrix.toLin'_apply',
      Module.End.exists_linearEquiv_conj_eq_iff_jordanPartition_parts_eq _ _
        ((isNilpotent_mulVecLin_iff _).mpr u.property)
          ((isNilpotent_mulVecLin_iff _).mpr v.property)]
    exact congrArg Nat.Partition.parts h
  let g (u : {u : GL ι K // IsNilpotent (u.val - 1)}) : ConjClasses (GL ι K) :=
    ConjClasses.mk u.val
  have hf : Function.FactorsThrough g p := fun u v h ↦ hp u v h
  refine (Set.finite_range (Function.extend p g fun _ ↦ 1)).subset ?_
  rintro _ ⟨u, hu, rfl⟩
  exact ⟨p ⟨u, hu⟩, hf.extend_apply _ ⟨u, hu⟩⟩

/-- **A unipotent matrix is conjugate to its `q`-th power** if `q` is not zero in the field. -/
theorem isConj_pow_of_isNilpotent_sub_one {u : GL ι K} (hu : IsNilpotent (u.val - 1)) {q : ℕ}
    (hq : (q : K) ≠ 0) : IsConj u (u ^ q) := by
  let s : Matrix ι ι K := ∑ i ∈ Finset.range q, u.val ^ i
  have hs : (u ^ q).val - 1 = s * (u.val - 1) := by rw [Units.val_pow_eq_pow_val, geom_sum_mul]
  have hc : Commute s (u.val - 1) := Commute.sum_left _ _ _ fun i _ ↦
    (Commute.pow_self u.val i).sub_right (Commute.one_right _)
  have hn : IsNilpotent ((u ^ q).val - 1) := by
    rw [Units.val_pow_eq_pow_val]
    exact hu.isNilpotent_pow_sub_one q
  have hq' : IsUnit (q : Matrix ι ι K) := by
    simpa using (IsUnit.mk0 (q : K) hq).map (algebraMap K (Matrix ι ι K))
  have hunit : IsUnit s := hu.isUnit_geom_sum hq'
  refine (isConj_iff_finrank_ker_pow_eq hu hn).mpr fun k ↦ ?_
  have hk : LinearMap.ker (s ^ k).mulVecLin = ⊥ :=
    LinearMap.ker_eq_bot.mpr (mulVec_injective_of_isUnit (hunit.pow k))
  rw [hs, hc.mul_pow, mulVecLin_mul, LinearMap.ker_comp_of_ker_eq_bot _ hk]

section Extension

variable {L : Type*} [Field L]

/-- **Unipotent classes have rational representatives**: a unipotent matrix over an extension of `K`
is conjugate to the image of a unipotent matrix over `K`. -/
theorem exists_isConj_map_of_isNilpotent_sub_one (f : K →+* L) {u : GL ι L}
    (hu : IsNilpotent (u.val - 1)) :
    ∃ v : GL ι K, IsNilpotent (v.val - 1) ∧ IsConj (GeneralLinearGroup.map f v) u := by
  let P := Module.End.jordanPartition (u.val - 1).mulVecLin ((isNilpotent_mulVecLin_iff _).mpr hu)
  -- `P` is a partition of the cardinality of `ι`, which is the dimension of both spaces.
  obtain ⟨g, hg, h⟩ := Module.End.exists_jordanPartition_eq (K := K) (V := ι → K)
    ⟨P.parts, P.parts_pos, P.parts_sum.trans (by simp only [finrank_fintype_fun_eq_card])⟩
  have h : (Module.End.jordanPartition g hg).parts = P.parts := congrArg Nat.Partition.parts h
  have hM : IsNilpotent (LinearMap.toMatrix' g) := by
    rwa [← isNilpotent_mulVecLin_iff, LinearMap.mulVecLin_toMatrix']
  obtain ⟨v, hv⟩ := hM.isUnit_one_add
  have hv' : v.val - 1 = LinearMap.toMatrix' g := by rw [hv, add_sub_cancel_left]
  have hw : (GeneralLinearGroup.map f v).val - 1 = (LinearMap.toMatrix' g).map f := by
    rw [← hv', ← RingHom.mapMatrix_apply, map_sub, map_one]
    exact congrArg (· - 1) (Matrix.ext fun i j ↦ GeneralLinearGroup.map_apply f i j v)
  refine ⟨v, hv' ▸ hM, (isConj_iff_finrank_ker_pow_eq ?_ hu).mpr fun k ↦ ?_⟩
  · rw [hw]
    exact hM.map f.mapMatrix
  · have hk : (LinearMap.toMatrix' g).map f ^ k = (LinearMap.toMatrix' g ^ k).map f :=
      (map_pow f.mapMatrix _ k).symm
    rw [hw, hk, finrank_ker_mulVecLin_map, mulVecLin_pow, LinearMap.mulVecLin_toMatrix',
      mulVecLin_pow,
      Module.End.finrank_ker_pow_eq_sum_jordanPartition g hg, h,
      Module.End.finrank_ker_pow_eq_sum_jordanPartition _ ((isNilpotent_mulVecLin_iff _).mpr hu)]

end Extension

end Matrix.GeneralLinearGroup
