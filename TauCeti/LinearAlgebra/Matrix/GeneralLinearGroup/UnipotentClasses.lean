/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.RingTheory.Nilpotent.Defs
public import TauCeti.LinearAlgebra.End.JordanChain.Partition
import Mathlib.LinearAlgebra.Matrix.Diagonal
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.RingTheory.Nilpotent.Lemmas
import TauCeti.LinearAlgebra.End.JordanChain.Shift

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

/-- Conjugacy of invertible matrices is conjugacy of the endomorphisms of `u - 1` and `v - 1`. -/
private theorem isConj_iff_exists_linearEquiv (u v : GL ι K) :
    IsConj u v ↔ ∃ e : (ι → K) ≃ₗ[K] (ι → K),
      e.conj (u.val - 1).mulVecLin = (v.val - 1).mulVecLin := by
  have key (c : GL ι K) : (c * u * c⁻¹).val - 1 = c.val * ((u.val - 1) * c⁻¹.val) := by
    rw [sub_mul, mul_sub, one_mul, ← mul_assoc, ← Units.val_mul c c⁻¹, mul_inv_cancel,
      Units.val_one, Units.val_mul, Units.val_mul]
  rw [isConj_iff]
  constructor
  · rintro ⟨c, rfl⟩
    refine ⟨.ofLinearMap c.val.mulVecLin c⁻¹.val.mulVecLin ?_ ?_, ?_⟩
    · rw [← mulVecLin_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, mulVecLin_one]
    · rw [← mulVecLin_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, mulVecLin_one]
    · refine Eq.trans ?_ (congrArg mulVecLin (key c)).symm
      refine Eq.trans ?_ ((mulVecLin_mul _ _).trans
        (congrArg (c.val.mulVecLin ∘ₗ ·) (mulVecLin_mul _ _))).symm
      exact LinearMap.ext fun x ↦ rfl
  · rintro ⟨e, he⟩
    let c : GL ι K := ⟨LinearMap.toMatrix' e.toLinearMap, LinearMap.toMatrix' e.symm.toLinearMap,
      by rw [← LinearMap.toMatrix'_comp, e.comp_symm, LinearMap.toMatrix'_id],
      by rw [← LinearMap.toMatrix'_comp, e.symm_comp, LinearMap.toMatrix'_id]⟩
    refine ⟨c, Units.ext (sub_left_injective (b := 1) (mulVecLin_injective ?_))⟩
    have h₁ : c.val.mulVecLin = e.toLinearMap := LinearMap.mulVecLin_toMatrix' _
    have h₂ : c⁻¹.val.mulVecLin = e.symm.toLinearMap := LinearMap.mulVecLin_toMatrix' _
    change ((c * u * c⁻¹).val - 1).mulVecLin = (v.val - 1).mulVecLin
    rw [← he, key, mulVecLin_mul, mulVecLin_mul, h₁, h₂]
    rw [LinearEquiv.conj_apply, LinearMap.comp_assoc]

/-- **Unipotent matrices are conjugate exactly when the kernels of the powers of `u - 1` and `v - 1`
have the same dimensions.** -/
theorem isConj_iff_finrank_ker_pow_eq {u v : GL ι K} (hu : IsNilpotent (u.val - 1))
    (hv : IsNilpotent (v.val - 1)) :
    IsConj u v ↔ ∀ k, finrank K (LinearMap.ker ((u.val - 1) ^ k).mulVecLin) =
      finrank K (LinearMap.ker ((v.val - 1) ^ k).mulVecLin) := by
  rw [isConj_iff_exists_linearEquiv,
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
    rw [ConjClasses.mk_eq_mk_iff_isConj, isConj_iff_exists_linearEquiv,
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
  have hs : (u ^ q).val - 1 = (u.val - 1) * s := by
    rw [Units.val_pow_eq_pow_val, mul_geom_sum]
  have hc : Commute (u.val - 1) s := by
    refine Commute.sum_right _ _ _ fun i _ ↦ ?_
    exact ((Commute.refl u.val).pow_right i).sub_left (Commute.one_left _)
  have hn : IsNilpotent ((u ^ q).val - 1) := by
    rw [hs]
    exact hc.isNilpotent_mul_right hu
  have hunit : IsUnit s := by
    have hd : IsNilpotent (s - (q : Matrix ι ι K)) := by
      have h : s - (q : Matrix ι ι K) = ∑ i ∈ Finset.range q, (u.val ^ i - 1) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_one]
      rw [h]
      refine Commute.isNilpotent_sum (fun i _ ↦ ?_) fun i j _ _ ↦ ?_
      · rw [← mul_geom_sum]
        refine Commute.isNilpotent_mul_right ?_ hu
        exact Commute.sum_right _ _ _ fun j _ ↦
          ((Commute.refl u.val).pow_right j).sub_left (Commute.one_left _)
      · exact (((Commute.refl u.val).pow_pow i j).sub_left (Commute.one_left _)).sub_right
          (Commute.one_right _)
    have hq' : IsUnit (q : Matrix ι ι K) := by
      have := (IsUnit.mk0 (q : K) hq).map (algebraMap K (Matrix ι ι K))
      rwa [map_natCast] at this
    have := hd.isUnit_add_left_of_commute hq' (Nat.cast_commute q _).symm
    rwa [add_sub_cancel] at this
  refine (isConj_iff_finrank_ker_pow_eq hu hn).mpr fun k ↦ ?_
  have hk : LinearMap.ker (((u ^ q).val - 1) ^ k).mulVecLin =
      LinearMap.ker ((u.val - 1) ^ k).mulVecLin := by
    obtain ⟨t, ht⟩ := hunit.pow k
    rw [hs, hc.mul_pow, (hc.pow_pow k k).eq, ← ht, mulVecLin_mul]
    refine LinearMap.ker_comp_of_ker_eq_bot _ (LinearMap.ker_eq_bot'.mpr fun x hx ↦ ?_)
    have h := congrArg t⁻¹.val.mulVecLin hx
    rwa [map_zero, ← LinearMap.comp_apply, ← mulVecLin_mul, ← Units.val_mul, inv_mul_cancel,
      Units.val_one, mulVecLin_one, LinearMap.id_apply] at h
  rw [hk]

section Extension

variable {L : Type*} [Field L]

omit [DecidableEq ι] in
/-- A field homomorphism preserves the dimension of the kernel of a matrix. -/
private theorem finrank_ker_map (f : K →+* L) (M : Matrix ι ι K) :
    finrank L (LinearMap.ker (M.map f).mulVecLin) = finrank K (LinearMap.ker M.mulVecLin) := by
  classical
  have hr : (M.map f).rank = M.rank := by
    obtain ⟨S, T, D, rfl⟩ := Pivot.exists_list_transvec_mul_diagonal_mul_list_transvec M
    have hS : IsUnit (S.map TransvectionStruct.toMatrix).prod.det := by
      rw [TransvectionStruct.det_toMatrix_prod]
      exact isUnit_one
    have hT : IsUnit (T.map TransvectionStruct.toMatrix).prod.det := by
      rw [TransvectionStruct.det_toMatrix_prod]
      exact isUnit_one
    have hS' := hS.map f
    have hT' := hT.map f
    rw [RingHom.map_det, RingHom.mapMatrix_apply] at hS' hT'
    rw [Matrix.map_mul, Matrix.map_mul, rank_mul_eq_left_of_isUnit_det _ _ hT',
      rank_mul_eq_right_of_isUnit_det _ _ hS', rank_mul_eq_left_of_isUnit_det _ _ hT,
      rank_mul_eq_right_of_isUnit_det _ _ hS, diagonal_map f.map_zero, rank_diagonal,
      rank_diagonal]
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun i ↦ map_ne_zero f)
  have h₁ := LinearMap.finrank_range_add_finrank_ker (M.map f).mulVecLin
  have h₂ := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  rw [finrank_range_mulVecLin, finrank_fintype_fun_eq_card] at h₁ h₂
  omega

private theorem exists_jordanPartition_parts_eq {V : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {n : ℕ} (h : finrank K V = n) (μ : Nat.Partition n) :
    ∃ (g : End K V) (hg : IsNilpotent g), (g.jordanPartition hg).parts = μ.parts := by
  subst h
  obtain ⟨g, hg, h⟩ := Module.End.exists_jordanPartition_eq μ
  exact ⟨g, hg, congrArg Nat.Partition.parts h⟩

/-- **Unipotent classes have rational representatives**: a unipotent matrix over an extension of `K`
is conjugate to the image of a unipotent matrix over `K`. -/
theorem exists_isConj_map_of_isNilpotent_sub_one (f : K →+* L) {u : GL ι L}
    (hu : IsNilpotent (u.val - 1)) :
    ∃ v : GL ι K, IsNilpotent (v.val - 1) ∧ IsConj (GeneralLinearGroup.map f v) u := by
  obtain ⟨g, hg, h⟩ := exists_jordanPartition_parts_eq (K := K) (V := ι → K)
    (by simp only [finrank_fintype_fun_eq_card])
    (Module.End.jordanPartition (u.val - 1).mulVecLin ((isNilpotent_mulVecLin_iff _).mpr hu))
  have hM : IsNilpotent (LinearMap.toMatrix' g) := by
    rwa [← isNilpotent_mulVecLin_iff, LinearMap.mulVecLin_toMatrix']
  obtain ⟨v, hv⟩ := hM.isUnit_one_add
  have hv' : v.val - 1 = LinearMap.toMatrix' g := by rw [hv, add_sub_cancel_left]
  have hw : (GeneralLinearGroup.map f v).val - 1 = (LinearMap.toMatrix' g).map f := by
    rw [← hv']
    exact ((map_sub f.mapMatrix v.val 1).trans (by rw [map_one]; rfl)).symm
  refine ⟨v, hv' ▸ hM, (isConj_iff_finrank_ker_pow_eq ?_ hu).mpr fun k ↦ ?_⟩
  · rw [hw]
    exact hM.map f.mapMatrix
  · have hk : (LinearMap.toMatrix' g).map f ^ k = (LinearMap.toMatrix' g ^ k).map f :=
      (map_pow f.mapMatrix _ k).symm
    rw [hw, hk, finrank_ker_map, mulVecLin_pow, LinearMap.mulVecLin_toMatrix', mulVecLin_pow,
      Module.End.finrank_ker_pow_eq_sum_jordanPartition g hg, h,
      Module.End.finrank_ker_pow_eq_sum_jordanPartition _ ((isNilpotent_mulVecLin_iff _).mpr hu)]

end Extension

end Matrix.GeneralLinearGroup
