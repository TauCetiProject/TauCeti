/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Index
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.Triangular
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-!
# Finite index of parahoric subgroups

Reduction modulo an ideal with finite quotient makes the block parahoric subgroup finite index.
In particular, finiteness of the residue field, not of the local ring, suffices to sum over its
cosets. For any monotone labelling, the index of its parahoric subgroup times the relative index
of the lower Iwahori in its Levi subgroup is at most the index of the lower Iwahori.
-/

public section

namespace TauCeti

/-- The parahoric attached to a finite quotient ring has finite index. -/
instance {ι A α : Type*} [Fintype ι] [DecidableEq ι] [CommRing A] [LinearOrder α]
    (τ : ι → α) (I : Ideal A) [Finite (A ⧸ I)] : (parahoricSubgroup τ I).FiniteIndex := by
  have h : parahoricSubgroup τ I =
      (blockTriangularGroup (A ⧸ I) (OrderDual.toDual ∘ τ)).comap
        (Matrix.GeneralLinearGroup.map (Ideal.Quotient.mk I)) := by
    ext g
    simp [Matrix.BlockTriangular, Ideal.Quotient.eq_zero_iff_mem]
  rw [h]
  infer_instance

private theorem index_parahoricSubgroup_eq_zero_of_infinite {ι A α : Type*}
    [Fintype ι] [DecidableEq ι] [CommRing A] [LinearOrder α]
    {τ : ι → α} {I : Ideal A} [Infinite (A ⧸ I)] {i j : ι} (hij : τ i < τ j) :
    (parahoricSubgroup τ I).index = 0 := by
  have hne : i ≠ j := fun h ↦ hij.ne (congrArg τ h)
  let tr (a : A) : GL ι A :=
    Matrix.SpecialLinearGroup.toGL (Matrix.SpecialLinearGroup.transvection hne a)
  have htr_mul (a b : A) : ((tr a)⁻¹ * tr b : GL ι A).val = Matrix.transvection i j (b - a) := by
    have hinv : (tr a)⁻¹ = tr (-a) := inv_eq_of_mul_eq_one_right <| by
      apply Units.ext
      simpa [tr, Matrix.SpecialLinearGroup.toGL, Matrix.SpecialLinearGroup.transvection] using
        Matrix.transvection_mul_transvection_same i j hne a (-a)
    rw [hinv, Units.val_mul]
    simpa [tr, Matrix.SpecialLinearGroup.toGL, Matrix.SpecialLinearGroup.transvection,
      sub_eq_add_neg, add_comm] using Matrix.transvection_mul_transvection_same i j hne (-a) b
  have hmem_iff (a b : A) : (tr a)⁻¹ * tr b ∈ parahoricSubgroup τ I ↔ a - b ∈ I := by
    rw [mem_parahoricSubgroup]
    constructor
    · intro h
      have hij' := h i j hij
      rw [htr_mul, Matrix.transvection, Matrix.add_apply, Matrix.one_apply_ne hne, zero_add,
        Matrix.single_apply_same] at hij'
      simpa using I.neg_mem hij'
    · intro hab r s hrs
      rw [htr_mul, Matrix.transvection, Matrix.add_apply,
        Matrix.one_apply_ne (fun h ↦ hrs.ne (congrArg τ h)), zero_add, Matrix.single_apply]
      split_ifs
      · simpa using I.neg_mem hab
      · exact I.zero_mem
  let f : A ⧸ I → GL ι A ⧸ parahoricSubgroup τ I :=
    Quotient.lift (fun a ↦ QuotientGroup.mk (tr a)) fun a b hab ↦
      QuotientGroup.eq.mpr ((hmem_iff a b).mpr (by simpa [Submodule.quotientRel_def] using hab))
  have hinj : Function.Injective f := fun x y hxy ↦ by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact Ideal.Quotient.eq.mpr ((hmem_iff a b).mp (QuotientGroup.eq.mp hxy))
  have : Infinite (GL ι A ⧸ parahoricSubgroup τ I) := Infinite.of_injective f hinj
  rw [Subgroup.index, Nat.card_eq_zero_of_infinite]

/-- For a monotone labelling `τ` and an ideal `I`, the index of the parahoric subgroup of `τ`
times the relative index of the lower Iwahori in the Levi subgroup of `τ` is at most the index
of the lower Iwahori. -/
theorem index_parahoricSubgroup_mul_relIndex_leviSubgroup_le {ι A α : Type*}
    [Fintype ι] [LinearOrder ι] [CommRing A] [LinearOrder α]
    {τ : ι → α} (hτ : Monotone τ) (I : Ideal A) :
    (parahoricSubgroup τ I).index *
        (parahoricSubgroup (id : ι → ι) I).relIndex (leviSubgroup τ A) ≤
      (parahoricSubgroup (id : ι → ι) I).index := by
  by_cases hfin : Finite (A ⧸ I)
  · have hlevi : leviSubgroup τ A ≤ parahoricSubgroup τ I := fun g hg ↦
      (mem_parahoricSubgroup τ I).mpr fun i j hij ↦ by
        rw [(mem_leviSubgroup τ).mp hg i j hij.ne]
        exact I.zero_mem
    have hle : parahoricSubgroup (id : ι → ι) I ≤ parahoricSubgroup τ I := fun g hg ↦
      (mem_parahoricSubgroup τ I).mpr fun i j hij ↦
        (mem_parahoricSubgroup (id : ι → ι) I).mp hg i j (hτ.reflect_lt hij)
    calc
      (parahoricSubgroup τ I).index *
          (parahoricSubgroup (id : ι → ι) I).relIndex (leviSubgroup τ A) ≤
          (parahoricSubgroup τ I).index *
            (parahoricSubgroup (id : ι → ι) I).relIndex (parahoricSubgroup τ I) := by
        gcongr
        exact Subgroup.relIndex_le_of_le_right hlevi Subgroup.index_ne_zero_of_finite
      _ = (parahoricSubgroup (id : ι → ι) I).index := by
        rw [mul_comm, Subgroup.relIndex_mul_index hle]
  · have : Infinite (A ⧸ I) := not_finite_iff_infinite.mp hfin
    by_cases hlt : ∃ i j : ι, τ i < τ j
    · obtain ⟨i, j, hij⟩ := hlt
      simp [index_parahoricSubgroup_eq_zero_of_infinite hij]
    · push Not at hlt
      have hpar : parahoricSubgroup τ I = ⊤ := by
        ext g
        simp only [Subgroup.mem_top, iff_true, mem_parahoricSubgroup]
        exact fun i j hij ↦ absurd hij (hlt i j).not_gt
      have hlev : leviSubgroup τ A = ⊤ := by
        ext g
        simp only [Subgroup.mem_top, iff_true, mem_leviSubgroup]
        exact fun i j hne ↦ absurd (le_antisymm (hlt j i) (hlt i j)) hne
      rw [hpar, hlev, Subgroup.index_top, one_mul, Subgroup.relIndex_top_right]

end TauCeti
