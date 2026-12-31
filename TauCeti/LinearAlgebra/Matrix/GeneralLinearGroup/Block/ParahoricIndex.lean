/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Index
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.Triangular
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Transvection

/-!
# Index of parahoric subgroups

Reduction modulo an ideal with finite quotient makes the block parahoric subgroup finite index.
In particular, finiteness of the residue field, not of the local ring, suffices to sum over its
cosets. Conversely, when the quotient `A ⧸ I` is infinite and `τ` takes at least two distinct
values, the parahoric subgroup has infinite index (`index_parahoricSubgroup_eq_zero_of_infinite`).
For any refinement `σ` of `τ`, the index of `parahoricSubgroup τ I` times the relative index of
`parahoricSubgroup σ I` in `leviSubgroup τ A` is at most the index of `parahoricSubgroup σ I`
(`index_parahoricSubgroup_mul_relIndex_leviSubgroup_le`).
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

/-- If `A ⧸ I` is infinite and `τ i < τ j`, the parahoric subgroup `parahoricSubgroup τ I` has
infinite index (so `Subgroup.index` is `0`). -/
theorem index_parahoricSubgroup_eq_zero_of_infinite {ι A α : Type*}
    [Fintype ι] [DecidableEq ι] [CommRing A] [LinearOrder α]
    {τ : ι → α} {I : Ideal A} [Infinite (A ⧸ I)] {i j : ι} (hij : τ i < τ j) :
    (parahoricSubgroup τ I).index = 0 := by
  have hne : i ≠ j := fun h ↦ hij.ne (congrArg τ h)
  have hmem_iff (a b : A) :
      (transvectionUnit hne a)⁻¹ * transvectionUnit hne b ∈ parahoricSubgroup τ I ↔ a - b ∈ I := by
    rw [transvectionUnit_inv, ← transvectionUnit_add, neg_add_eq_sub, mem_parahoricSubgroup]
    constructor
    · intro h
      have hij' := h i j hij
      rw [coe_transvectionUnit_apply_same] at hij'
      simpa using I.neg_mem hij'
    · intro hab r s hrs
      rw [coe_transvectionUnit_apply_of_ne hne (fun h ↦ hrs.ne (congrArg τ h))]
      split_ifs
      · simpa using I.neg_mem hab
      · exact I.zero_mem
  let f : A ⧸ I → GL ι A ⧸ parahoricSubgroup τ I :=
    Quotient.lift (fun a ↦ QuotientGroup.mk (transvectionUnit hne a)) fun a b hab ↦
      QuotientGroup.eq.mpr ((hmem_iff a b).mpr (by simpa [Submodule.quotientRel_def] using hab))
  have hinj : Function.Injective f := fun x y hxy ↦ by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact Ideal.Quotient.eq.mpr ((hmem_iff a b).mp (QuotientGroup.eq.mp hxy))
  have : Infinite (GL ι A ⧸ parahoricSubgroup τ I) := Infinite.of_injective f hinj
  rw [Subgroup.index, Nat.card_eq_zero_of_infinite]

/-- For a labelling `σ` refining `τ` (every `τ i < τ j` implies `σ i < σ j`) and an ideal `I`,
the index of `parahoricSubgroup τ I` times the relative index of `parahoricSubgroup σ I` in
`leviSubgroup τ A` is at most the index of `parahoricSubgroup σ I`. -/
theorem index_parahoricSubgroup_mul_relIndex_leviSubgroup_le {ι A α β : Type*}
    [Fintype ι] [DecidableEq ι] [CommRing A] [LinearOrder α] [LinearOrder β]
    {τ : ι → α} {σ : ι → β} (h : ∀ i j, τ i < τ j → σ i < σ j) (I : Ideal A) :
    (parahoricSubgroup τ I).index *
        (parahoricSubgroup σ I).relIndex (leviSubgroup τ A) ≤
      (parahoricSubgroup σ I).index := by
  by_cases hfin : Finite (A ⧸ I)
  · calc
      (parahoricSubgroup τ I).index *
          (parahoricSubgroup σ I).relIndex (leviSubgroup τ A) ≤
          (parahoricSubgroup τ I).index *
            (parahoricSubgroup σ I).relIndex (parahoricSubgroup τ I) := by
        gcongr
        exact Subgroup.relIndex_le_of_le_right (leviSubgroup_le_parahoricSubgroup τ I)
          Subgroup.index_ne_zero_of_finite
      _ = (parahoricSubgroup σ I).index := by
        rw [mul_comm, Subgroup.relIndex_mul_index (parahoricSubgroup_le_of_lt_imp_lt h I)]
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
