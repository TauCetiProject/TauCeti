/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.IntegralLattice.PosDef.ShortVectors
public import TauCeti.NumberTheory.NumberField.Global.Orders.Basic

/-!
# Index bounds for spans over number-field orders

Choose a rational basis of the field contained in the order. Its products with a field basis
of the ambient space form a rational basis of that space. When the products lie in a positive
definite integral lattice, Hadamard's inequality bounds the relative index of the order span
in terms of their lengths.
-/

public section

open Module

namespace TauCeti.GlobalNumberFields.NumberFieldOrder

variable {E V : Type*} [Field E] [NumberField E] [AddCommGroup V] [Module E V]
  [Module ℚ V] {L : IntegralLattice V}

/-- The relative index of the order span of an `E`-basis is controlled by the squared lengths
of the products with a rational basis in the order. Taking the integral span of these
products can only increase the index. -/
theorem relIndex_span_sq_le_pow (O : NumberFieldOrder E) (hL : L.IsPosDef)
    {ι κ : Type*} (w : Basis ι ℚ E) (hw : ∀ i, w i ∈ O.toSubalgebra)
    (b : Basis κ E V) (hb : ∀ i j, w i • b j ∈ L.carrier) {C : ℚ}
    (hC : ∀ i j, L.norm (w i • b j) ≤ C) :
    let S := (Submodule.span O.toSubalgebra (Set.range b)).toAddSubgroup
    0 < S.relIndex L.carrier.toAddSubgroup ∧
      (S.relIndex L.carrier.toAddSubgroup : ℚ) ^ 2 ≤ C ^ finrank ℚ V := by
  let c := w.smulTower b
  have := L.finiteDimensional
  let := FiniteDimensional.fintypeBasisIndex c
  let M := Submodule.span ℤ (Set.range c)
  let S := Submodule.span O.toSubalgebra (Set.range b)
  have hle : M ≤ S.restrictScalars ℤ := by
    refine Submodule.span_le.mpr (Set.range_subset_iff.mpr fun ij ↦ ?_)
    rw [SetLike.mem_coe, Submodule.restrictScalars_mem, Basis.smulTower_apply]
    exact S.smul_mem (⟨w ij.1, hw ij.1⟩ : O.toSubalgebra)
      (Submodule.subset_span (Set.mem_range_self ij.2))
  have hsub : M.toAddSubgroup ≤ S.toAddSubgroup := by
    simpa only [← Submodule.toIntSubmodule_toAddSubgroup, AddSubgroup.toIntSubmodule_toAddSubgroup]
      using Submodule.toAddSubgroup_mono hle
  have : M.IsFullLattice ℚ := c.isFullLattice_span_range
  have hm : M.toAddSubgroup.relIndex L.carrier.toAddSubgroup ≠ 0 :=
    Submodule.IsFullLattice.relIndex_ne_zero
  refine ⟨Nat.pos_of_ne_zero (fun hz ↦ hm (AddSubgroup.relIndex_eq_zero_of_le_left hsub hz)), ?_⟩
  have hc (ij) : c ij ∈ L.carrier := by rw [Basis.smulTower_apply]; exact hb _ _
  refine le_trans (pow_le_pow_left₀ (by positivity)
    (Nat.cast_le.mpr (AddSubgroup.relIndex_le_of_le_left hsub hm)) 2)
    ((hL.relIndex_span_sq_le_prod_norm c hc).trans ?_)
  rw [finrank_eq_card_basis c, ← Finset.card_univ, ← Finset.prod_const]
  refine Finset.prod_le_prod₀ (fun ij _ ↦ ?_) fun ij _ ↦ ?_
  · rw [IntegralLattice.norm_apply]
    exact hL.nonneg _
  rw [Basis.smulTower_apply]
  exact hC _ _

end TauCeti.GlobalNumberFields.NumberFieldOrder
