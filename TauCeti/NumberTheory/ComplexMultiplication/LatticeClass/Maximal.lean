/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ComplexMultiplication.LatticeClass
public import TauCeti.NumberTheory.NumberField.Global.Orders.Maximal

/-!
# Period lattices stable under the maximal order

## Provenance

Extracted from the Chowla–Selberg conjugate lattice argument, based on [ShortProof],
`grh/src/Lib/CM/ChowlaSelberg.lean` (lsernau/grh-lean, 72fead1, Apache 2.0,
Copyright 2026 Anthropic, PBC).
-/

@[expose] public section

open NumberField PeriodPair TauCeti.GlobalNumberFields FractionalIdeal
open scoped nonZeroDivisors

namespace TauCeti.NumberField

variable {K : Type*} [Field K] [NumberField K] {ι : K →+* ℂ}

/-- The lattice of `L` is `c ι(I)`. -/
def IsIdealLattice (ι : K →+* ℂ) (L : PeriodPair) (I : FractionalIdeal (𝓞 K)⁰ K)
    (c : ℂ) : Prop := ∀ z, z ∈ L.lattice ↔ ∃ y ∈ I, c * ι y = z

omit [NumberField K] in
/-- Membership in the scaled ideal is witnessed by a preimage in the ideal. -/
theorem isIdealLattice_iff {L : PeriodPair} {I : FractionalIdeal (𝓞 K)⁰ K} {c : ℂ} :
    IsIdealLattice ι L I c ↔ ∀ z, z ∈ L.lattice ↔ ∃ y ∈ I, c * ι y = z := Iff.rfl

/-- A lattice stable under `ι(𝓞 K)`, for a non-real `ι`, is `c ι(I)` for a fractional ideal `I`. -/
theorem exists_isIdealLattice (hι : ¬ ComplexEmbedding.IsReal ι) {L : PeriodPair}
    (hL : ∀ y : 𝓞 K, ∀ l ∈ L.lattice, ι y * l ∈ L.lattice) :
    ∃ (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (c : ℂˣ), IsIdealLattice ι L I c := by
  obtain ⟨I, c, hI⟩ := NumberFieldOrder.exists_lattice_smul_eq_image
    (O := maximalNumberFieldOrder K) hι (L := L) (by
      rintro _ ⟨x, hx, rfl⟩
      exact Submodule.mem_leftOrder_iff.mpr fun l hl ↦ hL ⟨x, by simpa using hx⟩ l hl)
  rw [lattice_smul, Submodule.map_coe] at hI
  have hmem : ∀ z, z ∈ L.lattice ↔
      ∃ y ∈ maximalOrderFractionalIdealEquiv K I, ((c⁻¹ : ℂˣ) : ℂ) * ι y = z := fun z ↦ by
    have := Set.ext_iff.1 hI (c * z)
    simp only [Set.mem_image, SetLike.mem_coe, LinearMap.mulLeft_apply,
      mul_right_inj' c.ne_zero, exists_eq_right] at this
    simp only [this, mem_maximalOrderFractionalIdealEquiv]
    exact exists_congr fun _ ↦ and_congr_right' (by
      rw [Units.val_inv_eq_inv_val, inv_mul_eq_iff_eq_mul₀ c.ne_zero])
  have h0 : maximalOrderFractionalIdealEquiv K I ≠ 0 := fun h0 ↦ by
    obtain ⟨y, hy, e⟩ := (hmem _).1 L.ω₁_mem_lattice
    rw [h0, mem_zero_iff] at hy
    exact L.ω₁_ne_zero (by rw [← e, hy, map_zero, mul_zero])
  exact ⟨Units.mk0 _ h0, c⁻¹, hmem⟩

end TauCeti.NumberField
