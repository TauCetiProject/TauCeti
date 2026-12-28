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

For a non-real embedding, stability under the maximal order identifies a period lattice
with a scaled fractional ideal. This lets ideal-class arguments act on CM lattices through
the membership criterion in `isIdealLattice_iff`, and `TauCeti.NumberField.IsIdealLattice.smul_le`
turns an inclusion `𝔟 A ≤ B` of ideals into the inclusion `(y / x) ι(z) Λ_L ≤ Λ_M`, `z ∈ 𝔟`, of
the lattices `Λ_L = x ι(A)` and `Λ_M = y ι(B)`.

## Provenance

Extracted from the Chowla–Selberg conjugate lattice argument, based on [ShortProof],
`grh/src/Lib/CM/ChowlaSelberg.lean` (lsernau/grh-lean, 72fead1, Apache 2.0,
Copyright 2026 Anthropic, PBC).
-/

public section

open NumberField PeriodPair TauCeti.GlobalNumberFields FractionalIdeal
open scoped nonZeroDivisors Pointwise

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
  have h0 := (maximalOrderFractionalIdealEquiv K).map_ne_zero_iff.mpr
    (NumberFieldOrder.ne_zero_of_coe_lattice_eq hI)
  refine ⟨Units.mk0 _ h0, c⁻¹, isIdealLattice_iff.mpr fun z ↦ ?_⟩
  have hz := Set.ext_iff.mp hI (c * z)
  simp only [SetLike.mem_coe, mul_mem_lattice_smul_iff, Set.mem_image] at hz
  simp only [hz, Units.val_mk0, mem_maximalOrderFractionalIdealEquiv,
    Units.val_inv_eq_inv_val, inv_mul_eq_iff_eq_mul₀ c.ne_zero]

omit [NumberField K] in
/-- If `Λ_L = x ι(A)`, `Λ_M = y ι(B)` and `𝔟 A ≤ B`, then multiplication by `(y / x) ι(z)`, for
`z ∈ 𝔟`, maps `Λ_L` into `Λ_M`. -/
theorem IsIdealLattice.smul_le {L M : PeriodPair} {A B 𝔟 : FractionalIdeal (𝓞 K)⁰ K} {x y : ℂ}
    (hL : IsIdealLattice ι L A x) (hM : IsIdealLattice ι M B y) (h : 𝔟 * A ≤ B) {z : K}
    (hz : z ∈ 𝔟) : (y / x * ι z) • L.lattice ≤ M.lattice := fun _ hw ↦ by
  obtain ⟨l, hl, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 hw
  obtain ⟨α, hα, rfl⟩ := (isIdealLattice_iff.mp hL l).1 hl
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  refine (isIdealLattice_iff.mp hM _).2 ⟨z * α, h (mul_mem_mul hz hα), ?_⟩
  simp only [map_mul, smul_eq_mul]
  field_simp

end TauCeti.NumberField
