/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Elliptic.CMLattice.Ideal
public import TauCeti.NumberTheory.Multiquadratic.Quadratic.SquareIdealRepresentative
public import TauCeti.NumberTheory.QuadraticOrder.Maximal

/-!
# Normalized square ideals for CM lattices

Prime discriminant makes every ideal class a square. Scaling the resulting ideal square by
its inverse norm leaves the same complex factor Ω in the area formula and the period Ω N(𝔠).

## Provenance

Adapted from [ShortProof], `New.CMLattice.complex_multiplication_theta` in
`Lib/CM/ChowlaSelberg.lean` (lsernau/grh-lean, 72fead1, Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

@[expose] public section

open NumberField QuadraticAlgebra TauCeti TauCeti.QuadraticOrder
open scoped nonZeroDivisors Real

namespace PeriodPair

local notation "Kcm(" d ")" => QuadraticAlgebra ℚ ((-d : ℤ) : ℚ) 0

/-- The complex embedding used for the CM lattice of discriminant `-d`. -/
noncomputable abbrev cmEmbedding (d : ℕ) : Kcm(d) →+* ℂ :=
  (complexEmbedding (Int.cast_nonpos.mpr (Int.neg_nonpos_of_nonneg (Nat.cast_nonneg d)))).toRingHom

/-- Evaluation of the CM embedding agrees with the standard quadratic embedding. -/
theorem cmEmbedding_apply (d : ℕ) (x : Kcm(d)) :
    cmEmbedding d x =
      complexEmbedding (Int.cast_nonpos.mpr (Int.neg_nonpos_of_nonneg (Nat.cast_nonneg d))) x :=
  (rfl)

/-- A lattice stable under the CM generator for prime d has a normalized square ideal
representative. Its area determines the norm of the scaling factor. -/
theorem exists_cm_square_of_cmOmega_mul_mem {d : ℕ} [NeZero d] (hp : Nat.Prime d) {L : PeriodPair}
    (hmul : ∀ l ∈ L.lattice, cmOmega d * l ∈ L.lattice) :
    (∀ a : 𝓞 Kcm(d), cmEmbedding d (a : Kcm(d)) ∈ L.lattice.leftOrder) ∧
    ∃ (Ω : ℂˣ) (𝔠 : (Ideal (𝓞 Kcm(d)))⁰),
      (∀ z : ℂ, z ∈ L.lattice ↔ ∃ a ∈ 𝔠.val ^ 2,
        (Ω : ℂ) * cmEmbedding d ((a : Kcm(d)) / 𝔠.val.absNorm) = z) ∧
      (Ω : ℂ) * 𝔠.val.absNorm ∈ L.lattice ∧
      ZLattice.covolume L.lattice = ‖(Ω : ℂ)‖ ^ 2 * √(d : ℝ) / 2 := by
  let K := Kcm(d)
  have hD0 : (-d : ℤ) ≤ 0 := Int.neg_nonpos_of_nonneg (Nat.cast_nonneg d)
  let φ := cmEmbedding d
  have hd := mod_four_eq_three_of_cmOmega_mul_mem hmul
  let hD : (-d : ℤ) % 4 = 0 ∨ (-d : ℤ) % 4 = 1 := Or.inr (by omega)
  have hprimeDiscr_neg : TauCeti.Multiquadratic.IsPrimeDiscriminant (-d : ℤ) := by
    rw [← TauCeti.Multiquadratic.oddPrimeDiscriminant_of_mod_four_eq_three hd]
    exact TauCeti.Multiquadratic.isPrimeDiscriminant_oddPrimeDiscriminant hp
      (hp.odd_of_ne_two (by omega))
  have hfund : Int.IsFundamentalDiscr (-d : ℤ) := hprimeDiscr_neg.isFundamentalDiscr
  have hleft := leftOrder_eq_complexOrder_of_cmOmega_mul_mem hp.squarefree hmul hD
  have hdiscr : NumberField.discr K = (-d : ℤ) :=
    QuadraticAlgebra.discr_eq_iff_isFundamentalDiscr.mpr hfund
  refine ⟨fun a ↦ ?_, ?_⟩
  · rw [hleft]
    simpa only [hdiscr] using apply_coe_mem_complexOrder
      (QuadraticAlgebra.finrank_eq_two _ _) (hdiscr.le.trans hD0) φ a
  have hprimeDiscr : TauCeti.Multiquadratic.IsPrimeDiscriminant (NumberField.discr K) :=
    hdiscr.symm ▸ hprimeDiscr_neg
  obtain ⟨𝔞, c, -, hc⟩ :=
    BinaryQuadraticForm.exists_lattice_eq_map_mulLeft_complexFractionalIdeal d hD hleft
  let I := fractionalIdealUnitsEquivOfIsFundamentalDiscr hfund 𝔞
  have : IsTotallyComplex K := QuadraticAlgebra.isTotallyComplex_iff.mpr
    (by exact_mod_cast lt_of_le_of_ne hD0 hfund.ne_zero)
  simpa only [hdiscr, Int.cast_neg, Int.cast_natCast, abs_neg, Nat.abs_cast]
    using TauCeti.Multiquadratic.exists_normalized_square_of_isPrimeDiscriminant
      (L := L.lattice) (QuadraticAlgebra.finrank_eq_two _ _) hprimeDiscr φ c I (by
        rw [hc, Submodule.map_coe, complexFractionalIdeal_def, Submodule.map_coe, Set.image_image]
        -- Both images use y ↦ c * φ y. Only the coefficient rings of the ideals differ.
        congr 1
        ext y
        exact (mem_fractionalIdealUnitsEquivOfIsFundamentalDiscr hfund).symm)

end PeriodPair
