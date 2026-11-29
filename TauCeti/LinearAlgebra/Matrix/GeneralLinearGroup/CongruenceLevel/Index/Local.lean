/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.CongruenceLevel
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
import TauCeti.RingTheory.DiscreteValuationRing.Basic
import TauCeti.RingTheory.LocalRing.Basic
import TauCeti.RingTheory.LocalRing.Card
import TauCeti.RingTheory.LocalRing.Quotient
import TauCeti.RingTheory.LocalRing.ResidueField.Quotient

/-!
# Congruence subgroup indices over local rings

Let `A` be a commutative local ring with residue field of size `q`. Counting unimodular rows and
units of `A ⧸ I` gives the following indices for `I ≠ A` and finite `A ⧸ I`.

* `q² · [GL₂(A) : K₁(I)] = #(A ⧸ I)² · (q² - 1)`,
* `q · [GL₂(A) : K₀(I)] = #(A ⧸ I) · (q + 1)`, and
* `q · [K₀(I) : K₁(I)] = #(A ⧸ I) · (q - 1)`.

For a discrete valuation ring with finite residue field and `e ≥ 1`, where `#(A ⧸ 𝔭ᵉ) = qᵉ`,
these read
`[GL₂(A) : K₀(𝔭ᵉ)] = qᵉ⁻¹ (q + 1)`, `[GL₂(A) : K₁(𝔭ᵉ)] = q²ᵉ⁻² (q² - 1)` and
`[K₀(𝔭ᵉ) : K₁(𝔭ᵉ)] = qᵉ⁻¹ (q - 1)`.

The projective line of `A ⧸ I` is not the projective line of a field with `#(A ⧸ I)` elements:
`ℙ¹(ℤ/4)` has six points, the four `(1 : t)` together with `(0 : 1)` and `(2 : 1)`, and the
formula for `K₀` gives `[GL₂(ℤ₂) : K₀(4)] = 6`, not five.

## Main results

* `TauCeti.GL2K1.card_residueField_sq_mul_index`, `TauCeti.GL2K0.card_residueField_mul_index`,
  `TauCeti.GL2K1.card_residueField_mul_relIndex`: the three indices over a local ring.
* `TauCeti.GL2K0.index_maximalIdeal_pow`, `TauCeti.GL2K1.index_maximalIdeal_pow`,
  `TauCeti.GL2K1.relIndex_maximalIdeal_pow`: the indices at `𝔭ᵉ` over a discrete valuation ring.

## References

* J. Voight, *Quaternion Algebras*, GTM 288, Lemma 26.4.1 and 26.4.3 (pp. 438–440), for the
  projective line of a commutative ring and `#ℙ¹(O_v ⧸ 𝔭_v^e) = q_v^e + q_v^{e-1}`.
-/

public section

namespace TauCeti

variable {A : Type*} [CommRing A] (I : Ideal A)

/-! ### The indices over a local ring with finite quotient -/

section IsLocalRing

variable [IsLocalRing A]

open _root_.IsLocalRing

variable [Finite (A ⧸ I)] {I}

/-- **The index of `K₁(I)`** over a local ring with finite quotient `A ⧸ I ≠ 0`:
`q² · [GL₂(A) : K₁(I)] = #(A ⧸ I)² · (q² - 1)`, where `q` is the size of the residue field. -/
theorem GL2K1.card_residueField_sq_mul_index (hI : I ≠ ⊤) :
    Nat.card (ResidueField A) ^ 2 * (GL2K1 I).index =
      Nat.card (A ⧸ I) ^ 2 * (Nat.card (ResidueField A) ^ 2 - 1) := by
  have := isLocalRing_quotient hI
  have hq := card_residueField_of_surjective (Ideal.Quotient.mk_surjective (I := I))
  rw [Subgroup.index_eq_card,
    ← Nat.card_congr (QuotientGroup.quotientRightRelEquivQuotientLeftRel _),
    Nat.card_congr (GL2K1.rightCosetEquiv I (hasStableRangeLE_one_of_isLocalRing (A ⧸ I))), ← hq]
  exact TauCeti.IsLocalRing.card_residueField_pow_mul_card_isUnimodular (A ⧸ I) (Fin 2)

/-- **The index of `K₁(I)` in `K₀(I)`** over a local ring with finite quotient `A ⧸ I ≠ 0`:
`q · [K₀(I) : K₁(I)] = #(A ⧸ I) · (q - 1)`, the number of units of `A ⧸ I` multiplied by `q`. -/
theorem GL2K1.card_residueField_mul_relIndex (hI : I ≠ ⊤) :
    Nat.card (ResidueField A) * (GL2K1 I).relIndex (GL2K0 I) =
      Nat.card (A ⧸ I) * (Nat.card (ResidueField A) - 1) := by
  have := isLocalRing_quotient hI
  have hq := card_residueField_of_surjective (Ideal.Quotient.mk_surjective (I := I))
  rw [GL2K1.relIndex_GL2K0_eq_card_units, ← hq]
  exact TauCeti.IsLocalRing.card_residueField_mul_card_units (A ⧸ I)

/-- **The index of `K₀(I)`** over a local ring with finite quotient `A ⧸ I ≠ 0`:
`q · [GL₂(A) : K₀(I)] = #(A ⧸ I) · (q + 1)`, where `q` is the size of the residue field. -/
theorem GL2K0.card_residueField_mul_index (hI : I ≠ ⊤) :
    Nat.card (ResidueField A) * (GL2K0 I).index =
      Nat.card (A ⧸ I) * (Nat.card (ResidueField A) + 1) := by
  have := isLocalRing_quotient hI
  have hq := card_residueField_of_surjective (Ideal.Quotient.mk_surjective (I := I))
  have : Finite (ResidueField (A ⧸ I)) := Finite.of_surjective _ residue_surjective
  have hq2 : 2 ≤ Nat.card (ResidueField A) := hq ▸ Finite.one_lt_card
  have hR : 0 < Nat.card (A ⧸ I) := Nat.card_pos
  have h1 := GL2K1.card_residueField_sq_mul_index hI
  have h2 := GL2K1.card_residueField_mul_relIndex hI
  rw [← Subgroup.relIndex_mul_index (GL2K1.le_GL2K0 I)] at h1
  set q := Nat.card (ResidueField A)
  -- Multiply the claim by `#(A ⧸ I) · (q - 1) = q · [K₀(I) : K₁(I)]` and compare with `h1`.
  refine Nat.eq_of_mul_eq_mul_right (Nat.mul_pos hR (by omega) : 0 < Nat.card (A ⧸ I) * (q - 1)) ?_
  have hsq : q ^ 2 - 1 = (q + 1) * (q - 1) := by simpa using Nat.sq_sub_sq q 1
  calc q * (GL2K0 I).index * (Nat.card (A ⧸ I) * (q - 1))
      = q ^ 2 * ((GL2K1 I).relIndex (GL2K0 I) * (GL2K0 I).index) := by rw [← h2]; ring
    _ = Nat.card (A ⧸ I) * (q + 1) * (Nat.card (A ⧸ I) * (q - 1)) := by rw [h1, hsq]; ring

end IsLocalRing

/-! ### The levels `K₀(𝔭ᵉ)` and `K₁(𝔭ᵉ)` of a discrete valuation ring -/

section IsDiscreteValuationRing

open _root_.IsLocalRing

variable [IsDomain A] [IsDiscreteValuationRing A] [Finite (ResidueField A)] {e : ℕ}

/-- Cancelling `q > 0` from `q · x = qᵉ · c` with `e ≥ 1`: the step shared by the three indices at
`𝔭ᵉ`, where `#(A ⧸ 𝔭ᵉ) = qᵉ`. -/
private theorem eq_pow_sub_one_mul_of_mul_eq {q x c : ℕ} (hq : 0 < q) (he : e ≠ 0)
    (h : q * x = q ^ e * c) : x = q ^ (e - 1) * c := by
  refine Nat.eq_of_mul_eq_mul_left hq ?_
  rw [h, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr he)]

/-- **`[GL₂(A) : K₀(𝔭ᵉ)] = qᵉ⁻¹ (q + 1)`** for a discrete valuation ring with finite residue field
of size `q` and `e ≥ 1`. -/
theorem GL2K0.index_maximalIdeal_pow (he : e ≠ 0) :
    (GL2K0 (maximalIdeal A ^ e)).index =
      Nat.card (ResidueField A) ^ (e - 1) * (Nat.card (ResidueField A) + 1) := by
  have h := GL2K0.card_residueField_mul_index (IsLocalRing.maximalIdeal_pow_ne_top (R := A) he)
  rw [TauCeti.IsDiscreteValuationRing.natCard_quotient_maximalIdeal_pow] at h
  exact eq_pow_sub_one_mul_of_mul_eq Nat.card_pos he h

/-- **`[GL₂(A) : K₁(𝔭ᵉ)] = q²ᵉ⁻² (q² - 1)`** for a discrete valuation ring with finite residue
field of size `q` and `e ≥ 1`. -/
theorem GL2K1.index_maximalIdeal_pow (he : e ≠ 0) :
    (GL2K1 (maximalIdeal A ^ e)).index =
      Nat.card (ResidueField A) ^ (2 * e - 2) * (Nat.card (ResidueField A) ^ 2 - 1) := by
  have h := GL2K1.card_residueField_sq_mul_index (IsLocalRing.maximalIdeal_pow_ne_top (R := A) he)
  rw [TauCeti.IsDiscreteValuationRing.natCard_quotient_maximalIdeal_pow, ← pow_mul, mul_comm e,
    pow_mul] at h
  rw [show 2 * e - 2 = 2 * (e - 1) by omega, pow_mul]
  exact eq_pow_sub_one_mul_of_mul_eq (pow_pos Nat.card_pos 2) he h

/-- **`[K₀(𝔭ᵉ) : K₁(𝔭ᵉ)] = qᵉ⁻¹ (q - 1)`**, the number of units of `A ⧸ 𝔭ᵉ`, for a discrete
valuation ring with finite residue field of size `q` and `e ≥ 1`. -/
theorem GL2K1.relIndex_maximalIdeal_pow (he : e ≠ 0) :
    (GL2K1 (maximalIdeal A ^ e)).relIndex (GL2K0 (maximalIdeal A ^ e)) =
      Nat.card (ResidueField A) ^ (e - 1) * (Nat.card (ResidueField A) - 1) := by
  have h := GL2K1.card_residueField_mul_relIndex (IsLocalRing.maximalIdeal_pow_ne_top (R := A) he)
  rw [TauCeti.IsDiscreteValuationRing.natCard_quotient_maximalIdeal_pow] at h
  exact eq_pow_sub_one_mul_of_mul_eq Nat.card_pos he h

end IsDiscreteValuationRing

end TauCeti
