/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.IntegralLattice.AntipodalPairs.ModTwo
public import TauCeti.LinearAlgebra.IntegralLattice.Rank24.Leech.Minimum

/-!
# The coordinate frame of the Leech lattice

The Leech lattice `Λ ⊆ ℚ^(Fin 24)` contains the forty-eight vectors `±4 eᵢ`, of norm `8` for the
halved dot product. They are pairwise congruent modulo `2Λ`, because `2 eᵢ - 2 eⱼ` lies in `Λ`,
so they share one class of `Λ / 2Λ`, the *frame class* `TauCeti.leechFrameClass`. Conversely a
vector of norm `8` in that class is one of them: the minimum of `Λ` is `4`, so by
`TauCeti.IntegralLattice.eq_or_eq_neg_or_form_eq_zero_of_mk_eq` two congruent vectors of norm `8`
are equal, opposite or orthogonal, and a vector orthogonal to every `4 eᵢ` is zero. The
forty-eight vectors are the *coordinate frame* of `Λ`.

The isometries of `Λ` fixing the frame class are determined in
`TauCeti.Sporadic.Co0.reductionHom_apply_leechFrameClass_eq_iff`.

## Main declarations

* `TauCeti.leechFrameVector`: the vectors `4 eᵢ` of the Leech lattice.
* `TauCeti.leechFrameClass`: their common class in `Λ / 2Λ`.
* `TauCeti.mem_vectorsOfNorm_and_mk_eq_leechFrameClass_iff`: the vectors of norm `8` in the frame
  class are exactly the vectors `±4 eᵢ`.

## References

* J. H. Conway, *A group of order 8,315,553,613,086,720,000*, Bull. London Math. Soc. **1**
  (1969), 79–88.
* J. H. Conway and N. J. A. Sloane, *Sphere Packings, Lattices and Groups*, Chapter 10, §3.
* R. A. Wilson, *The Finite Simple Groups*, §5.4.
-/

public section

namespace TauCeti

open IntegralLattice BinaryGolay

/-- An even integer vector whose half has even coordinate sum lies in the Leech lattice: it
reduces to the zero codeword and its coordinate sum is divisible by four. -/
private theorem two_mul_intCast_mem_leechLattice {b : Fin 24 → ℤ} (hb : Even (∑ i, b i)) :
    (fun i ↦ ((2 * b i : ℤ) : ℚ)) ∈ leechLattice.carrier := by
  refine constructionBLattice_carrier_le_leechLattice_carrier ?_
  rw [constructionBLattice_carrier, ConstructionB.intCast_mem_lattice, ← Finset.mul_sum]
  refine ⟨?_, ?_⟩
  · convert code.zero_mem using 1
    funext i
    simp [CharTwo.two_eq_zero]
  · obtain ⟨k, hk⟩ := hb
    exact ⟨k, by rw [hk]; ring⟩

/-- The vector `4 eᵢ` lies in the Leech lattice. -/
private theorem single_four_mem_leechLattice (i : Fin 24) :
    (Pi.single i 4 : Fin 24 → ℚ) ∈ leechLattice.carrier := by
  convert two_mul_intCast_mem_leechLattice (b := Pi.single i 2) (by simp) using 1
  funext k
  by_cases hk : k = i <;> simp [hk]

/-- **The coordinate frame vectors.** The vector `4 eᵢ` of the Leech lattice, of norm `8`. -/
noncomputable def leechFrameVector (i : Fin 24) : leechLattice :=
  ⟨Pi.single i 4, single_four_mem_leechLattice i⟩

/-- The frame vector `leechFrameVector i` is `4 eᵢ`. -/
theorem coe_leechFrameVector (i : Fin 24) :
    (leechFrameVector i : Fin 24 → ℚ) = Pi.single i 4 := (rfl)

/-- The frame vectors have norm `8`. -/
@[simp]
theorem norm_leechFrameVector (i : Fin 24) :
    leechLattice.norm (leechFrameVector i : Fin 24 → ℚ) = 8 := by
  rw [coe_leechFrameVector, norm_apply, leechLattice_form, ConstructionA.form_apply,
    single_dotProduct, Pi.single_eq_same]
  norm_num

/-- Pairing with the frame vector `4 eᵢ` reads off twice the coordinate `i`. -/
theorem leechLattice_form_leechFrameVector_right (x : Fin 24 → ℚ) (i : Fin 24) :
    leechLattice.form x (leechFrameVector i) = 2 * x i := by
  rw [coe_leechFrameVector, leechLattice_form, ConstructionA.form_apply, dotProduct_single]
  ring

/-- **The frame class**: the class of the coordinate frame vectors `±4 eᵢ` in `Λ / 2Λ`. -/
noncomputable def leechFrameClass : QuotSMulTop (2 : ℤ) leechLattice :=
  Submodule.Quotient.mk (leechFrameVector 0)

/-- The frame class is the class of `4 e₀`. -/
theorem leechFrameClass_def : leechFrameClass = Submodule.Quotient.mk (leechFrameVector 0) :=
  (rfl)

/-- Every frame vector `4 eᵢ` represents the frame class, because `2 eᵢ - 2 e₀` lies in the Leech
lattice. -/
@[simp]
theorem mk_leechFrameVector (i : Fin 24) :
    (Submodule.Quotient.mk (leechFrameVector i) : QuotSMulTop (2 : ℤ) leechLattice) =
      leechFrameClass := by
  rw [leechFrameClass_def, Submodule.Quotient.eq, Submodule.mem_smul_pointwise_iff_exists]
  refine ⟨⟨_, two_mul_intCast_mem_leechLattice (b := Pi.single i 1 - Pi.single 0 1)
    (by simp [Finset.sum_sub_distrib])⟩, Submodule.mem_top, Subtype.ext (funext fun k ↦ ?_)⟩
  simp only [Submodule.coe_smul, Pi.smul_apply, Submodule.coe_sub, coe_leechFrameVector,
    Pi.sub_apply, Pi.single_apply]
  split_ifs <;> norm_num

/-- The frame class is represented by vectors of norm `8`. -/
@[simp]
theorem leechFrameClass_mem_normClassesModTwo :
    leechFrameClass ∈ leechLattice.normClassesModTwo 8 :=
  leechLattice.mk_mem_normClassesModTwo (mem_vectorsOfNorm.mpr (norm_leechFrameVector 0))

/-- **The coordinate frame.** The vectors of norm `8` of the Leech lattice that represent the
frame class are exactly the forty-eight vectors `±4 eᵢ`. -/
theorem mem_vectorsOfNorm_and_mk_eq_leechFrameClass_iff {x : leechLattice} :
    x ∈ leechLattice.vectorsOfNorm 8 ∧
        (Submodule.Quotient.mk x : QuotSMulTop (2 : ℤ) leechLattice) = leechFrameClass ↔
      ∃ i, x = leechFrameVector i ∨ x = -leechFrameVector i := by
  refine ⟨fun ⟨hx, h⟩ ↦ ?_, ?_⟩
  · by_contra hne
    push Not at hne
    -- A vector congruent to every `4 eᵢ` and different from all `±4 eᵢ` is orthogonal to them.
    have hzero (i : Fin 24) : (x : Fin 24 → ℚ) i = 0 := by
      have hmin (z : leechLattice) (hz : z ≠ 0) :
          leechLattice.norm x + leechLattice.norm (leechFrameVector i) ≤
            4 * leechLattice.norm z := by
        rw [mem_vectorsOfNorm.mp hx, norm_leechFrameVector]
        linarith [four_le_norm_leechLattice z.property fun h0 ↦ hz (Subtype.ext h0)]
      rcases leechLattice.eq_or_eq_neg_or_form_eq_zero_of_mk_eq hmin
        (h.trans (mk_leechFrameVector i).symm) with h | h | h
      · exact absurd h (hne i).1
      · exact absurd h (hne i).2
      · rw [leechLattice_form_leechFrameVector_right] at h
        linarith
    have hx0 : (x : Fin 24 → ℚ) = 0 := funext hzero
    rw [mem_vectorsOfNorm, hx0, leechLattice.norm_zero] at hx
    norm_num at hx
  · rintro ⟨i, rfl | rfl⟩
    · exact ⟨mem_vectorsOfNorm.mpr (norm_leechFrameVector i), mk_leechFrameVector i⟩
    · exact ⟨by rw [mem_vectorsOfNorm, Submodule.coe_neg, leechLattice.norm_neg,
          norm_leechFrameVector],
        by rw [Submodule.Quotient.mk_neg, QuotSMulTop.neg_eq_self, mk_leechFrameVector]⟩

end TauCeti
