/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.IntegralLattice.AntipodalPairs.ModTwo
public import TauCeti.LinearAlgebra.IntegralLattice.Rank24.Leech.Minimum
import TauCeti.LinearAlgebra.IntegralLattice.Isometry.ModTwo

/-!
# The coordinate frame of the Leech lattice

The Leech lattice `Λ ⊆ ℚ^(Fin 24)` contains the forty-eight vectors `±4 eᵢ`, of norm `8` for the
halved dot product. They are pairwise congruent modulo `2Λ`, because `2 eᵢ - 2 eⱼ` lies in `Λ`,
so they share one class of `Λ / 2Λ`, the *frame class* `TauCeti.leechFrameClass`. Conversely a
vector of norm `8` in that class is one of them: the minimum of `Λ` is `4`, so by
`TauCeti.IntegralLattice.eq_or_eq_neg_or_form_eq_zero_of_mk_eq` two congruent vectors of norm `8`
are equal, opposite or orthogonal, and a vector orthogonal to every `4 eᵢ` is zero. The
forty-eight vectors are the *coordinate frame* of `Λ`.

The frame class is also the only nonzero class of `Λ / 2Λ` orthogonal to the Golay Construction B
lattice `K`, the sublattice of index two of integer vectors of `Λ`: the image of `K` in the
nonsingular space `Λ / 2Λ` is a hyperplane, and the frame vectors pair evenly with `K`.

The isometries of `Λ` fixing the frame class are determined in
`TauCeti.Sporadic.Co0.reductionHom_apply_leechFrameClass_eq_iff`.

## Main declarations

* `TauCeti.leechFrameVector`: the vectors `4 eᵢ` of the Leech lattice.
* `TauCeti.leechFrameClass`: their common class in `Λ / 2Λ`.
* `TauCeti.mem_vectorsOfNorm_and_mk_eq_leechFrameClass_iff`: the vectors of norm `8` in the frame
  class are exactly the vectors `±4 eᵢ`.
* `TauCeti.exists_eq_leechFrameVector_or_eq_neg_of_forall_apply_eq_zero`: a vector of norm `8`
  with at most two nonzero coordinates is some `±4 eᵢ`.
* `TauCeti.mk_eq_zero_or_eq_leechFrameClass_iff`: the vectors pairing evenly with the Golay
  Construction B lattice are those representing the zero class or the frame class.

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

/-- Pairing with the frame vector `4 eᵢ` in the integral form reads off twice the coordinate
`i`. -/
theorem intCast_integralForm_leechFrameVector (i : Fin 24) (y : leechLattice) :
    ((leechLattice.integralForm (leechFrameVector i) y : ℤ) : ℚ) = 2 * (y : Fin 24 → ℚ) i := by
  rw [integralForm_cast, ← leechLattice.isSymm.eq, leechLattice_form_leechFrameVector_right]

/-- **A vector of norm `8` with at most two nonzero coordinates is a frame vector up to sign.**
Twice a coordinate of a vector of the Leech lattice is an integer, and `64` is a sum of two
integer squares only as `8² + 0²`. -/
theorem exists_eq_leechFrameVector_or_eq_neg_of_forall_apply_eq_zero {x : leechLattice}
    (hx : x ∈ leechLattice.vectorsOfNorm 8) {i j : Fin 24}
    (h : ∀ k, k ≠ i → k ≠ j → (x : Fin 24 → ℚ) k = 0) :
    ∃ m, x = leechFrameVector m ∨ x = -leechFrameVector m := by
  wlog hij : i ≠ j generalizing j
  · obtain ⟨j', hj'⟩ := exists_ne i
    exact this (fun k hki _ ↦ h k hki (not_not.mp hij ▸ hki)) hj'.symm
  -- A vector with one coordinate `±4` and the others zero is a frame vector up to sign.
  have aux {m l : Fin 24} (hl : ∀ k, k ≠ m → k ≠ l → (x : Fin 24 → ℚ) k = 0)
      (hm : (x : Fin 24 → ℚ) m = 4 ∨ (x : Fin 24 → ℚ) m = -4)
      (hl0 : (x : Fin 24 → ℚ) l = 0) : ∃ m, x = leechFrameVector m ∨ x = -leechFrameVector m := by
    refine ⟨m, hm.imp (fun hm ↦ ?_) fun hm ↦ ?_⟩ <;> refine Subtype.ext (funext fun k ↦ ?_)
    all_goals
      rcases eq_or_ne k m with rfl | hkm
      · simp [coe_leechFrameVector, hm]
      · rcases eq_or_ne k l with rfl | hkl
        · simp [coe_leechFrameVector, hkm, hl0]
        · simp [coe_leechFrameVector, hkm, hl k hkm hkl]
  have hnorm : (x : Fin 24 → ℚ) i * (x : Fin 24 → ℚ) i +
      (x : Fin 24 → ℚ) j * (x : Fin 24 → ℚ) j = 16 := by
    have h8 := mem_vectorsOfNorm.mp hx
    rw [norm_apply, leechLattice_form, ConstructionA.form_apply, dotProduct,
      ← Finset.sum_subset (Finset.subset_univ {i, j}) (fun k _ hk ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        rw [h k hk.1 hk.2, mul_zero]), Finset.sum_pair hij] at h8
    linarith
  -- Twice the two coordinates are integers `a` and `b` with `a² + b² = 64`.
  have ha := intCast_integralForm_leechFrameVector i x
  have hb := intCast_integralForm_leechFrameVector j x
  generalize leechLattice.integralForm (leechFrameVector i) x = a at ha
  generalize leechLattice.integralForm (leechFrameVector j) x = b at hb
  have hab : a * a + b * b = 64 := by
    have : (a : ℚ) * a + b * b = 64 := by rw [ha, hb]; linarith
    exact_mod_cast this
  have key : ∀ a ∈ Finset.Icc (-8 : ℤ) 8, ∀ b ∈ Finset.Icc (-8 : ℤ) 8, a * a + b * b = 64 →
      (a = 8 ∨ a = -8) ∧ b = 0 ∨ a = 0 ∧ (b = 8 ∨ b = -8) := by decide
  rcases key a (Finset.mem_Icc.mpr ⟨by nlinarith, by nlinarith⟩) b
    (Finset.mem_Icc.mpr ⟨by nlinarith, by nlinarith⟩) hab with ⟨ha', rfl⟩ | ⟨rfl, hb'⟩
  · refine aux h (ha'.imp (fun h8 ↦ ?_) fun h8 ↦ ?_) (by simpa using hb.symm) <;>
      rw [h8] at ha <;> push_cast at ha <;> linarith
  · refine aux (fun k hkj hki ↦ h k hki hkj) (hb'.imp (fun h8 ↦ ?_) fun h8 ↦ ?_)
      (by simpa using ha.symm) <;>
      rw [h8] at hb <;> push_cast at hb <;> linarith

/-- The frame vectors pair evenly with the vectors of the Golay Construction B lattice, which are
integer vectors. -/
theorem even_integralForm_leechFrameVector (i : Fin 24) {y : leechLattice}
    (hy : (y : Fin 24 → ℚ) ∈ constructionBLattice.carrier) :
    Even (leechLattice.integralForm (leechFrameVector i) y) := by
  obtain ⟨z, hz⟩ := ConstructionB.exists_intCast_eq_of_mem (constructionBLattice_carrier ▸ hy)
  refine even_iff_two_dvd.mpr ⟨z i, Int.cast_injective (α := ℚ) ?_⟩
  rw [intCast_integralForm_leechFrameVector, hz, Int.cast_mul, Int.cast_ofNat]

/-- A vector of the Leech lattice `Λ` that pairs evenly with the Golay Construction B lattice and
with the Leech shift pairs evenly with all of `Λ`, so it lies in `2Λ` by unimodularity. -/
private theorem mk_eq_zero_of_forall_even {u : leechLattice}
    (hu : ∀ y : leechLattice, (y : Fin 24 → ℚ) ∈ constructionBLattice.carrier →
      Even (leechLattice.integralForm u y))
    (hus : Even (leechLattice.integralForm u ⟨leechShift, leechShift_mem_leechLattice_carrier⟩)) :
    (Submodule.Quotient.mk u : QuotSMulTop (2 : ℤ) leechLattice) = 0 := by
  refine (nondegenerate_polarBilin_reduceModTwo_quadraticForm isEven_leechLattice
    isUnimodular_leechLattice).1 _ fun d ↦ ?_
  induction d using Submodule.Quotient.induction_on with
  | _ y =>
    rw [QuadraticMap.polarBilin_apply_apply, QuadraticForm.polar_reduceModTwo_mk,
      polar_quadraticForm, ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_ofNat, ← even_iff_two_dvd]
    rcases (mem_leechLattice_carrier_iff _).mp y.property with hy | hy
    · exact hu y hy
    · rw [← sub_add_cancel y ⟨leechShift, leechShift_mem_leechLattice_carrier⟩, map_add]
      exact (hu _ hy).add hus

/-- **The frame class is the only nonzero class orthogonal to the Golay Construction B lattice.**
The class modulo `2Λ` of a vector `x` of the Leech lattice `Λ` is `0` or the frame class, the
class of the vectors `4 eᵢ`, exactly when the pairings of `x` with the vectors of the Golay
Construction B lattice, the integer vectors of `Λ`, are all even. -/
theorem mk_eq_zero_or_eq_leechFrameClass_iff {x : leechLattice} :
    (Submodule.Quotient.mk x : QuotSMulTop (2 : ℤ) leechLattice) = 0 ∨
        (Submodule.Quotient.mk x : QuotSMulTop (2 : ℤ) leechLattice) = leechFrameClass ↔
      ∀ y : leechLattice, (y : Fin 24 → ℚ) ∈ constructionBLattice.carrier →
        Even (leechLattice.integralForm x y) := by
  refine ⟨fun hx y hy ↦ ?_, fun h ↦ ?_⟩
  · -- The parity of a pairing is the polar form of `Λ / 2Λ`, which only sees the class of `x`.
    have hpolar (u : leechLattice) : Even (leechLattice.integralForm u y) ↔
        QuadraticMap.polar (leechLattice.quadraticForm isEven_leechLattice).reduceModTwo
          (Submodule.Quotient.mk u) (Submodule.Quotient.mk y) = 0 := by
      rw [QuadraticForm.polar_reduceModTwo_mk, polar_quadraticForm,
        ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_ofNat, even_iff_two_dvd]
    rcases hx with hx | hx
    · rw [hpolar, hx, QuadraticMap.polar_zero_left]
    · rw [hpolar, hx, leechFrameClass_def, ← hpolar]
      exact even_integralForm_leechFrameVector 0 hy
  · -- The frame vector pairs to `-3` with the Leech shift.
    have hframe : leechLattice.integralForm (leechFrameVector 0)
        ⟨leechShift, leechShift_mem_leechLattice_carrier⟩ = -3 :=
      Int.cast_injective (α := ℚ) (by rw [intCast_integralForm_leechFrameVector]; norm_num)
    by_cases hxs : Even (leechLattice.integralForm x
      ⟨leechShift, leechShift_mem_leechLattice_carrier⟩)
    · exact .inl (mk_eq_zero_of_forall_even h hxs)
    · refine .inr ?_
      rw [leechFrameClass_def, ← sub_eq_zero, ← Submodule.Quotient.mk_sub]
      refine mk_eq_zero_of_forall_even (fun y hy ↦ ?_) ?_
      · rw [map_sub, LinearMap.sub_apply]
        exact (h y hy).sub (even_integralForm_leechFrameVector 0 hy)
      · rw [map_sub, LinearMap.sub_apply, hframe]
        exact (Int.not_even_iff_odd.mp hxs).sub_odd (by decide)

end TauCeti
