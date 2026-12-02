/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.FirstMinimum
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.GenusGram
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import TauCeti.NumberTheory.NumberField.CMField.GramData

/-!
# Counting Hermitian genus classes from short bases

A short rational basis of each point lattice bounds the entries of its Gram matrix at every
infinite place. Rounding the entries of the inverse finite frame in that basis gives the
additional mixed Gram matrix needed to distinguish classes. This turns length and scalar
approximation bounds into an explicit count for the standard definite genus.

The counting bound and the use of inverse approximations follow `New.Space.card_stdClasses_le`
in `New/UpperBound/Size/ClassCount.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead1/grh/src).
-/

public section

open IsDedekindDomain Matrix NumberField
open scoped MatrixGroups NumberField.AdeleRing

namespace TauCeti.FramedHermitianSpace

variable {E ι : Type*} [Field E] [NumberField E] [IsCMField E] [Fintype ι] [DecidableEq ι]

/-- The columns of `Y` belong to the standard definite lattice moved by `g` precisely when
`g⁻¹Y` is an integral finite adelic matrix. -/
theorem forall_col_mem_lattice_smul_standard_iff (g : finiteAdelicUnitaryGroup E ι)
    (Y : Matrix ι ι E) :
    (∀ j, Y.col j ∈ (MulOpposite.op (adelicUnitaryGroup.ofFinite E 1 g) • (standard E ι)).lattice) ↔
    ((↑(g : GL ι 𝔸ᶠ[E])⁻¹ : Matrix ι ι 𝔸ᶠ[E]) * Y.map (algebraMap E 𝔸ᶠ[E])) ∈
      (FiniteAdeleRing.integralAdeles (𝓞 E) E).toSubring.matrix := by
  simp only [mem_lattice_iff, frame_smul, MulOpposite.unop_op, frame_standard, one_mul,
    adelicUnitaryGroup.coe_ofFinite]
  have hcol (j : ι) : (Y.map (algebraMap E 𝔸ᶠ[E])).col j = algebraMap E 𝔸ᶠ[E] ∘ Y.col j :=
    funext fun _ ↦ by simp only [col_apply, Matrix.map_apply, Function.comp_apply]
  -- The matrix subring tests entrywise membership; the left side tests the same by columns.
  constructor <;> intro h
  · intro i j
    apply Subalgebra.mem_toSubring.mpr
    simpa only [← col_apply (_ * _) j i, col_mul_eq_mulVec_col, hcol] using h j i
  · intro j i
    have hij := Subalgebra.mem_toSubring.mp
      (h i j : _ ∈ (FiniteAdeleRing.integralAdeles (𝓞 E) E).toSubring)
    simpa only [← col_apply (_ * _) j i, col_mul_eq_mulVec_col, hcol] using hij

/-- Bound the standard definite genus from short bases of its point lattices and a scalar
approximation estimate. The squared length hypothesis is `f n² N²`, where `f` is the number
of infinite places and `n` is the rank; it is half the corresponding trace bound. For the
inverse-frame coordinates only an integral finite error and the scalar bound `4 f² N` are
needed; the resulting approximation matrix need not be invertible. -/
theorem finite_and_natCard_doubleCosetQuotient_standard_le_of_short_bases (N : ℕ)
    (hshort : ∀ g : finiteAdelicUnitaryGroup E ι, ∃ b : Module.Basis ι E (ι → E),
      (∀ j, b j ∈ (MulOpposite.op (adelicUnitaryGroup.ofFinite E 1 g) • (standard E ι)).lattice) ∧
      ∀ j, (standard E ι).vectorLength (b j) ^ 2 ≤
        (Fintype.card (InfinitePlace E) : ℝ) * (Fintype.card ι * N : ℝ) ^ 2)
    (happrox : ∀ z : 𝔸ᶠ[E], ∃ a : E,
      z - algebraMap E 𝔸ᶠ[E] a ∈ FiniteAdeleRing.integralAdeles (𝓞 E) E ∧
      ∀ w : InfinitePlace E, w a ≤ (2 * (Fintype.card (InfinitePlace E) : ℝ)) ^ 2 * N) :
    let C := DoubleCoset.Quotient
      ((standard E ι).finiteRationalPoints : Set (finiteAdelicUnitaryGroup E ι))
      (integralAdelicUnitaryGroup E ι : Set (finiteAdelicUnitaryGroup E ι))
    let c : ℝ := 6 * N * ((Fintype.card (InfinitePlace E) : ℝ) * Fintype.card ι) ^ 2
    Finite C ∧ (Nat.card C : ℝ) ≤
      (1 + 2 * c ^ 3) ^ (4 * Fintype.card (InfinitePlace E) * Fintype.card ι ^ 2) := by
  refine finite_and_natCard_doubleCosetQuotient_standard_le E ι ?_
  intro g
  obtain ⟨b, hb, hlen⟩ := hshort g
  let Y : GL ι E := GeneralLinearGroup.toLin.symm
    (LinearMap.GeneralLinearGroup.ofLinearEquiv b.equivFun.symm)
  have hY (j : ι) : (Y : Matrix ι ι E).col j = b j := by
    rw [← mulVec_single_one, ← mulVecLin_apply, ← GeneralLinearGroup.coe_toLin]
    simp [Y]
  let A := (g : GL ι 𝔸ᶠ[E])⁻¹ * GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) Y
  choose a ha harch using fun i j ↦ happrox ((↑A⁻¹ : Matrix ι ι 𝔸ᶠ[E]) i j)
  refine ⟨Y, Matrix.of a, ?_, ?_, ?_⟩
  · rw [Units.val_mul, GeneralLinearGroup.val_map_apply, ← forall_col_mem_lattice_smul_standard_iff]
    simpa only [hY] using hb
  · exact ha
  · intro w i j
    simp only [← w.norm_embedding_eq]
    apply Matrix.max_norm_conjTranspose_mul_self_apply_norm_conjTranspose_mul_self_mul_apply_le
    · intro k l
      rw [w.norm_embedding_eq]
      have hentry : w ((Y : Matrix ι ι E) k l) ≤ (standard E ι).vectorLength (b l) := by
        simpa only [frame_standard, Prod.fst_one, inv_one, Units.val_one, one_mulVec,
          Function.comp_apply, InfiniteAdeleRing.norm_algebraMap_apply, ← hY l, col_apply] using
          (standard E ι).norm_inv_frame_mulVec_apply_le_vectorLength (b l) k w
      have hf : (1 : ℝ) ≤ Fintype.card (InfinitePlace E) := Nat.one_le_cast.mpr Fintype.card_pos
      have : Nonempty ι := ⟨i⟩
      have hn : (1 : ℝ) ≤ Fintype.card ι := Nat.one_le_cast.mpr Fintype.card_pos
      have hlen' : (standard E ι).vectorLength (b l) ≤
          (Fintype.card (InfinitePlace E) : ℝ) * Fintype.card ι * N := by
        apply le_of_pow_le_pow_left₀ two_ne_zero (by positivity)
        refine (hlen l).trans ?_
        simpa only [← mul_pow, mul_assoc] using
          mul_le_mul_of_nonneg_right (le_self_pow₀ hf two_ne_zero)
            (sq_nonneg ((Fintype.card ι : ℝ) * N))
      refine hentry.trans (hlen'.trans ?_)
      let d : ℝ := (Fintype.card (InfinitePlace E) : ℝ) * Fintype.card ι
      have hd : 1 ≤ d := one_le_mul_of_one_le_of_one_le hf hn
      calc
        _ ≤ d ^ 2 * N := mul_le_mul_of_nonneg_right (le_self_pow₀ hd two_ne_zero) (by positivity)
        _ = 1 * N * d ^ 2 := by ring
        _ ≤ _ := by gcongr; norm_num
    · intro k
      rw [w.norm_embedding_eq, Matrix.of_apply]
      exact harch k j w

end TauCeti.FramedHermitianSpace
