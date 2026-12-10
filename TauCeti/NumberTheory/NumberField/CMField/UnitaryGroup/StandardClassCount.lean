/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.DoubleCoset
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ArchimedeanCoordinates
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.GenusGram
import TauCeti.NumberTheory.NumberField.CMField.GramData

/-!
# Counting Hermitian genus classes from short bases

A short rational basis of each point lattice bounds the entries of its Gram matrix at every
infinite place. Rounding the entries of the inverse finite frame in that basis gives the
additional mixed Gram matrix needed to distinguish classes. This turns length and scalar
approximation bounds into an explicit count for the standard definite genus.

The counting bound and the use of inverse approximations follow `New.Space.card_stdClasses_le`
in `New/UpperBound/Size/ClassCount.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead1/grh/src) (Apache 2.0,
Copyright 2026 Anthropic, PBC). Adapted from Tau Ceti PR #51030 by sqrt-of-2.
-/

public section

open IsDedekindDomain Matrix NumberField
open scoped MatrixGroups NumberField.AdeleRing

namespace TauCeti.FramedHermitianSpace

variable {E ι : Type*} [Field E] [NumberField E] [IsCMField E] [Fintype ι] [DecidableEq ι]

/-- **Counting the standard definite genus from short bases.** Let `f` be the number of infinite
places of `E`, `n` the rank and `c = 6 N (f n)²`. Suppose that for every `g ∈ G_f` the lattice of
the standard space moved by `(1, g)` has an `E`-basis of vectors of length at most `c`, and that
every finite adele is within an integral adele of some `a ∈ E` with `w a ≤ (2 f)² N` at every
infinite place `w`. Then the double coset space `Γ_f \ G_f / K` of the standard genus is finite
with at most `(1 + 2 c³) ^ (4 f n²)` elements. The approximation matrix built from the inverse
frame need not be invertible. -/
theorem finite_and_natCard_doubleCosetQuotient_standard_le_of_short_bases (N : ℕ)
    (hshort : ∀ g : finiteAdelicUnitaryGroup E ι, ∃ b : Module.Basis ι E (ι → E), ∀ j,
      b j ∈ (MulOpposite.op (adelicUnitaryGroup.ofFinite E 1 g) • standard E ι).lattice ∧
      (MulOpposite.op (adelicUnitaryGroup.ofFinite E 1 g) • standard E ι).vectorLength (b j) ≤
        6 * N * ((Fintype.card (InfinitePlace E) : ℝ) * Fintype.card ι) ^ 2)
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
  obtain ⟨b, hb⟩ := hshort g
  let Y : GL ι E := GeneralLinearGroup.toLin.symm
    (LinearMap.GeneralLinearGroup.ofLinearEquiv b.equivFun.symm)
  have hY (j : ι) : (Y : Matrix ι ι E).col j = b j := by
    rw [← mulVec_single_one, ← mulVecLin_apply, ← GeneralLinearGroup.coe_toLin]
    simp [Y]
  let A := (g : GL ι 𝔸ᶠ[E])⁻¹ * GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) Y
  choose a ha harch using fun i j ↦ happrox ((↑A⁻¹ : Matrix ι ι 𝔸ᶠ[E]) i j)
  refine ⟨Y, Matrix.of a, ?_, ?_, ?_⟩
  · have h := (forall_col_mem_lattice_iff
      (MulOpposite.op (adelicUnitaryGroup.ofFinite E 1 g) • standard E ι)
      (Y : Matrix ι ι E)).mp fun j ↦ by simpa only [hY] using (hb j).1
    simpa only [Units.val_mul, GeneralLinearGroup.val_map_apply, frame_smul, MulOpposite.unop_op,
      frame_standard, one_mul, adelicUnitaryGroup.coe_ofFinite] using h
  · exact ha
  · intro w i j
    simp only [← w.norm_embedding_eq]
    apply Matrix.max_norm_conjTranspose_mul_self_apply_norm_conjTranspose_mul_self_mul_apply_le
    · intro k l
      rw [w.norm_embedding_eq]
      refine le_trans ?_ (hb l).2
      simpa only [frame_smul, MulOpposite.unop_op, adelicUnitaryGroup.coe_ofFinite, frame_standard,
        Prod.fst_mul, Prod.fst_one, mul_one, inv_one, Units.val_one, one_mulVec,
        Function.comp_apply, InfiniteAdeleRing.norm_algebraMap_apply, ← hY l, col_apply] using
        (MulOpposite.op (adelicUnitaryGroup.ofFinite E 1 g) • standard E ι)
          |>.norm_inv_frame_mulVec_apply_le_vectorLength (b l) k w
    · intro k
      rw [w.norm_embedding_eq, Matrix.of_apply]
      exact harch k j w

end TauCeti.FramedHermitianSpace
