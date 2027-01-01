/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.DoubleCoset
public import Mathlib.RingTheory.DedekindDomain.Different
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame
import TauCeti.Data.Matrix.Basic
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.FirstMinimum.Definite
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.GenusGram
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ShortBasis.Signed
import TauCeti.NumberTheory.NumberField.CMField.Gram.Data
import TauCeti.NumberTheory.NumberField.Global.Approximation.Different
import TauCeti.NumberTheory.NumberField.InfinitePlace.Basic

/-!
# Counting Hermitian genus classes from short bases

An `E`-basis of `E^n` contained in a point lattice and with small coordinates has a Gram matrix with
bounded entries at every infinite place. Rounding the entries of the inverse finite frame in that
basis gives the additional mixed Gram matrix needed to distinguish classes. This turns coordinate
and scalar approximation bounds into an explicit count for the standard definite genus. When a
positive integer `N` lies in the different of `E`, both hypotheses hold, by the short bases of
definite spaces and the effective approximation of finite adeles.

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
the standard space moved by `(1, g)` contains an `E`-basis of `E^n` whose coordinates `y_i` satisfy
`w y_i ≤ c` at every infinite place `w`, and that every finite adele is within an integral adele
of some `a ∈ E` with `w a ≤ (2 f)² N` at every infinite place `w`. Then the double coset space
`Γ_f \ G_f / K` of the standard genus is finite with at most `(1 + 2 c³) ^ (4 f n²)` elements. -/
theorem finite_and_natCard_doubleCosetQuotient_standard_le_of_short_bases (N : ℕ)
    (hshort : ∀ g : finiteAdelicUnitaryGroup E ι, ∃ b : Module.Basis ι E (ι → E), ∀ j,
      b j ∈ (MulOpposite.op (adelicUnitaryGroup.ofFinite E 1 g) • standard E ι).lattice ∧
      ∀ (w : InfinitePlace E) i,
        w (b j i) ≤ 6 * N * ((Fintype.card (InfinitePlace E) : ℝ) * Fintype.card ι) ^ 2)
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
  let _ := (Pi.basisFun E ι).invertibleToMatrix b
  let Y : GL ι E := unitOfInvertible ((Pi.basisFun E ι).toMatrix b)
  have hY (i j : ι) : (Y : Matrix ι ι E) i j = b j i := by
    simp only [Y, val_unitOfInvertible, Module.Basis.toMatrix_apply, Pi.basisFun_repr]
  have hYcol (j : ι) : (Y : Matrix ι ι E).col j = b j := funext fun i ↦ by rw [col_apply, hY]
  let A := (g : GL ι 𝔸ᶠ[E])⁻¹ * GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) Y
  choose a ha harch using fun i j ↦ happrox ((↑A⁻¹ : Matrix ι ι 𝔸ᶠ[E]) i j)
  -- The approximation matrix `Matrix.of a` need not be invertible.
  refine ⟨Y, Matrix.of a, ?_, ?_, ?_⟩
  · have h := (forall_col_mem_lattice_iff
      (MulOpposite.op (adelicUnitaryGroup.ofFinite E 1 g) • standard E ι)
      (Y : Matrix ι ι E)).mp fun j ↦ by simpa only [hYcol] using (hb j).1
    rw [frame_smul_ofFinite_snd, frame_standard, Prod.snd_one, one_mul] at h
    refine Subring.mem_matrix.2 fun i j ↦ Subalgebra.mem_toSubring.2 ?_
    simpa only [A, Units.val_mul, GeneralLinearGroup.val_map_apply, SetLike.mem_coe] using
      Set.mem_matrix.1 h i j
  · refine Subring.mem_matrix.2 fun i j ↦ Subalgebra.mem_toSubring.2 ?_
    rw [Matrix.sub_apply, Matrix.map_apply, Matrix.of_apply]
    exact ha i j
  · intro w i j
    simp only [← w.norm_embedding_eq]
    apply Matrix.max_norm_conjTranspose_mul_self_apply_norm_conjTranspose_mul_self_mul_apply_le
    · intro k l
      rw [w.norm_embedding_eq, hY]
      exact (hb l).2 w k
    · intro k
      rw [w.norm_embedding_eq, Matrix.of_apply]
      exact harch k j w

/-- **Counting the standard definite genus at an integer in the different.** If a positive
integer `N` lies in the different of `E`, then with `f` the number of infinite places of `E`,
`n` the rank and `c = 6 N (f n)²`, the double coset space `Γ_f \ G_f / K` of the standard genus
is finite with at most `(1 + 2 c³) ^ (4 f n²)` elements. -/
theorem finite_and_natCard_doubleCosetQuotient_standard_le_of_mem_differentIdeal {N : ℕ}
    (hN : N ≠ 0) (hNd : (N : 𝓞 E) ∈ differentIdeal ℤ (𝓞 E)) :
    let C := DoubleCoset.Quotient
      ((standard E ι).finiteRationalPoints : Set (finiteAdelicUnitaryGroup E ι))
      (integralAdelicUnitaryGroup E ι : Set (finiteAdelicUnitaryGroup E ι))
    let c : ℝ := 6 * N * ((Fintype.card (InfinitePlace E) : ℝ) * Fintype.card ι) ^ 2
    Finite C ∧ (Nat.card C : ℝ) ≤
      (1 + 2 * c ^ 3) ^ (4 * Fintype.card (InfinitePlace E) * Fintype.card ι ^ 2) := by
  have hd : Module.finrank ℚ E = 2 * Fintype.card (InfinitePlace E) :=
    IsTotallyComplex.finrank_eq_two_mul_card_infinitePlace E
  have hN₀ : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  refine finite_and_natCard_doubleCosetQuotient_standard_le_of_short_bases N (fun g ↦ ?_)
    fun z ↦ ?_
  · -- a short basis of the definite space moved by `(1, g)`, whose first minimum is one
    set W := MulOpposite.op (adelicUnitaryGroup.ofFinite E 1 g) • standard E ι
    have hframe : W.frame.1 = 1 := by
      simp [W, frame_smul, frame_standard, adelicUnitaryGroup.coe_ofFinite]
    obtain ⟨b, hb⟩ := W.exists_basis_mem_lattice_vectorLength_le hN hNd
    rw [firstMinimum_eq_one_of_definite, mul_one, hd] at hb
    refine ⟨b, fun j ↦ ⟨(hb j).1, fun w i ↦ ?_⟩⟩
    have h := ((PiLp.norm_apply_le (W.archCoords (b j)) (i, w)).trans_eq
      (W.vectorLength_def _).symm).trans (hb j).2
    rw [archCoords_apply_eq_embedding _ hframe, InfinitePlace.norm_embedding_eq] at h
    have hfn : (Fintype.card (InfinitePlace E) : ℝ) * Fintype.card ι ≤
        ((Fintype.card (InfinitePlace E) : ℝ) * Fintype.card ι) ^ 2 := by
      exact_mod_cast Nat.le_self_pow two_ne_zero _
    push_cast at h
    nlinarith [hN₀]
  · -- effective approximation of `z` with zero archimedean target
    obtain ⟨a, ha, hw⟩ := NumberField.exists_sub_mem_integralAdeles_norm_sub_embedding_le
      (Nat.cast_ne_zero.mpr hN) ((FractionalIdeal.mem_coeIdeal _).2 ⟨_, hNd, map_natCast _ _⟩)
      0 z
    refine ⟨a, ha, fun w ↦ (hw w).trans_eq' ?_ |>.trans ?_⟩
    · rw [Pi.zero_apply, zero_sub, norm_neg, InfinitePlace.norm_embedding_eq]
    · have hf : (Fintype.card (InfinitePlace E) : ℝ) ≤ Fintype.card (InfinitePlace E) ^ 2 := by
        exact_mod_cast Nat.le_self_pow two_ne_zero _
      rw [map_natCast, Complex.norm_natCast, hd]
      push_cast
      rw [mul_div_cancel_left₀ _ two_ne_zero]
      have hs : √(Fintype.card (InfinitePlace E) : ℝ) ≤ Fintype.card (InfinitePlace E) :=
        (Real.sqrt_le_left (Nat.cast_nonneg _)).2 hf
      nlinarith [hN₀]

end TauCeti.FramedHermitianSpace
