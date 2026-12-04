/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import Mathlib.Data.Int.Interval

/-!
# Bounded cochain complexes and their canonical truncations

Mathlib records the boundedness of a cochain complex indexed by `ℤ` in the classes
`CochainComplex.IsStrictlyGE` and `CochainComplex.IsStrictlyLE`, and converts them into vanishing
statements one strict inequality at a time. An argument that runs over the degrees of a bounded
complex instead wants the two bounds packaged as a single finite interval `Finset.Icc a b`, so
that membership in the summation range is the only case distinction left.

This file records the resulting two statements: outside `Finset.Icc a b`, the terms of a strictly
bounded complex vanish, while its cohomology vanishes under the corresponding cohomological
bounds. They are the finiteness input to alternating-sum (Euler characteristic) computations over
a bounded complex. It also records that the canonical truncation `K.truncGE a` keeps an upper
bound of `K`, and describes the canonical truncation `τ_{≤ n} K` of a complex strictly bounded
below by `n` and the cokernel of `τ_{≤ n} K ⟶ K`.

## Main results

* `CochainComplex.isZero_X_of_notMem_Icc`: the terms vanish outside the bounding interval.
* `CochainComplex.isZero_homology_of_notMem_Icc`: the cohomology vanishes outside the
  bounding interval.
* `CochainComplex.isStrictlyLE_truncGE`: the truncation `K.truncGE a` is strictly bounded above
  by any strict upper bound of `K`.
* `CochainComplex.isZero_truncLE_X_of_ne`, `CochainComplex.truncLEXIsoHomology`: if `K` is
  strictly bounded below by `n`, then `K.truncLE n` is concentrated in degree `n`, where it is
  the cohomology `K.homology n`, naturally in `K`.
* `CochainComplex.isGE_shortComplexTruncLE_X₃`,
  `CochainComplex.isStrictlyGE_shortComplexTruncLE_X₃`: the cokernel of `K.truncLE n ⟶ K` is
  exact in degrees at most `n` and keeps the strict lower bounds of `K`.
-/

public section

open CategoryTheory CategoryTheory.Limits

universe v u

namespace CochainComplex

variable {A : Type u} [Category.{v} A] [HasZeroMorphisms A]

/-- A strictly bounded cochain complex is zero outside any interval supplied by its bounds. -/
theorem isZero_X_of_notMem_Icc (K : CochainComplex A ℤ) (a b : ℤ) [K.IsStrictlyGE a]
    [K.IsStrictlyLE b] {n : ℤ} (hn : n ∉ Finset.Icc a b) : IsZero (K.X n) := by
  obtain h | h : n < a ∨ b < n := by simp only [Finset.mem_Icc] at hn; omega
  exacts [K.isZero_of_isStrictlyGE a n h, K.isZero_of_isStrictlyLE b n h]

/-- The homology of a cochain complex is zero outside any interval supplied by its cohomological
bounds. -/
theorem isZero_homology_of_notMem_Icc (K : CochainComplex A ℤ) (a b : ℤ) [K.IsGE a]
    [K.IsLE b] {n : ℤ} [K.HasHomology n] (hn : n ∉ Finset.Icc a b) :
    IsZero (K.homology n) := by
  obtain h | h : n < a ∨ b < n := by simp only [Finset.mem_Icc] at hn; omega
  exacts [K.isZero_of_isGE a n h, K.isZero_of_isLE b n h]

/-- The canonical truncation `K.truncGE a` of a complex strictly bounded above by `b` is still
strictly bounded above by `b`: its terms are those of `K` in degrees `> a`, a quotient of `K.X a`
in degree `a`, and zero below. -/
instance isStrictlyLE_truncGE [HasZeroObject A] (K : CochainComplex A ℤ) [∀ i, K.HasHomology i]
    (a b : ℤ) [K.IsStrictlyLE b] : (K.truncGE a).IsStrictlyLE b := by
  rw [isStrictlyLE_iff]
  intro i hi
  rcases lt_trichotomy a i with h | rfl | h
  · exact (K.isZero_of_isStrictlyLE b i).of_iso (K.truncGEXIso a i)
  · exact ((K.isZero_of_isStrictlyLE b a).of_epi (K.pOpcycles a)).of_iso
      (K.truncGEXIsoOpcycles a)
  · exact (K.truncGE a).isZero_of_isStrictlyGE a i

section Truncation

variable [HasZeroObject A] (K : CochainComplex A ℤ) [∀ i, K.HasHomology i]

/-- The canonical truncation `K.truncLE n` of a complex strictly bounded below by `n` is
concentrated in degree `n`. -/
lemma isZero_truncLE_X_of_ne (n : ℤ) [K.IsStrictlyGE n] (i : ℤ) (hi : i ≠ n) :
    IsZero ((K.truncLE n).X i) := by
  rcases lt_or_gt_of_ne hi with hi | hi
  · exact (K.truncLE n).isZero_of_isStrictlyGE n i hi
  · exact (K.truncLE n).isZero_of_isStrictlyLE n i hi

/-- The degree `n` term of the canonical truncation `K.truncLE n` of a complex strictly bounded
below by `n` is the cohomology `K.homology n`: it is concentrated in degree `n`, and the
truncation does not change the cohomology in degree `n`. -/
noncomputable def truncLEXIsoHomology (n : ℤ) [K.IsStrictlyGE n] :
    (K.truncLE n).X n ≅ K.homology n :=
  have := (K.truncLE n).isIso_iCycles n (n + 1) (by simp)
    ((K.isZero_truncLE_X_of_ne n (n + 1) (by omega)).eq_of_tgt _ _)
  have := (K.truncLE n).isIso_homologyπ (n - 1) n (by simp)
    ((K.isZero_truncLE_X_of_ne n (n - 1) (by omega)).eq_of_src _ _)
  (asIso ((K.truncLE n).iCycles n)).symm ≪≫ asIso ((K.truncLE n).homologyπ n) ≪≫
    asIso (HomologicalComplex.homologyMap (K.ιTruncLE n) n)

/-- The isomorphism `CochainComplex.truncLEXIsoHomology` is natural. -/
@[reassoc]
lemma truncLEXIsoHomology_hom_naturality {L : CochainComplex A ℤ} [∀ i, L.HasHomology i]
    (φ : K ⟶ L) (n : ℤ) [K.IsStrictlyGE n] [L.IsStrictlyGE n] :
    (truncLEMap φ n).f n ≫ (L.truncLEXIsoHomology n).hom =
      (K.truncLEXIsoHomology n).hom ≫ HomologicalComplex.homologyMap φ n := by
  have := (K.truncLE n).isIso_iCycles n (n + 1) (by simp)
    ((K.isZero_truncLE_X_of_ne n (n + 1) (by omega)).eq_of_tgt _ _)
  rw [← cancel_epi ((K.truncLE n).iCycles n)]
  simp [truncLEXIsoHomology, ← HomologicalComplex.cyclesMap_i_assoc,
    ← HomologicalComplex.cyclesMap_comp_assoc]

end Truncation

section Abelian

variable {C : Type*} [Category* C] [Abelian C] (K : CochainComplex C ℤ)

/-- The cokernel of `K.truncLE n ⟶ K` is exact in degrees at most `n`. -/
instance isGE_shortComplexTruncLE_X₃ (n : ℤ) : (K.shortComplexTruncLE n).X₃.IsGE (n + 1) :=
  ((ComplexShape.Embedding.embeddingUpInt_areComplementary n (n + 1) rfl).isSupportedOutside₁_iff
    _).1 (K.shortComplexTruncLE_X₃_isSupportedOutside _)

/-- The cokernel of `K.truncLE n ⟶ K`, a quotient of `K` in each degree, is strictly bounded
below by any strict lower bound of `K`. -/
instance isStrictlyGE_shortComplexTruncLE_X₃ (m n : ℤ) [K.IsStrictlyGE m] :
    (K.shortComplexTruncLE n).X₃.IsStrictlyGE m := by
  rw [isStrictlyGE_iff]
  intro i hi
  exact @IsZero.of_epi _ _ _ _ _ _ ((K.shortComplexTruncLE_shortExact n).map_of_exact
    (HomologicalComplex.eval C (ComplexShape.up ℤ) i)).epi_g (K.isZero_of_isStrictlyGE m i hi)

end Abelian

end CochainComplex
