/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.SpectralMeasure.Basic
public import TauCeti.Analysis.Polynomial.RootMeasure

/-!
# Characteristic polynomial root measures

`Matrix.IsHermitian.rootMeasure_charpoly` identifies `Polynomial.rootMeasure` of the
characteristic polynomial of a real Hermitian matrix with `Matrix.spectralMeasure`.
-/

public section

open MeasureTheory TauCeti.Probability

namespace Matrix.IsHermitian

/-- For a real Hermitian matrix of positive size, the normalized root-counting measure of
its characteristic polynomial is the measure underlying its spectral probability measure. -/
theorem rootMeasure_charpoly {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) :
    A.charpoly.rootMeasure = (A.spectralMeasure hA : Measure ℝ) := by
  have hroots : A.charpoly.roots = Finset.univ.val.map hA.eigenvalues := by
    rw [hA.roots_charpoly_eq_eigenvalues, RCLike.ofReal_real_eq_id, Function.id_comp]
  have hcard : A.charpoly.roots.card = Fintype.card n := by
    rw [hroots, Multiset.card_map, Finset.card_val, Finset.card_univ]
  rw [Polynomial.rootMeasure_eq_inv_card_smul, Matrix.spectralMeasure_def,
    empiricalMeasureOfFintype_toMeasure, hcard, ← Finset.smul_sum]
  rw [hroots, Finset.sum_eq_multiset_sum, Multiset.map_map, Function.comp_def]

end Matrix.IsHermitian
