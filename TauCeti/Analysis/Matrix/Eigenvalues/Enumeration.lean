/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import TauCeti.LinearAlgebra.Matrix.Charpoly.Enumeration
public import TauCeti.LinearAlgebra.SymmetricPower.Matrix
import TauCeti.Analysis.SpecialFunctions.Log.Base

/-!
# Analytic properties of eigenvalue enumerations

An eigenvalue enumeration lists the roots of a matrix's characteristic polynomial with algebraic
multiplicity, as defined in `TauCeti.LinearAlgebra.Matrix.Charpoly.Enumeration`. Over a normed
field, the spectral radius is the largest modulus of its values. The real eigenvalues of a
Hermitian matrix, read in the scalar field, form an enumeration. If the characteristic polynomial of
a matrix splits, the logarithms of the absolute values of the eigenvalues of its `k`-th symmetric
power are bounded by `k` times the bound for the matrix itself.

See L. N. Trefethen and D. Bau, *Numerical Linear Algebra*, SIAM, 1997, Lecture 24.

## Main results

* `Matrix.IsEigenvalueEnumeration.spectralRadius_eq_iSup`: the spectral radius is the largest
  modulus of the values of an enumeration, and is zero for a matrix with no rows.
* `Matrix.eNorm_det_le_spectralRadius_pow`: if the characteristic polynomial of an `n × n` matrix
  splits, the norm of its determinant is at most the `n`-th power of its spectral radius.
* `Matrix.forall_mem_spectrum_symmetricPower_abs_logb_norm_le_iff`: if the characteristic
  polynomial of `A` splits and `k ≠ 0`, the eigenvalues `z` of the `k`-th symmetric power of `A`
  satisfy `|log_b |z|| ≤ k c` exactly if those of `A` satisfy `|log_b |z|| ≤ c`.
* `Matrix.IsHermitian.isEigenvalueEnumeration_eigenvalues`,
  `Matrix.IsHermitian.isEigenvalueEnumeration_eigenvalues₀`: the eigenvalues of a Hermitian
  matrix enumerate its spectrum.
-/

public section

namespace Matrix

variable {n K : Type*} [Fintype n] [DecidableEq n]

/-- Over a normed field, the spectral radius of `A` is the largest norm of the values of an
enumeration of its eigenvalues; it is `0` for a matrix with no rows. -/
theorem IsEigenvalueEnumeration.spectralRadius_eq_iSup [NormedField K] {A : Matrix n n K}
    {α : n → K} (h : A.IsEigenvalueEnumeration α) :
    spectralRadius K A = ⨆ i, ‖α i‖ₑ := by
  rw [spectralRadius_eq_of_unital, ← h.range_eq_spectrum, iSup_range]

/-- Over a normed field, if the characteristic polynomial of `A` splits, then the norm of the
determinant of `A` is at most the `n`-th power of the spectral radius of `A`, where `n` is the
number of rows. -/
theorem eNorm_det_le_spectralRadius_pow [NormedField K] {A : Matrix n n K}
    (hA : A.charpoly.Splits) : ‖A.det‖ₑ ≤ spectralRadius K A ^ Fintype.card n := by
  obtain ⟨α, hα⟩ := (exists_isEigenvalueEnumeration_iff_splits A).2 hA
  rw [← hα.prod_eq_det, eNorm_eq_nnNorm, nnNorm_prod]
  push_cast
  rw [hα.spectralRadius_eq_iSup, ← Finset.card_univ]
  exact Finset.prod_le_pow_card _ _ _ fun i _ ↦ le_iSup (fun j ↦ ‖α j‖ₑ) i

/-- **The size of the eigenvalues of a symmetric power.** If the characteristic polynomial of `A`
splits and `k ≠ 0`, then `|log_b |z|| ≤ k c` for all eigenvalues `z` of the `k`-th symmetric power
of `A` exactly if `|log_b |z|| ≤ c` for all eigenvalues `z` of `A`. The reason is that the
eigenvalues of the symmetric power are the products of `k` eigenvalues of `A`, among them the `k`-th
powers. For the eigenvalue `0` the logarithm is `0` by convention. -/
theorem forall_mem_spectrum_symmetricPower_abs_logb_norm_le_iff [NormedField K] {A : Matrix n n K}
    (hA : A.charpoly.Splits) {k : ℕ} (hk : k ≠ 0) {b c : ℝ} :
    (∀ z ∈ spectrum K (A.symmetricPower k), |Real.logb b ‖z‖| ≤ k * c) ↔
      ∀ z ∈ spectrum K A, |Real.logb b ‖z‖| ≤ c := by
  obtain ⟨α, hα⟩ := (exists_isEigenvalueEnumeration_iff_splits A).2 hA
  rw [← (hα.symmetricPower k).range_eq_spectrum, ← hα.range_eq_spectrum, Set.forall_mem_range,
    Set.forall_mem_range]
  refine ⟨fun h i ↦ ?_, fun h s ↦ ?_⟩
  · have hi := h (Sym.replicate k i)
    rw [Sym.coe_replicate, Multiset.map_replicate, Multiset.prod_replicate, norm_pow,
      Real.logb_pow, abs_mul, Nat.abs_cast] at hi
    exact le_of_mul_le_mul_left hi (Nat.cast_pos.2 (Nat.pos_of_ne_zero hk))
  · rw [← normHom_apply, map_multiset_prod, Multiset.map_map]
    simpa using Real.abs_logb_multiset_prod_le (b := b) (c := c)
      (s := (s : Multiset n).map fun i ↦ ‖α i‖) (by simpa using fun i _ ↦ h i)

section RCLike

variable {𝕜 : Type*} [RCLike 𝕜]

/-- The real eigenvalues of a Hermitian matrix, read in the scalar field, enumerate its
eigenvalues. -/
theorem IsHermitian.isEigenvalueEnumeration_eigenvalues {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    A.IsEigenvalueEnumeration fun i ↦ (hA.eigenvalues i : 𝕜) := by
  rw [isEigenvalueEnumeration_iff_map_univ, hA.roots_charpoly_eq_eigenvalues, Function.comp_def]

/-- The eigenvalues of a Hermitian matrix indexed by `Fin k`, in decreasing order and read in
the scalar field, enumerate its eigenvalues. -/
theorem IsHermitian.isEigenvalueEnumeration_eigenvalues₀ {k : ℕ} {A : Matrix (Fin k) (Fin k) 𝕜}
    (hA : A.IsHermitian) :
    A.IsEigenvalueEnumeration
      fun i ↦ (hA.eigenvalues₀ (Fin.cast (Fintype.card_fin k).symm i) : 𝕜) := by
  rw [isEigenvalueEnumeration_iff_map_univ, hA.roots_charpoly_eq_eigenvalues₀]
  conv_rhs => rw [← Multiset.map_univ_val_equiv (finCongr (Fintype.card_fin k).symm),
    Multiset.map_map]
  simp only [Function.comp_def, finCongr_apply]

end RCLike

end Matrix
