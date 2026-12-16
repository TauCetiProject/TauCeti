/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Compact order intervals for the Loewner order

For the Loewner order on square matrices over `ℝ` or `ℂ` (`open scoped MatrixOrder`), every closed
interval `Set.Icc a b` is compact. If the interval is nonempty, then `b - a` is positive
semidefinite and every `x` in it has `0 ≤ x - a ≤ b - a`, so the spectrum of `x - a` lies in
`[0, r]` for any upper bound `r` of the spectrum of `b - a`; the `ℓ²` operator norm of `x - a`,
which is its spectral radius, is then at most `r`. The interval is closed because the Loewner
order is.

This is the compactness behind fixed-point arguments on sets of matrices such as
`{S | α • 1 ≤ S ≤ β • 1}`, which are also convex.

Reindexing rows and columns along one equivalence preserves and reflects the Loewner order.
Congruence by a rectangular matrix preserves the Loewner order. If the spectra of two Hermitian
matrices lie in an interval `[a, b]`, then both lie between `a • 1` and `b • 1`, hence so does each
convex combination of them, whose spectrum therefore lies in `[a, b]` as well. A scalar lower bound
`c ≤ A` of a Hermitian matrix places its spectrum in every upper set containing `c`, and the least
eigenvalue is such a bound. A positive semidefinite matrix is bounded, up to the weights `1 + ε`
and `1 + ε⁻¹`, by its compressions to a Hermitian `P` and to `1 - P`.

## Main statements

* `Matrix.instCompactIccSpace`: the Loewner order on `Matrix n n 𝕜` has compact closed intervals.
* `Matrix.submatrix_le_submatrix_iff`: `A.submatrix e e ≤ B.submatrix e e ↔ A ≤ B` for an
  equivalence `e`.
* `Matrix.conjTranspose_mul_mul_le_conjTranspose_mul_mul`: rectangular congruence is monotone.
* `Matrix.exists_le_mul_eq_mul_smul`: a positive semidefinite matrix has a majorant preserving
  the range of a given isometry, with prescribed scaling of its compression.
* `Matrix.IsHermitian.spectrum_one_sub_smul_add_smul_subset`: the real spectrum of a convex
  combination of Hermitian matrices whose spectra lie in an interval lies in that interval.
* `Matrix.IsHermitian.exists_mem_algebraMap_le`: the least eigenvalue is a scalar lower bound.
* `Matrix.IsHermitian.spectrum_subset_of_algebraMap_le`: a scalar lower bound `c ≤ B` places the
  spectrum of `B` in every upper set containing `c`.
* `Matrix.le_smul_mul_mul_add_smul_mul_mul`: the weighted pinching bound
  `A ≤ (1 + ε) • (P * A * P) + (1 + ε⁻¹) • ((1 - P) * A * (1 - P))` for `0 ≤ A` and Hermitian `P`.
-/

public section

open scoped MatrixOrder ComplexOrder

namespace Matrix

/-- Congruence by a fixed rectangular matrix preserves the Loewner order. -/
theorem conjTranspose_mul_mul_le_conjTranspose_mul_mul {m n 𝕜 : Type*} [RCLike 𝕜] [Fintype m]
    (V : Matrix m n 𝕜) {A B : Matrix m m 𝕜} (h : A ≤ B) :
    Vᴴ * A * V ≤ Vᴴ * B * V := by
  simpa only [le_iff, Matrix.mul_sub, Matrix.sub_mul] using
    (le_iff.mp h).conjTranspose_mul_mul_same V

/-- The dilation step: for an isometry `V`, a positive semidefinite `A` and `s ≠ 0`, there is a
matrix `B ≥ A` with `B V = V ((1 + s²) Vᴴ A V)`, namely `B = A + Rᴴ A R` with
`R = s V Vᴴ - s⁻¹ (1 - V Vᴴ)`. -/
theorem exists_le_mul_eq_mul_smul {m n 𝕜 : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [DecidableEq n] (V : Matrix m n 𝕜) {A : Matrix m m 𝕜} (hA0 : 0 ≤ A) (hV : Vᴴ * V = 1)
    {s : ℝ} (hs : s ≠ 0) :
    ∃ B, A ≤ B ∧ B * V = V * ((1 + s ^ 2) • (Vᴴ * A * V)) := by
  classical
  set P : Matrix m m 𝕜 := V * Vᴴ with hP
  set R : Matrix m m 𝕜 := s • P - s⁻¹ • (1 - P) with hR
  have hPV : P * V = V := by rw [hP, Matrix.mul_assoc, hV, Matrix.mul_one]
  have hRV : R * V = s • V := by
    simp [hR, Matrix.sub_mul, Matrix.smul_mul, hPV]
  have hRs : star R = R := by
    simp [hR, hP, star_eq_conjTranspose]
  refine ⟨A + star R * A * R, le_add_of_nonneg_right (star_left_conjugate_nonneg hA0 R), ?_⟩
  have hRAV : R * (A * V) = s • (P * (A * V)) - s⁻¹ • (A * V - P * (A * V)) := by
    simp only [hR, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul]
  calc (A + star R * A * R) * V = A * V + s • (R * (A * V)) := by
        simp only [Matrix.add_mul, hRs, Matrix.mul_assoc, hRV, Matrix.mul_smul]
    _ = (1 + s ^ 2) • (P * (A * V)) := by
        rw [hRAV]
        match_scalars <;> field_simp <;> ring
    _ = V * ((1 + s ^ 2) • (Vᴴ * A * V)) := by
        simp only [hP, Matrix.mul_assoc, Matrix.mul_smul]

variable {n 𝕜 : Type*} [RCLike 𝕜] [Finite n]

open scoped ContinuousFunctionalCalculus in
/-- Closed intervals of the Loewner order on square matrices are compact. -/
instance instCompactIccSpace : CompactIccSpace (Matrix n n 𝕜) where
  isCompact_Icc {a b} := by
    classical
    have := Fintype.ofFinite n
    rcases (Set.Icc a b).eq_empty_or_nonempty with h | ⟨x₀, hx₀⟩
    · simp [h]
    have hba : 0 ≤ b - a := sub_nonneg.2 (hx₀.1.trans hx₀.2)
    obtain ⟨r, hr⟩ := (isCompact_iff_compactSpace.mpr inferInstance :
      IsCompact (spectrum ℝ (b - a))).bddAbove
    have hbar : b - a ≤ algebraMap ℝ _ r :=
      le_algebraMap_of_spectrum_le (fun x hx ↦ hr hx) hba.isSelfAdjoint
    -- Measure the interval with the `ℓ²` operator norm, whose topology is the entrywise one.
    open scoped Matrix.Norms.L2Operator in
    let := Matrix.l2OpNormedAlgebraReal (n := n) (𝕜 := 𝕜)
    refine Metric.isCompact_of_isClosed_isBounded isClosed_Icc
      ((Metric.isBounded_closedBall (x := a) (r := max r 0)).subset fun x hx ↦ ?_)
    have hy : 0 ≤ x - a := sub_nonneg.2 hx.1
    have hyr : x - a ≤ algebraMap ℝ _ r := (sub_le_sub_right hx.2 a).trans hbar
    rw [Metric.mem_closedBall, dist_eq_norm, ← cfc_id' ℝ (x - a) hy.isSelfAdjoint]
    refine norm_cfc_le (le_max_right _ _) fun t ht ↦ ?_
    have h₁ := (StarOrderedRing.nonneg_iff_spectrum_nonneg _ hy.isSelfAdjoint).1 hy t ht
    have h₂ := (le_algebraMap_iff_spectrum_le (ha := hy.isSelfAdjoint)).1 hyr t ht
    rw [Real.norm_eq_abs, abs_of_nonneg h₁]
    exact h₂.trans (le_max_left _ _)

omit [Finite n] in
/-- Reindexing rows and columns along one equivalence preserves and reflects the Loewner order. -/
@[simp]
theorem submatrix_le_submatrix_iff {m : Type*} (e : m ≃ n) {A B : Matrix n n 𝕜} :
    A.submatrix e e ≤ B.submatrix e e ↔ A ≤ B := by
  have h : (B - A).submatrix e e = B.submatrix e e - A.submatrix e e := by
    rw [submatrix_sub, Pi.sub_apply, Pi.sub_apply]
  rw [le_iff, le_iff, ← h]
  exact posSemidef_submatrix_equiv e

omit [Finite n] in
/-- The real spectrum of a convex combination of Hermitian matrices whose real spectra lie in an
interval `I` (an order-connected set) lies in `I`. -/
theorem IsHermitian.spectrum_one_sub_smul_add_smul_subset [Fintype n] [DecidableEq n]
    {A B : Matrix n n 𝕜} (hA : A.IsHermitian) (hB : B.IsHermitian) {I : Set ℝ} (hI : I.OrdConnected)
    (hAI : spectrum ℝ A ⊆ I) (hBI : spectrum ℝ B ⊆ I) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    spectrum ℝ ((1 - t) • A + t • B) ⊆ I := by
  set C := (1 - t) • A + t • B
  have hC : C.IsHermitian :=
    (hA.smul (IsSelfAdjoint.all _)).add (hB.smul (IsSelfAdjoint.all _))
  intro x hx
  -- The spectra of `A` and `B` together have a least element `a` and a greatest element `b`.
  have hne : (spectrum ℝ A ∪ spectrum ℝ B).Nonempty := by
    obtain ⟨i, -⟩ := (hC.spectrum_real_eq_range_eigenvalues ▸ hx :)
    exact ⟨_, Or.inl (hA.eigenvalues_mem_spectrum_real i)⟩
  have hfin : (spectrum ℝ A ∪ spectrum ℝ B).Finite :=
    A.finite_real_spectrum.union B.finite_real_spectrum
  obtain ⟨a, ha, hamin⟩ := Set.exists_min_image _ id hfin hne
  obtain ⟨b, hb, hbmax⟩ := Set.exists_max_image _ id hfin hne
  -- Squeeze `C` between `a • 1` and `b • 1`.
  have hconv (c : ℝ) : algebraMap ℝ (Matrix n n 𝕜) c =
      (1 - t) • algebraMap ℝ (Matrix n n 𝕜) c + t • algebraMap ℝ (Matrix n n 𝕜) c := by
    rw [← add_smul, sub_add_cancel, one_smul]
  have hlo : algebraMap ℝ (Matrix n n 𝕜) a ≤ C := by
    rw [hconv]
    exact add_le_add
      (smul_le_smul_of_nonneg_left (algebraMap_le_of_le_spectrum
        (fun y hy ↦ hamin y (Or.inl hy)) hA.isSelfAdjoint) (sub_nonneg.2 ht.2))
      (smul_le_smul_of_nonneg_left (algebraMap_le_of_le_spectrum
        (fun y hy ↦ hamin y (Or.inr hy)) hB.isSelfAdjoint) ht.1)
  have hhi : C ≤ algebraMap ℝ (Matrix n n 𝕜) b := by
    rw [hconv]
    exact add_le_add
      (smul_le_smul_of_nonneg_left (le_algebraMap_of_spectrum_le
        (fun y hy ↦ hbmax y (Or.inl hy)) hA.isSelfAdjoint) (sub_nonneg.2 ht.2))
      (smul_le_smul_of_nonneg_left (le_algebraMap_of_spectrum_le
        (fun y hy ↦ hbmax y (Or.inr hy)) hB.isSelfAdjoint) ht.1)
  have hs : ∀ y ∈ spectrum ℝ A ∪ spectrum ℝ B, y ∈ I := fun y hy ↦ hy.elim (@hAI y) (@hBI y)
  exact hI.out (hs a ha) (hs b hb)
    ⟨(algebraMap_le_iff_le_spectrum (ha := hC.isSelfAdjoint)).1 hlo x hx,
      (le_algebraMap_iff_spectrum_le (ha := hC.isSelfAdjoint)).1 hhi x hx⟩

section Spectrum

omit [Finite n]
variable [Fintype n] [DecidableEq n]

/-- A Hermitian matrix over a nonempty index type dominates a scalar from every set containing its
spectrum, namely its least eigenvalue. -/
theorem IsHermitian.exists_mem_algebraMap_le [Nonempty n] {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    {I : Set ℝ} (hAI : spectrum ℝ A ⊆ I) : ∃ c ∈ I, algebraMap ℝ (Matrix n n 𝕜) c ≤ A := by
  obtain ⟨c, hc, hmin⟩ := Set.exists_min_image _ id A.finite_real_spectrum
    (ContinuousFunctionalCalculus.spectrum_nonempty A hA.isSelfAdjoint)
  exact ⟨c, hAI hc, algebraMap_le_of_le_spectrum hmin hA.isSelfAdjoint⟩

/-- A Hermitian matrix dominating a scalar from an upper set `I` of `ℝ` has its spectrum in `I`. -/
theorem IsHermitian.spectrum_subset_of_algebraMap_le {B : Matrix n n 𝕜} (hB : B.IsHermitian)
    {I : Set ℝ} (hI : IsUpperSet I) {c : ℝ} (hc : c ∈ I)
    (h : algebraMap ℝ (Matrix n n 𝕜) c ≤ B) : spectrum ℝ B ⊆ I := fun x hx ↦
  hI ((algebraMap_le_iff_le_spectrum hB.isSelfAdjoint).1 h x hx) hc

/-- The weighted pinching bound: for `0 ≤ A`, a Hermitian `P` and `ε > 0`,
`A ≤ (1 + ε) • (P * A * P) + (1 + ε⁻¹) • ((1 - P) * A * (1 - P))`. When `P` is a projection, this
bounds `A` by its two diagonal blocks for the decomposition `1 = P + (1 - P)`. -/
theorem le_smul_mul_mul_add_smul_mul_mul {A P : Matrix n n 𝕜} (hA : 0 ≤ A) (hP : Pᴴ = P) {ε : ℝ}
    (hε : 0 < ε) : A ≤ (1 + ε) • (P * A * P) + (1 + ε⁻¹) • ((1 - P) * A * (1 - P)) := by
  set R : Matrix n n 𝕜 := ε • P - (1 - P) with hR_def
  have hR : Rᴴ = R := by
    simp [hR_def, conjTranspose_sub, conjTranspose_smul, hP]
  have h0 : 0 ≤ ε⁻¹ • (Rᴴ * A * R) := by
    refine smul_nonneg (inv_nonneg.2 hε.le) ?_
    simpa using R.conjTranspose_mul_mul_le_conjTranspose_mul_mul hA
  rw [← sub_nonneg]
  convert h0 using 1
  rw [hR, hR_def]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    Matrix.mul_one, smul_sub, smul_smul]
  match_scalars <;> field_simp <;> ring

end Spectrum

end Matrix
