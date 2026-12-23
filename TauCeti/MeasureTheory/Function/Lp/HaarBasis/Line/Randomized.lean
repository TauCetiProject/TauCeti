/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lp.HaarBasis.Line.Martingale
public import TauCeti.Analysis.Normed.Module.UMD.Randomized.OnCover

/-!
# Randomized finite Haar sums on shifted line grids

Each one-sided randomized martingale bound gives the corresponding bound for finite
Banach-valued Haar sums on every compatible shifted dyadic grid, with exactly the same
constant. Signs are assigned independently to individual cells, including cells of the
same generation. The upper and lower estimates are proved separately and do not assume
that the fibre is UMD.

The dyadic expectations of a finite Haar polynomial form a finite martingale. At a fixed
spatial point at most one cell of each generation contributes, so grouping the pieces by
generation preserves the randomized seminorm. This identifies the Haar tests with the
martingale difference tests without changing either one-sided constant.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §4.2, Theorem 4.2.13, pp. 287–290.
-/

public noncomputable section

open MeasureTheory Set Finset
open scoped ENNReal NNReal

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {b : ℤ → ℝ} (hb : IsDyadicOffset b) (f : ℝ → E) (s : Finset (ℤ × ℤ))
  {p : ℝ≥0∞}

omit [CompleteSpace E] in
private theorem gridPolynomial_fiber_eq (K : ℤ) (N : ℕ) (φ : s → Fin N)
    (hφ : ∀ i : s, K + (φ i : ℤ) = i.val.1) (j : Fin N) (x : ℝ) :
    (∑ i : s with φ i = j, gridPiece b i f x) =
      ∑ i ∈ s with i.1 = K + j, gridPiece b i f x := by
  have hφ' (i : s) : φ i = j ↔ i.val.1 = K + j := by
    have := hφ i
    constructor
    · rintro rfl
      omega
    · intro h
      apply Fin.ext
      omega
  simp only [sum_filter, hφ']
  exact Finset.sum_coe_sort s (fun i ↦ if i.1 = K + j then gridPiece b i f x else 0)

omit [CompleteSpace E] in
private theorem gridPolynomial_random_norm (K : ℤ) (N : ℕ) (φ : s → Fin N)
    (hφ : ∀ i : s, K + (φ i : ℤ) = i.val.1) :
    rademacherELpNorm
      (fun j : Fin N ↦ fun x ↦ ∑ i ∈ s with i.1 = K + j, gridPiece b i f x) p volume =
        rademacherELpNorm (fun i : s ↦ gridPiece b i f) p volume := by
  have heq := gridPolynomial_fiber_eq (b := b) f s K N φ hφ
  simp_rw [← heq]
  apply rademacherELpNorm_sum_fiberwise _ _ _ φ
    (fun i ↦ by simpa only [gridPiece_def] using
      (memLp_haarPiece p _ _ f).aestronglyMeasurable)
  exact .of_forall fun x i hi j hj hij ↦ by
    have hgen : i.val.1 = j.val.1 := by rw [← hφ i, ← hφ j, hij]
    have hmem {a : s} (ha : gridPiece b a f x ≠ 0) :
        x ∈ dyadicGridCell b a.val.1 a.val.2 := by
      by_contra hn
      exact ha (gridPiece_of_notMem hn f)
    apply Subtype.ext
    apply Prod.ext hgen
    exact (dyadicGridIndex_eq_iff.mpr (hmem hi)).symm.trans
      (by simpa only [hgen] using dyadicGridIndex_eq_iff.mpr (hmem hj))

namespace UMD

/-- Each upper or lower randomized martingale bound controls the corresponding finite
Haar sum on every compatible shifted line grid, with the same constant. Signs are
independent for individual cells. No bound in the opposite direction is assumed,
and no integrability assumption is needed on the input of the Haar projections. -/
theorem RandomBound.le_sum_gridPiece {upper : Bool} {C : ℝ≥0}
    (hC : RandomBound E upper p C) (hp : 1 ≤ p) (hptop : p ≠ ∞)
    (hb : IsDyadicOffset b) (f : ℝ → E) (s : Finset (ℤ × ℤ)) :
    (if upper then rademacherELpNorm (fun i : s ↦ gridPiece b i f) p volume
      else eLpNorm (fun x ↦ ∑ i ∈ s, gridPiece b i f x) p volume) ≤
      C * (if upper then eLpNorm (fun x ↦ ∑ i ∈ s, gridPiece b i f x) p volume
        else rademacherELpNorm (fun i : s ↦ gridPiece b i f) p volume) := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  let K := s.inf' hs Prod.fst
  let L := s.sup' hs Prod.fst + 1
  let N := (L - K).toNat
  have hwin (i : s) : K ≤ i.val.1 ∧ i.val.1 < L := by
    have hlo := Finset.inf'_le Prod.fst i.property
    have hhi := Finset.le_sup' Prod.fst i.property
    constructor <;> dsimp only [K, L] <;> omega
  let φ : s → Fin N := fun i ↦ ⟨(i.val.1 - K).toNat, by
    have := hwin i
    dsimp only [N]
    omega⟩
  have hφ (i : s) : K + (φ i : ℤ) = i.val.1 := by
    have := hwin i
    dsimp only [φ]
    omega
  have hplain : (fun x ↦ ∑ j : Fin N,
      ∑ i ∈ s with i.1 = K + j, gridPiece b i f x) =
        fun x ↦ ∑ i ∈ s, gridPiece b i f x := by
    funext x
    have hsums := Finset.sum_fiberwise (s := Finset.univ) φ
      (fun i : s ↦ gridPiece b i f x)
    simp only [gridPolynomial_fiber_eq (b := b) f s K N φ hφ] at hsums
    exact hsums.trans (Finset.sum_coe_sort s (fun i ↦ gridPiece b i f x))
  have h := hC.le_of_lpDifferences (hb.lpDifferences_sum_gridPiece f s K N hp) hp hptop
  rwa [hplain, gridPolynomial_random_norm f s K N φ hφ] at h

end UMD

end TauCeti
