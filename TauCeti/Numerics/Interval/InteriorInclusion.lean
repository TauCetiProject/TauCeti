/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import TauCeti.Numerics.Interval.Matrix
import TauCeti.Algebra.Order.Interval.Basic
import TauCeti.Analysis.Matrix.ApproximateInverse
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.CollatzWielandt

/-!
# Interior inclusion bounds the spectral radius

If the affine map `x ↦ z + C₀ x`, for a real square matrix `C₀`, sends a box `X` (a product of
nonempty compact intervals) into its interior, then the spectral radius of `C₀`, viewed as a
complex matrix, is less than one. More precisely, writing `w j` for the width of `X j`, strict
inclusion implies `∑ j, |C₀ i j| * w j < w i` for every row `i`. This is the inequality
`|C| rad(X) < rad(X)` of Rump's proof of Lemma 10.5.

The hypothesis is on the real affine image of the box. For an interval matrix `C` and an interval
vector `Z`, interval arithmetic encloses this image in the box of `Z + C X` whenever `z ∈ box Z` and
`C₀ ∈ matrixBox C`, so the hypothesis is weaker than Rump's interval inclusion `Z + C X ⊆ int X`.

The bound also gives nonsingularity. If, for a real square matrix `R`, a real vector `z` and an
interval matrix `J`, the map `y ↦ z + (I - R M) y` sends `X` into its interior for every
`M ∈ matrixBox J`, then `R` and every matrix of `matrixBox J` are nonsingular.

## Main results

* `TauCeti.sum_norm_mul_lt_of_mapsTo_interior`: strict affine inclusion of a finite-dimensional
  box gives the strict inequality `∑ j, |C₀ i j| * ((X j).snd - (X j).fst) < (X i).snd - (X i).fst`
  for every row `i`.
* `Matrix.spectralRadius_lt_one_of_mapsTo_interior_of_fintype`: over any finite index type, if
  `x ↦ z + C₀ x` maps `box X` into its interior, then
  `spectralRadius ℂ (C₀.map (algebraMap ℝ ℂ)) < 1`.
* `Matrix.spectralRadius_lt_one_of_mapsTo_interior`: the same spectral-radius bound for matrices
  indexed by `Fin n`.
* `TauCeti.det_ne_zero_of_forall_mem_matrixBox_mapsTo_interior`: over any finite index type, if, for
  a vector `z`, `z + (1 - R * M) *ᵥ y` lies in the interior of `box X` for all `M ∈ matrixBox J` and
  `y ∈ box X`, then `R` and every matrix of `matrixBox J` are nonsingular.
* `TauCeti.spectralRadius_lt_one_of_intervalMulVec_of_fintype`: over any finite index type, if the
  box of the interval-arithmetic enclosure `Z + C X` is contained in the interior of `box X`, then
  every real matrix `C₀ ∈ matrixBox C` has `spectralRadius ℂ (C₀.map (algebraMap ℝ ℂ)) < 1`.
* `TauCeti.spectralRadius_lt_one_of_intervalMulVec`: the same interval-data bound for matrices
  indexed by `Fin n`.

For an empty index type, the space of vectors is a single point and every box is the whole space,
so the hypotheses of the spectral theorems and of the nonsingularity theorem hold automatically. The
unique empty matrix has spectral radius zero and determinant one.

## References

* S. M. Rump, *Verification methods: rigorous results using floating-point arithmetic*,
  Acta Numerica 19 (2010), 287–449, Lemma 10.5, p. 342.
* lean-NASC, commit `e3d2bb7`, `NASC/VerifiedComputation/Enclosures.lean`, theorem
  `NASC.realMatrixSpectralRadius_lt_one_of_image_subset_interior`. That formalization uses
  diagonal similarity and an operator-norm bound; the proofs here use a weighted
  Collatz–Wielandt bound instead.
-/

public section

open scoped Interval Matrix

namespace TauCeti

/-- **Interior inclusion bounds weighted row sums.** If the affine map `x ↦ z + C x` sends `box X`
into its interior, then `∑ j, |C i j| * w j < w i` for every row `i`, where `w j` is the width
`(X j).snd - (X j).fst`. -/
theorem sum_norm_mul_lt_of_mapsTo_interior {ι : Type*} [Fintype ι] {C : Matrix ι ι ℝ}
    {z : ι → ℝ} {X : ι → NonemptyInterval ℝ}
    (h : ∀ x ∈ box X, z + C *ᵥ x ∈ interior (box X)) (i : ι) :
    ∑ j, ‖C i j‖ * ((X j).snd - (X j).fst) < (X i).snd - (X i).fst := by
  simp only [interior_box, Set.mem_univ_pi, Set.mem_Ioo, Pi.add_apply] at h
  obtain ⟨x, hx, y, hy, hsum⟩ := exists_forall_mem_sum_abs_mul_eq_sub (C i) X
  simp only [Real.norm_eq_abs, hsum]
  have hx' := (h x (mem_box.mpr hx) i).2
  have hy' := (h y (mem_box.mpr hy) i).1
  rw [Matrix.mulVec_apply_eq_sum] at hx' hy'
  linarith

end TauCeti

namespace Matrix

open TauCeti

/-- **Interior inclusion bounds the spectral radius.** Over any finite index type, if the affine
map `x ↦ z + C x` sends `box X` into its interior, then the spectral radius of `C`, viewed as a
complex matrix, is less than one. -/
theorem spectralRadius_lt_one_of_mapsTo_interior_of_fintype {ι : Type*} [Fintype ι]
    (C : Matrix ι ι ℝ) (z : ι → ℝ) (X : ι → NonemptyInterval ℝ)
    (h : ∀ x ∈ box X, z + C *ᵥ x ∈ interior (box X)) :
    spectralRadius ℂ (C.map (algebraMap ℝ ℂ)) < 1 := by
  refine (C.map (algebraMap ℝ ℂ)).spectralRadius_lt_one_of_sum_norm_mul_lt
    (w := fun j ↦ (X j).snd - (X j).fst)
    (fun j ↦ sub_nonneg.2 (X j).fst_le_snd) fun i ↦ ?_
  simpa only [Matrix.map_apply, norm_algebraMap', Real.norm_eq_abs] using
    sum_norm_mul_lt_of_mapsTo_interior h i

/-- **Interior inclusion bounds the spectral radius.** If the affine map `x ↦ z + C x` sends
`box X` into its interior, then the spectral radius of `C`, viewed as a complex matrix, is less
than one. This is the specialization of
`spectralRadius_lt_one_of_mapsTo_interior_of_fintype` to `Fin n`. -/
theorem spectralRadius_lt_one_of_mapsTo_interior {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (z : Fin n → ℝ) (X : Fin n → NonemptyInterval ℝ)
    (h : ∀ x ∈ box X, z + C *ᵥ x ∈ interior (box X)) :
    spectralRadius ℂ (C.map (algebraMap ℝ ℂ)) < 1 :=
  spectralRadius_lt_one_of_mapsTo_interior_of_fintype C z X h

end Matrix

namespace TauCeti

/-- **Nonsingularity from interior inclusion.** Let `ι` be finite and let `z : ι → ℝ`. If
`z + (1 - R * M) *ᵥ y` lies in the interior of `box X` for all `M ∈ matrixBox J` and `y ∈ box X`,
then `R` and every matrix of `matrixBox J` are nonsingular. -/
theorem det_ne_zero_of_forall_mem_matrixBox_mapsTo_interior {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R : Matrix ι ι ℝ} {X : ι → NonemptyInterval ℝ} {J : ι → ι → NonemptyInterval ℝ} {z : ι → ℝ}
    (hK : ∀ M ∈ matrixBox J, ∀ y ∈ box X, z + (1 - R * M) *ᵥ y ∈ interior (box X)) :
    R.det ≠ 0 ∧ ∀ M ∈ matrixBox J, M.det ≠ 0 := by
  have h (M : Matrix ι ι ℝ) (hM : M ∈ matrixBox J) : M.det ≠ 0 ∧ R.det ≠ 0 :=
    Matrix.det_ne_zero_of_spectralRadius_lt_one M R
      (Matrix.spectralRadius_lt_one_of_mapsTo_interior_of_fintype _ z X (hK M hM))
  obtain ⟨M, hM⟩ := matrixBox_nonempty J
  exact ⟨(h M hM).2, fun M hM ↦ (h M hM).1⟩

/-- **Interior inclusion for interval data.** Over any finite index type, if the box of the
interval-arithmetic enclosure `Z + C X` is contained in the interior of `box X`, then every real
matrix `C₀ ∈ matrixBox C`, viewed as a complex matrix, has spectral radius less than one. -/
theorem spectralRadius_lt_one_of_intervalMulVec_of_fintype {ι : Type*} [Fintype ι]
    (C : ι → ι → NonemptyInterval ℝ) (Z X : ι → NonemptyInterval ℝ)
    (h : box (fun i ↦ Z i + intervalMulVec C X i) ⊆ interior (box X)) :
    ∀ C₀ ∈ matrixBox C, spectralRadius ℂ (C₀.map (algebraMap ℝ ℂ)) < 1 := by
  intro C₀ hC₀
  apply Matrix.spectralRadius_lt_one_of_mapsTo_interior_of_fintype C₀ (fun i ↦ (Z i).fst) X
  intro x hx
  apply h
  refine mem_box.mpr fun i ↦ ?_
  rw [Pi.add_apply]
  exact NonemptyInterval.add_mem_add (mem_box.mp (fst_mem_box Z) i)
    (mulVec_apply_mem_intervalMulVec hC₀ (mem_box.mp hx) i)

/-- **Interior inclusion for interval data.** If the box of the interval-arithmetic enclosure
`Z + C X` is contained in the interior of `box X`, then every real matrix `C₀ ∈ matrixBox C`,
viewed as a complex matrix, has spectral radius less than one. This is the specialization of
`spectralRadius_lt_one_of_intervalMulVec_of_fintype` to `Fin n`. -/
theorem spectralRadius_lt_one_of_intervalMulVec {n : ℕ}
    (C : Fin n → Fin n → NonemptyInterval ℝ) (Z X : Fin n → NonemptyInterval ℝ)
    (h : box (fun i ↦ Z i + intervalMulVec C X i) ⊆ interior (box X)) :
    ∀ C₀ ∈ matrixBox C, spectralRadius ℂ (C₀.map (algebraMap ℝ ℂ)) < 1 :=
  spectralRadius_lt_one_of_intervalMulVec_of_fintype C Z X h

end TauCeti
