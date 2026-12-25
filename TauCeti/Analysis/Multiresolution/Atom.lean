/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.L2Space
public import TauCeti.MeasureTheory.Function.Lp.Dilation

/-!
# Dyadic atoms in `L²(ℝ)`

For `g ∈ L²(ℝ)`, the atom of level `j ∈ ℤ` and position `k ∈ ℤ` is
`g_{j,k}(x) = 2^{j/2} g(2^j x - k)`. Multiresolution analyses and wavelet bases consist of the
atoms of a scaling function and of a wavelet.

The map `g ↦ g_{j,k}` is a linear isometric equivalence, and it is defined as such, so that
linearity, continuity and the preservation of inner products and of orthonormal families are those
of any isometry. Atoms of atoms are atoms again, as long as the inner level is nonnegative or the
outer position is `0`.

## Main definitions

* `TauCeti.L2R`: the real Hilbert space `L²(ℝ)`.
* `TauCeti.waveletAtom`: the isometry `g ↦ g_{j,k}`.

## Main results

* `TauCeti.coeFn_waveletAtom`: the pointwise formula, almost everywhere.
* `TauCeti.waveletAtom_waveletAtom`, `TauCeti.waveletAtom_zero_waveletAtom`,
  `TauCeti.waveletAtom_waveletAtom_zero`: atoms of atoms.
* `TauCeti.orthonormal_waveletAtom`: if the integer translates of `f` are orthonormal, then so are
  its atoms of any level.
* `TauCeti.hasSum_smul_waveletAtom`: a two-scale relation passes to all levels.

## References

* A. Cohen, *Numerical Analysis of Wavelet Methods*, Studies in Mathematics and its Applications
  32, North-Holland, 2003, §2.2.
* R. A. DeVore, *Nonlinear approximation*, Acta Numerica 7 (1998), 51–150, §7.
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace TauCeti

/-- The real Hilbert space `L²(ℝ)` of square integrable functions on the line. -/
abbrev L2R : Type := Lp ℝ 2 (volume : Measure ℝ)

/-- The atom `g_{j,k} = 2^{j/2} g(2^j · - k)` of level `j` and position `k`, as a linear isometric
equivalence of `L²(ℝ)` in `g`: translation by `k` followed by the normalized dilation by
`2^{-j}`. -/
def waveletAtom (j k : ℤ) : L2R ≃ₗᵢ[ℝ] L2R :=
  ((volume : Measure ℝ).translateLp 2 (-(k : ℝ))).trans
    ((volume : Measure ℝ).dilateLp ℝ 2 ((2 : ℝ) ^ (-j)) (zpow_pos two_pos _))

/-- The atom `g_{j,k}` is the normalized dilation by `2^{-j}` of the translate of `g` by `k`. -/
theorem waveletAtom_apply (j k : ℤ) (g : L2R) :
    waveletAtom j k g = (volume : Measure ℝ).dilateLp ℝ 2 ((2 : ℝ) ^ (-j)) (zpow_pos two_pos _)
      ((volume : Measure ℝ).translateLp 2 (-(k : ℝ)) g) :=
  (rfl)

/-- The atom of a class with representative `g` is almost everywhere `x ↦ 2^{j/2} g(2^j x - k)`. -/
theorem coeFn_waveletAtom_of_ae_eq (j k : ℤ) {f : L2R} {g : ℝ → ℝ} (hf : f =ᵐ[volume] g) :
    waveletAtom j k f =ᵐ[volume] fun x ↦ (2 : ℝ) ^ ((j : ℝ) / 2) * g (2 ^ j * x - k) := by
  have h1 := (Measure.coeFn_translateLp (mu := volume) (-(k : ℝ)) f).trans
    ((measurePreserving_add_right volume (-(k : ℝ))).quasiMeasurePreserving.ae_eq_comp hf)
  refine (Measure.coeFn_dilateLp_of_ae_eq (𝕜 := ℝ) (zpow_pos two_pos (-j)) h1).trans
    (.of_forall fun x ↦ ?_)
  have h2 : ((2 : ℝ) ^ (-j)) ^ (-((Module.finrank ℝ ℝ : ℝ) / (2 : ℝ≥0∞).toReal)) =
      2 ^ ((j : ℝ) / 2) := by
    rw [← Real.rpow_intCast, ← Real.rpow_mul two_pos.le]
    congr 1
    simp
    ring
  simp only [h2, ← zpow_neg, neg_neg, smul_eq_mul, Function.comp_apply, sub_eq_add_neg]

/-- The atom `f_{j,k}` is almost everywhere `x ↦ 2^{j/2} f(2^j x - k)`. -/
theorem coeFn_waveletAtom (j k : ℤ) (f : L2R) :
    waveletAtom j k f =ᵐ[volume] fun x ↦ (2 : ℝ) ^ ((j : ℝ) / 2) * f (2 ^ j * x - k) :=
  coeFn_waveletAtom_of_ae_eq j k .rfl

/-- The atom of level `0` and position `0` is the function itself. -/
@[simp]
theorem waveletAtom_zero_zero (f : L2R) : waveletAtom 0 0 f = f :=
  Lp.ext <| (coeFn_waveletAtom 0 0 f).trans <| .of_forall fun x ↦ by simp

/-- Dilating an atom by `2^{-i}` raises its level by `i` and keeps its position. -/
@[simp]
theorem waveletAtom_zero_waveletAtom (i j k : ℤ) (f : L2R) :
    waveletAtom i 0 (waveletAtom j k f) = waveletAtom (i + j) k f := by
  refine Lp.ext <| (coeFn_waveletAtom_of_ae_eq i 0 (coeFn_waveletAtom j k f)).trans <|
    .trans (.of_forall fun x ↦ ?_) (coeFn_waveletAtom (i + j) k f).symm
  simp only [Int.cast_zero, sub_zero, Int.cast_add, add_div, Real.rpow_add two_pos,
    zpow_add₀ (two_ne_zero' ℝ)]
  ring_nf

/-- The atom of level `i` and position `k` of an atom of level `m ≥ 0` and position `n` is the atom
of level `i + m` and position `2^m k + n`. -/
theorem waveletAtom_waveletAtom (i k n : ℤ) (m : ℕ) (f : L2R) :
    waveletAtom i k (waveletAtom m n f) = waveletAtom (i + m) (2 ^ m * k + n) f := by
  refine Lp.ext <| (coeFn_waveletAtom_of_ae_eq i k (coeFn_waveletAtom m n f)).trans <|
    .trans (.of_forall fun x ↦ ?_) (coeFn_waveletAtom (i + m) (2 ^ m * k + n) f).symm
  simp only [Int.cast_add, add_div, Real.rpow_add two_pos, zpow_add₀ (two_ne_zero' ℝ),
    zpow_natCast, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, ← mul_assoc]
  ring_nf

/-- The atom of level `i` and position `k` of the translate of `f` by `n` is the atom of `f` of
level `i` and position `k + n`. -/
@[simp]
theorem waveletAtom_waveletAtom_zero (i k n : ℤ) (f : L2R) :
    waveletAtom i k (waveletAtom 0 n f) = waveletAtom i (k + n) f := by
  simpa using waveletAtom_waveletAtom i k n 0 f

/-- The inverse of the dilation by `2^{-j}` is the dilation by `2^j`. -/
@[simp]
theorem waveletAtom_zero_right_symm (j : ℤ) : (waveletAtom j 0).symm = waveletAtom (-j) 0 :=
  LinearIsometryEquiv.ext fun f ↦ (LinearIsometryEquiv.symm_apply_eq _).2 <| by
    simp

/-- The inverse of the translation by `k` is the translation by `-k`. -/
@[simp]
theorem waveletAtom_zero_left_symm (k : ℤ) : (waveletAtom 0 k).symm = waveletAtom 0 (-k) :=
  LinearIsometryEquiv.ext fun f ↦ (LinearIsometryEquiv.symm_apply_eq _).2 <| by
    simp

/-- If the integer translates of `f` are orthonormal, then so are the atoms `f_{j,k}`, `k ∈ ℤ`, of
every level `j`. -/
theorem orthonormal_waveletAtom {f : L2R} (hf : Orthonormal ℝ fun k : ℤ ↦ waveletAtom 0 k f)
    (j : ℤ) : Orthonormal ℝ fun k : ℤ ↦ waveletAtom j k f := by
  simpa [Function.comp_def] using hf.comp_linearIsometryEquiv (waveletAtom j 0)

/-- If `g = ∑ₙ cₙ f_{1,n}`, then `g_{j,k} = ∑ₙ cₙ f_{j+1,n+2k}` for every level `j` and position
`k`: a two-scale relation passes to all levels. -/
theorem hasSum_smul_waveletAtom {c : ℤ → ℝ} {f g : L2R}
    (h : HasSum (fun n : ℤ ↦ c n • waveletAtom 1 n f) g) (j k : ℤ) :
    HasSum (fun n : ℤ ↦ c n • waveletAtom (j + 1) (n + 2 * k) f) (waveletAtom j k g) := by
  refine (h.mapL (waveletAtom j k : L2R →L[ℝ] L2R)).congr_fun fun n ↦ ?_
  have := waveletAtom_waveletAtom j k n 1 f
  simp only [Nat.cast_one, pow_one] at this
  simp [this, add_comm n]

end TauCeti
