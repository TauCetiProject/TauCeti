/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Distribution.TemperateGrowth
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.RandomMatrix.Wigner.Basic
public import TauCeti.Analysis.Complex.NormSq

/-!
# Gaussian orthogonal and unitary ensembles

The matrix `gaussianEnsemble β n g` built from an array `g` of reals: for `β = 1` the real
symmetric matrix with entries `g (i, j)` above the diagonal and `√2 * g (i, i)` on it, and
otherwise the Hermitian matrix with entries `(g (i, j) + I * g (j, i)) / √2` above the diagonal
and `g (i, i)` on it, all divided by `√n`. With independent standard Gaussian entries this is the
GOE (`β = 1`) or the GUE (`β = 2`). Realizations are Wigner matrices
(`TauCeti.wignerMatrix`), which gives the Hermitian property and the second-moment computation.

## Main definitions

* `TauCeti.Probability.gaussianEnsemble`: the matrix built from the array `g`.
* `TauCeti.Probability.gaussianEnsembleCLM`: the matrix as a continuous real-linear map of the
  array.
* `TauCeti.Probability.gaussianWignerUpper` and `TauCeti.Probability.gaussianWignerDiag`: the
  entries, as functions of an array on `ℕ × ℕ`, of the Wigner matrix that gives the ensembles of
  all dimensions.

## Main results

* `TauCeti.Probability.gaussianEnsemble_corner_eq_wignerMatrix`: the ensembles of the corners of an
  array on `ℕ × ℕ` are the normalized corners of one Wigner matrix.
* `TauCeti.Probability.isHermitian_gaussianEnsemble`: the matrix is Hermitian.
* `TauCeti.Probability.im_gaussianEnsemble_one`,
  `TauCeti.Probability.im_gaussianEnsemble_of_lt_of_ne_one`, and
  `TauCeti.Probability.gaussianEnsemble_eq_gaussianEnsemble_two_of_ne_one`: imaginary-part and
  `β ≠ 1` entry properties.
* `TauCeti.Probability.exists_gaussianEnsemble_eq`: for `β ≠ 1` every Hermitian matrix arises from
  some array.
* `TauCeti.Probability.gaussianEnsemble_add` and `TauCeti.Probability.gaussianEnsemble_smul`: the
  matrix is real-linear in the array, so `TauCeti.Probability.gaussianEnsemble_eq_sum_smul_single`
  expands it in the ensembles of the unit arrays.
* `TauCeti.Probability.continuous_gaussianEnsemble` and
  `TauCeti.Probability.hasTemperateGrowth_gaussianEnsemble`: it depends continuously on the array,
  and has temperate growth in it.
* `TauCeti.Probability.norm_gaussianEnsemble_apply_sq_le`,
  `TauCeti.Probability.frobenius_norm_gaussianEnsemble_sq_le` and
  `TauCeti.Probability.lipschitzWith_gaussianEnsemble`: each entry has squared modulus at most
  `(g (i, j) ² + g (j, i) ²) / n`, so the matrix is `√2 / √n`-Lipschitz in the Euclidean
  coordinates of the array for the Frobenius norm.
* `TauCeti.Probability.l2_opNorm_gaussianEnsemble_sub_le`: the matrix is also
  `√2 / √n`-Lipschitz in the Euclidean coordinates of the array for the `L²` operator norm, which
  the Frobenius norm dominates.
* `TauCeti.Probability.hasLaw_gaussianEnsemble`: with independent `N(0, v)` coordinates the
  ensemble has the law of `√v` times the ensemble of standard Gaussian coordinates.
* `TauCeti.Probability.gaussianEnsemble_one_zero_zero_hasLaw` and
  `TauCeti.Probability.gaussianEnsemble_two_zero_zero_hasLaw`: the laws of the `1 × 1` ensembles,
  `N(0, 2)` and `N(0, 1)`.
* `TauCeti.Probability.integral_re_trace_gaussianEnsemble_one_sq_div` and
  `TauCeti.Probability.integral_re_trace_gaussianEnsemble_two_sq_div`: the normalized trace of
  the square has expectation `1 + 1 / n` for the GOE and `1` for the GUE.

## References

* G. W. Anderson, A. Guionnet, O. Zeitouni, *An Introduction to Random Matrices*, Cambridge
  University Press (2010), §2.5.
* T. Tao, *Topics in Random Matrix Theory*, Graduate Studies in Mathematics 132, AMS (2012),
  §2.6.
-/

public section

noncomputable section

open MeasureTheory Matrix ProbabilityTheory

namespace TauCeti

namespace Probability

section WignerEntries

variable {β : ℕ}

/-- The above-diagonal entry of the Wigner matrix of the Gaussian ensemble, as a function of the
pair `(ω (i, j), ω (j, i))` of coordinates: the first coordinate `x` for `β = 1`, and
`(x + I * y) / √2` otherwise. -/
def gaussianWignerUpperEntry (β : ℕ) (p : ℝ × ℝ) : ℂ :=
  if β = 1 then (p.1 : ℂ) else ((p.1 : ℂ) + Complex.I * p.2) / (Real.sqrt 2 : ℝ)

/-- The diagonal entry of the Wigner matrix of the Gaussian ensemble, as a function of the
coordinate `ω (i, i)`: it is `√2 * x` for `β = 1`, and `x` otherwise. -/
def gaussianWignerDiagEntry (β : ℕ) (x : ℝ) : ℝ :=
  if β = 1 then Real.sqrt 2 * x else x

/-- For `β = 1` the above-diagonal entry is the first coordinate of the pair. -/
@[simp]
theorem gaussianWignerUpperEntry_one (p : ℝ × ℝ) : gaussianWignerUpperEntry 1 p = p.1 :=
  ite_eq_left rfl

/-- For `β ≠ 1` the above-diagonal entry is `(x + I * y) / √2` at the pair `(x, y)`. -/
@[simp]
theorem gaussianWignerUpperEntry_of_ne_one (hβ : β ≠ 1) (p : ℝ × ℝ) :
    gaussianWignerUpperEntry β p = ((p.1 : ℂ) + Complex.I * p.2) / (Real.sqrt 2 : ℝ) :=
  ite_eq_right hβ

/-- For `β = 1` the diagonal entry is `√2` times the coordinate. -/
@[simp]
theorem gaussianWignerDiagEntry_one (x : ℝ) : gaussianWignerDiagEntry 1 x = Real.sqrt 2 * x :=
  ite_eq_left rfl

/-- For `β ≠ 1` the diagonal entry is the coordinate. -/
@[simp]
theorem gaussianWignerDiagEntry_of_ne_one (hβ : β ≠ 1) (x : ℝ) :
    gaussianWignerDiagEntry β x = x :=
  ite_eq_right hβ

/-- The above-diagonal entry is a measurable function of its pair of coordinates. -/
@[fun_prop]
theorem measurable_gaussianWignerUpperEntry (β : ℕ) : Measurable (gaussianWignerUpperEntry β) := by
  rcases eq_or_ne β 1 with rfl | hβ
  · simp only [funext gaussianWignerUpperEntry_one]
    fun_prop
  · simp only [funext (gaussianWignerUpperEntry_of_ne_one hβ)]
    fun_prop

/-- The diagonal entry is a measurable function of its coordinate. -/
@[fun_prop]
theorem measurable_gaussianWignerDiagEntry (β : ℕ) : Measurable (gaussianWignerDiagEntry β) := by
  rcases eq_or_ne β 1 with rfl | hβ
  · simp only [funext gaussianWignerDiagEntry_one]
    fun_prop
  · simp only [funext (gaussianWignerDiagEntry_of_ne_one hβ)]
    fun_prop

/-- The upper entries of the Wigner matrix whose corners are the Gaussian ensembles of the
corners of `ω`. -/
def gaussianWignerUpper (β : ℕ) (ij : StrictUpper) (ω : ℕ × ℕ → ℝ) : ℂ :=
  gaussianWignerUpperEntry β (ω ij.val, ω (ij.val.2, ij.val.1))

/-- The diagonal entries of the Wigner matrix whose corners are the Gaussian ensembles of the
corners of `ω`. -/
def gaussianWignerDiag (β : ℕ) (i : ℕ) (ω : ℕ × ℕ → ℝ) : ℝ :=
  gaussianWignerDiagEntry β (ω (i, i))

/-- The upper entry at `(i, j)` is the entry function at the pair `(ω (i, j), ω (j, i))`. -/
@[simp]
theorem gaussianWignerUpper_apply (β : ℕ) (ij : StrictUpper) (ω : ℕ × ℕ → ℝ) :
    gaussianWignerUpper β ij ω = gaussianWignerUpperEntry β (ω ij.val, ω (ij.val.2, ij.val.1)) :=
  (rfl)

/-- The diagonal entry at `i` is the entry function at `ω (i, i)`. -/
@[simp]
theorem gaussianWignerDiag_apply (β i : ℕ) (ω : ℕ × ℕ → ℝ) :
    gaussianWignerDiag β i ω = gaussianWignerDiagEntry β (ω (i, i)) :=
  (rfl)

end WignerEntries

/-- The array `g`, extended to `ℕ × ℕ` by its `(0, 0)` entry outside its `n × n` corner when
`n > 0`, and by `1` when `n = 0`. -/
private def extendArray {Ω : Type*} (n : ℕ) (g : Fin n × Fin n → Ω → ℝ) (p : ℕ × ℕ)
    (ω : Ω) : ℝ :=
  if h : p.1 < n ∧ p.2 < n then g (⟨p.1, h.1⟩, ⟨p.2, h.2⟩) ω
  else if hn : 0 < n then g (⟨0, hn⟩, ⟨0, hn⟩) ω else 1

private theorem extendArray_apply {Ω : Type*} {n : ℕ} (g : Fin n × Fin n → Ω → ℝ) (i j : Fin n)
    (ω : Ω) : extendArray n g (i.val, j.val) ω = g (i, j) ω := by
  simp [extendArray, i.isLt, j.isLt]

/-- The above-diagonal entries of the Wigner matrix equal to `gaussianEnsemble β n`. -/
private def ensembleUpper {Ω : Type*} (β n : ℕ) (g : Fin n × Fin n → Ω → ℝ) :
    StrictUpper → Ω → ℂ :=
  fun ij ω ↦ gaussianWignerUpper β ij fun p ↦ extendArray n g p ω

/-- The diagonal entries of the Wigner matrix equal to `gaussianEnsemble β n`. -/
private def ensembleDiag {Ω : Type*} (β n : ℕ) (g : Fin n × Fin n → Ω → ℝ) : ℕ → Ω → ℝ :=
  fun i ω ↦ gaussianWignerDiag β i fun p ↦ extendArray n g p ω

/-- The Gaussian ensemble built from the array `g`: for `β = 1` the real symmetric matrix with
entries `g (i, j)` for `i < j` and `√2 * g (i, i)` on the diagonal, and otherwise the Hermitian
matrix with entries `(g (i, j) + I * g (j, i)) / √2` for `i < j` and `g (i, i)` on the diagonal,
all divided by `√n`. With independent standard Gaussian entries this is the GOE (`β = 1`) or the
GUE (`β = 2`). -/
def gaussianEnsemble (β n : ℕ) (g : Fin n × Fin n → ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  wignerMatrix (ensembleUpper β n (fun p _ ↦ g p))
    (ensembleDiag β n (fun p _ ↦ g p)) n ()

section Entries

variable {β n : ℕ} (g : Fin n × Fin n → ℝ)

/-- Entry formula for `gaussianEnsemble`, with the common factor `1 / √n` outside the cases.
For `β = 1`, diagonal entries use `√2 * g (i, i)` and off-diagonal entries use the corresponding
upper-triangular sample symmetrically. For `β ≠ 1`, the diagonal is `g (i, i)`, the upper entries
are `(g (i, j) + I * g (j, i)) / √2`, and the lower entries are their complex conjugates. -/
theorem gaussianEnsemble_apply (i j : Fin n) :
    gaussianEnsemble β n g i j = ((Real.sqrt n)⁻¹ : ℂ) *
      if β = 1 then
        if i = j then ((Real.sqrt 2 * g (i, i) : ℝ) : ℂ)
        else if i < j then (g (i, j) : ℂ) else (g (j, i) : ℂ)
      else
        if i = j then (g (i, i) : ℂ)
        else if i < j then ((g (i, j) : ℂ) + Complex.I * g (j, i)) / (Real.sqrt 2 : ℝ)
        else ((g (j, i) : ℂ) - Complex.I * g (i, j)) /         (Real.sqrt 2 : ℝ) := by
  rw [gaussianEnsemble]
  rcases lt_trichotomy i j with h | h | h
  · rw [wignerMatrix_apply_of_lt _ _ _ h]
    by_cases hβ : β = 1 <;>
      simp [ensembleUpper, extendArray_apply, h, h.ne, hβ]
  · subst j
    rw [wignerMatrix_apply_self]
    by_cases hβ : β = 1 <;> simp [ensembleDiag, extendArray_apply, hβ]
  · rw [wignerMatrix_apply_of_gt _ _ _ h]
    by_cases hβ : β = 1 <;>
      simp [ensembleUpper, extendArray_apply, h.not_gt, h.ne', sub_eq_add_neg, hβ,
        Complex.conj_ofReal]

/-- The diagonal entries of the `β = 1` ensemble are `√2 * g (i, i) / √n`. -/
@[simp]
theorem gaussianEnsemble_apply_self_of_eq_one (hβ : β = 1) (i : Fin n) :
    gaussianEnsemble β n g i i = ((Real.sqrt n)⁻¹ : ℂ) * ((Real.sqrt 2 * g (i, i) : ℝ) : ℂ) := by
  simp [gaussianEnsemble_apply, hβ]

/-- Above the diagonal the `β = 1` ensemble has entries `g (i, j) / √n`. -/
@[simp]
theorem gaussianEnsemble_apply_of_lt_of_eq_one (hβ : β = 1) {i j : Fin n} (h : i < j) :
    gaussianEnsemble β n g i j = ((Real.sqrt n)⁻¹ : ℂ) * (g (i, j) : ℂ) := by
  simp [gaussianEnsemble_apply, hβ, h, h.ne]

/-- Below the diagonal the `β = 1` ensemble has entries `g (j, i) / √n`. -/
@[simp]
theorem gaussianEnsemble_apply_of_gt_of_eq_one (hβ : β = 1) {i j : Fin n} (h : j < i) :
    gaussianEnsemble β n g i j = ((Real.sqrt n)⁻¹ : ℂ) * (g (j, i) : ℂ) := by
  simp [gaussianEnsemble_apply, hβ, h.not_gt, h.ne']

/-- The diagonal entries of the `β ≠ 1` ensemble are `g (i, i) / √n`. -/
@[simp]
theorem gaussianEnsemble_apply_self_of_ne_one (hβ : β ≠ 1) (i : Fin n) :
    gaussianEnsemble β n g i i = ((Real.sqrt n)⁻¹ : ℂ) * (g (i, i) : ℂ) := by
  simp [gaussianEnsemble_apply, hβ]

/-- Above the diagonal the `β ≠ 1` ensemble has entries `(g (i, j) + I * g (j, i)) / √(2n)`. -/
@[simp]
theorem gaussianEnsemble_apply_of_lt_of_ne_one (hβ : β ≠ 1) {i j : Fin n} (h : i < j) :
    gaussianEnsemble β n g i j = ((Real.sqrt n)⁻¹ : ℂ) *
      (((g (i, j) : ℂ) + Complex.I * g (j, i)) / (Real.sqrt 2 : ℝ)) := by
  simp [gaussianEnsemble_apply, hβ, h, h.ne]

/-- Below the diagonal the `β ≠ 1` ensemble has entries `(g (j, i) - I * g (i, j)) / √(2n)`. -/
@[simp]
theorem gaussianEnsemble_apply_of_gt_of_ne_one (hβ : β ≠ 1) {i j : Fin n} (h : j < i) :
    gaussianEnsemble β n g i j = ((Real.sqrt n)⁻¹ : ℂ) *
      (((g (j, i) : ℂ) - Complex.I * g (i, j)) / (Real.sqrt 2 : ℝ)) := by
  simp [gaussianEnsemble_apply, hβ, h.not_gt, h.ne']

/-- For `β ≠ 1`, every Hermitian matrix is the Gaussian ensemble of some array. -/
theorem exists_gaussianEnsemble_eq (hβ : β ≠ 1) {H : Matrix (Fin n) (Fin n) ℂ}
    (hH : H.IsHermitian) : ∃ g, gaussianEnsemble β n g = H := by
  refine ⟨fun ij ↦ √n * if ij.1 = ij.2 then (H ij.1 ij.2).re else
    if ij.1 < ij.2 then √2 * (H ij.1 ij.2).re else √2 * (H ij.2 ij.1).im, ?_⟩
  ext i j
  have hn : (√n : ℂ) ≠ 0 := by
    have := i.pos
    simp only [ne_eq, Complex.ofReal_eq_zero]
    positivity
  have h2 : (√2 : ℂ) ≠ 0 := by simp
  rcases lt_trichotomy i j with h | rfl | h
  · rw [gaussianEnsemble_apply_of_lt_of_ne_one _ hβ h]
    simp only [h.ne, h.ne', h, h.not_gt, ↓reduceIte, Complex.ofReal_mul]
    field_simp
    rw [mul_comm Complex.I, Complex.re_add_im]
  · rw [gaussianEnsemble_apply_self_of_ne_one _ hβ]
    simp only [↓reduceIte, Complex.ofReal_mul]
    rw [inv_mul_cancel_left₀ hn]
    exact Complex.conj_eq_iff_re.1 (hH.apply i i)
  · rw [gaussianEnsemble_apply_of_gt_of_ne_one _ hβ h, ← hH.apply i j]
    simp only [h.ne, h.ne', h, h.not_gt, ↓reduceIte, Complex.ofReal_mul]
    field_simp
    simp [Complex.ext_iff]

end Entries

section Linear

variable {β n : ℕ}

/-- The Gaussian ensemble is additive in the array. -/
@[simp]
theorem gaussianEnsemble_add (g h : Fin n × Fin n → ℝ) :
    gaussianEnsemble β n (g + h) = gaussianEnsemble β n g + gaussianEnsemble β n h := by
  ext i j
  simp only [gaussianEnsemble_apply, Pi.add_apply, Matrix.add_apply]
  split_ifs <;> push_cast <;> ring

/-- The Gaussian ensemble is homogeneous in the array for real scalars. -/
@[simp]
theorem gaussianEnsemble_smul (c : ℝ) (g : Fin n × Fin n → ℝ) :
    gaussianEnsemble β n (c • g) = c • gaussianEnsemble β n g := by
  ext i j
  simp only [gaussianEnsemble_apply, Pi.smul_apply, smul_eq_mul, Matrix.smul_apply,
    Complex.real_smul]
  split_ifs <;> push_cast <;> ring

/-- The Gaussian ensemble of the zero array is zero. -/
@[simp]
theorem gaussianEnsemble_zero : gaussianEnsemble β n 0 = 0 := by
  simpa using gaussianEnsemble_smul (β := β) 0 (0 : Fin n × Fin n → ℝ)

/-- The Gaussian ensemble commutes with negation in the array. -/
@[simp]
theorem gaussianEnsemble_neg (g : Fin n × Fin n → ℝ) :
    gaussianEnsemble β n (-g) = -gaussianEnsemble β n g := by
  simpa using gaussianEnsemble_smul (β := β) (-1 : ℝ) g

/-- The Gaussian ensemble is subtractive in the array. -/
@[simp]
theorem gaussianEnsemble_sub (g h : Fin n × Fin n → ℝ) :
    gaussianEnsemble β n (g - h) = gaussianEnsemble β n g - gaussianEnsemble β n h := by
  ext i j
  simp only [gaussianEnsemble_apply, Pi.sub_apply, Matrix.sub_apply]
  split_ifs <;> push_cast <;> ring

/-- The Gaussian ensemble depends continuously on the array. -/
@[fun_prop]
theorem continuous_gaussianEnsemble : Continuous (gaussianEnsemble β n) := by
  refine continuous_matrix fun i j ↦ ?_
  simp only [gaussianEnsemble_apply]
  split_ifs <;> fun_prop

/-- The Gaussian ensemble as a continuous real-linear map of the array. -/
def gaussianEnsembleCLM (β n : ℕ) : (Fin n × Fin n → ℝ) →L[ℝ] Matrix (Fin n) (Fin n) ℂ where
  toFun := gaussianEnsemble β n
  map_add' := gaussianEnsemble_add
  map_smul' := gaussianEnsemble_smul
  cont := continuous_gaussianEnsemble

/-- The function underlying `TauCeti.Probability.gaussianEnsembleCLM` is the Gaussian ensemble. -/
@[simp]
theorem coe_gaussianEnsembleCLM (β n : ℕ) : ⇑(gaussianEnsembleCLM β n) = gaussianEnsemble β n :=
  (rfl)

/-- The Gaussian ensemble of an array `g` is the combination, with coefficients `g ab`, of the
ensembles of the unit arrays `Pi.single ab 1`. -/
theorem gaussianEnsemble_eq_sum_smul_single (β n : ℕ) (g : Fin n × Fin n → ℝ) :
    gaussianEnsemble β n g = ∑ ab, g ab • gaussianEnsemble β n (Pi.single ab 1) := by
  have h := (gaussianEnsembleCLM β n).toLinearMap.pi_apply_eq_sum_univ g
  simp only [ContinuousLinearMap.coe_coe, coe_gaussianEnsembleCLM] at h
  refine h.trans (Finset.sum_congr rfl fun ab _ ↦ ?_)
  -- The basis vectors of `pi_apply_eq_sum_univ` are the unit arrays `Pi.single ab 1`.
  have hab : (fun j ↦ if ab = j then (1 : ℝ) else 0) = Pi.single ab 1 := by
    ext j
    simp [Pi.single_apply, eq_comm]
  rw [hab]

/-- The Gaussian ensemble is a measurable function of the array. -/
@[fun_prop]
theorem measurable_gaussianEnsemble : Measurable (gaussianEnsemble β n) :=
  continuous_gaussianEnsemble.measurable

end Linear

section Norm

open scoped Matrix.Norms.Frobenius

variable {β n : ℕ}

/-- The Gaussian ensemble has temperate growth in the array, for the Frobenius norm on matrices. -/
@[fun_prop]
theorem hasTemperateGrowth_gaussianEnsemble : (gaussianEnsemble β n).HasTemperateGrowth := by
  rw [← coe_gaussianEnsembleCLM]
  exact (gaussianEnsembleCLM β n).hasTemperateGrowth

/-- Each entry of `gaussianEnsemble β n g` has squared modulus at most
`(g (i, j) ² + g (j, i) ²) / n`. Equality holds on the diagonal for `β = 1`, where the entry is
`√2 g (i, i) / √n`. For `β ≠ 1` the squared modulus is exactly half the bound, both on and off
the diagonal: for `i < j` the entry is `(g (i, j) + I * g (j, i)) / √(2 n)`, and the entries
below the diagonal are the complex conjugates of those above it. -/
theorem norm_gaussianEnsemble_apply_sq_le (g : Fin n × Fin n → ℝ) (i j : Fin n) :
    ‖gaussianEnsemble β n g i j‖ ^ 2 ≤ (g (i, j) ^ 2 + g (j, i) ^ 2) / n := by
  have hn : (0 : ℝ) < n := by exact_mod_cast i.pos
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  -- Rewrite each of the six entry kinds by its `@[simp]` formula, then compare the numerators.
  rcases lt_trichotomy i j with h | h | h <;> by_cases hβ : β = 1 <;>
    simp [h, hβ, h2, hn, ← div_eq_inv_mul, div_pow, mul_pow, div_le_div_iff_of_pos_right,
      Complex.sq_norm, Complex.normSq_apply] <;>
    nlinarith

/-- The Frobenius norm of `gaussianEnsemble β n g` is at most `√(2 / n)` times the Euclidean norm
of the array `g`. -/
theorem frobenius_norm_gaussianEnsemble_sq_le (g : Fin n × Fin n → ℝ) :
    ‖gaussianEnsemble β n g‖ ^ 2 ≤ 2 / n * ∑ p, g p ^ 2 := by
  rw [Matrix.frobenius_norm_sq_eq_sum_norm_sq]
  calc ∑ i, ∑ j, ‖gaussianEnsemble β n g i j‖ ^ 2
      ≤ ∑ i, ∑ j, (g (i, j) ^ 2 + g (j, i) ^ 2) / n := by
        gcongr with i _ j _
        exact norm_gaussianEnsemble_apply_sq_le g i j
    _ = 2 / n * ∑ p, g p ^ 2 := by
      simp only [← Finset.sum_div, Finset.sum_add_distrib, Fintype.sum_prod_type]
      rw [Finset.sum_comm (f := fun i j ↦ g (j, i) ^ 2)]
      ring

/-- In the Euclidean coordinates of the array `g`, the matrix `gaussianEnsemble β n g` is
`√2 / √n`-Lipschitz for the Frobenius norm. -/
theorem lipschitzWith_gaussianEnsemble (β n : ℕ) :
    LipschitzWith (NNReal.sqrt 2 / NNReal.sqrt n)
      (fun x : EuclideanSpace ℝ (Fin n × Fin n) ↦ gaussianEnsemble β n x.ofLp) := by
  refine lipschitzWith_iff_norm_sub_le.mpr fun x y ↦ le_of_sq_le_sq ?_ (by positivity)
  rw [← gaussianEnsemble_sub, ← WithLp.ofLp_sub]
  refine (frobenius_norm_gaussianEnsemble_sq_le _).trans_eq ?_
  push_cast
  rw [mul_pow, div_pow, Real.sq_sqrt zero_le_two, Real.sq_sqrt (Nat.cast_nonneg n),
    EuclideanSpace.real_norm_sq_eq]

end Norm

open scoped Matrix.Norms.L2Operator in
/-- In the Euclidean coordinates of the array `g`, the matrix `gaussianEnsemble β n g` is
`√2 / √n`-Lipschitz for the `L²` operator norm, since the Frobenius norm of
`TauCeti.Probability.lipschitzWith_gaussianEnsemble` dominates it. -/
theorem l2_opNorm_gaussianEnsemble_sub_le (β n : ℕ) (x y : EuclideanSpace ℝ (Fin n × Fin n)) :
    ‖gaussianEnsemble β n x.ofLp - gaussianEnsemble β n y.ofLp‖ ≤
      (NNReal.sqrt 2 / NNReal.sqrt n : NNReal) * ‖x - y‖ := by
  have hFrob : (open scoped Matrix.Norms.Frobenius in
      ‖gaussianEnsemble β n x.ofLp - gaussianEnsemble β n y.ofLp‖) ≤
        (NNReal.sqrt 2 / NNReal.sqrt n : NNReal) * ‖x - y‖ := by
    open scoped Matrix.Norms.Frobenius in
    exact lipschitzWith_iff_norm_sub_le.mp (lipschitzWith_gaussianEnsemble β n) x y
  exact (l2_opNorm_le_frobenius_norm _).trans hFrob

/-- **The law of a Gaussian ensemble with independent `N(0, v)` coordinates.** If the coordinates
`g (i, j)` are independent with law `N(0, v)`, the ensemble has the law of `√v` times the ensemble
of independent standard Gaussian coordinates: `√v` times the GOE (`β = 1`) or GUE (`β = 2`). -/
theorem hasLaw_gaussianEnsemble {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (β : ℕ) {n : ℕ} {g : Fin n × Fin n → Ω → ℝ} {v : NNReal}
    (hg : ∀ ij, HasLaw (g ij) (gaussianReal 0 v) P) (hindep : iIndepFun g P) :
    HasLaw (fun ω ↦ gaussianEnsemble β n (fun ij ↦ g ij ω))
      ((Measure.pi fun _ : Fin n × Fin n ↦ gaussianReal 0 1).map
        fun x ↦ Real.sqrt v • gaussianEnsemble β n x) P := by
  have hv : gaussianReal 0 v = (gaussianReal 0 1).map (Real.sqrt v * ·) := by
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]
    congr
    exact NNReal.eq (Real.sq_sqrt v.val_nonneg).symm
  have hpi : Measure.pi (fun _ : Fin n × Fin n ↦ gaussianReal 0 v) =
      (Measure.pi fun _ : Fin n × Fin n ↦ gaussianReal 0 1).map (Real.sqrt v • ·) := by
    rw [hv, ← Measure.pi_map_pi fun _ ↦ by fun_prop]
    -- scalar multiplication on arrays is coordinatewise multiplication
    rfl
  have hlaw := (⟨by fun_prop, rfl⟩ : HasLaw (gaussianEnsemble β n) _ _).comp (hindep.hasLaw_pi hg)
  rw [hpi, Measure.map_map (by fun_prop) (by fun_prop)] at hlaw
  simpa [Function.comp_def, gaussianEnsemble_smul] using hlaw

/-- A sampled Gaussian ensemble is the corresponding Wigner matrix with its entry functions. -/
private theorem gaussianEnsemble_eq_wignerMatrix {Ω : Type*} (β n : ℕ)
    (g : Fin n × Fin n → Ω → ℝ) (ω : Ω) :
    gaussianEnsemble β n (fun p ↦ g p ω) =
      wignerMatrix (ensembleUpper β n g) (ensembleDiag β n g) n ω := by
  rw [gaussianEnsemble]
  apply wignerMatrix_congr
  · intro ij hij
    simp [ensembleUpper, extendArray, hij]
  · intro i hi
    simp [ensembleDiag, extendArray, hi]

/-- The Gaussian ensemble of the `n × n` corner of an array `ω` on `ℕ × ℕ` is the `n`th normalized
corner of one Wigner matrix, with the entries `gaussianWignerUpper` and `gaussianWignerDiag`. -/
theorem gaussianEnsemble_corner_eq_wignerMatrix (β n : ℕ) (ω : ℕ × ℕ → ℝ) :
    gaussianEnsemble β n (fun p ↦ ω (p.1.val, p.2.val)) =
      wignerMatrix (gaussianWignerUpper β) (gaussianWignerDiag β) n ω := by
  rw [gaussianEnsemble]
  apply wignerMatrix_congr
  · intro ij hij
    simp [ensembleUpper, extendArray, hij, ij.property.trans hij]
  · intro i hi
    simp [ensembleDiag, extendArray, hi]

/-- The Gaussian ensemble is Hermitian for every array. -/
theorem isHermitian_gaussianEnsemble (β n : ℕ) (g : Fin n × Fin n → ℝ) :
    (gaussianEnsemble β n g).IsHermitian := by
  have := gaussianEnsemble_eq_wignerMatrix β n (fun p (_ : Unit) ↦ g p) ()
  rw [this]
  exact wignerMatrix_isHermitian _ _ _ n

/-- A **deformed** Gaussian ensemble `D + s H`, with `D` Hermitian and `s` real, is Hermitian. -/
theorem isHermitian_add_smul_gaussianEnsemble {n : ℕ} {D : Matrix (Fin n) (Fin n) ℂ}
    (hD : D.IsHermitian) (β : ℕ) (s : ℝ) (g : Fin n × Fin n → ℝ) :
    (D + s • gaussianEnsemble β n g).IsHermitian :=
  hD.add ((isHermitian_gaussianEnsemble β n g).smul (.all s))

/-- Every entry of the `β = 1` Gaussian ensemble has zero imaginary part. -/
@[simp] theorem im_gaussianEnsemble_one {n : ℕ} (g : Fin n × Fin n → ℝ) (i j : Fin n) :
    (gaussianEnsemble 1 n g i j).im = 0 := by
  rcases lt_trichotomy i j with h | rfl | h <;>
    simp [*, ← Complex.ofReal_inv, ← Complex.ofReal_mul]

/-- Above the diagonal, the `β ≠ 1` Gaussian ensemble has imaginary part `g (j, i) / √(2n)`. -/
theorem im_gaussianEnsemble_of_lt_of_ne_one {β n : ℕ} (g : Fin n × Fin n → ℝ) (hβ : β ≠ 1)
    {i j : Fin n} (h : i < j) :
    (gaussianEnsemble β n g i j).im = (Real.sqrt n)⁻¹ * ((Real.sqrt 2)⁻¹ * g (j, i)) := by
  rw [gaussianEnsemble_apply_of_lt_of_ne_one g hβ h, ← Complex.ofReal_inv, div_eq_mul_inv,
    ← Complex.ofReal_inv]
  simp only [Complex.mul_im, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im]; ring

/-- For `β = 2` and `n = 2`, the imaginary part of the `(0, 1)` entry is `g (1, 0) / 2`. -/
theorem im_gaussianEnsemble_two_zero_one (g : Fin 2 × Fin 2 → ℝ) :
    (gaussianEnsemble 2 2 g 0 1).im = g (1, 0) / 2 := by
  rw [im_gaussianEnsemble_of_lt_of_ne_one g (by decide) (by decide : (0 : Fin 2) < 1),
    Nat.cast_ofNat, ← mul_assoc, ← mul_inv, Real.mul_self_sqrt (by norm_num), div_eq_inv_mul]

/-- All `β ≠ 1` branches of `TauCeti.Probability.gaussianEnsemble` coincide with `β = 2`. -/
theorem gaussianEnsemble_eq_gaussianEnsemble_two_of_ne_one {β n : ℕ} (hβ : β ≠ 1)
    (g : Fin n × Fin n → ℝ) : gaussianEnsemble β n g = gaussianEnsemble 2 n g := by
  ext i j; rw [gaussianEnsemble_apply, gaussianEnsemble_apply, ite_eq_right hβ,
    ite_eq_right (by decide : (2 : ℕ) ≠ 1)]

/-- For `n = 1` and `β = 1`, the single entry `√2 * g (0, 0)` of the ensemble is `N(0, 2)` when
`g (0, 0)` is a standard Gaussian. -/
theorem gaussianEnsemble_one_zero_zero_hasLaw {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} (g : Fin 1 × Fin 1 → Ω → ℝ) (hg : HasLaw (g (0, 0)) (gaussianReal 0 1) μ) :
    HasLaw (fun ω ↦ (gaussianEnsemble 1 1 (fun p ↦ g p ω) 0 0).re)
      (gaussianReal 0 2) μ := by
  have e : (fun ω ↦ (gaussianEnsemble 1 1 (fun p ↦ g p ω) 0 0).re) =
      fun ω ↦ Real.sqrt 2 * g (0, 0) ω := by
    funext ω
    simp [Real.sqrt_one]
  have h : HasLaw (fun ω ↦ Real.sqrt 2 * g (0, 0) ω) (gaussianReal (Real.sqrt 2 * 0)
      (NNReal.mk (Real.sqrt 2 ^ 2) (sq_nonneg _) * 1)) μ := gaussianReal_const_mul hg (Real.sqrt 2)
  rw [e]
  convert h using 2
  · simp
  · rw [mul_one]
    exact NNReal.eq (Real.sq_sqrt (by norm_num)).symm

/-- For `n = 1` and `β = 2`, the single entry `g (0, 0)` of the ensemble is `N(0, 1)` when
`g (0, 0)` is a standard Gaussian. -/
theorem gaussianEnsemble_two_zero_zero_hasLaw {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} (g : Fin 1 × Fin 1 → Ω → ℝ) (hg : HasLaw (g (0, 0)) (gaussianReal 0 1) μ) :
    HasLaw (fun ω ↦ (gaussianEnsemble 2 1 (fun p ↦ g p ω) 0 0).re)
      (gaussianReal 0 1) μ := by
  have e : (fun ω ↦ (gaussianEnsemble 2 1 (fun p ↦ g p ω) 0 0).re) = g (0, 0) := by
    funext ω
    simp [Real.sqrt_one]
  rwa [e]

private theorem integral_re_trace_gaussianEnsemble_sq_div_of_wigner {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {σ2 s : ℝ} (β n : ℕ) (g : Fin n × Fin n → Ω → ℝ)
    (hξi : ∀ ij, Integrable (fun ω ↦ ‖ensembleUpper β n g ij ω‖ ^ 2) μ)
    (hξ : ∀ ij, ∫ ω, ‖ensembleUpper β n g ij ω‖ ^ 2 ∂μ = s)
    (hηi : ∀ i, Integrable (fun ω ↦ ensembleDiag β n g i ω ^ 2) μ)
    (hη : ∀ i, ∫ ω, ensembleDiag β n g i ω ^ 2 ∂μ = σ2) :
    ∫ ω, (gaussianEnsemble β n (fun p ↦ g p ω) ^ 2).trace.re / n ∂μ =
      (σ2 + (n - 1) * s) / n := by
  rw [← integral_re_trace_wignerMatrix_mul_self hξi hξ hηi hη n]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  simp only [gaussianEnsemble_eq_wignerMatrix, sq]
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.re_ofReal_mul, div_eq_inv_mul]

/-- The moments of the extended array, given those of the entries `g p` with `R p`. -/
private theorem extendArray_sq_moments {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {n : ℕ} (hn : 0 < n) (g : Fin n × Fin n → Ω → ℝ) (R : Fin n × Fin n → Prop)
    (hint : ∀ p, R p → Integrable (fun ω ↦ g p ω ^ 2) μ)
    (hvar : ∀ p, R p → ∫ ω, g p ω ^ 2 ∂μ = 1)
    (hint00 : Integrable (fun ω ↦ g ((⟨0, hn⟩ : Fin n), ⟨0, hn⟩) ω ^ 2) μ)
    (hvar00 : ∫ ω, g ((⟨0, hn⟩ : Fin n), ⟨0, hn⟩) ω ^ 2 ∂μ = 1) (p : ℕ × ℕ)
    (hp : ∀ h : p.1 < n ∧ p.2 < n, R (⟨p.1, h.1⟩, ⟨p.2, h.2⟩)) :
    Integrable (fun ω ↦ extendArray n g p ω ^ 2) μ ∧ ∫ ω, extendArray n g p ω ^ 2 ∂μ = 1 := by
  by_cases h : p.1 < n ∧ p.2 < n
  · simp only [extendArray, h, and_self, ↓reduceDIte]
    exact ⟨hint _ (hp h), hvar _ (hp h)⟩
  · simp [extendArray, h, hn, hint00, hvar00]

/-- The GOE has `E trₙ H² = 1 + 1 / n`, where `trₙ = n⁻¹ tr`: it suffices that the entries
`g (i, j)` with `i ≤ j` have second moment `1`. The diagonal entries of the ensemble have second
moment `2 / n` and the off-diagonal ones `1 / n`. -/
theorem integral_re_trace_gaussianEnsemble_one_sq_div {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {n : ℕ} (hn : 0 < n) (g : Fin n × Fin n → Ω → ℝ)
    (hint : ∀ i j, i ≤ j → Integrable (fun ω ↦ g (i, j) ω ^ 2) μ)
    (hvar : ∀ i j, i ≤ j → ∫ ω, g (i, j) ω ^ 2 ∂μ = 1) :
    ∫ ω, (gaussianEnsemble 1 n (fun p ↦ g p ω) ^ 2).trace.re / n ∂μ = 1 + 1 / n := by
  have hm := extendArray_sq_moments hn g (fun p ↦ p.1 ≤ p.2)
    (fun p hp ↦ hint p.1 p.2 hp) (fun p hp ↦ hvar p.1 p.2 hp)
    (hint ⟨0, hn⟩ ⟨0, hn⟩ le_rfl) (hvar ⟨0, hn⟩ ⟨0, hn⟩ le_rfl)
  have hξ (ij : StrictUpper) :
      ∀ ω, ‖ensembleUpper 1 n g ij ω‖ ^ 2 = extendArray n g ij.val ω ^ 2 := by
    intro ω
    simp [ensembleUpper]
  have hη (i : ℕ) : ∀ ω, ensembleDiag 1 n g i ω ^ 2 = 2 * extendArray n g (i, i) ω ^ 2 := by
    intro ω
    simp [ensembleDiag, mul_pow]
  have hd (i : ℕ) := hm (i, i) fun _ ↦ le_rfl
  have hu (ij : StrictUpper) := hm ij.val fun h ↦ (Fin.mk_le_mk.2 ij.property.le)
  rw [integral_re_trace_gaussianEnsemble_sq_div_of_wigner (σ2 := 2) (s := 1) 1 n g
    (fun ij ↦ by simp only [hξ]; exact (hu ij).1)
    (fun ij ↦ by simp only [hξ]; exact (hu ij).2)
    (fun i ↦ by simp only [hη]; exact (hd i).1.const_mul 2)
    (fun i ↦ by simp only [hη, integral_const_mul, (hd i).2]; norm_num)]
  have : (n : ℝ) ≠ 0 := by positivity
  field_simp
  ring

/-- The GUE has `E trₙ H² = 1`, where `trₙ = n⁻¹ tr`: it suffices that the entries of `g` have
second moment `1`. -/
theorem integral_re_trace_gaussianEnsemble_two_sq_div {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {n : ℕ} (hn : 0 < n) (g : Fin n × Fin n → Ω → ℝ)
    (hint : ∀ p, Integrable (fun ω ↦ g p ω ^ 2) μ) (hvar : ∀ p, ∫ ω, g p ω ^ 2 ∂μ = 1) :
    ∫ ω, (gaussianEnsemble 2 n (fun p ↦ g p ω) ^ 2).trace.re / n ∂μ = 1 := by
  have hm := extendArray_sq_moments hn g (fun _ ↦ True) (fun p _ ↦ hint p)
    (fun p _ ↦ hvar p) (hint (⟨0, hn⟩, ⟨0, hn⟩)) (hvar (⟨0, hn⟩, ⟨0, hn⟩))
  have hξ (ij : StrictUpper) : ∀ ω, ‖ensembleUpper 2 n g ij ω‖ ^ 2 =
      (extendArray n g ij.val ω ^ 2 + extendArray n g (ij.val.2, ij.val.1) ω ^ 2) / 2 := by
    intro ω
    simpa [ensembleUpper] using Complex.norm_sq_add_I_mul_div_sqrt_two _ _
  have hη (i : ℕ) : ∀ ω, ensembleDiag 2 n g i ω ^ 2 = extendArray n g (i, i) ω ^ 2 := by
    intro ω
    simp [ensembleDiag]
  have hd (i : ℕ) := hm (i, i) fun _ ↦ trivial
  have hu (ij : StrictUpper) := hm ij.val fun _ ↦ trivial
  have hu' (ij : StrictUpper) := hm (ij.val.2, ij.val.1) fun _ ↦ trivial
  rw [integral_re_trace_gaussianEnsemble_sq_div_of_wigner (σ2 := 1) (s := 1) 2 n g
    (fun ij ↦ by simp only [hξ]; exact ((hu ij).1.add (hu' ij).1).div_const 2)
    (fun ij ↦ by
      simp only [hξ]
      rw [integral_div, integral_add (hu ij).1 (hu' ij).1, (hu ij).2, (hu' ij).2]
      norm_num)
    (fun i ↦ by simp only [hη]; exact (hd i).1)
    (fun i ↦ by simp only [hη]; exact (hd i).2)]
  have : (n : ℝ) ≠ 0 := by positivity
  field_simp
  ring

end Probability

end TauCeti
