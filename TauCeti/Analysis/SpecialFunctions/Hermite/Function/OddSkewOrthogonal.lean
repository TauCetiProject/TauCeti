/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Vandermonde
public import TauCeti.Analysis.SpecialFunctions.Hermite.Function.SkewOrthogonal
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Integral
import TauCeti.LinearAlgebra.Matrix.Pfaffian.Sign
import TauCeti.LinearAlgebra.SymplecticGroup
import TauCeti.MeasureTheory.MeasurableSpace.Embedding
import TauCeti.MeasureTheory.MeasurableSpace.Sum

/-!
# Skew-orthogonal Hermite functions for an odd number of points

For `c > 0` let `φₖ` be the Hermite functions dilated by `c` and let `ε` be the mean primitive,
`(ε f)(x) = ½ ∫ sign(x - y) f(y) dy`. The first `2m + 1` functions `φₖ` span a space of odd
dimension, on which the skew form `(f, g) ↦ ∫ f · ε g` is degenerate. The functions `φ'₂ₖ₊₁` and
`φ₂ₖ₊₁`, `k < m`, form a canonical basis for it on a subspace of dimension `2m`, and `φ₂ₘ` spans the
kernel of the form.

The form becomes nondegenerate when a point `∞` of mass one, above all real numbers, is added to
the line. The function that vanishes on the line and takes the value `-2 / ∫ φ₂ₘ` at `∞` has the
constant mean primitive `1 / ∫ φ₂ₘ` on the line and is the partner of `φ₂ₘ`. The matrix kernel of
the `2m + 2` functions is a Pfaffian projection kernel of rank `2m + 2` on the extended line. Its
second row at `(∞, x)` vanishes for real `x`, so its restriction to the line is a Pfaffian
projection kernel of rank `2m + 1`, whose Pfaffian at `2m + 1` real points is the Pfaffian of the
extended kernel at these points and `∞`.

With `n = 2m + 1`, the upper right entry of the kernel is

`∑_{k < n} φₖ(x) φₖ(y) + c √(n / 2) φₙ₋₁(x) (ε φₙ)(y) + φₙ₋₁(x) / ∫ φₙ₋₁`.

The first two terms are those of the kernel `TauCeti.skewHermiteKernel` for an even number `n`.

## Main definitions

* `TauCeti.oddSkewHermiteMatrix c m x`: the values at `x` of the `2m + 2` functions and of their
  mean primitives.
* `TauCeti.oddSkewHermiteKernel c m`: their matrix kernel.

## Main results

* `TauCeti.isPfaffianProjectionKernel_oddSkewHermiteKernel`: the kernel is a Pfaffian projection
  kernel of rank `2m + 1`.
* `TauCeti.kernelPfaffian_oddSkewHermiteKernel_eq_zero_of_lt`: its Pfaffians at more than `2m + 1`
  points vanish.
* `TauCeti.exists_kernelPfaffian_oddSkewHermiteKernel_eq`: its Pfaffian at `2m + 1` points.
* `TauCeti.oddSkewHermiteKernel_apply_zero_one` and its companions: the entries of the kernel.
* `TauCeti.oddSkewHermiteKernel_apply_one_one_eq_integral`: the lower right entry is a primitive of
  the upper right one, minus `sign(x - y) / 2`.

## References

* M. L. Mehta, *Random Matrices*, 3rd ed., Pure and Applied Mathematics 142, Elsevier (2004),
  Chapter 7.
* P. J. Forrester and A. Mays, *A method to calculate correlation functions for `β = 1` random
  matrices of odd size*, J. Stat. Phys. 134 (2009), 443–462.
-/

public section

noncomputable section

open MeasureTheory Matrix Finset

namespace TauCeti

variable {c : ℝ} {m : ℕ}

/-! ### The functions and their kernel -/

private theorem card_option_sum_option (m : ℕ) :
    Fintype.card (Option (Fin m) ⊕ Option (Fin m)) = 2 * m + 1 + 1 := by
  simp
  ring

/-- The **functions for an odd number of points and their mean primitives**: at `x`, the matrix with
the rows `(φ'₂ₖ₊₁(x), φ₂ₖ₊₁(x))` and `(φ₂ₖ₊₁(x), (ε φ₂ₖ₊₁)(x))` for `k < m`, the row
`(φ₂ₘ(x), (ε φ₂ₘ)(x))` and its partner `(0, 1 / ∫ φ₂ₘ)`. -/
def oddSkewHermiteMatrix (c : ℝ) (m : ℕ) (x : ℝ) :
    Matrix (Option (Fin m) ⊕ Option (Fin m)) (Fin 2) ℝ :=
  of <| Sum.elim
    (fun k ↦ k.elim ![0, (∫ y, dilatedHermiteFunction c (2 * m) y)⁻¹] fun k ↦
      ![deriv (dilatedHermiteFunction c (2 * k + 1)) x, dilatedHermiteFunction c (2 * k + 1) x])
    fun k ↦ k.elim
      ![dilatedHermiteFunction c (2 * m) x, meanPrimitive (dilatedHermiteFunction c (2 * m)) x]
      fun k ↦ ![dilatedHermiteFunction c (2 * k + 1) x,
        meanPrimitive (dilatedHermiteFunction c (2 * k + 1)) x]

/-- The row of the partner of `φ₂ₘ`. -/
@[simp]
theorem oddSkewHermiteMatrix_inl_none (c : ℝ) (m : ℕ) (x : ℝ) :
    oddSkewHermiteMatrix c m x (.inl none) = ![0, (∫ y, dilatedHermiteFunction c (2 * m) y)⁻¹] :=
  (rfl)

/-- The row of the function `φ'₂ₖ₊₁`. -/
@[simp]
theorem oddSkewHermiteMatrix_inl_some (c : ℝ) (x : ℝ) (k : Fin m) :
    oddSkewHermiteMatrix c m x (.inl (some k)) =
      ![deriv (dilatedHermiteFunction c (2 * k + 1)) x, dilatedHermiteFunction c (2 * k + 1) x] :=
  (rfl)

/-- The row of the function `φ₂ₘ`. -/
@[simp]
theorem oddSkewHermiteMatrix_inr_none (c : ℝ) (m : ℕ) (x : ℝ) :
    oddSkewHermiteMatrix c m x (.inr none) =
      ![dilatedHermiteFunction c (2 * m) x, meanPrimitive (dilatedHermiteFunction c (2 * m)) x] :=
  (rfl)

/-- The row of the function `φ₂ₖ₊₁`. -/
@[simp]
theorem oddSkewHermiteMatrix_inr_some (c : ℝ) (x : ℝ) (k : Fin m) :
    oddSkewHermiteMatrix c m x (.inr (some k)) =
      ![dilatedHermiteFunction c (2 * k + 1) x,
        meanPrimitive (dilatedHermiteFunction c (2 * k + 1)) x] :=
  (rfl)

/-- The entries of the matrix of the functions and their mean primitives are continuous. -/
theorem continuous_oddSkewHermiteMatrix (c : ℝ) (m : ℕ) (i : Option (Fin m) ⊕ Option (Fin m))
    (σ : Fin 2) : Continuous fun x ↦ oddSkewHermiteMatrix c m x i σ := by
  have hφ := continuous_dilatedHermiteFunction c
  have hφ' := continuous_deriv_dilatedHermiteFunction c
  have hε (k : ℕ) := continuous_meanPrimitive (integrable_dilatedHermiteFunction c k)
  rcases i with (_ | k) | (_ | k) <;> fin_cases σ <;>
    simp [hφ, hφ', hε, continuous_const, -deriv_dilatedHermiteFunction]

/-- The **matrix kernel of the skew-orthogonal Hermite functions for an odd number of points**: the
corrected pair kernel `(G x)ᵀ * J * G y - !![0, 0; 0, sign(x - y) / 2]`, where `G x` is the matrix
`TauCeti.oddSkewHermiteMatrix c m x` of the functions and their mean primitives. -/
def oddSkewHermiteKernel (c : ℝ) (m : ℕ) : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
  correctedPairKernel (Matrix.J (Option (Fin m)) ℝ) (oddSkewHermiteMatrix c m)
    fun x y ↦ (SignType.sign (x - y) : ℝ) / 2

/-- The defining formula of `TauCeti.oddSkewHermiteKernel`. -/
theorem oddSkewHermiteKernel_def (c : ℝ) (m : ℕ) : oddSkewHermiteKernel c m =
    correctedPairKernel (Matrix.J (Option (Fin m)) ℝ) (oddSkewHermiteMatrix c m)
      fun x y ↦ (SignType.sign (x - y) : ℝ) / 2 :=
  (rfl)

/-- The kernel is skew: `K(y, x)ᵀ = -K(x, y)`. -/
theorem oddSkewHermiteKernel_transpose (c : ℝ) (m : ℕ) (x y : ℝ) :
    (oddSkewHermiteKernel c m y x)ᵀ = -oddSkewHermiteKernel c m x y := by
  rw [oddSkewHermiteKernel_def]
  exact correctedPairKernel_transpose (Matrix.J_transpose _ ℝ) sign_sub_div_two_swap _ x y

/-- The entries of the kernel are measurable. -/
theorem measurable_oddSkewHermiteKernel (c : ℝ) (m : ℕ) (σ τ : Fin 2) :
    Measurable fun p : ℝ × ℝ ↦ oddSkewHermiteKernel c m p.1 p.2 σ τ := by
  rw [oddSkewHermiteKernel_def]
  exact measurable_correctedPairKernel
    (fun i σ ↦ (continuous_oddSkewHermiteMatrix c m i σ).measurable) measurable_sign_sub_div_two σ τ

/-! ### The kernel on the extended line

The line with a point `∞` above it is `ℝ ⊕ Unit`, with the image of Lebesgue measure plus the unit
mass at `∞`. -/

/-- The scalar kernel `sign(x - y) / 2` on the extended line. -/
private def extendedSign : ℝ ⊕ Unit → ℝ ⊕ Unit → ℝ :=
  Sum.elim (fun x ↦ Sum.elim (fun y ↦ (SignType.sign (x - y) : ℝ) / 2) fun _ ↦ -1 / 2)
    fun _ ↦ Sum.elim (fun _ ↦ 1 / 2) fun _ ↦ 0

private theorem extendedSign_swap (x y : ℝ ⊕ Unit) : extendedSign y x = -extendedSign x y := by
  rcases x with x | x <;> rcases y with y | y
  · exact sign_sub_div_two_swap x y
  all_goals norm_num [extendedSign]

/-- The values of the `2m + 2` functions on the extended line. -/
private def extendedFunction (c : ℝ) (m : ℕ) (i : Option (Fin m) ⊕ Option (Fin m)) :
    ℝ ⊕ Unit → ℝ :=
  Sum.elim (fun x ↦ oddSkewHermiteMatrix c m x i 0) fun _ ↦
    if i = .inl none then -2 / ∫ y, dilatedHermiteFunction c (2 * m) y else 0

/-- The values of the mean primitives of the `2m + 2` functions on the extended line. -/
private def extendedPrimitive (c : ℝ) (m : ℕ) (i : Option (Fin m) ⊕ Option (Fin m)) :
    ℝ ⊕ Unit → ℝ :=
  Sum.elim (fun x ↦ oddSkewHermiteMatrix c m x i 1) fun _ ↦
    if i = .inr none then (∫ y, dilatedHermiteFunction c (2 * m) y) / 2 else 0

/-- The matrix kernel of the `2m + 2` functions on the extended line. -/
private def extendedKernel (c : ℝ) (m : ℕ) : ℝ ⊕ Unit → ℝ ⊕ Unit → Matrix (Fin 2) (Fin 2) ℝ :=
  correctedPairKernel (Matrix.J (Option (Fin m)) ℝ)
    (fun x ↦ of fun i ↦ ![extendedFunction c m i x, extendedPrimitive c m i x]) extendedSign

private theorem extendedKernel_inl_inl (c : ℝ) (m : ℕ) :
    (fun x y ↦ extendedKernel c m (.inl x) (.inl y)) = oddSkewHermiteKernel c m := by
  have hG (x : ℝ) : (of fun i ↦ ![extendedFunction c m i (.inl x),
      extendedPrimitive c m i (.inl x)]) = oddSkewHermiteMatrix c m x := by
    ext i σ
    fin_cases σ <;> rfl
  funext x y
  rw [extendedKernel, oddSkewHermiteKernel_def, correctedPairKernel_def, correctedPairKernel_def,
    hG, hG]
  rfl

/-- The two rows of the extended kernel at `∞`. -/
private theorem extendedKernel_inr_apply (c : ℝ) (m : ℕ) (y : ℝ ⊕ Unit) (σ τ : Fin 2) :
    extendedKernel c m (.inr ()) y σ τ =
      ![2 / (∫ y, dilatedHermiteFunction c (2 * m) y) *
          ![extendedFunction c m (.inr none) y, extendedPrimitive c m (.inr none) y] τ,
        (∫ y, dilatedHermiteFunction c (2 * m) y) / 2 *
          ![extendedFunction c m (.inl none) y, extendedPrimitive c m (.inl none) y] τ] σ -
      !![0, 0; 0, extendedSign (.inr ()) y] σ τ := by
  rw [extendedKernel, correctedPairKernel_def, Matrix.sub_apply, Matrix.mul_assoc, Matrix.mul_apply]
  congr 1
  fin_cases σ <;>
    simp [extendedFunction, extendedPrimitive, Matrix.J, Matrix.mul_apply,
      Fintype.sum_sum_type, neg_div]

private theorem extendedKernel_inr_inr (hc : 0 < c) (m : ℕ) :
    extendedKernel c m (.inr ()) (.inr ()) 0 1 = 1 := by
  have := (integral_dilatedHermiteFunction_two_mul_pos hc m).ne'
  rw [extendedKernel_inr_apply]
  simp [extendedPrimitive, this]

private theorem extendedKernel_inr_inl (hc : 0 < c) (m : ℕ) (x : ℝ) (τ : Fin 2) :
    extendedKernel c m (.inr ()) (.inl x) 1 τ = 0 := by
  have := (integral_dilatedHermiteFunction_two_mul_pos hc m).ne'
  rw [extendedKernel_inr_apply]
  fin_cases τ
  · simp [extendedFunction]
  · simp [extendedPrimitive, extendedSign]
    field_simp
    norm_num

/-- Integration over the extended line. -/
private theorem integral_extended {g : ℝ ⊕ Unit → ℝ} (hg : Integrable fun x ↦ g (.inl x)) :
    Integrable g (volume.map Sum.inl + Measure.dirac (.inr ())) ∧
      ∫ z, g z ∂(volume.map Sum.inl + Measure.dirac (.inr ())) =
        (∫ x, g (.inl x)) + g (.inr ()) := by
  have h1 : Integrable g (volume.map Sum.inl) := MeasurableEmbedding.inl.integrable_map_iff.2 hg
  have h2 : Integrable g (Measure.dirac (.inr ())) := integrable_dirac (by simp)
  refine ⟨h1.add_measure h2, ?_⟩
  rw [integral_add_measure h1 h2, MeasurableEmbedding.inl.integral_map, integral_dirac]

private theorem integrable_oddSkewHermiteMatrix (c : ℝ) (m : ℕ)
    (i : Option (Fin m) ⊕ Option (Fin m)) :
    Integrable fun x ↦ oddSkewHermiteMatrix c m x i 0 := by
  have hφ := integrable_dilatedHermiteFunction c
  have hφ' := integrable_deriv_dilatedHermiteFunction c
  rcases i with (_ | k) | (_ | k) <;> simp [hφ, hφ', -deriv_dilatedHermiteFunction]

private theorem exists_abs_oddSkewHermiteMatrix_le (c : ℝ) (m : ℕ)
    (i : Option (Fin m) ⊕ Option (Fin m)) :
    ∃ C, ∀ x, |oddSkewHermiteMatrix c m x i 1| ≤ C := by
  have hε (k : ℕ) := abs_meanPrimitive_le (integrable_dilatedHermiteFunction c k)
  rcases i with (_ | k) | (_ | k)
  · exact ⟨|(∫ y, dilatedHermiteFunction c (2 * m) y)⁻¹|, fun x ↦ le_rfl⟩
  · have h := abs_meanPrimitive_le (integrable_deriv_dilatedHermiteFunction c (2 * k + 1))
    rw [meanPrimitive_deriv_dilatedHermiteFunction] at h
    exact ⟨_, h⟩
  · exact ⟨_, hε _⟩
  · exact ⟨_, hε _⟩

/-- The functions `F` are the mean primitives of the functions `f` on the extended line. -/
private theorem integral_extendedSign_mul (c : ℝ) (m : ℕ) (i : Option (Fin m) ⊕ Option (Fin m))
    (x : ℝ ⊕ Unit) :
    ∫ z, extendedSign x z * extendedFunction c m i z
      ∂(volume.map Sum.inl + Measure.dirac (.inr ())) = extendedPrimitive c m i x := by
  have hodd (k : ℕ) := integral_dilatedHermiteFunction_eq_zero_of_odd c (odd_two_mul_add_one k)
  rcases x with x | x
  · rw [(integral_extended (integrable_sign_sub_div_two_mul
      (integrable_oddSkewHermiteMatrix c m i) x)).2]
    have h : ∫ z, extendedSign (.inl x) (.inl z) * extendedFunction c m i (.inl z) =
        meanPrimitive (fun z ↦ oddSkewHermiteMatrix c m z i 0) x := (meanPrimitive_def _ x).symm
    rw [h]
    rcases i with (_ | k) | (_ | k)
    · simp [extendedSign, extendedFunction, extendedPrimitive, meanPrimitive_def]
      ring
    all_goals simp [extendedFunction, extendedPrimitive, -deriv_dilatedHermiteFunction]
  · rw [(integral_extended ((integrable_oddSkewHermiteMatrix c m i).const_mul (1 / 2))).2]
    simp only [extendedSign, extendedFunction, extendedPrimitive, Sum.elim_inl, Sum.elim_inr,
      integral_const_mul, zero_mul, add_zero]
    rcases i with (_ | k) | (_ | k) <;>
      simp [hodd, integral_deriv_dilatedHermiteFunction, div_eq_inv_mul,
        -deriv_dilatedHermiteFunction]

private theorem integrable_extendedFunction_mul (c : ℝ) (m : ℕ)
    (i j : Option (Fin m) ⊕ Option (Fin m)) :
    Integrable fun x ↦ extendedFunction c m i (.inl x) * extendedPrimitive c m j (.inl x) := by
  obtain ⟨C, hC⟩ := exists_abs_oddSkewHermiteMatrix_le c m j
  exact (integrable_oddSkewHermiteMatrix c m i).mul_bdd (c := C)
    (continuous_oddSkewHermiteMatrix c m j 1).aestronglyMeasurable (.of_forall hC)

/-- **Skew-orthogonality on the extended line.** -/
private theorem integral_extendedFunction_mul (hc : 0 < c) (m : ℕ)
    (i j : Option (Fin m) ⊕ Option (Fin m)) :
    ∫ z, extendedFunction c m i z * extendedPrimitive c m j z
      ∂(volume.map Sum.inl + Measure.dirac (.inr ())) = Matrix.J (Option (Fin m)) ℝ i j := by
  have hI := (integral_dilatedHermiteFunction_two_mul_pos hc m).ne'
  have hodd (k : ℕ) := integral_dilatedHermiteFunction_eq_zero_of_odd c (odd_two_mul_add_one k)
  have hφ := integrable_dilatedHermiteFunction c
  have horth := integral_dilatedHermiteFunction_mul_dilatedHermiteFunction hc
  have hskew (k l : ℕ) : ∫ x, deriv (dilatedHermiteFunction c k) x *
      meanPrimitive (dilatedHermiteFunction c l) x = -if k = l then 1 else 0 := by
    rw [integral_mul_meanPrimitive (integrable_deriv_dilatedHermiteFunction c k) (hφ l),
      meanPrimitive_deriv_dilatedHermiteFunction, horth]
    simp only [eq_comm]
  have h0 (k : Fin m) := integral_dilatedHermiteFunction_mul_meanPrimitive_eq_zero (m := m) hc
    (i := 2 * k + 1) (by omega)
  have h0' (k : Fin m) := integral_mul_meanPrimitive (hφ (2 * m)) (hφ (2 * k + 1))
  simp only [h0, neg_zero] at h0'
  have hd (k l : ℕ) := integral_deriv_dilatedHermiteFunction_mul_dilatedHermiteFunction_eq_zero c
    (odd_two_mul_add_one k |>.add_odd (odd_two_mul_add_one l))
  have he (k l : ℕ) := integral_dilatedHermiteFunction_mul_meanPrimitive_eq_zero_of_even c
    (odd_two_mul_add_one k |>.add_odd (odd_two_mul_add_one l))
  have he' := integral_dilatedHermiteFunction_mul_meanPrimitive_eq_zero_of_even c
    (even_two_mul m |>.add (even_two_mul m))
  have hne (k : ℕ) : 2 * m ≠ 2 * k + 1 := by omega
  have hne' (k : ℕ) : 2 * k + 1 ≠ 2 * m := by omega
  have h1 : -2 / (∫ y, dilatedHermiteFunction c (2 * m) y) *
      ((∫ y, dilatedHermiteFunction c (2 * m) y) / 2) = -1 := by field_simp
  rw [(integral_extended (integrable_extendedFunction_mul c m i j)).2]
  simp only [extendedFunction, extendedPrimitive, Sum.elim_inl, Sum.elim_inr]
  rcases i with (_ | k) | (_ | k) <;> rcases j with (_ | l) | (_ | l) <;>
    simp [Matrix.J, Matrix.one_apply, integral_mul_const, hodd, horth, hskew, h0, h0', hd, he, he',
      hne, hne', hI, h1, integral_deriv_dilatedHermiteFunction, Fin.val_inj,
      -deriv_dilatedHermiteFunction]

private theorem isPfaffianProjectionKernel_extendedKernel (hc : 0 < c) (m : ℕ) :
    IsPfaffianProjectionKernel (extendedKernel c m)
      (volume.map Sum.inl + Measure.dirac (.inr ())) (2 * m + 1 + 1) := by
  rw [extendedKernel, ← card_option_sum_option]
  refine isPfaffianProjectionKernel_correctedPairKernel extendedSign_swap (Matrix.J_transpose _ _)
    (fun i x ↦ ?_) (integral_extendedSign_mul c m)
    (fun i j ↦ (integral_extended (integrable_extendedFunction_mul c m i j)).1) ?_
  · refine (integral_extended ?_).1
    rcases x with x | _
    · exact integrable_sign_sub_div_two_mul (integrable_oddSkewHermiteMatrix c m i) x
    · exact (integrable_oddSkewHermiteMatrix c m i).const_mul (1 / 2)
  · have h : (of fun i j ↦ ∫ z, extendedFunction c m i z * extendedPrimitive c m j z
        ∂(volume.map Sum.inl + Measure.dirac (.inr ()))) = Matrix.J (Option (Fin m)) ℝ := by
      ext i j
      exact integral_extendedFunction_mul hc m i j
    rw [h, Matrix.J_squared]

/-- The Pfaffian of the kernel is that of the extended kernel at the points completed by `∞`. -/
private theorem kernelPfaffian_oddSkewHermiteKernel (hc : 0 < c) {k : ℕ} (x : Fin k → ℝ) :
    kernelPfaffian (oddSkewHermiteKernel c m) x = kernelPfaffian (extendedKernel c m)
      (Fin.cons (.inr ()) fun i ↦ .inl (x i) : Fin (k + 1) → ℝ ⊕ Unit) := by
  rw [kernelPfaffian_cons_of_apply_one_eq_zero fun i ↦ extendedKernel_inr_inl hc m (x i),
    extendedKernel_inr_inr hc, one_mul, ← extendedKernel_inl_inl,
    kernelPfaffian_comp (extendedKernel c m) Sum.inl]
  rfl

/-! ### The Pfaffians of the kernel -/

/-- **The kernel of the skew-orthogonal Hermite functions for an odd number of points is a Pfaffian
projection kernel**, of rank `2m + 1`. -/
theorem isPfaffianProjectionKernel_oddSkewHermiteKernel (hc : 0 < c) (m : ℕ) :
    IsPfaffianProjectionKernel (oddSkewHermiteKernel c m) volume (2 * m + 1) := by
  rw [← extendedKernel_inl_inl]
  exact (isPfaffianProjectionKernel_extendedKernel hc m).comp_of_map_add_dirac
    measurable_inl.aemeasurable (extendedKernel_inr_inr hc m) (extendedKernel_inr_inl hc m)

/-- The kernel of the skew-orthogonal Hermite functions for `2m + 1` points has vanishing Pfaffians
at more than `2m + 1` points. -/
theorem kernelPfaffian_oddSkewHermiteKernel_eq_zero_of_lt (c : ℝ) {k : ℕ} (hk : 2 * m + 1 < k)
    (x : Fin k → ℝ) : kernelPfaffian (oddSkewHermiteKernel c m) x = 0 := by
  rw [oddSkewHermiteKernel_def]
  rcases (Nat.succ_le_of_lt hk).eq_or_lt with rfl | hk
  · -- At `2m + 2` points the determinant of the functions has a vanishing row.
    let e := (Fintype.equivFinOfCardEq (card_option_sum_option m)).symm
    obtain ⟨a, ha⟩ := exists_kernelPfaffian_correctedPairKernel_eq
      (Matrix.J_transpose (Option (Fin m)) ℝ) (Matrix.J_apply_self _ _)
      (oddSkewHermiteMatrix c m) (fun x y ↦ (SignType.sign (x - y) : ℝ) / 2) e
    rw [ha, det_eq_zero_of_row_eq_zero (e.symm (.inl none)) fun j ↦ by simp, mul_zero, zero_mul]
  · exact kernelPfaffian_correctedPairKernel_eq_zero_of_card_lt (Matrix.J_transpose _ _)
      (Matrix.J_apply_self _ _) _ _
      (by simpa only [card_option_sum_option, Fintype.card_fin] using hk) x

/-- At a scale `c ≤ 0` the dilated Hermite functions vanish, and so do the Pfaffians of the kernel
at one or more points. -/
private theorem kernelPfaffian_oddSkewHermiteKernel_of_nonpos (hc : c ≤ 0) {k : ℕ}
    (x : Fin (k + 1) → ℝ) : kernelPfaffian (oddSkewHermiteKernel c m) x = 0 := by
  have hφ (k : ℕ) : dilatedHermiteFunction c k = 0 := by
    ext x
    simp [dilatedHermiteFunction_def, Real.sqrt_eq_zero_of_nonpos hc]
  have hG (x : ℝ) : oddSkewHermiteMatrix c m x = 0 := by
    ext i σ
    rcases i with (_ | k) | (_ | k) <;> fin_cases σ <;> simp [hφ, meanPrimitive_def]
  have h : oddSkewHermiteKernel c m = correctedPairKernel (0 : Matrix (Fin 0) (Fin 0) ℝ) 0
      fun x y ↦ (SignType.sign (x - y) : ℝ) / 2 := by
    ext x y σ τ
    simp [oddSkewHermiteKernel_def, correctedPairKernel_def, hG]
  rw [h]
  exact kernelPfaffian_correctedPairKernel_eq_zero_of_card_lt (by simp) (by simp) _ _ (by simp) x

/-- The `2m + 2` functions on the extended line are combinations of the indicator function of `∞`
and of `φ₀, …, φ₂ₘ`, extended by zero. -/
private theorem exists_extendedFunction_eq_sum (c : ℝ) (m : ℕ)
    (i : Option (Fin m) ⊕ Option (Fin m)) :
    ∃ v : Fin (2 * m + 1 + 1) → ℝ, ∀ y, extendedFunction c m i y =
      ∑ j, v j * (Fin.cons (Sum.elim 0 1) fun j : Fin (2 * m + 1) ↦
        Sum.elim (dilatedHermiteFunction c j) 0 : Fin (2 * m + 1 + 1) → ℝ ⊕ Unit → ℝ) j y := by
  rcases i with (_ | k) | (_ | k)
  · refine ⟨Pi.single 0 (-2 / ∫ y, dilatedHermiteFunction c (2 * m) y), fun y ↦ ?_⟩
    rcases y with y | y <;> simp [extendedFunction, Pi.single_apply]
  · refine ⟨Pi.single (Fin.succ ⟨2 * k, by omega⟩) (c * √((2 * k + 1 : ℕ) / 2)) -
      Pi.single (Fin.succ ⟨2 * k + 2, by omega⟩) (c * √(((2 * k + 1 : ℕ) + 1) / 2)), fun y ↦ ?_⟩
    rcases y with y | y <;>
      simp [extendedFunction, Pi.single_apply, sub_mul, Finset.sum_sub_distrib,
        deriv_dilatedHermiteFunction, add_assoc, one_add_one_eq_two, -Fin.succ_mk]
  · refine ⟨Pi.single (Fin.succ ⟨2 * m, by omega⟩) 1, fun y ↦ ?_⟩
    rcases y with y | y <;> simp [extendedFunction, Pi.single_apply, -Fin.succ_mk]
  · refine ⟨Pi.single (Fin.succ ⟨2 * k + 1, by omega⟩) 1, fun y ↦ ?_⟩
    rcases y with y | y <;> simp [extendedFunction, Pi.single_apply, -Fin.succ_mk]

/-- The Pfaffian of the scalar kernel at an odd number of real points and `∞`. -/
private theorem pfaffian_extendedSign (m : ℕ) (x : Fin (2 * m + 1) → ℝ) :
    pfaffian (of fun i j ↦ extendedSign
      ((Fin.cons (.inr ()) fun i ↦ .inl (x i) : Fin (2 * m + 1 + 1) → ℝ ⊕ Unit) i)
      ((Fin.cons (.inr ()) fun i ↦ .inl (x i) : Fin (2 * m + 1 + 1) → ℝ ⊕ Unit) j)) =
      -(-1 / 2) ^ (m + 1) * SignType.sign (vandermonde x).det := by
  -- The point `∞` can be replaced by any real number above the points.
  obtain ⟨M, hM⟩ := (Set.finite_range x).bddAbove
  have hz (i : Fin (2 * m + 1)) : x i < M + 1 :=
    (hM (Set.mem_range_self i)).trans_lt (lt_add_one M)
  have h : (of fun i j ↦ extendedSign
      ((Fin.cons (.inr ()) fun i ↦ .inl (x i) : Fin (2 * m + 1 + 1) → ℝ ⊕ Unit) i)
      ((Fin.cons (.inr ()) fun i ↦ .inl (x i) : Fin (2 * m + 1 + 1) → ℝ ⊕ Unit) j)) =
      of fun i j ↦ (SignType.sign ((Fin.cons (M + 1) x : Fin (2 * m + 1 + 1) → ℝ) i -
        (Fin.cons (M + 1) x : Fin (2 * m + 1 + 1) → ℝ) j) : ℝ) / 2 := by
    ext i j
    refine Fin.cases ?_ (fun i ↦ ?_) i <;> refine Fin.cases ?_ (fun j ↦ ?_) j
    · simp [extendedSign]
    · simp [extendedSign, sign_pos (sub_pos.2 (hz j))]
    · simp [extendedSign, sign_neg (sub_neg.2 (hz i))]
    · simp [extendedSign]
  rw [h, pfaffian_of_sign_sub_swap_div_two, pfaffian_of_sign_sub_cons (odd_two_mul_add_one m) hz,
    Fintype.card_fin, show (2 * m + 1 + 1) / 2 = m + 1 by omega]
  ring

/-- **The Pfaffian of the kernel at `2m + 1` points** is a multiple of `det [φᵢ(xⱼ)]`, for the first
`2m + 1` dilated Hermite functions `φᵢ`, times the sign of the Vandermonde determinant of the
points. -/
theorem exists_kernelPfaffian_oddSkewHermiteKernel_eq (c : ℝ) (m : ℕ) :
    ∃ a : ℝ, ∀ x : Fin (2 * m + 1) → ℝ, kernelPfaffian (oddSkewHermiteKernel c m) x =
      a * det (of fun i j : Fin (2 * m + 1) ↦ dilatedHermiteFunction c i (x j)) *
        SignType.sign (vandermonde x).det := by
  rcases le_or_gt c 0 with hc | hc
  · exact ⟨0, fun x ↦ by rw [kernelPfaffian_oddSkewHermiteKernel_of_nonpos hc]; simp⟩
  let e : Fin (2 * m + 1 + 1) ≃ Option (Fin m) ⊕ Option (Fin m) :=
    (Fintype.equivFinOfCardEq (card_option_sum_option m)).symm
  obtain ⟨a, ha⟩ := exists_kernelPfaffian_correctedPairKernel_eq
    (Matrix.J_transpose (Option (Fin m)) ℝ) (Matrix.J_apply_self _ _)
    (fun x ↦ of fun i ↦ ![extendedFunction c m i x, extendedPrimitive c m i x]) extendedSign e
  choose V hV using exists_extendedFunction_eq_sum c m
  refine ⟨a * det (of fun i j ↦ V (e i) j) * -(-1 / 2) ^ (m + 1), fun x ↦ ?_⟩
  set y : Fin (2 * m + 1 + 1) → ℝ ⊕ Unit := Fin.cons (.inr ()) fun i ↦ .inl (x i) with hy
  have hdet : det (of fun i j ↦ extendedFunction c m (e i) (y j)) =
      det (of fun i j ↦ V (e i) j) *
        det (of fun i j : Fin (2 * m + 1) ↦ dilatedHermiteFunction c i (x j)) := by
    -- At `∞` only the first of the functions does not vanish.
    have h1 : det (of fun i j ↦ (Fin.cons (Sum.elim 0 1) fun j : Fin (2 * m + 1) ↦
        Sum.elim (dilatedHermiteFunction c j) 0 : Fin (2 * m + 1 + 1) → ℝ ⊕ Unit → ℝ) i (y j)) =
        det (of fun i j : Fin (2 * m + 1) ↦ dilatedHermiteFunction c i (x j)) := by
      rw [det_succ_column_zero, Fin.sum_univ_succ]
      simp [hy, submatrix]
    rw [← h1, ← det_mul]
    congr 1
    ext i j
    simp only [of_apply, Matrix.mul_apply, hV]
  have ha' := ha y
  simp only [of_apply, cons_val_zero] at ha'
  rw [kernelPfaffian_oddSkewHermiteKernel hc, ← hy, extendedKernel, ha', hdet, hy,
    pfaffian_extendedSign]
  ring

/-! ### The entries of the kernel -/

/-- Telescoping of `∑ (p₂ₖ₊₁ g₂ₖ₊₁ - q₂ₖ₊₁ h₂ₖ₊₁)` when `q₂ₖ₊₁` and `g₂ₖ` are given by ladder
relations. -/
private theorem sum_mul_sub_mul_eq_of_odd {p q g h α : ℕ → ℝ} (h0 : α 0 = 0)
    (hq : ∀ k, q (2 * k + 1) = α (2 * k + 1) * p (2 * k) - α (2 * k + 2) * p (2 * k + 2))
    (hg : ∀ k, g (2 * k) = α (2 * k) * h (2 * k - 1) - α (2 * k + 1) * h (2 * k + 1)) (m : ℕ) :
    ∑ k ∈ range m, (p (2 * k + 1) * g (2 * k + 1) - q (2 * k + 1) * h (2 * k + 1)) =
      ∑ k ∈ range (2 * m + 1), p k * g k + α (2 * m + 1) * p (2 * m) * h (2 * m + 1) := by
  induction m with
  | zero => simp [show g 0 = -(α 1 * h 1) by simpa [h0] using hg 0]; ring
  | succ m ih =>
    have hg' := hg (m + 1)
    rw [show 2 * (m + 1) = 2 * m + 2 by ring] at hg' ⊢
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ (n := 2 * m + 2),
      Finset.sum_range_succ (n := 2 * m + 1), hq m, hg',
      show 2 * m + 2 - 1 = 2 * m + 1 by omega]
    ring

private theorem oddSkewHermiteKernel_apply (c : ℝ) (m : ℕ) (x y : ℝ) (σ τ : Fin 2) :
    oddSkewHermiteKernel c m x y σ τ = ∑ k ∈ range m,
      (![dilatedHermiteFunction c (2 * k + 1) x,
          meanPrimitive (dilatedHermiteFunction c (2 * k + 1)) x] σ *
        ![deriv (dilatedHermiteFunction c (2 * k + 1)) y,
          dilatedHermiteFunction c (2 * k + 1) y] τ -
      ![deriv (dilatedHermiteFunction c (2 * k + 1)) x, dilatedHermiteFunction c (2 * k + 1) x] σ *
        ![dilatedHermiteFunction c (2 * k + 1) y,
          meanPrimitive (dilatedHermiteFunction c (2 * k + 1)) y] τ) +
      (![dilatedHermiteFunction c (2 * m) x, meanPrimitive (dilatedHermiteFunction c (2 * m)) x] σ *
        ![0, (∫ t, dilatedHermiteFunction c (2 * m) t)⁻¹] τ -
      ![0, (∫ t, dilatedHermiteFunction c (2 * m) t)⁻¹] σ * ![dilatedHermiteFunction c (2 * m) y,
        meanPrimitive (dilatedHermiteFunction c (2 * m)) y] τ) -
      !![0, 0; 0, (SignType.sign (x - y) : ℝ) / 2] σ τ := by
  rw [oddSkewHermiteKernel_def, correctedPairKernel_def, Matrix.sub_apply, Matrix.mul_assoc,
    Matrix.mul_apply, ← Fin.sum_univ_eq_sum_range (fun k ↦ _ - _)]
  congr 1
  simp only [transpose_apply, Fintype.sum_sum_type, Fintype.sum_option, Matrix.mul_apply, Matrix.J,
    fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
    Matrix.zero_apply, Matrix.neg_apply, zero_mul, Finset.sum_const_zero, zero_add, add_zero,
    oddSkewHermiteMatrix_inl_none, oddSkewHermiteMatrix_inl_some, oddSkewHermiteMatrix_inr_none,
    oddSkewHermiteMatrix_inr_some, Matrix.one_apply, neg_mul, ite_mul, one_mul, reduceCtorEq,
    Option.some.injEq, ite_true, ite_false, neg_zero, Finset.sum_neg_distrib, Finset.sum_ite_eq,
    Finset.mem_univ, mul_neg, Finset.sum_sub_distrib]
  ring

/-- **The upper right entry of the kernel for `n = 2m + 1` points** is the kernel of the orthogonal
projection onto the first `n` dilated Hermite functions `φₖ`, plus the rank-one terms
`c √(n / 2) φₙ₋₁(x) (ε φₙ)(y)` and `φₙ₋₁(x) / ∫ φₙ₋₁`. -/
theorem oddSkewHermiteKernel_apply_zero_one (c : ℝ) (m : ℕ) (x y : ℝ) :
    oddSkewHermiteKernel c m x y 0 1 =
      ∑ k ∈ range (2 * m + 1), dilatedHermiteFunction c k x * dilatedHermiteFunction c k y +
        c * √((2 * m + 1 : ℕ) / 2) * dilatedHermiteFunction c (2 * m) x *
          meanPrimitive (dilatedHermiteFunction c (2 * m + 1)) y +
        dilatedHermiteFunction c (2 * m) x / ∫ t, dilatedHermiteFunction c (2 * m) t := by
  have h := sum_mul_sub_mul_eq_of_odd (α := fun k ↦ c * √(k / 2)) (by simp)
    (p := fun k ↦ dilatedHermiteFunction c k x) (q := fun k ↦ deriv (dilatedHermiteFunction c k) x)
    (g := fun k ↦ dilatedHermiteFunction c k y)
    (h := fun k ↦ meanPrimitive (dilatedHermiteFunction c k) y)
    (fun k ↦ by simp [add_assoc, one_add_one_eq_two])
    (fun k ↦ by simpa using dilatedHermiteFunction_eq_meanPrimitive c (2 * k) y) m
  rw [oddSkewHermiteKernel_apply]
  simpa [div_eq_mul_inv] using h

/-- **The upper left entry of the kernel for `n = 2m + 1` points** is
`∑_{k < n} φₖ(x) φ'ₖ(y) + c √(n / 2) φₙ₋₁(x) φₙ(y)`, for the dilated Hermite functions `φₖ`. -/
theorem oddSkewHermiteKernel_apply_zero_zero (c : ℝ) (m : ℕ) (x y : ℝ) :
    oddSkewHermiteKernel c m x y 0 0 =
      ∑ k ∈ range (2 * m + 1),
          dilatedHermiteFunction c k x * deriv (dilatedHermiteFunction c k) y +
        c * √((2 * m + 1 : ℕ) / 2) * dilatedHermiteFunction c (2 * m) x *
          dilatedHermiteFunction c (2 * m + 1) y := by
  have h := sum_mul_sub_mul_eq_of_odd (α := fun k ↦ c * √(k / 2)) (by simp)
    (p := fun k ↦ dilatedHermiteFunction c k x) (q := fun k ↦ deriv (dilatedHermiteFunction c k) x)
    (g := fun k ↦ deriv (dilatedHermiteFunction c k) y) (h := fun k ↦ dilatedHermiteFunction c k y)
    (fun k ↦ by simp [add_assoc, one_add_one_eq_two]) (fun k ↦ by simp) m
  rw [oddSkewHermiteKernel_apply]
  simpa using h

/-- **The lower right entry of the kernel for `n = 2m + 1` points** is
`∑_{k < n} (ε φₖ)(x) φₖ(y) + c √(n / 2) (ε φₙ₋₁)(x) (ε φₙ)(y)
+ ((ε φₙ₋₁)(x) - (ε φₙ₋₁)(y)) / ∫ φₙ₋₁ - sign(x - y) / 2`, for the dilated Hermite functions `φₖ`
and the mean primitive `ε`. -/
theorem oddSkewHermiteKernel_apply_one_one (c : ℝ) (m : ℕ) (x y : ℝ) :
    oddSkewHermiteKernel c m x y 1 1 =
      ∑ k ∈ range (2 * m + 1), meanPrimitive (dilatedHermiteFunction c k) x *
          dilatedHermiteFunction c k y +
        c * √((2 * m + 1 : ℕ) / 2) * meanPrimitive (dilatedHermiteFunction c (2 * m)) x *
          meanPrimitive (dilatedHermiteFunction c (2 * m + 1)) y +
        (meanPrimitive (dilatedHermiteFunction c (2 * m)) x -
          meanPrimitive (dilatedHermiteFunction c (2 * m)) y) /
            (∫ t, dilatedHermiteFunction c (2 * m) t) -
        (SignType.sign (x - y) : ℝ) / 2 := by
  have h := sum_mul_sub_mul_eq_of_odd (α := fun k ↦ c * √(k / 2)) (by simp)
    (p := fun k ↦ meanPrimitive (dilatedHermiteFunction c k) x)
    (q := fun k ↦ dilatedHermiteFunction c k x) (g := fun k ↦ dilatedHermiteFunction c k y)
    (h := fun k ↦ meanPrimitive (dilatedHermiteFunction c k) y)
    (fun k ↦ by simpa [add_assoc, one_add_one_eq_two] using
      dilatedHermiteFunction_eq_meanPrimitive c (2 * k + 1) x)
    (fun k ↦ by simpa using dilatedHermiteFunction_eq_meanPrimitive c (2 * k) y) m
  rw [oddSkewHermiteKernel_apply, sub_div, div_eq_mul_inv (meanPrimitive _ x),
    div_eq_inv_mul (meanPrimitive _ y)]
  simpa using h

/-- **The lower left entry of the kernel** is the negative of the upper right one with the variables
exchanged. -/
theorem oddSkewHermiteKernel_apply_one_zero (c : ℝ) (m : ℕ) (x y : ℝ) :
    oddSkewHermiteKernel c m x y 1 0 = -oddSkewHermiteKernel c m y x 0 1 :=
  congrFun₂ (oddSkewHermiteKernel_transpose c m y x) 0 1

/-- **The lower right entry of the kernel is a primitive of the upper right one**, apart from its
jump on the diagonal: `K(x, y)₁₁ = ∫_y^x K(t, y)₀₁ dt - sign(x - y) / 2`. -/
theorem oddSkewHermiteKernel_apply_one_one_eq_integral (c : ℝ) (m : ℕ) (x y : ℝ) :
    oddSkewHermiteKernel c m x y 1 1 =
      (∫ t in y..x, oddSkewHermiteKernel c m t y 0 1) - (SignType.sign (x - y) : ℝ) / 2 := by
  have hG : oddSkewHermiteMatrix c m = fun x ↦ of fun i ↦
      ![oddSkewHermiteMatrix c m x i 0, oddSkewHermiteMatrix c m x i 1] := by
    ext x i σ
    fin_cases σ <;> rfl
  simp only [oddSkewHermiteKernel_def]
  rw [hG]
  refine correctedPairKernel_apply_one_one_eq_integral (Matrix.J_transpose _ _) _
    (fun i ↦ (integrable_oddSkewHermiteMatrix c m i).intervalIntegrable) fun i ↦ ?_
  have hε {f : ℝ → ℝ} (hf : Integrable f) := (hf.meanPrimitive_sub_meanPrimitive y x).symm
  have hφ := integrable_dilatedHermiteFunction c
  rcases i with (_ | k) | (_ | k)
  · simp
  · simpa [-deriv_dilatedHermiteFunction] using
      hε (integrable_deriv_dilatedHermiteFunction c (2 * k + 1))
  · simpa using hε (hφ _)
  · simpa using hε (hφ _)

end TauCeti
