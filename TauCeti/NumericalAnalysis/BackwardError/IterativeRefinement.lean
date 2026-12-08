/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import TauCeti.NumericalAnalysis.FloatingPoint.Rounding.Error
import TauCeti.Analysis.Matrix.Normed
import TauCeti.Analysis.Normed.Ring.Units
import TauCeti.Analysis.SpecificLimits.Normed
import TauCeti.Data.Matrix.Mul
import TauCeti.LinearAlgebra.Matrix.AbsoluteValue
import TauCeti.LinearAlgebra.Matrix.MulVec.Basic

/-!
# Iterative refinement for linear systems

The predicate `TauCeti.IsRefinementStep` models one step `x ↦ x'` for `A x = b` by real
witnesses: a residual `s`, a rounded residual `r`, and a correction `d`. For unit-roundoff
parameters `ū` and `u`, they satisfy componentwise residual and update error bounds and an
exact perturbed solve `(A + ΔA) d = r`. No floating-point format or rounding operator is fixed.
The solver enters only through the perturbation `ΔA`.

If `A` is invertible, `A x* = b`, `0 ≤ u`, and `θ = ‖A⁻¹ ΔA‖∞ < 1`, then `A + ΔA` is
invertible, the matrix `F` with `(A + ΔA)⁻¹ = (I + F) A⁻¹` has `‖F‖∞ ≤ θ / (1 - θ)`, and
a step satisfies the entrywise bound `|x' - x*| ≤ G |x - x*| + g`, with

* `G = (1 + u) |F| + 2u I + (1 + u) (u + (1 + u) γ) (I + |F|) |A⁻¹| |A|`,
* `g = 2 (1 + u)² γ (I + |F|) |A⁻¹| |A| |x*| + u |x*|`,

where `γ = roundingGamma ū (n + 1) = (n + 1) ū / (1 - (n + 1) ū)` and `|·|` is taken
entrywise. For a sequence satisfying the step predicate at every iteration, `A x* = b`,
`0 ≤ u`, `‖Gᵢ‖∞ ≤ q < 1`, and `‖gᵢ‖∞ ≤ c` imply
`limsup ‖xᵢ - x*‖∞ ≤ c / (1 - q)`, the limiting accuracy of iterative refinement.

All matrix norms are `L∞` operator norms (`open scoped Matrix.Norms.Operator`).

## Main definitions

* `TauCeti.refinementF`, `TauCeti.refinementG`, `TauCeti.refinementg`: the matrices `F`, `G`
  and the vector `g`.
* `TauCeti.IsRefinementStep`: one step of iterative refinement.

## Main results

* `TauCeti.IsRefinementStep.abs_sub_le`: one step of iterative refinement.
* `TauCeti.limsup_norm_sub_le_of_isRefinementStep`: the limiting accuracy.

The limiting-accuracy proof uses `TauCeti.limsup_norm_le_of_refinement_bound` from
`TauCeti.Analysis.SpecificLimits.Normed`.
The limit of an affine error recursion follows `limsup_norm_le_of_refinement_bound` in
B. Braams, `lean-NASC`,
<https://github.com/bjbraams/lean-NASC>, file `NASC/DirectMethods/QR.lean`.

## References

* N. J. Higham, *Accuracy and Stability of Numerical Algorithms*, 2nd ed., SIAM, 2002,
  §11.1, (11.1)–(11.4), pp. 232–233.
* J. W. Demmel, *Applied Numerical Linear Algebra*, SIAM, 1997, Theorems 2.7–2.8, pp. 60–62.
-/

public section

open Filter Matrix
open scoped Matrix.Norms.Operator

namespace TauCeti

/-! ### One step of iterative refinement -/

variable {n : ℕ}

/-- The matrix `F = (A + ΔA)⁻¹ A - I`. For invertible `A`, it satisfies
`(A + ΔA)⁻¹ = (I + F) A⁻¹` (see `TauCeti.refinementF_eq_iff`). -/
noncomputable def refinementF (A ΔA : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (A + ΔA)⁻¹ * A - 1

theorem refinementF_def (A ΔA : Matrix (Fin n) (Fin n) ℝ) :
    refinementF A ΔA = (A + ΔA)⁻¹ * A - 1 := by
  rfl

/-- For invertible `A`, `F = refinementF A ΔA` is the unique matrix with
`(A + ΔA)⁻¹ = (I + F) A⁻¹`. -/
theorem refinementF_eq_iff {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsUnit A)
    (ΔA F : Matrix (Fin n) (Fin n) ℝ) :
    refinementF A ΔA = F ↔ (A + ΔA)⁻¹ = (1 + F) * A⁻¹ := by
  have hdet := (isUnit_iff_isUnit_det A).mp hA
  rw [refinementF_def]
  constructor
  · rintro rfl
    simp only [add_sub_cancel, Matrix.mul_assoc, mul_nonsing_inv _ hdet, Matrix.mul_one]
  · intro h
    simp only [h, Matrix.mul_assoc, nonsing_inv_mul _ hdet, Matrix.mul_one, add_sub_cancel_left]

/-- `(A + ΔA)⁻¹ = (I + F) A⁻¹` for invertible `A`. -/
theorem inv_add_eq_one_add_refinementF_mul {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsUnit A)
    (ΔA : Matrix (Fin n) (Fin n) ℝ) : (A + ΔA)⁻¹ = (1 + refinementF A ΔA) * A⁻¹ :=
  (refinementF_eq_iff hA ΔA _).mp rfl

/-- The matrix `G` of the one-step error bound `|x' - x*| ≤ G |x - x*| + g`,
`G = (1 + u)|F| + 2u I + (1 + u)(u + (1 + u) γ) (I + |F|) |A⁻¹| |A|`, where
`γ = roundingGamma ū (n + 1)`. -/
noncomputable def refinementG (A ΔA : Matrix (Fin n) (Fin n) ℝ) (u ū : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  (1 + u) • (refinementF A ΔA).map abs + (2 * u) • (1 : Matrix (Fin n) (Fin n) ℝ) +
    ((1 + u) * (u + (1 + u) * roundingGamma ū (n + 1))) •
      ((1 + (refinementF A ΔA).map abs) * (A⁻¹.map abs * A.map abs))

theorem refinementG_def (A ΔA : Matrix (Fin n) (Fin n) ℝ) (u ū : ℝ) :
    refinementG A ΔA u ū =
      (1 + u) • (refinementF A ΔA).map abs + (2 * u) • (1 : Matrix (Fin n) (Fin n) ℝ) +
        ((1 + u) * (u + (1 + u) * roundingGamma ū (n + 1))) •
          ((1 + (refinementF A ΔA).map abs) * (A⁻¹.map abs * A.map abs)) := by
  rfl

/-- The constant term `g = 2 (1 + u)² γ (I + |F|) |A⁻¹| |A| |x| + u |x|` of the one-step error
bound `|x' - x*| ≤ G |x - x*| + g`, where `γ = roundingGamma ū (n + 1)` and `x` plays the role
of `x*`. -/
noncomputable def refinementg (A ΔA : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) (u ū : ℝ) :
    Fin n → ℝ :=
  (2 * (1 + u) ^ 2 * roundingGamma ū (n + 1)) •
      (((1 + (refinementF A ΔA).map abs) * (A⁻¹.map abs * A.map abs)) *ᵥ |x|) + u • |x|

theorem refinementg_def (A ΔA : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) (u ū : ℝ) :
    refinementg A ΔA x u ū =
      (2 * (1 + u) ^ 2 * roundingGamma ū (n + 1)) •
        (((1 + (refinementF A ΔA).map abs) * (A⁻¹.map abs * A.map abs)) *ᵥ |x|) + u • |x| := by
  rfl

/-- The matrix `(I + |F|) |A⁻¹| |A|` in `G` and `g` is entrywise nonnegative. -/
private theorem one_add_map_abs_refinementF_mul_nonneg (A ΔA : Matrix (Fin n) (Fin n) ℝ)
    (i j : Fin n) : 0 ≤ ((1 + (refinementF A ΔA).map abs) * (A⁻¹.map abs * A.map abs)) i j :=
  mul_apply_nonneg (one_add_map_abs_nonneg _)
    (mul_apply_nonneg (fun _ _ ↦ abs_nonneg _) fun _ _ ↦ abs_nonneg _) i j

/-- The nonnegative terms of `G` dominate `|F|`, including when the inverse of `A` vanishes. -/
private theorem abs_refinementF_apply_le_refinementG {A ΔA : Matrix (Fin n) (Fin n) ℝ}
    {u ū : ℝ} (hu : 0 ≤ u) (hγ : 0 ≤ roundingGamma ū (n + 1) ∨ A⁻¹ = 0)
    (i j : Fin n) : |refinementF A ΔA i j| ≤ refinementG A ΔA u ū i j := by
  have hP := one_add_map_abs_refinementF_mul_nonneg A ΔA i j
  have hI := zero_le_one_elem (α := ℝ) i j
  simp only [refinementG_def, Matrix.add_apply, Matrix.smul_apply, map_apply, smul_eq_mul]
  rcases hγ with hγ | hzero
  · nlinarith [abs_nonneg (refinementF A ΔA i j), mul_nonneg hu hI,
      mul_nonneg (mul_nonneg (by linarith : 0 ≤ 1 + u)
        (by positivity : 0 ≤ u + (1 + u) * roundingGamma ū (n + 1))) hP]
  · simp only [hzero, Matrix.map_zero, abs_zero, Matrix.zero_mul,
      Matrix.zero_apply, mul_zero, add_zero]
    nlinarith [abs_nonneg (refinementF A ΔA i j), mul_nonneg hu hI]

/-- `G` is entrywise nonnegative when `u ≥ 0` and `γ = roundingGamma ū (n + 1) ≥ 0`. -/
theorem refinementG_nonneg (A ΔA : Matrix (Fin n) (Fin n) ℝ) {u ū : ℝ} (hu : 0 ≤ u)
    (hγ : 0 ≤ roundingGamma ū (n + 1)) (i j : Fin n) : 0 ≤ refinementG A ΔA u ū i j :=
  (abs_nonneg _).trans (abs_refinementF_apply_le_refinementG hu (Or.inl hγ) i j)

/-- `g` is entrywise nonnegative when `u ≥ 0` and `γ = roundingGamma ū (n + 1) ≥ 0`. -/
theorem refinementg_nonneg (A ΔA : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) {u ū : ℝ}
    (hu : 0 ≤ u) (hγ : 0 ≤ roundingGamma ū (n + 1)) : 0 ≤ refinementg A ΔA x u ū := by
  rw [refinementg_def]
  have := mulVec_nonneg (one_add_map_abs_refinementF_mul_nonneg A ΔA) (abs_nonneg x)
  positivity

/-- A model of one refinement step `x ↦ x'` for `A x = b`, with unit-roundoff parameters
`ū` and `u`. Real witnesses `s`, `r`, and `d` satisfy the componentwise residual and update
error bounds and the exact perturbed solve `(A + ΔA) d = r`. The predicate specifies no
floating-point format or rounding operator. -/
def IsRefinementStep (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) (u ū : ℝ)
    (ΔA : Matrix (Fin n) (Fin n) ℝ) (x x' : Fin n → ℝ) : Prop :=
  ∃ s r d : Fin n → ℝ,
    (∀ i, |s i - (b - A *ᵥ x) i| ≤ roundingGamma ū (n + 1) * (|b i| + (A.map abs *ᵥ |x|) i)) ∧
    (∀ i, |r i - s i| ≤ u * |s i|) ∧ (A + ΔA) *ᵥ d = r ∧
    ∀ i, |x' i - (x i + d i)| ≤ u * |x i + d i|

theorem isRefinementStep_iff {A : Matrix (Fin n) (Fin n) ℝ} {b : Fin n → ℝ} {u ū : ℝ}
    {ΔA : Matrix (Fin n) (Fin n) ℝ} {x x' : Fin n → ℝ} :
    IsRefinementStep A b u ū ΔA x x' ↔ ∃ s r d : Fin n → ℝ,
      (∀ i, |s i - (b - A *ᵥ x) i| ≤ roundingGamma ū (n + 1) * (|b i| + (A.map abs *ᵥ |x|) i)) ∧
      (∀ i, |r i - s i| ≤ u * |s i|) ∧ (A + ΔA) *ᵥ d = r ∧
      ∀ i, |x' i - (x i + d i)| ≤ u * |x i + d i| := by
  rfl

/-- For invertible `A` and an exact solver (`ΔA = 0`), the perturbation matrix `F` vanishes. -/
@[simp] theorem refinementF_zero {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsUnit A) :
    refinementF A 0 = 0 := by
  simp [refinementF_def, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hA)]

/-- In exact arithmetic, `G` is the entrywise absolute value of `F`. -/
@[simp] theorem refinementG_zero_zero (A ΔA : Matrix (Fin n) (Fin n) ℝ) :
    refinementG A ΔA 0 0 = (refinementF A ΔA).map abs := by
  simp [refinementG_def, roundingGamma_def]

/-- The constant error term vanishes in exact arithmetic. -/
@[simp] theorem refinementg_zero_zero (A ΔA : Matrix (Fin n) (Fin n) ℝ) (xs : Fin n → ℝ) :
    refinementg A ΔA xs 0 0 = 0 := by
  simp [refinementg_def, roundingGamma_def]

/-- The constant error term vanishes at the zero solution, for arbitrary roundoff parameters. -/
@[simp] theorem refinementg_zero (A ΔA : Matrix (Fin n) (Fin n) ℝ) (u ū : ℝ) :
    refinementg A ΔA 0 u ū = 0 := by
  simp [refinementg_def]

/-- For invertible `A`, in exact arithmetic with an exact solver, a refinement step returns
the exact solution. -/
@[simp] theorem isRefinementStep_zero_zero_zero_iff {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsUnit A) (b x x' : Fin n → ℝ) :
    IsRefinementStep A b 0 0 0 x x' ↔ x' = A⁻¹ *ᵥ b := by
  let := hA.nonempty_invertible.some
  simp only [isRefinementStep_iff, roundingGamma_def, mul_zero, zero_div, zero_mul,
    abs_nonpos_iff, sub_eq_zero, add_zero]
  constructor
  · rintro ⟨s, r, d, hs, hr, hd, hx'⟩
    have hs' : s = b - A *ᵥ x := funext hs
    have hr' : r = s := funext hr
    have hx'' : x' = x + d := funext hx'
    have hd' : d = A⁻¹ *ᵥ r := (inv_mulVec_eq_vec hd.symm).symm
    rw [hx'', hd', hr', hs', mulVec_sub, inv_mulVec_eq_vec rfl]
    abel
  · rintro rfl
    refine ⟨b - A *ᵥ x, b - A *ᵥ x, A⁻¹ *ᵥ b - x,
      fun _ ↦ rfl, fun _ ↦ rfl, ?_, ?_⟩
    · simp [mulVec_sub, mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hA)]
    · intro i
      simp

/-- The error `r - (b - A x)` of the rounded residual of a refinement step, when `γ ≥ 0`. -/
private theorem abs_sub_residual_le {A : Matrix (Fin n) (Fin n) ℝ} {b x xs s r : Fin n → ℝ}
    {u γ : ℝ} (hxs : A *ᵥ xs = b) (hu : 0 ≤ u) (hγ : 0 ≤ γ)
    (hs : ∀ i, |s i - (b - A *ᵥ x) i| ≤ γ * (|b i| + (A.map abs *ᵥ |x|) i))
    (hr : ∀ i, |r i - s i| ≤ u * |s i|) :
    |r - (b - A *ᵥ x)| ≤
      A.map abs *ᵥ ((u + (1 + u) * γ) • |x - xs| + (2 * (1 + u) * γ) • |xs|) := fun j ↦ by
  have hu1 : 0 ≤ 1 + u := by linarith
  have hAe : |(b - A *ᵥ x) j| ≤ (A.map abs *ᵥ |x - xs|) j := by
    simpa only [← hxs, ← mulVec_sub, ← neg_sub x xs, mulVec_neg, Pi.neg_apply, abs_neg,
      Pi.abs_apply] using abs_mulVec_le A (x - xs) j
  have hb : |b j| ≤ (A.map abs *ᵥ |xs|) j := hxs ▸ abs_mulVec_le A xs j
  have hAx : (A.map abs *ᵥ |x|) j ≤ (A.map abs *ᵥ |xs|) j + (A.map abs *ᵥ |x - xs|) j := by
    rw [← Pi.add_apply, ← mulVec_add]
    refine mulVec_mono (fun _ _ ↦ abs_nonneg _) (fun k ↦ ?_) j
    simp only [Pi.abs_apply, Pi.add_apply, Pi.sub_apply]
    linarith [abs_sub_abs_le_abs_sub (x k) (xs k)]
  have hS := abs_add_le ((b - A *ᵥ x) j) (s j - (b - A *ᵥ x) j)
  have hW := abs_add_le (r j - s j) (s j - (b - A *ᵥ x) j)
  rw [add_sub_cancel] at hS
  rw [sub_add_sub_cancel] at hW
  rw [mulVec_add, mulVec_smul, mulVec_smul]
  simp only [Pi.abs_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  have h₁ := mul_le_mul_of_nonneg_left (hs j) hu1
  have h₂ := mul_le_mul_of_nonneg_left (add_le_add hb hAx) (mul_nonneg hu1 hγ)
  simp only [Pi.sub_apply] at hW hS hAe h₁ h₂
  linarith [hr j, mul_le_mul_of_nonneg_left hS hu, mul_le_mul_of_nonneg_left hAe hu]

/-- The error identity `x + d - x* = -F (x - x*) + (I + F) A⁻¹ (r - (b - A x))` of a correction
`(A + ΔA) d = r`. -/
private theorem add_sub_eq_of_mulVec_eq {A ΔA : Matrix (Fin n) (Fin n) ℝ} {b x xs r d : Fin n → ℝ}
    (hA : IsUnit A) (hAΔ : IsUnit (A + ΔA)) (hxs : A *ᵥ xs = b) (hd : (A + ΔA) *ᵥ d = r) :
    x + d - xs = -(refinementF A ΔA *ᵥ (x - xs)) +
      (1 + refinementF A ΔA) *ᵥ (A⁻¹ *ᵥ (r - (b - A *ᵥ x))) := by
  set w := r - (b - A *ᵥ x) with hw
  have hr' : r = w - A *ᵥ (x - xs) := by rw [hw, mulVec_sub, hxs]; abel
  let := hA.nonempty_invertible.some
  let := hAΔ.nonempty_invertible.some
  have hd' : d = (A + ΔA)⁻¹ *ᵥ r := (inv_mulVec_eq_vec hd.symm).symm
  have hcancel : A⁻¹ *ᵥ (A *ᵥ (x - xs)) = x - xs := inv_mulVec_eq_vec rfl
  calc x + d - xs = x + (1 + refinementF A ΔA) *ᵥ (A⁻¹ *ᵥ r) - xs := by
         rw [hd', inv_add_eq_one_add_refinementF_mul hA, ← mulVec_mulVec]
    _ = -(refinementF A ΔA *ᵥ (x - xs)) + (1 + refinementF A ΔA) *ᵥ (A⁻¹ *ᵥ w) := by
         rw [hr', mulVec_sub, hcancel]
         simp only [mulVec_sub, add_mulVec, one_mulVec]
         abel

/-- A residual bound with a negative factor `γ` forces `b = 0` and `x = 0`, for invertible `A`. -/
private theorem eq_zero_and_eq_zero_of_neg {A : Matrix (Fin n) (Fin n) ℝ} {b x s : Fin n → ℝ}
    {γ : ℝ} (hA : IsUnit A) (hγ : γ < 0)
    (hs : ∀ i, |s i - (b - A *ᵥ x) i| ≤ γ * (|b i| + (A.map abs *ᵥ |x|) i)) : b = 0 ∧ x = 0 := by
  have hAx (j : Fin n) : 0 ≤ (A.map abs *ᵥ |x|) j :=
    mulVec_nonneg (fun _ _ ↦ abs_nonneg _) (abs_nonneg x) j
  have hS (j : Fin n) : |b j| + (A.map abs *ᵥ |x|) j ≤ 0 := by
    nlinarith [hs j, abs_nonneg (s j - (b - A *ᵥ x) j), abs_nonneg (b j), hAx j]
  refine ⟨funext fun j ↦ abs_eq_zero.mp (by linarith [hS j, hAx j, abs_nonneg (b j)]), ?_⟩
  have hAx0 : A *ᵥ x = 0 := funext fun j ↦ abs_eq_zero.mp <| le_antisymm
    ((abs_mulVec_le A x j).trans (by linarith [hS j, abs_nonneg (b j)])) (abs_nonneg _)
  exact mulVec_injective_of_isUnit hA (hAx0.trans (mulVec_zero A).symm)

/-- The entrywise error bound of one refinement step. -/
private theorem abs_sub_le_of_step_witnesses {A ΔA : Matrix (Fin n) (Fin n) ℝ}
    {b x x' xs s r d : Fin n → ℝ} {u ū : ℝ} (hA : IsUnit A) (hAΔ : IsUnit (A + ΔA))
    (hxs : A *ᵥ xs = b) (hu : 0 ≤ u)
    (hs : ∀ i, |s i - (b - A *ᵥ x) i| ≤ roundingGamma ū (n + 1) * (|b i| + (A.map abs *ᵥ |x|) i))
    (hr : ∀ i, |r i - s i| ≤ u * |s i|) (hd : (A + ΔA) *ᵥ d = r)
    (hx' : ∀ i, |x' i - (x i + d i)| ≤ u * |x i + d i|) (i : Fin n) :
    |x' i - xs i| ≤ (refinementG A ΔA u ū *ᵥ |x - xs|) i + refinementg A ΔA xs u ū i := by
  set γ := roundingGamma ū (n + 1)
  rcases lt_or_ge γ 0 with hγ | hγ
  · -- the residual bound forces `x = b = 0`, so `x* = s = r = d = x' = 0`
    obtain ⟨rfl, rfl⟩ := eq_zero_and_eq_zero_of_neg hA hγ hs
    have hxs0 : xs = 0 := mulVec_injective_of_isUnit hA (by rw [hxs, mulVec_zero])
    have hs0 : s = 0 := funext fun j ↦ abs_eq_zero.mp (by simpa using hs j)
    have hr0 : r = 0 := funext fun j ↦ abs_eq_zero.mp (by simpa [hs0] using hr j)
    have hd0 : d = 0 := mulVec_injective_of_isUnit hAΔ (by rw [hd, hr0, mulVec_zero])
    simpa only [hd0, hxs0, sub_zero, abs_zero, mulVec_zero, refinementg_zero,
      Pi.zero_apply, add_zero, mul_zero] using hx' i
  set F := refinementF A ΔA with hF
  set P := (1 + F.map abs) * (A⁻¹.map abs * A.map abs) with hPdef
  set z := (u + (1 + u) * γ) • |x - xs| + (2 * (1 + u) * γ) • |xs|
  have hu1 : 0 ≤ 1 + u := by linarith
  have hcorr : |(1 + F) *ᵥ (A⁻¹ *ᵥ (r - (b - A *ᵥ x)))| ≤ P *ᵥ z := calc
    _ ≤ (1 + F.map abs) *ᵥ |A⁻¹ *ᵥ (r - (b - A *ᵥ x))| := abs_one_add_mulVec_le F _
    _ ≤ (1 + F.map abs) *ᵥ (A⁻¹.map abs *ᵥ (A.map abs *ᵥ z)) :=
      mulVec_mono (one_add_map_abs_nonneg F) <| (abs_mulVec_le _ _).trans
        (mulVec_mono (fun _ _ ↦ abs_nonneg _) (abs_sub_residual_le hxs hu hγ hs hr))
    _ = P *ᵥ z := by simp only [P, mulVec_mulVec]
  have hE : |(x + d - xs) i| ≤ (F.map abs *ᵥ |x - xs|) i + (P *ᵥ z) i := by
    rw [add_sub_eq_of_mulVec_eq hA hAΔ hxs hd, Pi.add_apply, Pi.neg_apply]
    exact (abs_add_le _ _).trans (add_le_add (by rw [abs_neg]; exact abs_mulVec_le F _ i)
      (hcorr i))
  have hX := abs_add_le ((x + d - xs) i) (xs i)
  have hT := abs_add_le (x' i - (x i + d i)) ((x + d - xs) i)
  simp only [Pi.add_apply, Pi.sub_apply, sub_add_cancel] at hX hT hE
  rw [sub_add_sub_cancel] at hT
  rw [refinementG_def, refinementg_def, ← hF, ← hPdef]
  simp only [z, add_mulVec, smul_mulVec, one_mulVec, mulVec_add, mulVec_smul, Pi.add_apply,
    Pi.smul_apply, Pi.abs_apply, Pi.sub_apply, smul_eq_mul] at hE ⊢
  linarith [hx' i, mul_le_mul_of_nonneg_left hX hu, mul_le_mul_of_nonneg_left hE hu1,
    mul_nonneg hu (abs_nonneg (x i - xs i))]

/-- The entrywise error bound for a refinement step, assuming both the original and perturbed
matrices are invertible, `A x* = b`, and `u ≥ 0`. -/
theorem IsRefinementStep.abs_sub_le_of_isUnit {A ΔA : Matrix (Fin n) (Fin n) ℝ}
    {b x x' xs : Fin n → ℝ} {u ū : ℝ} (h : IsRefinementStep A b u ū ΔA x x')
    (hA : IsUnit A) (hAΔ : IsUnit (A + ΔA)) (hxs : A *ᵥ xs = b) (hu : 0 ≤ u) :
    |x' - xs| ≤ refinementG A ΔA u ū *ᵥ |x - xs| + refinementg A ΔA xs u ū := by
  obtain ⟨s, r, d, hs, hr, hd, hx'⟩ := isRefinementStep_iff.mp h
  exact abs_sub_le_of_step_witnesses hA hAΔ hxs hu hs hr hd hx'

/-- **One step of iterative refinement.** If `A` is invertible, `A x* = b`, `0 ≤ u` and
`θ = ‖A⁻¹ ΔA‖∞ < 1`, then `A + ΔA` is invertible, `‖F‖∞ ≤ θ / (1 - θ)`, and the error of a
refinement step satisfies the entrywise bound `|x' - x*| ≤ G |x - x*| + g`. -/
theorem IsRefinementStep.abs_sub_le {A ΔA : Matrix (Fin n) (Fin n) ℝ} {b x x' xs : Fin n → ℝ}
    {u ū : ℝ} (h : IsRefinementStep A b u ū ΔA x x') (hA : IsUnit A) (hxs : A *ᵥ xs = b)
    (hu : 0 ≤ u) (hθ : ‖A⁻¹ * ΔA‖ < 1) :
    IsUnit (A + ΔA) ∧ ‖refinementF A ΔA‖ ≤ ‖A⁻¹ * ΔA‖ / (1 - ‖A⁻¹ * ΔA‖) ∧
      ∀ i, |x' i - xs i| ≤ (refinementG A ΔA u ū *ᵥ |x - xs|) i + refinementg A ΔA xs u ū i := by
  have hinv : (↑hA.unit⁻¹ : Matrix (Fin n) (Fin n) ℝ) = A⁻¹ := by
    simp only [Matrix.coe_units_inv, hA.unit_spec]
  have hunit : IsUnit (A + ΔA) := by
    simpa only [hA.unit_spec] using
      NormedRing.isUnit_add_of_norm_inv_mul_lt_one hA.unit (by rwa [hinv])
  refine ⟨hunit, ?_, h.abs_sub_le_of_isUnit hA hunit hxs hu⟩
  have := NormedRing.norm_inverse_add_mul_sub_one_le hA.unit (by rwa [hA.unit_spec])
    (by rwa [hinv])
  rwa [hA.unit_spec, hinv, ← nonsing_inv_eq_ringInverse, ← refinementF_def] at this

/-! ### Limiting accuracy -/

/-- The nonnegative terms of `G` dominate `|F|`. This also holds for arbitrary `γ` if the
inverse of `A` vanishes, since then the term involving `γ` vanishes. -/
private theorem norm_refinementF_le_norm_refinementG {A ΔA : Matrix (Fin n) (Fin n) ℝ}
    {u ū : ℝ} (hu : 0 ≤ u) (hγ : 0 ≤ roundingGamma ū (n + 1) ∨ A⁻¹ = 0) :
    ‖refinementF A ΔA‖ ≤ ‖refinementG A ΔA u ū‖ := by
  refine linfty_opNorm_le_of_sum_norm_le (norm_nonneg _) fun i ↦ ?_
  exact (Finset.sum_le_sum fun j _ ↦
    (abs_refinementF_apply_le_refinementG hu hγ i j).trans (le_abs_self _)).trans
    (sum_norm_le_linfty_opNorm (refinementG A ΔA u ū) i)

/-- A small `F` makes `(A + ΔA)⁻¹ A = I + F` a unit, so both matrices are invertible. -/
private theorem isUnit_and_isUnit_of_norm_refinementF_lt_one {A ΔA : Matrix (Fin n) (Fin n) ℝ}
    (hF : ‖refinementF A ΔA‖ < 1) : IsUnit A ∧ IsUnit (A + ΔA) := by
  have hunit : IsUnit ((A + ΔA)⁻¹ * A) := by
    simpa only [refinementF_def, sub_neg_eq_add, add_sub_cancel] using
      IsUnit.one_sub_of_norm_lt_one (x := -refinementF A ΔA) (by rwa [norm_neg])
  have h := IsUnit.mul_iff.mp hunit
  exact ⟨h.2, isUnit_nonsing_inv_iff.mp h.1⟩

/-- **Limiting accuracy of iterative refinement.** For a sequence of refinement steps with
`A x* = b` and `u ≥ 0`, if `‖Gᵢ‖∞ ≤ q < 1` and `‖gᵢ‖∞ ≤ c`, then
`limsup ‖xᵢ - x*‖∞ ≤ c / (1 - q)`. -/
theorem limsup_norm_sub_le_of_isRefinementStep {A : Matrix (Fin n) (Fin n) ℝ}
    {b xs : Fin n → ℝ} {u ū q c : ℝ} (x : ℕ → Fin n → ℝ) (ΔA : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (h : ∀ i, IsRefinementStep A b u ū (ΔA i) (x i) (x (i + 1)))
    (hxs : A *ᵥ xs = b) (hu : 0 ≤ u) (hq' : q < 1)
    (hG : ∀ i, ‖refinementG A (ΔA i) u ū‖ ≤ q) (hg : ∀ i, ‖refinementg A (ΔA i) xs u ū‖ ≤ c) :
    limsup (fun i ↦ ‖x i - xs‖) atTop ≤ c / (1 - q) := by
  have hq : 0 ≤ q := (norm_nonneg _).trans (hG 0)
  have hA : IsUnit A := by
    by_contra hA
    have hzero := nonsing_inv_apply_not_isUnit A (by rwa [← isUnit_iff_isUnit_det])
    exact hA (isUnit_and_isUnit_of_norm_refinementF_lt_one
      ((norm_refinementF_le_norm_refinementG hu (Or.inr hzero)).trans_lt
        ((hG 0).trans_lt hq'))).1
  rcases lt_or_ge (roundingGamma ū (n + 1)) 0 with hγ | hγ
  · have hx (i : ℕ) : b = 0 ∧ x i = 0 := by
      obtain ⟨s, r, d, hs, _, _, _⟩ := isRefinementStep_iff.mp (h i)
      exact eq_zero_and_eq_zero_of_neg hA hγ hs
    have hxs0 : xs = 0 := mulVec_injective_of_isUnit hA (by rw [hxs, (hx 0).1, mulVec_zero])
    have hc : 0 ≤ c := (norm_nonneg _).trans (hg 0)
    simpa only [funext fun i ↦ (hx i).2, hxs0, sub_self, norm_zero, limsup_const] using
      div_nonneg hc (sub_pos.mpr hq').le
  refine limsup_norm_le_of_refinement_bound x xs hq hq' (Filter.Eventually.of_forall fun i ↦ ?_)
  have hAΔ := (isUnit_and_isUnit_of_norm_refinementF_lt_one
    ((norm_refinementF_le_norm_refinementG hu (Or.inl hγ)).trans_lt ((hG i).trans_lt hq'))).2
  have hstep := (h i).abs_sub_le_of_isUnit hA hAΔ hxs hu
  calc ‖x (i + 1) - xs‖
      ≤ ‖refinementG A (ΔA i) u ū *ᵥ |x i - xs| + refinementg A (ΔA i) xs u ū‖ :=
        norm_le_norm_of_abs_le_abs (hstep.trans (le_abs_self _))
    _ ≤ ‖refinementG A (ΔA i) u ū‖ * ‖|x i - xs|‖ + ‖refinementg A (ΔA i) xs u ū‖ :=
        (norm_add_le _ _).trans (add_le_add_left (linfty_opNorm_mulVec _ _) _)
    _ ≤ q * ‖x i - xs‖ + c := by
        rw [norm_abs_eq_norm]
        gcongr
        exacts [hG i, hg i]

end TauCeti
