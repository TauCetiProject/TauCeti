/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import TauCeti.NumericalAnalysis.FloatingPoint.Rounding.Error
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Analysis.Matrix.Normed
import TauCeti.Analysis.Normed.Ring.Units
import TauCeti.LinearAlgebra.Matrix.AbsoluteValue
import TauCeti.LinearAlgebra.Matrix.MulVec.Basic

/-!
# Iterative refinement for linear systems

One step `x ↦ x'` of iterative refinement for `A x = b` forms the residual `s ≈ b - A x` in a
precision `ū`, rounds it to `r` in a precision `u`, solves `(A + ΔA) d = r` by any solver, and
rounds the update `x' ≈ x + d` (`TauCeti.IsRefinementStep`). The solver enters only through the
perturbation `ΔA`. If `θ = ‖A⁻¹ ΔA‖∞ < 1`, then `A + ΔA` is invertible, the matrix `F` with
`(A + ΔA)⁻¹ = (I + F) A⁻¹` has `‖F‖∞ ≤ θ / (1 - θ)`, and the error contracts entrywise,
`|x' - x*| ≤ G |x - x*| + g`, with

* `G = (1 + u) |F| + 2u I + (1 + u) (u + (1 + u) γ) (I + |F|) |A⁻¹| |A|`,
* `g = 2 (1 + u)² γ (I + |F|) |A⁻¹| |A| |x*| + u |x*|`,

where `γ = roundingGamma ū (n + 1) = (n + 1) ū / (1 - (n + 1) ū)` and `|·|` is taken
entrywise. When every step satisfies `‖G‖∞ ≤ q < 1` and `‖g‖∞ ≤ c`, the errors have
`limsup ‖xᵢ - x*‖∞ ≤ c / (1 - q)`, the limiting accuracy of iterative refinement.

All matrix norms are `L∞` operator norms (`open scoped Matrix.Norms.Operator`).

## Main definitions

* `TauCeti.refinementF`, `TauCeti.refinementG`, `TauCeti.refinementg`: the matrices `F`, `G`
  and the vector `g`.
* `TauCeti.IsRefinementStep`: one step of iterative refinement.

## Main results

* `TauCeti.IsRefinementStep.abs_sub_le`: one step of iterative refinement.
* `TauCeti.limsup_le_div_one_sub_of_le_mul_add`: a nonnegative sequence with
  `aᵢ₊₁ ≤ q aᵢ + c`, `0 ≤ q < 1`, has `limsup aᵢ ≤ c / (1 - q)`.
* `TauCeti.limsup_norm_sub_le_of_isRefinementStep`: the limiting accuracy.

The limit of a contracting error recursion follows `limsup_le_div_one_sub_of_le_mul_add` and
`limsup_norm_le_of_refinement_bound` in B. Braams, `lean-NASC`,
<https://github.com/bjbraams/lean-NASC>, file `NASC/DirectMethods/QR.lean`.

## References

* N. J. Higham, *Accuracy and Stability of Numerical Algorithms*, 2nd ed., SIAM, 2002,
  §11.1, (11.1)–(11.4), pp. 232–233.
* J. W. Demmel, *Applied Numerical Linear Algebra*, SIAM, 1997, Theorems 2.7–2.8, pp. 60–62.
-/

public section

open Filter Matrix
open scoped Matrix.Norms.Operator

namespace Matrix

/-- A product of entrywise nonnegative matrices is entrywise nonnegative. -/
theorem mul_apply_nonneg {l m o R : Type*} [Fintype m] [Semiring R] [PartialOrder R]
    [IsOrderedRing R] {A : Matrix l m R} {B : Matrix m o R} (hA : ∀ i j, 0 ≤ A i j)
    (hB : ∀ i j, 0 ≤ B i j) (i : l) (j : o) : 0 ≤ (A * B) i j :=
  Finset.sum_nonneg fun k _ ↦ mul_nonneg (hA i k) (hB k j)

variable {ι : Type*} [DecidableEq ι]

/-- The matrix `1 + |F|` is entrywise nonnegative. -/
theorem one_add_map_abs_nonneg (F : Matrix ι ι ℝ) (i j : ι) : 0 ≤ (1 + F.map abs) i j := by
  rw [Matrix.add_apply, Matrix.one_apply]
  exact add_nonneg (by split_ifs <;> norm_num) (abs_nonneg _)

/-- The entrywise bound `|(1 + F) v| ≤ (1 + |F|) |v|`. -/
theorem abs_one_add_mulVec_le [Fintype ι] (F : Matrix ι ι ℝ) (v : ι → ℝ) :
    |(1 + F) *ᵥ v| ≤ (1 + F.map abs) *ᵥ |v| := by
  refine (abs_mulVec_le _ v).trans fun i ↦ ?_
  simp only [mulVec, dotProduct]
  refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  rw [map_apply, Matrix.add_apply, Matrix.add_apply, Matrix.one_apply]
  exact (abs_add_le _ _).trans (by split_ifs <;> simp)

end Matrix

namespace TauCeti

/-! ### The limit of a contracting error recursion -/

/-- A nonnegative real sequence with `a (i + 1) ≤ q a i + c` and `0 ≤ q < 1` has
`limsup a ≤ c / (1 - q)`. -/
theorem limsup_le_div_one_sub_of_le_mul_add {a : ℕ → ℝ} (ha : ∀ i, 0 ≤ a i) {q c : ℝ}
    (hq : 0 ≤ q) (hq' : q < 1) (h : ∀ i, a (i + 1) ≤ q * a i + c) :
    limsup a atTop ≤ c / (1 - q) := by
  set d := c / (1 - q)
  have hqd : q * d + c = d := by
    simp only [d]
    field_simp [(sub_pos.mpr hq').ne']
    ring
  have hbound (i : ℕ) : a i ≤ q ^ i * (a 0 - d) + d := by
    induction i with
    | zero => simp
    | succ i ih =>
      calc a (i + 1) ≤ q * a i + c := h i
        _ ≤ q * (q ^ i * (a 0 - d) + d) + c := by gcongr
        _ = q ^ (i + 1) * (a 0 - d) + d := by rw [pow_succ]; linear_combination hqd
  have hlim : Tendsto (fun i : ℕ ↦ q ^ i * (a 0 - d) + d) atTop (nhds d) := by
    simpa only [zero_mul, zero_add] using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hq hq').mul_const (a 0 - d)).add_const d
  refine le_of_forall_gt_imp_ge_of_dense fun y hy ↦ limsup_le_of_le ?_ ?_
  · exact isCoboundedUnder_le_of_le atTop ha
  · exact (hlim.eventually_le_const hy).mono fun i hi ↦ (hbound i).trans hi

/-- An error recursion `‖xᵢ₊₁ - x₀‖ ≤ q ‖xᵢ - x₀‖ + c` with `0 ≤ q < 1` has
`limsup ‖xᵢ - x₀‖ ≤ c / (1 - q)`. -/
theorem limsup_norm_le_of_refinement_bound {E : Type*} [SeminormedAddCommGroup E] (x : ℕ → E)
    (x₀ : E) {q c : ℝ} (hq : 0 ≤ q) (hq' : q < 1)
    (h : ∀ i, ‖x (i + 1) - x₀‖ ≤ q * ‖x i - x₀‖ + c) :
    limsup (fun i ↦ ‖x i - x₀‖) atTop ≤ c / (1 - q) :=
  limsup_le_div_one_sub_of_le_mul_add (fun _ ↦ norm_nonneg _) hq hq' h

/-! ### One step of iterative refinement -/

variable {n : ℕ}

/-- The matrix `F` with `(A + ΔA)⁻¹ = (I + F) A⁻¹` (see `TauCeti.refinementF_eq_iff`). -/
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
    rw [add_sub_cancel, Matrix.mul_assoc, mul_nonsing_inv _ hdet, Matrix.mul_one]
  · intro h
    rw [h, Matrix.mul_assoc, nonsing_inv_mul _ hdet, Matrix.mul_one, add_sub_cancel_left]

/-- `(A + ΔA)⁻¹ = (I + F) A⁻¹` for invertible `A`. -/
theorem inv_add_eq_one_add_refinementF_mul {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsUnit A)
    (ΔA : Matrix (Fin n) (Fin n) ℝ) : (A + ΔA)⁻¹ = (1 + refinementF A ΔA) * A⁻¹ :=
  (refinementF_eq_iff hA ΔA _).mp rfl

/-- The contraction matrix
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

/-- The residual vector `g = 2 (1 + u)² γ (I + |F|) |A⁻¹| |A| |x| + u |x|`, where
`γ = roundingGamma ū (n + 1)`. -/
noncomputable def refinementg (A ΔA : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) (u ū : ℝ) :
    Fin n → ℝ :=
  (2 * (1 + u) ^ 2 * roundingGamma ū (n + 1)) •
      (((1 + (refinementF A ΔA).map abs) * (A⁻¹.map abs * A.map abs)) *ᵥ |x|) + u • |x|

theorem refinementg_def (A ΔA : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) (u ū : ℝ) :
    refinementg A ΔA x u ū =
      (2 * (1 + u) ^ 2 * roundingGamma ū (n + 1)) •
        (((1 + (refinementF A ΔA).map abs) * (A⁻¹.map abs * A.map abs)) *ᵥ |x|) + u • |x| := by
  rfl

/-- `G` is entrywise nonnegative. -/
theorem refinementG_nonneg (A ΔA : Matrix (Fin n) (Fin n) ℝ) {u ū : ℝ} (hu : 0 ≤ u)
    (hγ : 0 ≤ roundingGamma ū (n + 1)) (i j : Fin n) : 0 ≤ refinementG A ΔA u ū i j := by
  rw [refinementG_def, Matrix.add_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply,
    Matrix.smul_apply, map_apply, Matrix.one_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  have hP : ∀ i j, 0 ≤ ((1 + (refinementF A ΔA).map abs) * (A⁻¹.map abs * A.map abs)) i j :=
    mul_apply_nonneg (one_add_map_abs_nonneg _)
      (mul_apply_nonneg (fun _ _ ↦ abs_nonneg _) fun _ _ ↦ abs_nonneg _)
  have := hP i j
  have : (0 : ℝ) ≤ if i = j then 1 else 0 := by split_ifs <;> norm_num
  positivity

/-- `g` is entrywise nonnegative. -/
theorem refinementg_nonneg (A ΔA : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) {u ū : ℝ}
    (hu : 0 ≤ u) (hγ : 0 ≤ roundingGamma ū (n + 1)) : 0 ≤ refinementg A ΔA x u ū := by
  rw [refinementg_def]
  have hP : ∀ i j, 0 ≤ ((1 + (refinementF A ΔA).map abs) * (A⁻¹.map abs * A.map abs)) i j :=
    mul_apply_nonneg (one_add_map_abs_nonneg _)
      (mul_apply_nonneg (fun _ _ ↦ abs_nonneg _) fun _ _ ↦ abs_nonneg _)
  have := mulVec_nonneg hP (abs_nonneg x)
  positivity

/-- One step `x ↦ x'` of iterative refinement for `A x = b`: a residual `s` formed in
precision `ū`, rounded to `r` in precision `u`, a correction `d` with `(A + ΔA) d = r` from any
solver, and the rounded update `x' ≈ x + d`. -/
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

/-- The error `r - (b - A x)` of the rounded residual of a refinement step, when `γ ≥ 0`. -/
private theorem abs_sub_residual_le {A : Matrix (Fin n) (Fin n) ℝ} {b x xs s r : Fin n → ℝ}
    {u γ : ℝ} (hxs : A *ᵥ xs = b) (hu : 0 ≤ u) (hγ : 0 ≤ γ)
    (hs : ∀ i, |s i - (b - A *ᵥ x) i| ≤ γ * (|b i| + (A.map abs *ᵥ |x|) i))
    (hr : ∀ i, |r i - s i| ≤ u * |s i|) :
    |r - (b - A *ᵥ x)| ≤
      A.map abs *ᵥ ((u + (1 + u) * γ) • |x - xs| + (2 * (1 + u) * γ) • |xs|) := fun j ↦ by
  have hu1 : 0 ≤ 1 + u := by linarith
  have hAe : |(b - A *ᵥ x) j| ≤ (A.map abs *ᵥ |x - xs|) j := by
    rw [← hxs, ← mulVec_sub, ← neg_sub x xs, mulVec_neg, Pi.neg_apply, abs_neg]
    exact abs_mulVec_le A (x - xs) j
  have hb : |b j| ≤ (A.map abs *ᵥ |xs|) j := hxs ▸ abs_mulVec_le A xs j
  have hAx : (A.map abs *ᵥ |x|) j ≤ (A.map abs *ᵥ |xs|) j + (A.map abs *ᵥ |x - xs|) j := by
    rw [← Pi.add_apply, ← mulVec_add]
    refine mulVec_mono (fun _ _ ↦ abs_nonneg _) (fun k ↦ ?_) j
    simp only [Pi.abs_apply, Pi.add_apply, Pi.sub_apply]
    linarith [abs_sub_abs_le_abs_sub (x k) (xs k)]
  have hS := abs_add_le ((b - A *ᵥ x) j) (s j - (b - A *ᵥ x) j)
  have hW := abs_add_le (s j - (b - A *ᵥ x) j) (r j - s j)
  rw [add_sub_cancel] at hS
  rw [show s j - (b - A *ᵥ x) j + (r j - s j) = (r - (b - A *ᵥ x)) j by simp] at hW
  rw [mulVec_add, mulVec_smul, mulVec_smul]
  simp only [Pi.abs_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have h₁ := mul_le_mul_of_nonneg_left (hs j) hu1
  have h₂ := mul_le_mul_of_nonneg_left (add_le_add hb hAx) (mul_nonneg hu1 hγ)
  linarith [hr j, mul_le_mul_of_nonneg_left hS hu, mul_le_mul_of_nonneg_left hAe hu]

/-- The error identity `x + d - x* = -F (x - x*) + (I + F) A⁻¹ (r - (b - A x))` of a correction
`(A + ΔA) d = r`. -/
private theorem add_sub_eq_of_mulVec_eq {A ΔA : Matrix (Fin n) (Fin n) ℝ} {b x xs r d : Fin n → ℝ}
    (hA : IsUnit A) (hAΔ : IsUnit (A + ΔA)) (hxs : A *ᵥ xs = b) (hd : (A + ΔA) *ᵥ d = r) :
    x + d - xs = -(refinementF A ΔA *ᵥ (x - xs)) +
      (1 + refinementF A ΔA) *ᵥ (A⁻¹ *ᵥ (r - (b - A *ᵥ x))) := by
  set w := r - (b - A *ᵥ x) with hw
  have hr' : r = w - A *ᵥ (x - xs) := by rw [hw, mulVec_sub, hxs]; abel
  have hd' : d = (A + ΔA)⁻¹ *ᵥ r := by
    rw [← hd, mulVec_mulVec, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hAΔ), one_mulVec]
  rw [hd', inv_add_eq_one_add_refinementF_mul hA, ← mulVec_mulVec, hr', mulVec_sub,
    mulVec_mulVec (x - xs) A⁻¹ A, nonsing_inv_mul _ ((isUnit_iff_isUnit_det A).mp hA),
    one_mulVec, mulVec_sub]
  simp only [add_mulVec, one_mulVec]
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
  rw [← one_mulVec x, ← nonsing_inv_mul _ ((isUnit_iff_isUnit_det A).mp hA), ← mulVec_mulVec,
    hAx0, mulVec_zero]

/-- The entrywise error bound of one refinement step. -/
private theorem abs_sub_le_of_isUnit {A ΔA : Matrix (Fin n) (Fin n) ℝ}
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
    have hxs0 : xs = 0 := by
      rw [← one_mulVec xs, ← nonsing_inv_mul _ ((isUnit_iff_isUnit_det A).mp hA),
        ← mulVec_mulVec, hxs, mulVec_zero]
    have hs0 : s = 0 := funext fun j ↦ abs_eq_zero.mp (by simpa using hs j)
    have hr0 : r = 0 := funext fun j ↦ abs_eq_zero.mp (by simpa [hs0] using hr j)
    have hd0 : d = 0 := by
      rw [← one_mulVec d, ← nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hAΔ),
        ← mulVec_mulVec, hd, hr0, mulVec_zero]
    simpa [hd0, hxs0, refinementg_def] using hx' i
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
  rw [show x' i - (x i + d i) + (x i + d i - xs i) = x' i - xs i by ring] at hT
  rw [refinementG_def, refinementg_def, ← hF, ← hPdef]
  simp only [z, add_mulVec, smul_mulVec, one_mulVec, mulVec_add, mulVec_smul, Pi.add_apply,
    Pi.smul_apply, Pi.abs_apply, Pi.sub_apply, smul_eq_mul] at hE ⊢
  linarith [hx' i, mul_le_mul_of_nonneg_left hX hu, mul_le_mul_of_nonneg_left hE hu1,
    mul_nonneg hu (abs_nonneg (x i - xs i))]

/-- **One step of iterative refinement.** If `A` is invertible, `A x* = b` and
`θ = ‖A⁻¹ ΔA‖∞ < 1`, then `A + ΔA` is invertible, `‖F‖∞ ≤ θ / (1 - θ)`, and the error of a
refinement step contracts entrywise: `|x' - x*| ≤ G |x - x*| + g`. -/
theorem IsRefinementStep.abs_sub_le {A ΔA : Matrix (Fin n) (Fin n) ℝ} {b x x' xs : Fin n → ℝ}
    {u ū : ℝ} (h : IsRefinementStep A b u ū ΔA x x') (hA : IsUnit A) (hxs : A *ᵥ xs = b)
    (hu : 0 ≤ u) (hθ : ‖A⁻¹ * ΔA‖ < 1) :
    IsUnit (A + ΔA) ∧ ‖refinementF A ΔA‖ ≤ ‖A⁻¹ * ΔA‖ / (1 - ‖A⁻¹ * ΔA‖) ∧
      ∀ i, |x' i - xs i| ≤ (refinementG A ΔA u ū *ᵥ |x - xs|) i + refinementg A ΔA xs u ū i := by
  have hinv : (↑hA.unit⁻¹ : Matrix (Fin n) (Fin n) ℝ) = A⁻¹ := by
    rw [nonsing_inv_eq_ringInverse, ← Ring.inverse_unit, hA.unit_spec]
  have hunit : IsUnit (A + ΔA) := by
    simpa only [hA.unit_spec] using
      NormedRing.isUnit_add_of_norm_inv_mul_lt_one hA.unit (by rwa [hinv])
  obtain ⟨s, r, d, hs, hr, hd, hx'⟩ := h
  refine ⟨hunit, ?_, abs_sub_le_of_isUnit hA hunit hxs hu hs hr hd hx'⟩
  have := NormedRing.norm_inverse_add_mul_sub_one_le hA.unit (by rwa [hA.unit_spec])
    (by rwa [hinv])
  rwa [hA.unit_spec, hinv, ← nonsing_inv_eq_ringInverse, ← refinementF_def] at this

/-! ### Limiting accuracy -/

/-- **Limiting accuracy of iterative refinement.** If every step of iterative refinement
satisfies the hypotheses of `TauCeti.IsRefinementStep.abs_sub_le` with `‖Gᵢ‖∞ ≤ q < 1` and
`‖gᵢ‖∞ ≤ c`, then `limsup ‖xᵢ - x*‖∞ ≤ c / (1 - q)`. -/
theorem limsup_norm_sub_le_of_isRefinementStep {A : Matrix (Fin n) (Fin n) ℝ}
    {b xs : Fin n → ℝ} {u ū q c : ℝ} (x : ℕ → Fin n → ℝ) (ΔA : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (h : ∀ i, IsRefinementStep A b u ū (ΔA i) (x i) (x (i + 1))) (hA : IsUnit A)
    (hxs : A *ᵥ xs = b) (hu : 0 ≤ u) (hθ : ∀ i, ‖A⁻¹ * ΔA i‖ < 1) (hq : 0 ≤ q) (hq' : q < 1)
    (hG : ∀ i, ‖refinementG A (ΔA i) u ū‖ ≤ q) (hg : ∀ i, ‖refinementg A (ΔA i) xs u ū‖ ≤ c) :
    limsup (fun i ↦ ‖x i - xs‖) atTop ≤ c / (1 - q) := by
  refine limsup_norm_le_of_refinement_bound x xs hq hq' fun i ↦ ?_
  have hstep := ((h i).abs_sub_le hA hxs hu (hθ i)).2.2
  calc ‖x (i + 1) - xs‖
      ≤ ‖refinementG A (ΔA i) u ū *ᵥ |x i - xs| + refinementg A (ΔA i) xs u ū‖ := by
        refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j ↦ ?_
        rw [Pi.sub_apply, Real.norm_eq_abs]
        refine (hstep j).trans ((le_abs_self _).trans ?_)
        simpa only [Real.norm_eq_abs, Pi.add_apply] using norm_le_pi_norm
          (refinementG A (ΔA i) u ū *ᵥ |x i - xs| + refinementg A (ΔA i) xs u ū) j
    _ ≤ ‖refinementG A (ΔA i) u ū‖ * ‖|x i - xs|‖ + ‖refinementg A (ΔA i) xs u ū‖ :=
        (norm_add_le _ _).trans (add_le_add_left (linfty_opNorm_mulVec _ _) _)
    _ ≤ q * ‖x i - xs‖ + c := by
        rw [norm_abs_eq_norm]
        gcongr
        exacts [hG i, hg i]

end TauCeti
