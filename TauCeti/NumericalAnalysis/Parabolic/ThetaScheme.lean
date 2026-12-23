/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# The θ-scheme for an abstract parabolic problem

Let `V` be a real seminormed space, `H` a real inner product space (the pivot space),
`ι : V →L[ℝ] H` a continuous linear map and `a : V →L[ℝ] V →L[ℝ] ℝ` a bilinear form. For a
trial space `S : Submodule ℝ V`, a parameter `θ`, a time step `k` and a forcing `F : ℕ → H`,
the **θ-scheme** for the parabolic problem `(u', χ) + a(u, χ) = (f, χ)` asks for a sequence
`U : ℕ → V` in `S` with
`⟪ι (U (n + 1) - U n), ι χ⟫ + k * a (θ • U (n + 1) + (1 - θ) • U n) χ = k * ⟪F n, ι χ⟫`
for every `n` and every `χ ∈ S`. The backward Euler method is `θ = 1` with `F n = f ((n + 1) k)`,
and the Crank–Nicolson method is `θ = 1 / 2` with `F n = f ((n + 1 / 2) k)`.

As for the Ritz and pivot projections, the scheme is a predicate on sequences rather than a
chosen sequence.

## Main definitions and results

* `TauCeti.IsThetaSchemeSolution ι a S θ k F U`: `U` solves the θ-scheme, with the
  characterisation `TauCeti.isThetaSchemeSolution_iff` and the equivalent form
  `TauCeti.isThetaSchemeSolution_iff_inner_add_eq` of a step, in which the unknown `U (n + 1)`
  is on the left side.
* `TauCeti.isThetaSchemeSolution_one_iff`, `TauCeti.isThetaSchemeSolution_inv_two_iff`: the
  backward Euler and Crank–Nicolson steps.
* `TauCeti.IsThetaSchemeSolution.add`, `.sub`, `.smul`, `TauCeti.isThetaSchemeSolution_zero`:
  the scheme is linear in the pair of the forcing and the solution.
* `TauCeti.IsThetaSchemeSolution.eq_of_zero_eq`: two solutions with the same forcing and the
  same initial value agree, if the form `⟪ι r, ι χ⟫ + k θ a(r, χ)` is nondegenerate on `S`.
* `TauCeti.IsThetaSchemeSolution.norm_succ_le`: **stability of the θ-scheme step** for
  `θ ≥ 1/2`, `‖ι (U (n + 1))‖ ≤ ‖ι (U n)‖ + k ‖F n‖` if `a` is nonnegative on `S` and `k ≥ 0`.
* `TauCeti.IsThetaSchemeSolution.norm_le_add_sum`: summed over the steps,
  `‖ι (U n)‖ ≤ ‖ι (U 0)‖ + k ∑_{j < n} ‖F j‖`.
* `TauCeti.IsThetaSchemeSolution.eNorm_map_sub_le_add_sum`: two solutions whose forcings differ by
  `k⁻¹ ω n` satisfy `‖ι (U n - U' n)‖ ≤ ‖ι (U 0 - U' 0)‖ + ∑_{j < n} ‖ω j‖`.
* `TauCeti.IsThetaSchemeSolution.norm_map_sub_eq_zero_of_step_zero`: with step `k = 0`,
  `ι (U n - U 0)` has seminorm `0` for every `n`.
* `TauCeti.existsUnique_isThetaSchemeSolution_of_nondegenerate`: on a finite-dimensional trial
  space on which that form is nondegenerate, the θ-scheme has a unique solution with a given
  initial value in `S`.
* `TauCeti.existsUnique_isThetaSchemeSolution`: this holds in particular if `ι` is injective on
  `S`, `a` is nonnegative on `S`, `0 ≤ θ` and `0 ≤ k`.

## References

* V. Thomée, *Galerkin Finite Element Methods for Parabolic Problems*, 2nd ed., Springer, 2006:
  (1.47), p. 14, for the backward Euler method, and (1.54), p. 16, for the Crank–Nicolson method.
-/

public section

open scoped InnerProductSpace

namespace TauCeti

variable {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]

section Seminormed

variable {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
  {ι : V →L[ℝ] H} {a : V →L[ℝ] V →L[ℝ] ℝ} {S : Submodule ℝ V} {θ k : ℝ} {F F' : ℕ → H}
  {U U' : ℕ → V}

variable (ι a S θ k F U) in
/-- `U : ℕ → V` solves the θ-scheme with step `k` and forcing `F n` on the step from `n` to
`n + 1`, on the trial space `S`: every `U n` lies in `S`, and
`⟪ι (U (n + 1) - U n), ι χ⟫ + k * a (θ • U (n + 1) + (1 - θ) • U n) χ = k * ⟪F n, ι χ⟫` for every
`n` and every `χ ∈ S`. -/
structure IsThetaSchemeSolution : Prop where
  /-- Every member of the sequence lies in the trial space. -/
  mem : ∀ n, U n ∈ S
  /-- The equation of the step from `n` to `n + 1`, tested with `χ ∈ S`. -/
  step : ∀ n, ∀ χ ∈ S,
    ⟪ι (U (n + 1) - U n), ι χ⟫_ℝ + k * a (θ • U (n + 1) + (1 - θ) • U n) χ = k * ⟪F n, ι χ⟫_ℝ

theorem isThetaSchemeSolution_iff :
    IsThetaSchemeSolution ι a S θ k F U ↔ (∀ n, U n ∈ S) ∧ ∀ n, ∀ χ ∈ S,
      ⟪ι (U (n + 1) - U n), ι χ⟫_ℝ + k * a (θ • U (n + 1) + (1 - θ) • U n) χ =
        k * ⟪F n, ι χ⟫_ℝ :=
  ⟨fun h => ⟨h.mem, h.step⟩, fun h => ⟨h.1, h.2⟩⟩

/-- The equation of one step of the θ-scheme, with the unknown `w` on the left side: the step
from `u` to `w` with forcing `g`, tested with `χ`, says that
`⟪ι w, ι χ⟫ + k θ a(w, χ) = ⟪ι u, ι χ⟫ - k (1 - θ) a(u, χ) + k ⟪g, ι χ⟫`. -/
theorem inner_sub_add_mul_apply_eq_iff {u w χ : V} {g : H} :
    ⟪ι (w - u), ι χ⟫_ℝ + k * a (θ • w + (1 - θ) • u) χ = k * ⟪g, ι χ⟫_ℝ ↔
      ⟪ι w, ι χ⟫_ℝ + k * θ * a w χ =
        ⟪ι u, ι χ⟫_ℝ - k * (1 - θ) * a u χ + k * ⟪g, ι χ⟫_ℝ := by
  simp only [map_sub, inner_sub_left, map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
  constructor <;> intro h <;> linarith

/-- A solution of the θ-scheme satisfies the equation of each step with the unknown
`U (n + 1)` on the left side. -/
theorem IsThetaSchemeSolution.inner_add_eq (h : IsThetaSchemeSolution ι a S θ k F U) (n : ℕ)
    {χ : V} (hχ : χ ∈ S) :
    ⟪ι (U (n + 1)), ι χ⟫_ℝ + k * θ * a (U (n + 1)) χ =
      ⟪ι (U n), ι χ⟫_ℝ - k * (1 - θ) * a (U n) χ + k * ⟪F n, ι χ⟫_ℝ :=
  inner_sub_add_mul_apply_eq_iff.1 (h.step n χ hχ)

/-- The θ-scheme with the unknown `U (n + 1)` on the left side of each step. -/
theorem isThetaSchemeSolution_iff_inner_add_eq :
    IsThetaSchemeSolution ι a S θ k F U ↔ (∀ n, U n ∈ S) ∧ ∀ n, ∀ χ ∈ S,
      ⟪ι (U (n + 1)), ι χ⟫_ℝ + k * θ * a (U (n + 1)) χ =
        ⟪ι (U n), ι χ⟫_ℝ - k * (1 - θ) * a (U n) χ + k * ⟪F n, ι χ⟫_ℝ := by
  simp only [isThetaSchemeSolution_iff, inner_sub_add_mul_apply_eq_iff]

/-- **The backward Euler method** is the θ-scheme with `θ = 1`: each step is
`⟪ι (U (n + 1) - U n), ι χ⟫ + k * a (U (n + 1)) χ = k * ⟪F n, ι χ⟫`. -/
theorem isThetaSchemeSolution_one_iff :
    IsThetaSchemeSolution ι a S 1 k F U ↔ (∀ n, U n ∈ S) ∧ ∀ n, ∀ χ ∈ S,
      ⟪ι (U (n + 1) - U n), ι χ⟫_ℝ + k * a (U (n + 1)) χ = k * ⟪F n, ι χ⟫_ℝ := by
  simp only [isThetaSchemeSolution_iff, one_smul, sub_self, zero_smul, add_zero]

/-- **The Crank–Nicolson method** is the θ-scheme with `θ = 1 / 2`: each step is
`⟪ι (U (n + 1) - U n), ι χ⟫ + k * a (2⁻¹ • (U (n + 1) + U n)) χ = k * ⟪F n, ι χ⟫`. -/
theorem isThetaSchemeSolution_inv_two_iff :
    IsThetaSchemeSolution ι a S 2⁻¹ k F U ↔ (∀ n, U n ∈ S) ∧ ∀ n, ∀ χ ∈ S,
      ⟪ι (U (n + 1) - U n), ι χ⟫_ℝ + k * a ((2⁻¹ : ℝ) • (U (n + 1) + U n)) χ =
        k * ⟪F n, ι χ⟫_ℝ := by
  have h : (1 : ℝ) - 2⁻¹ = 2⁻¹ := by norm_num
  simp only [isThetaSchemeSolution_iff, h, smul_add]

/-! ### Linearity -/

/-- The zero sequence solves the θ-scheme with zero forcing. -/
@[simp] theorem isThetaSchemeSolution_zero : IsThetaSchemeSolution ι a S θ k 0 0 :=
  ⟨fun _ => S.zero_mem, fun n χ _ => by simp⟩

/-- The sum of two solutions of the θ-scheme solves the scheme with the sum of the forcings. -/
theorem IsThetaSchemeSolution.add (h : IsThetaSchemeSolution ι a S θ k F U)
    (h' : IsThetaSchemeSolution ι a S θ k F' U') :
    IsThetaSchemeSolution ι a S θ k (F + F') (U + U') :=
  isThetaSchemeSolution_iff_inner_add_eq.2 ⟨fun n => S.add_mem (h.mem n) (h'.mem n),
    fun n χ hχ => by
      simp only [Pi.add_apply, map_add, inner_add_left, add_apply]
      linear_combination h.inner_add_eq n hχ + h'.inner_add_eq n hχ⟩

/-- The difference of two solutions of the θ-scheme solves the scheme with the difference of
the forcings. -/
theorem IsThetaSchemeSolution.sub (h : IsThetaSchemeSolution ι a S θ k F U)
    (h' : IsThetaSchemeSolution ι a S θ k F' U') :
    IsThetaSchemeSolution ι a S θ k (F - F') (U - U') :=
  isThetaSchemeSolution_iff_inner_add_eq.2 ⟨fun n => S.sub_mem (h.mem n) (h'.mem n),
    fun n χ hχ => by
      simp only [Pi.sub_apply, map_sub, inner_sub_left, sub_apply]
      linear_combination h.inner_add_eq n hχ - h'.inner_add_eq n hχ⟩

/-- A scalar multiple of a solution of the θ-scheme solves the scheme with the multiple of the
forcing. -/
theorem IsThetaSchemeSolution.smul (h : IsThetaSchemeSolution ι a S θ k F U) (c : ℝ) :
    IsThetaSchemeSolution ι a S θ k (c • F) (c • U) :=
  isThetaSchemeSolution_iff_inner_add_eq.2 ⟨fun n => S.smul_mem c (h.mem n),
    fun n χ hχ => by
      simp only [Pi.smul_apply, map_smul, real_inner_smul_left, smul_apply, smul_eq_mul]
      linear_combination c * h.inner_add_eq n hχ⟩

/-! ### Unique solvability -/

/-- A solution of the θ-scheme with zero forcing and zero initial value is zero, if the form
`⟪ι r, ι χ⟫ + k θ a(r, χ)` is nondegenerate on the trial space. -/
theorem IsThetaSchemeSolution.eq_zero
    (hnd : ∀ r ∈ S, (∀ χ ∈ S, ⟪ι r, ι χ⟫_ℝ + k * θ * a r χ = 0) → r = 0)
    (h : IsThetaSchemeSolution ι a S θ k 0 U) (h0 : U 0 = 0) : U = 0 := by
  funext n
  induction n with
  | zero => exact h0
  | succ n ih =>
    refine hnd _ (h.mem (n + 1)) fun χ hχ => ?_
    rw [h.inner_add_eq n hχ, ih]
    simp

/-- Two solutions of the θ-scheme with the same forcing and the same initial value agree, if the
form `⟪ι r, ι χ⟫ + k θ a(r, χ)` is nondegenerate on the trial space. -/
theorem IsThetaSchemeSolution.eq_of_zero_eq
    (hnd : ∀ r ∈ S, (∀ χ ∈ S, ⟪ι r, ι χ⟫_ℝ + k * θ * a r χ = 0) → r = 0)
    (h : IsThetaSchemeSolution ι a S θ k F U) (h' : IsThetaSchemeSolution ι a S θ k F U')
    (h0 : U 0 = U' 0) : U = U' := by
  have hd := h.sub h'
  rw [sub_self] at hd
  exact sub_eq_zero.1 (hd.eq_zero hnd (by simp [h0]))

/-- With step `k = 0`, the θ-scheme does not move `ι ∘ U`, up to a vector of seminorm `0`. -/
theorem IsThetaSchemeSolution.norm_map_sub_eq_zero_of_step_zero
    (h : IsThetaSchemeSolution ι a S θ 0 F U) (n : ℕ) : ‖ι (U n - U 0)‖ = 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have heq := h.step n _ (S.sub_mem (h.mem (n + 1)) (h.mem n))
    simp only [zero_mul, add_zero, real_inner_self_eq_norm_sq] at heq
    have hd : ‖ι (U (n + 1) - U n)‖ = 0 := pow_eq_zero_iff two_ne_zero |>.1 heq
    refine le_antisymm ?_ (norm_nonneg _)
    calc ‖ι (U (n + 1) - U 0)‖ = ‖ι (U (n + 1) - U n) + ι (U n - U 0)‖ := by
          rw [← map_add, sub_add_sub_cancel]
      _ ≤ ‖ι (U (n + 1) - U n)‖ + ‖ι (U n - U 0)‖ := norm_add_le _ _
      _ = 0 := by rw [hd, ih, add_zero]

/-- The θ-scheme step for `1/2 ≤ θ ≤ 1`: test with `w = θ U (n + 1) + (1 - θ) U n`, whose image
has norm at most `θ ‖ι (U (n + 1))‖ + (1 - θ) ‖ι (U n)‖`. -/
private theorem IsThetaSchemeSolution.norm_succ_le_of_le_one
    (h : IsThetaSchemeSolution ι a S θ k F U)
    (hθ : 1 / 2 ≤ θ) (hθ1 : θ ≤ 1) (hnn : ∀ χ ∈ S, 0 ≤ a χ χ) (hk : 0 ≤ k) (n : ℕ) :
    ‖ι (U (n + 1))‖ ≤ ‖ι (U n)‖ + k * ‖F n‖ := by
  -- Test the step with `w = θ U (n + 1) + (1 - θ) U n`.
  set w := θ • U (n + 1) + (1 - θ) • U n
  have hw : w ∈ S := S.add_mem (S.smul_mem _ (h.mem _)) (S.smul_mem _ (h.mem _))
  have heq := h.step n w hw
  set x := ι (U (n + 1))
  set y := ι (U n)
  have hιw : ι w = θ • x + (1 - θ) • y := by simp [w, x, y]
  have hin : ⟪ι (U (n + 1) - U n), ι w⟫_ℝ =
      θ * ‖x‖ ^ 2 + (1 - 2 * θ) * ⟪x, y⟫_ℝ - (1 - θ) * ‖y‖ ^ 2 := by
    -- `x` and `y` are local definitions, so `map_sub` gives `ι (U (n + 1) - U n) = x - y`.
    rw [show ι (U (n + 1) - U n) = x - y from map_sub _ _ _, hιw]
    simp only [inner_sub_left, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      real_inner_comm x y]
    ring
  -- `s = θ ‖x‖ + (1 - θ) ‖y‖` bounds `‖ι w‖`.
  have hs : 0 ≤ θ * ‖x‖ + (1 - θ) * ‖y‖ :=
    add_nonneg (mul_nonneg (by linarith) (norm_nonneg _))
      (mul_nonneg (by linarith) (norm_nonneg _))
  have hwn : ‖ι w‖ ≤ θ * ‖x‖ + (1 - θ) * ‖y‖ := by
    rw [hιw]
    refine (norm_add_le _ _).trans_eq ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith),
      Real.norm_of_nonneg (by linarith)]
  -- Since `1 - 2θ ≤ 0`, the left side is at least `(‖x‖ - ‖y‖) s`; the right side is at most
  -- `k ‖F n‖ s`.
  have h1 := mul_le_mul_of_nonpos_left (real_inner_le_norm x y) (by linarith : 1 - 2 * θ ≤ 0)
  have h2 := mul_le_mul_of_nonneg_left (real_inner_le_norm (F n) (ι w)) hk
  have h3 := mul_le_mul_of_nonneg_left hwn (mul_nonneg hk (norm_nonneg (F n)))
  have h4 := mul_nonneg hk (hnn w hw)
  have key : (‖x‖ - ‖y‖) * (θ * ‖x‖ + (1 - θ) * ‖y‖) ≤
      k * ‖F n‖ * (θ * ‖x‖ + (1 - θ) * ‖y‖) := by
    nlinarith
  rcases hs.eq_or_lt with h0 | hpos
  · -- `s = 0` forces `x = 0`, since `θ > 0`.
    nlinarith [mul_nonneg (sub_nonneg.2 hθ) (norm_nonneg x),
      mul_nonneg (sub_nonneg.2 hθ1) (norm_nonneg y), norm_nonneg y,
      mul_nonneg hk (norm_nonneg (F n))]
  · exact (sub_le_iff_le_add').1 (le_of_mul_le_mul_right key hpos)

/-- The θ-scheme step for `θ ≥ 1`: with `w = θ U (n + 1) + (1 - θ) U n`, the step bounds
`‖ι w‖ ≤ ‖ι (U n)‖ + θ k ‖F n‖`, and `θ ι (U (n + 1)) = ι w + (θ - 1) ι (U n)`. -/
private theorem IsThetaSchemeSolution.norm_succ_le_of_one_le
    (h : IsThetaSchemeSolution ι a S θ k F U)
    (hθ : 1 ≤ θ) (hnn : ∀ χ ∈ S, 0 ≤ a χ χ) (hk : 0 ≤ k) (n : ℕ) :
    ‖ι (U (n + 1))‖ ≤ ‖ι (U n)‖ + k * ‖F n‖ := by
  set w := θ • U (n + 1) + (1 - θ) • U n
  have hw : w ∈ S := S.add_mem (S.smul_mem _ (h.mem _)) (S.smul_mem _ (h.mem _))
  have heq := h.step n w hw
  set x := ι (U (n + 1))
  set y := ι (U n)
  set z := ι w
  have hθ0 : 0 < θ := by linarith
  have hz : z = θ • x + (1 - θ) • y := by simp [z, w, x, y]
  have hzy : θ • (x - y) = z - y := by
    rw [hz, smul_sub, sub_smul, one_smul]
    abel
  have hin : θ * ⟪ι (U (n + 1) - U n), z⟫_ℝ = ‖z‖ ^ 2 - ⟪y, z⟫_ℝ := by
    -- `x` and `y` are local definitions, so `map_sub` gives `ι (U (n + 1) - U n) = x - y`.
    rw [show ι (U (n + 1) - U n) = x - y from map_sub _ _ _, ← real_inner_smul_left, hzy,
      inner_sub_left, real_inner_self_eq_norm_sq]
  have h1 := real_inner_le_norm y z
  have h2 := mul_le_mul_of_nonneg_left (real_inner_le_norm (F n) z) hk
  have h4 := mul_nonneg hk (hnn w hw)
  -- `‖z‖² ≤ (‖y‖ + θ k ‖F n‖) ‖z‖`, hence `‖z‖ ≤ ‖y‖ + θ k ‖F n‖`.
  have hzn : ‖z‖ ≤ ‖y‖ + θ * (k * ‖F n‖) := by
    by_contra! hcon
    have hz0 : 0 < ‖z‖ := lt_of_le_of_lt (by positivity) hcon
    nlinarith [mul_lt_mul_of_pos_right hcon hz0]
  have hx : θ * ‖x‖ ≤ ‖z‖ + (θ - 1) * ‖y‖ := by
    have hxz : θ • x = z + (θ - 1) • y := by
      rw [hz, sub_smul, one_smul, sub_smul, one_smul]
      abel
    calc θ * ‖x‖ = ‖θ • x‖ := by rw [norm_smul, Real.norm_of_nonneg hθ0.le]
      _ = ‖z + (θ - 1) • y‖ := by rw [hxz]
      _ ≤ ‖z‖ + ‖(θ - 1) • y‖ := norm_add_le _ _
      _ = ‖z‖ + (θ - 1) * ‖y‖ := by rw [norm_smul, Real.norm_of_nonneg (by linarith)]
  exact le_of_mul_le_mul_left (by nlinarith) hθ0

/-- **Stability of the θ-scheme step**, for `θ ≥ 1/2`, in particular of the backward Euler
(`θ = 1`) and Crank–Nicolson (`θ = 1/2`) steps. If `a` is nonnegative on the trial space and
`k ≥ 0`, a solution of the θ-scheme with forcing `F` satisfies
`‖ι (U (n + 1))‖ ≤ ‖ι (U n)‖ + k ‖F n‖`. -/
theorem IsThetaSchemeSolution.norm_succ_le (h : IsThetaSchemeSolution ι a S θ k F U)
    (hθ : 1 / 2 ≤ θ) (hnn : ∀ χ ∈ S, 0 ≤ a χ χ) (hk : 0 ≤ k) (n : ℕ) :
    ‖ι (U (n + 1))‖ ≤ ‖ι (U n)‖ + k * ‖F n‖ := by
  rcases le_total θ 1 with hθ1 | hθ1
  · exact h.norm_succ_le_of_le_one hθ hθ1 hnn hk n
  · exact h.norm_succ_le_of_one_le hθ1 hnn hk n

/-- **Stability of the θ-scheme**, for `θ ≥ 1/2`. If the form `a` is nonnegative on the trial
space and `0 ≤ k`, then `‖ι (U n)‖ ≤ ‖ι (U 0)‖ + k ∑_{j < n} ‖F j‖`. -/
theorem IsThetaSchemeSolution.norm_le_add_sum (h : IsThetaSchemeSolution ι a S θ k F U)
    (hθ : 1 / 2 ≤ θ) (hnn : ∀ χ ∈ S, 0 ≤ a χ χ) (hk : 0 ≤ k) (n : ℕ) :
    ‖ι (U n)‖ ≤ ‖ι (U 0)‖ + k * ∑ j ∈ Finset.range n, ‖F j‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add]
    linarith [h.norm_succ_le hθ hnn hk n]

/-- **Stability of the θ-scheme against a perturbed forcing**, for `θ ≥ 1/2`. If `U` solves the
θ-scheme with forcing `F` and `U'` with forcing `F n + k⁻¹ ω n`, the form `a` is nonnegative on the
trial space and `0 ≤ k`, then `‖ι (U n - U' n)‖ ≤ ‖ι (U 0 - U' 0)‖ + ∑_{j < n} ‖ω j‖`. -/
theorem IsThetaSchemeSolution.eNorm_map_sub_le_add_sum {ω : ℕ → H}
    (h : IsThetaSchemeSolution ι a S θ k F U)
    (h' : IsThetaSchemeSolution ι a S θ k (fun n ↦ F n + k⁻¹ • ω n) U') (hθ : 1 / 2 ≤ θ)
    (hnn : ∀ χ ∈ S, 0 ≤ a χ χ) (hk : 0 ≤ k) (n : ℕ) :
    ‖ι (U n - U' n)‖ₑ ≤ ‖ι (U 0 - U' 0)‖ₑ + ∑ j ∈ Finset.range n, ‖ω j‖ₑ := by
  have hle := (h.sub h').norm_le_add_sum hθ hnn hk n
  simp only [Pi.sub_apply, sub_add_cancel_left, norm_neg, norm_smul, norm_inv, Real.norm_eq_abs,
    abs_of_nonneg hk, ← Finset.mul_sum, ← mul_assoc] at hle
  have hs : 0 ≤ ∑ j ∈ Finset.range n, ‖ω j‖ := Finset.sum_nonneg fun j _ ↦ norm_nonneg _
  simp only [← ofReal_norm]
  rw [← ENNReal.ofReal_sum_of_nonneg fun j _ ↦ norm_nonneg _,
    ← ENNReal.ofReal_add (norm_nonneg _) hs]
  -- `k k⁻¹ ∑ ‖ω j‖ ≤ ∑ ‖ω j‖`, with equality unless `k = 0`.
  refine ENNReal.ofReal_le_ofReal (hle.trans ?_)
  gcongr
  exact mul_le_of_le_one_left hs mul_inv_le_one

open scoped ENNReal in
/-- Comparison with a θ-scheme solution whose forcing includes a scaled defect.
If the increase of `d` covers each defect, the error at any target `v` is bounded by the
initial discrepancy, the comparison error at `v` and the accumulated bound `d n`. -/
theorem IsThetaSchemeSolution.eNorm_sub_le_of_defect {ω : ℕ → H}
    (h : IsThetaSchemeSolution ι a S θ k F U)
    (h' : IsThetaSchemeSolution ι a S θ k (fun i ↦ F i + k⁻¹ • ω i) U')
    (hθ : 1 / 2 ≤ θ) (hnn : ∀ χ ∈ S, 0 ≤ a χ χ) (hk : 0 ≤ k)
    (d : ℕ → ℝ≥0∞) (hd : ∀ i, d i + ‖ω i‖ₑ ≤ d (i + 1)) (n : ℕ) (v : V) :
    ‖ι (U n - v)‖ₑ ≤ ‖ι (U 0 - U' 0)‖ₑ + ‖ι (U' n - v)‖ₑ + d n := by
  have hsum : ∑ j ∈ Finset.range n, ‖ω j‖ₑ ≤ d n := by
    induction n with
    | zero => simp
    | succ i ih =>
      rw [Finset.sum_range_succ]
      exact (add_le_add_left ih _).trans (hd i)
  have hbound := (h.eNorm_map_sub_le_add_sum h' hθ hnn hk n).trans (add_le_add_right hsum _)
  rw [← sub_add_sub_cancel (U n) (U' n) v, map_add, add_right_comm]
  exact (eNorm_add_le _ _).trans (add_le_add_left hbound _)

/-- One step of the θ-scheme is uniquely solvable on a finite-dimensional trial space on which
the form `⟪ι r, ι χ⟫ + k θ a(r, χ)` is nondegenerate. -/
private theorem existsUnique_mem_and_step [FiniteDimensional ℝ S]
    (hnd : ∀ r ∈ S, (∀ χ ∈ S, ⟪ι r, ι χ⟫_ℝ + k * θ * a r χ = 0) → r = 0) (g : H) (u : V) :
    ∃! w, w ∈ S ∧ ∀ χ ∈ S,
      ⟪ι (w - u), ι χ⟫_ℝ + k * a (θ • w + (1 - θ) • u) χ = k * ⟪g, ι χ⟫_ℝ := by
  simp only [inner_sub_add_mul_apply_eq_iff]
  -- The left side is an injective map `S → Dual S`; by dimension count it is onto.
  let B : S →ₗ[ℝ] Module.Dual ℝ S :=
    ((innerₗ H).compl₁₂ (ι : V →ₗ[ℝ] H) (ι : V →ₗ[ℝ] H) +
      (k * θ) • ContinuousLinearMap.toLinearMap₁₂ a).domRestrict₁₂ S S
  let ℓ : Module.Dual ℝ S :=
    ((innerₗ H (ι u)).comp (ι : V →ₗ[ℝ] H) - (k * (1 - θ)) • (a u : V →ₗ[ℝ] ℝ) +
      k • (innerₗ H g).comp (ι : V →ₗ[ℝ] H)).domRestrict S
  have hB (r χ : S) : B r χ = ⟪ι r, ι χ⟫_ℝ + k * θ * a r χ := by
    simp [B, LinearMap.domRestrict₁₂_apply]
  have hℓ (χ : S) : ℓ χ = ⟪ι u, ι χ⟫_ℝ - k * (1 - θ) * a u χ + k * ⟪g, ι χ⟫_ℝ := by
    simp [ℓ]
  have hinj : Function.Injective B := (injective_iff_map_eq_zero B).2 fun r hr =>
    Subtype.ext <| hnd r r.property fun χ hχ => by
      rw [← hB r ⟨χ, hχ⟩, hr, LinearMap.zero_apply]
  obtain ⟨w, hw⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    Subspace.dual_finrank_eq.symm).1 hinj ℓ
  refine ⟨w, ⟨w.property, fun χ hχ => ?_⟩, fun w' hw' => ?_⟩
  · rw [← hB w ⟨χ, hχ⟩, hw, hℓ]
  · refine sub_eq_zero.1 <| hnd _ (S.sub_mem hw'.1 w.property) fun χ hχ => ?_
    have h1 := hw'.2 χ hχ
    have h2 := hB w ⟨χ, hχ⟩
    rw [hw, hℓ] at h2
    simp only [map_sub, inner_sub_left, sub_apply]
    linarith

variable (ι a S) in
/-- **Unique solvability of the θ-scheme.** On a finite-dimensional trial space `S` on which the
form `⟪ι r, ι χ⟫ + k θ a(r, χ)` is nondegenerate, the θ-scheme with forcing `F` has a unique
solution with a given initial value `x ∈ S`. -/
theorem existsUnique_isThetaSchemeSolution_of_nondegenerate [FiniteDimensional ℝ S]
    (hnd : ∀ r ∈ S, (∀ χ ∈ S, ⟪ι r, ι χ⟫_ℝ + k * θ * a r χ = 0) → r = 0) (F : ℕ → H) {x : V}
    (hx : x ∈ S) : ∃! U, U 0 = x ∧ IsThetaSchemeSolution ι a S θ k F U := by
  choose f hf using fun (n : ℕ) (u : V) => (existsUnique_mem_and_step hnd (F n) u).exists
  -- The sequence is defined by recursion, so `U (n + 1) = f n (U n)` holds by definition.
  have hU : IsThetaSchemeSolution ι a S θ k F fun n => Nat.rec x f n :=
    ⟨fun n => Nat.casesOn n hx fun n => (hf n _).1, fun n χ hχ => (hf n _).2 χ hχ⟩
  exact ⟨_, ⟨rfl, hU⟩, fun U' hU' => hU'.2.eq_of_zero_eq hnd hU hU'.1⟩

end Seminormed

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Unique solvability of the θ-scheme.** If `ι` is injective on the finite-dimensional trial
space `S`, the form `a` is nonnegative on `S`, `0 ≤ θ` and `0 ≤ k`, then the θ-scheme with forcing
`F` has a unique solution with a given initial value `x ∈ S`. -/
theorem existsUnique_isThetaSchemeSolution (ι : V →L[ℝ] H) (a : V →L[ℝ] V →L[ℝ] ℝ)
    (S : Submodule ℝ V) [FiniteDimensional ℝ S] (hι : ∀ χ ∈ S, ι χ = 0 → χ = 0)
    (hnn : ∀ χ ∈ S, 0 ≤ a χ χ) {θ k : ℝ} (hθ : 0 ≤ θ) (hk : 0 ≤ k) (F : ℕ → H) {x : V}
    (hx : x ∈ S) : ∃! U, U 0 = x ∧ IsThetaSchemeSolution ι a S θ k F U := by
  refine existsUnique_isThetaSchemeSolution_of_nondegenerate ι a S (fun r hr h => hι r hr ?_) F hx
  -- With `χ = r` the two nonnegative terms `‖ι r‖ ^ 2` and `k θ a(r, r)` add up to `0`.
  have h1 := h r hr
  rw [real_inner_self_eq_norm_sq] at h1
  have h2 := mul_nonneg (mul_nonneg hk hθ) (hnn r hr)
  exact norm_eq_zero.1 <| pow_eq_zero_iff two_ne_zero |>.1 <|
    le_antisymm (by linarith) (sq_nonneg _)

end TauCeti
