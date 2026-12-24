/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.SymbolicDynamics.FiniteType.RuelleOperator
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import TauCeti.Dynamics.SymbolicDynamics.FiniteType.Primitive
import TauCeti.MeasureTheory.Integral.ContinuousMap
import TauCeti.MeasureTheory.Integral.RieszMarkovKakutani.Compact

/-!
# Eigenfunction and eigenmeasure of the Ruelle operator

Let `A` be a relation on a finite alphabet with primitive transition matrix, `Σ = sftOneSided A`,
and `φ` a potential that is Lipschitz for the metric `d_θ`, `0 ≤ θ < 1`
(`TauCeti.sftLipschitz`). This file proves the existence, uniqueness and convergence parts of the
**Ruelle–Perron–Frobenius theorem** for the Ruelle operator `L` of `φ`: there are `r > 0`, a
strictly positive `h`, Lipschitz for `d_θ`, and a Borel probability `ν` with

`L h = r h`, `∫ L f dν = r ∫ f dν` for every continuous `f`, and `∫ h dν = 1`,

and `r^(-n) L^n f` converges uniformly to `(∫ f dν) h` for every continuous `f`. The triple
`(r, h, ν)` is unique. We call it the eigentriple of `φ` (`TauCeti.IsRuelleEigentriple`).

The proof constructs `ν` before `h`. The quotients `L^n f / L^n 1` are averages of `f` over the
fibres of `σ^n`, and passing from `n` to `N + n` averages them again. By the uniform mixing of the
shift (`TauCeti.exists_forall_exists_sftShift_iterate_eq`) the averages at two points `x`, `x'` give
a fixed proportion of their mass to two points that agree on many coordinates, so the oscillation of
`L^n f / L^n 1` contracts, up to an error that the Lasota–Yorke inequality makes small. Hence these
quotients converge uniformly to a constant, which is a positive normalized functional of `f`, that
is, `∫ f dν` for a probability `ν`. It is an eigenmeasure for `r = ∫ L 1 dν`, the functions
`r^(-n) L^n 1` form a Cauchy sequence, and `h` is their limit.

## Main definitions

* `TauCeti.IsRuelleEigentriple φ r h ν`: `r` is an eigenvalue of the Ruelle operator of `φ` with
  strictly positive eigenfunction `h` and eigenmeasure `ν`, a probability with `∫ h dν = 1`.

## Main results

* `TauCeti.exists_isRuelleEigentriple`: existence.
* `TauCeti.IsRuelleEigentriple.unique`: uniqueness.
* `TauCeti.IsRuelleEigentriple.eigenvalue_eq_of_forall_pos` and
  `TauCeti.IsRuelleEigentriple.eq_integral_smul_of_ruelleOperator_eq_smul`: `r` is the only
  eigenvalue with a strictly positive eigenfunction, and it is simple.
* `TauCeti.IsRuelleEigentriple.mem_sftLipschitz`: the eigenfunction is Lipschitz for `d_θ`.
* `TauCeti.IsRuelleEigentriple.tendsto_inv_pow_smul_ruelleOperator_pow`: uniform convergence of
  `r^(-n) L^n f` to `(∫ f dν) h`.
* `TauCeti.IsRuelleEigentriple.exists_norm_inv_pow_smul_ruelleOperator_pow_sub_le`: this convergence
  is uniform over the functions with bounded norm and Lipschitz constant.
* `TauCeti.exists_mul_pow_le_ruelleOperator_pow_one`: an eigenvalue `r` with a positive
  eigenfunction gives `c r^n ≤ L^n 1 ≤ C r^n`, for any relation and any continuous potential.

## References

* W. Parry and M. Pollicott, *Zeta functions and the periodic orbit structure of hyperbolic
  dynamics*, Astérisque 187–188 (1990), Theorem 2.2.
-/

public section

noncomputable section

open Set Filter Topology MeasureTheory

namespace TauCeti

variable {α : Type*} [TopologicalSpace α] [DiscreteTopology α] {A : α → α → Bool} [Fintype α]
  {φ f h : C(sftOneSided A, ℝ)} {θ K M r : ℝ}

/-! ### Growth of the iterates on the constant function -/

/-- An eigenfunction of the Ruelle operator is an eigenfunction of its iterates. -/
theorem ruelleOperator_pow_eq_smul_of_eq_smul (hf : ruelleOperator A φ f = r • f) (n : ℕ) :
    (ruelleOperator A φ ^ n) f = r ^ n • f := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, mul_apply_eq_comp, hf, map_smul, ih, smul_smul, pow_succ']

/-- The eigenvalue of a strictly positive eigenfunction of the Ruelle operator is positive. -/
theorem eigenvalue_pos_of_ruelleOperator_eq_smul [Nonempty (sftOneSided A)] (hpos : ∀ x, 0 < h x)
    (hh : ruelleOperator A φ h = r • h) : 0 < r := by
  let y : sftOneSided A := Classical.arbitrary _
  have h1 := ruelleOperator_pow_apply_pos φ 1 ⟨y, rfl⟩ hpos
  rw [pow_one, hh] at h1
  exact pos_of_mul_pos_left h1 (hpos _).le

/-- If the Ruelle operator has a strictly positive eigenfunction for the eigenvalue `r`, then
`L^n 1` lies between constant multiples of `r^n`. -/
theorem exists_mul_pow_le_ruelleOperator_pow_one (hpos : ∀ x, 0 < h x)
    (hh : ruelleOperator A φ h = r • h) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (n : ℕ) (x : sftOneSided A),
      c * r ^ n ≤ (ruelleOperator A φ ^ n) 1 x ∧ (ruelleOperator A φ ^ n) 1 x ≤ C * r ^ n := by
  rcases isEmpty_or_nonempty (sftOneSided A) with hX | hX
  · exact ⟨1, 1, one_pos, one_pos, fun _ x ↦ hX.elim x⟩
  have hr := eigenvalue_pos_of_ruelleOperator_eq_smul hpos hh
  have hpow := ruelleOperator_pow_eq_smul_of_eq_smul hh
  -- `m ≤ h ≤ H` for the minimum `m` and the norm `H` of `h`.
  obtain ⟨x₀, -, hx₀⟩ := isCompact_univ.exists_isMinOn univ_nonempty h.continuous.continuousOn
  set m := h x₀
  have hm : 0 < m := hpos x₀
  have hH : 0 < ‖h‖ := hm.trans_le (h.apply_le_norm x₀)
  have hlow : m • (1 : C(sftOneSided A, ℝ)) ≤ h := ContinuousMap.le_def.2 fun x ↦ by
    simpa using hx₀ (mem_univ x)
  have hupp : h ≤ ‖h‖ • (1 : C(sftOneSided A, ℝ)) := ContinuousMap.le_def.2 fun x ↦ by
    simpa using h.apply_le_norm x
  refine ⟨m / ‖h‖, ‖h‖ / m, div_pos hm hH, div_pos hH hm, fun n x ↦ ⟨?_, ?_⟩⟩
  · have h1 : r ^ n * h x ≤ ‖h‖ * (ruelleOperator A φ ^ n) 1 x := by
      simpa [hpow] using ContinuousMap.le_def.1 (ruelleOperator_pow_mono φ n hupp) x
    have h2 : m ≤ h x := hx₀ (mem_univ x)
    rw [div_mul_eq_mul_div, div_le_iff₀ hH]
    nlinarith [pow_pos hr n]
  · have h1 : m * (ruelleOperator A φ ^ n) 1 x ≤ r ^ n * h x := by
      simpa [hpow] using ContinuousMap.le_def.1 (ruelleOperator_pow_mono φ n hlow) x
    have h2 : h x ≤ ‖h‖ := h.apply_le_norm x
    rw [div_mul_eq_mul_div, le_div_iff₀ hm]
    nlinarith [pow_pos hr n]

omit [DiscreteTopology α] [Fintype α] in
/-- A Lipschitz potential for `d_θ`, `θ < 1`, is Lipschitz for some `d_η` with `0 ≤ η < 1`. -/
private theorem exists_nonneg_mem_sftLipschitz (hθ₁ : θ < 1) (hφ : φ ∈ sftLipschitz A θ) :
    ∃ η : ℝ, 0 ≤ η ∧ η < 1 ∧ φ ∈ sftLipschitz A η :=
  ⟨max θ 0, le_max_right _ _, max_lt hθ₁ one_pos, sftLipschitz_mono (le_max_left _ _) hφ⟩

/-- If the transition matrix is primitive and the potential is Lipschitz for `d_θ`, the maximum of
`L^n 1` is at most a constant multiple of its minimum, uniformly in `n`. -/
theorem exists_norm_ruelleOperator_pow_one_le [DecidableEq α]
    (hA : (sftTransitionMatrix ℝ A).IsPrimitive) (hθ₁ : θ < 1) (hφ : φ ∈ sftLipschitz A θ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (x : sftOneSided A),
      ‖(ruelleOperator A φ ^ n) 1‖ ≤ C * (ruelleOperator A φ ^ n) 1 x := by
  obtain ⟨θ, hθ₀, hθ₁, hφ⟩ := exists_nonneg_mem_sftLipschitz hθ₁ hφ
  obtain ⟨K, hK⟩ := mem_sftLipschitz_iff.1 hφ
  obtain ⟨N, hN⟩ := exists_forall_exists_sftShift_iterate_eq hA
  rcases isEmpty_or_nonempty (sftOneSided A) with hX | ⟨⟨x₀⟩⟩
  · exact ⟨1, one_pos, fun _ x ↦ hX.elim x⟩
  have : Nonempty (sftOneSided A) := ⟨x₀⟩
  have hK0 : 0 ≤ K := by simpa using hK 0 x₀ x₀ fun _ _ ↦ rfl
  have hD : 0 ≤ K / (1 - θ) := div_nonneg hK0 (sub_nonneg.2 hθ₁.le)
  set D := K / (1 - θ)
  set u : ℕ → C(sftOneSided A, ℝ) := fun n ↦ (ruelleOperator A φ ^ n) 1
  have hu (n : ℕ) (x : sftOneSided A) : 0 ≤ u n x := ruelleOperator_pow_one_apply_nonneg φ n x
  set a := 1 + D * Real.exp D
  have : 0 < a := by positivity
  set b := Real.exp (N * ‖φ‖) * ‖u N‖
  have : 0 ≤ b := by positivity
  have key (n : ℕ) (x z : sftOneSided A) : u n z ≤ a * b * u n x := by
    obtain ⟨y, hy, hyz⟩ := hN 0 x z
    have h1 : u n z ≤ a * u n y := by
      have := (abs_le.1 (abs_ruelleOperator_pow_sub_le_of_apply_zero_eq (f := 1) (M := 0) hθ₀ hθ₁ hK
        (by simp) n 0 (hyz 0 le_rfl) (by simp))).1
      simp only [mul_zero, zero_add, norm_one, mul_one, pow_zero] at this
      change -(u n y * (D * Real.exp D)) ≤ u n y - u n z at this
      rw [one_add_mul]
      linarith
    have h2 : Real.exp (-(N * ‖φ‖)) * u n y ≤ (ruelleOperator A φ ^ N) (u n) x :=
      exp_neg_mul_norm_mul_le_ruelleOperator_pow_apply φ N (fun z ↦ hu n z) hy
    have h3 : (ruelleOperator A φ ^ N) (u n) x ≤ u n x * ‖u N‖ := by
      have hcomm : (ruelleOperator A φ ^ N) (u n) = (ruelleOperator A φ ^ n) (u N) := by
        simp only [u, ← mul_apply_eq_comp, ← pow_add, add_comm N n]
      rw [hcomm]
      exact (le_abs_self _).trans (abs_ruelleOperator_pow_apply_le φ (u N) n x)
    have h4 : u n y ≤ b * u n x := by
      calc u n y = Real.exp (N * ‖φ‖) * (Real.exp (-(N * ‖φ‖)) * u n y) := by
            rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
        _ ≤ Real.exp (N * ‖φ‖) * (u n x * ‖u N‖) :=
            mul_le_mul_of_nonneg_left (h2.trans h3) (Real.exp_pos _).le
        _ = b * u n x := by ring
    calc u n z ≤ a * u n y := h1
      _ ≤ a * (b * u n x) := by gcongr
      _ = a * b * u n x := by ring
  refine ⟨a * b + 1, by positivity, fun n x ↦ ?_⟩
  refine (ContinuousMap.norm_le _ (mul_nonneg (by positivity) (hu n x))).2 fun z ↦ ?_
  rw [Real.norm_of_nonneg (hu n z)]
  linarith [key n x z, hu n x]

/-! ### Contraction of the normalized iterates -/

section Ratio

/-- The quotient `L^n f / L^n 1`, an average of `f` over the fibres of the `n`-th iterate of the
shift. -/
private def ratio (φ : C(sftOneSided A, ℝ)) (n : ℕ) (f : C(sftOneSided A, ℝ))
    (x : sftOneSided A) : ℝ :=
  (ruelleOperator A φ ^ n) f x / (ruelleOperator A φ ^ n) 1 x

private theorem ratio_neg (n : ℕ) (x : sftOneSided A) : ratio φ n (-f) x = -ratio φ n f x := by
  rw [ratio, ratio, map_neg, neg_apply, neg_div]

/-- The surjectivity of the shift makes `L^n 1` positive. -/
private theorem pow_one_pos (hσ : Function.Surjective (sftShift A)) (n : ℕ) (x : sftOneSided A) :
    0 < (ruelleOperator A φ ^ n) 1 x :=
  ruelleOperator_pow_apply_pos φ n (hσ.iterate n x) fun _ ↦ one_pos

private theorem abs_ratio_le (hσ : Function.Surjective (sftShift A)) (n : ℕ)
    (x : sftOneSided A) : |ratio φ n f x| ≤ ‖f‖ := by
  rw [ratio, abs_div, abs_of_pos (pow_one_pos hσ n x), div_le_iff₀ (pow_one_pos hσ n x), mul_comm]
  exact abs_ruelleOperator_pow_apply_le φ f n x

private theorem abs_ratio_sub_ratio_le (hσ : Function.Surjective (sftShift A)) (n : ℕ)
    (g : C(sftOneSided A, ℝ)) (x : sftOneSided A) :
    |ratio φ n f x - ratio φ n g x| ≤ ‖f - g‖ := by
  have : ratio φ n f x - ratio φ n g x = ratio φ n (f - g) x := by
    simp only [ratio, map_sub, sub_apply, sub_div]
  rw [this]
  exact abs_ratio_le hσ n x

/-- Averaging improves an upper bound `b` for `L^n f / L^n 1` in proportion to the weight of any
one point `y` of the fibre and to the gap at `y`. -/
private theorem ratio_add_le (hσ : Function.Surjective (sftShift A)) {n N : ℕ} {b δ : ℝ}
    (hb : ∀ z, ratio φ n f z ≤ b) {x y : sftOneSided A} (hy : (sftShift A)^[N] y = x)
    (hδ : δ * (ruelleOperator A φ ^ (N + n)) 1 x ≤
      Real.exp (-(N * ‖φ‖)) * (ruelleOperator A φ ^ n) 1 y) :
    ratio φ (N + n) f x ≤ b - δ * (b - ratio φ n f y) := by
  have hu := pow_one_pos (φ := φ) hσ
  let g : C(sftOneSided A, ℝ) := b • (ruelleOperator A φ ^ n) 1 - (ruelleOperator A φ ^ n) f
  have hg (z : sftOneSided A) : g z = (ruelleOperator A φ ^ n) 1 z * (b - ratio φ n f z) := by
    simp only [g, sub_apply, smul_apply, smul_eq_mul, ratio, mul_sub,
      mul_div_cancel₀ _ (hu n z).ne', mul_comm b]
  have hg0 : 0 ≤ g := ContinuousMap.le_def.2 fun z ↦ by
    rw [hg]
    exact mul_nonneg (hu n z).le (sub_nonneg.2 (hb z))
  have h1 := exp_neg_mul_norm_mul_le_ruelleOperator_pow_apply φ N hg0 hy
  have h2 : (ruelleOperator A φ ^ N) g x =
      b * (ruelleOperator A φ ^ (N + n)) 1 x - (ruelleOperator A φ ^ (N + n)) f x := by
    simp only [g, map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul, pow_add,
      mul_apply_eq_comp]
  have h3 := mul_le_mul_of_nonneg_right hδ (sub_nonneg.2 (hb y))
  rw [h2, hg, ← mul_assoc] at h1
  rw [ratio, div_le_iff₀ (hu (N + n) x)]
  linarith

/-- The values of `L^(m+n) f / L^(m+n) 1` lie in every interval containing those of
`L^n f / L^n 1`. -/
private theorem ratio_add_le_of_forall_le (hσ : Function.Surjective (sftShift A)) {n : ℕ} {b : ℝ}
    (hb : ∀ z, ratio φ n f z ≤ b) (m : ℕ) (x : sftOneSided A) : ratio φ (m + n) f x ≤ b := by
  obtain ⟨y, hy⟩ := hσ.iterate m x
  simpa using ratio_add_le hσ hb hy (δ := 0) (by
    rw [zero_mul]
    exact mul_nonneg (Real.exp_pos _).le (pow_one_pos hσ n y).le)

private theorem abs_ratio_add_sub_le (hσ : Function.Surjective (sftShift A)) {n : ℕ} {s : ℝ}
    (hs : ∀ z z', |ratio φ n f z - ratio φ n f z'| ≤ s) (m : ℕ) (x x' : sftOneSided A) :
    |ratio φ (m + n) f x - ratio φ n f x'| ≤ s := by
  have h1 := ratio_add_le_of_forall_le hσ (b := ratio φ n f x' + s)
    (fun z ↦ by linarith [(abs_le.1 (hs z x')).2]) m x
  have h2 := ratio_add_le_of_forall_le hσ (f := -f) (b := -ratio φ n f x' + s)
    (fun z ↦ by rw [ratio_neg]; linarith [(abs_le.1 (hs z x')).1]) m x
  rw [ratio_neg] at h2
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- The contraction step. If the fibres over `x` and `x'` contain points `y` and `y'` of relative
weight at least `δ` at which `L^n f / L^n 1` differs by at most `t`, a bound `s` for the oscillation
of `L^n f / L^n 1` improves to `(1 - δ) s + δ t`. -/
private theorem ratio_add_sub_le (hσ : Function.Surjective (sftShift A)) {n N : ℕ} {s t δ : ℝ}
    (hδ₀ : 0 ≤ δ) (hs : ∀ z z', |ratio φ n f z - ratio φ n f z'| ≤ s)
    (hδ : ∀ x y, δ * (ruelleOperator A φ ^ (N + n)) 1 x ≤
      Real.exp (-(N * ‖φ‖)) * (ruelleOperator A φ ^ n) 1 y)
    {x x' y y' : sftOneSided A} (hy : (sftShift A)^[N] y = x) (hy' : (sftShift A)^[N] y' = x')
    (ht : ratio φ n f y - ratio φ n f y' ≤ t) :
    ratio φ (N + n) f x - ratio φ (N + n) f x' ≤ (1 - δ) * s + δ * t := by
  have : Nonempty (sftOneSided A) := ⟨x⟩
  have hbdd : BddAbove (range (ratio φ n f)) :=
    ⟨ratio φ n f x + s, forall_mem_range.2 fun z ↦ by linarith [(abs_le.1 (hs z x)).2]⟩
  set b := ⨆ z, ratio φ n f z
  have hb (z : sftOneSided A) : ratio φ n f z ≤ b := le_ciSup hbdd z
  have hb' (z : sftOneSided A) : b ≤ ratio φ n f z + s :=
    ciSup_le fun z' ↦ by linarith [(abs_le.1 (hs z' z)).2]
  have h1 := ratio_add_le hσ hb hy (hδ x y)
  have h2 := ratio_add_le hσ (f := -f) (b := s - b)
    (fun z ↦ by rw [ratio_neg]; linarith [hb' z]) hy' (hδ x' y')
  rw [ratio_neg, ratio_neg] at h2
  linarith [mul_le_mul_of_nonneg_left ht hδ₀]

/-- The quotients `L^n f / L^n 1` satisfy a Lipschitz bound that does not depend on `n`. -/
private theorem abs_ratio_sub_le (hσ : Function.Surjective (sftShift A)) (hθ₀ : 0 ≤ θ)
    (hθ₁ : θ < 1)
    (hφ : ∀ (m : ℕ) (x y : sftOneSided A), (∀ k < m, x.val k = y.val k) → |φ x - φ y| ≤ K * θ ^ m)
    (hfM : ‖f‖ ≤ M)
    (hf : ∀ (m : ℕ) (x y : sftOneSided A), (∀ k < m, x.val k = y.val k) → |f x - f y| ≤ M * θ ^ m)
    (n m : ℕ) {x x' : sftOneSided A} (h0 : x.val 0 = x'.val 0) (hx : ∀ k < m, x.val k = x'.val k) :
    |ratio φ n f x - ratio φ n f x'| ≤
      (1 + 2 * (K / (1 - θ) * Real.exp (K / (1 - θ)))) * θ ^ m * M := by
  have hK : 0 ≤ K := by simpa using hφ 0 x x fun _ _ ↦ rfl
  have hD : 0 ≤ K / (1 - θ) * Real.exp (K / (1 - θ)) :=
    mul_nonneg (div_nonneg hK (sub_nonneg.2 hθ₁.le)) (Real.exp_pos _).le
  have hM : 0 ≤ M := (norm_nonneg f).trans hfM
  have hu := pow_one_pos (φ := φ) hσ n x
  have hu' := pow_one_pos (φ := φ) hσ n x'
  have h1 := abs_ruelleOperator_pow_sub_le_of_apply_zero_eq hθ₀ hθ₁ hφ hf n m h0 hx
  have h2 : |(ruelleOperator A φ ^ n) 1 x - (ruelleOperator A φ ^ n) 1 x'| ≤
      (ruelleOperator A φ ^ n) 1 x * (K / (1 - θ) * Real.exp (K / (1 - θ))) * θ ^ m := by
    have : Nonempty (sftOneSided A) := ⟨x⟩
    simpa using abs_ruelleOperator_pow_sub_le_of_apply_zero_eq (f := 1) (M := 0) hθ₀ hθ₁ hφ
      (by simp) n m h0 hx
  have h3 : |ratio φ n f x'| ≤ M := (abs_ratio_le hσ n x').trans hfM
  set D := K / (1 - θ) * Real.exp (K / (1 - θ))
  have hsplit : ratio φ n f x - ratio φ n f x' =
      (((ruelleOperator A φ ^ n) f x - (ruelleOperator A φ ^ n) f x') -
        ratio φ n f x' * ((ruelleOperator A φ ^ n) 1 x - (ruelleOperator A φ ^ n) 1 x')) /
      (ruelleOperator A φ ^ n) 1 x := by
    simp only [ratio]
    field_simp
    ring
  rw [hsplit, abs_div, abs_of_pos hu, div_le_iff₀ hu]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul]
  calc _ ≤ (ruelleOperator A φ ^ n) 1 x * (1 * M + D * M) * θ ^ m +
        M * ((ruelleOperator A φ ^ n) 1 x * D * θ ^ m) := by
        refine add_le_add (h1.trans ?_) (by gcongr)
        gcongr
        exact pow_le_one₀ hθ₀ hθ₁.le
    _ = _ := by ring

variable [DecidableEq α]

/-- For fixed `N`, every point of a fibre of the `N`-th iterate of the shift has weight at least
`δ > 0` in the averages defining `L^(N+n) f / L^(N+n) 1`, uniformly in `n`. -/
private theorem exists_mul_pow_one_le (hA : (sftTransitionMatrix ℝ A).IsPrimitive)
    (hθ₁ : θ < 1) (hφ : φ ∈ sftLipschitz A θ) (N : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ (n : ℕ) (x y : sftOneSided A),
      δ * (ruelleOperator A φ ^ (N + n)) 1 x ≤
        Real.exp (-(N * ‖φ‖)) * (ruelleOperator A φ ^ n) 1 y := by
  obtain ⟨C, hC, hCu⟩ := exists_norm_ruelleOperator_pow_one_le hA hθ₁ hφ
  set a := ‖(ruelleOperator A φ ^ N) 1‖ * C
  have : 0 ≤ a := by positivity
  set e := Real.exp (-(N * ‖φ‖))
  have : 0 < e := Real.exp_pos _
  refine ⟨min 1 (e / (a + 1)), lt_min one_pos (by positivity), min_le_left _ _, fun n x y ↦ ?_⟩
  have hy : 0 ≤ (ruelleOperator A φ ^ n) 1 y := ruelleOperator_pow_one_apply_nonneg φ n y
  have hu : (ruelleOperator A φ ^ (N + n)) 1 x ≤ a * (ruelleOperator A φ ^ n) 1 y := by
    calc (ruelleOperator A φ ^ (N + n)) 1 x
        ≤ (ruelleOperator A φ ^ N) 1 x * ‖(ruelleOperator A φ ^ n) 1‖ := by
          rw [pow_add, mul_apply_eq_comp]
          exact (le_abs_self _).trans (abs_ruelleOperator_pow_apply_le φ _ N x)
      _ ≤ ‖(ruelleOperator A φ ^ N) 1‖ * (C * (ruelleOperator A φ ^ n) 1 y) := by
          gcongr
          · exact ContinuousMap.apply_le_norm _ x
          · exact hCu n y
      _ = _ := by ring
  calc _ ≤ e / (a + 1) * (a * (ruelleOperator A φ ^ n) 1 y) := by
        gcongr
        · exact ruelleOperator_pow_one_apply_nonneg φ (N + n) x
        · exact min_le_right _ _
    _ = e * (ruelleOperator A φ ^ n) 1 y * (a / (a + 1)) := by ring
    _ ≤ e * (ruelleOperator A φ ^ n) 1 y :=
        mul_le_of_le_one_right (by positivity) (div_le_one_of_le₀ (by linarith) (by positivity))

/-- The oscillation of `L^n f / L^n 1` tends to `0`, uniformly over the functions `f` with bounded
norm and Lipschitz constant. -/
private theorem exists_abs_ratio_sub_le (hA : (sftTransitionMatrix ℝ A).IsPrimitive)
    (hθ₀ : 0 ≤ θ) (hθ₁ : θ < 1) (hφ : φ ∈ sftLipschitz A θ) {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, ∀ (f : C(sftOneSided A, ℝ)) (M : ℝ), ‖f‖ ≤ M →
      (∀ (m : ℕ) (x y : sftOneSided A), (∀ k < m, x.val k = y.val k) → |f x - f y| ≤ M * θ ^ m) →
      ∀ x x', |ratio φ n f x - ratio φ n f x'| ≤ ε * M := by
  obtain ⟨K, hK⟩ := mem_sftLipschitz_iff.1 hφ
  have hσ := surjective_sftShift_of_isPrimitive hA
  obtain ⟨N, hN⟩ := exists_forall_exists_sftShift_iterate_eq hA
  set D := 1 + 2 * (K / (1 - θ) * Real.exp (K / (1 - θ)))
  -- Points agreeing on `k` coordinates give nearly the same value of the quotients.
  obtain ⟨k, hk⟩ : ∃ k : ℕ, D * θ ^ k ≤ ε / 2 := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one hθ₀ hθ₁).const_mul D
    rw [mul_zero] at this
    exact (this.eventually_le_const (half_pos hε)).exists
  obtain ⟨δ, hδ₀, hδ₁, hδ⟩ := exists_mul_pow_one_le hA hθ₁ hφ (N + k)
  obtain ⟨j, hj⟩ : ∃ j : ℕ, 2 * (1 - δ) ^ j ≤ ε / 2 := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.2 hδ₁)
      (sub_lt_self 1 hδ₀)).const_mul 2
    rw [mul_zero] at this
    exact (this.eventually_le_const (half_pos hε)).exists
  refine ⟨j * (N + k), fun f M hfM hf ↦ ?_⟩
  have hM : 0 ≤ M := (norm_nonneg f).trans hfM
  have hosc (i : ℕ) : ∀ x x', |ratio φ (i * (N + k)) f x - ratio φ (i * (N + k)) f x'| ≤
      (2 * (1 - δ) ^ i + ε / 2) * M := by
    induction i with
    | zero =>
      intro x x'
      rw [zero_mul]
      refine (abs_sub _ _).trans ((add_le_add ((abs_ratio_le hσ 0 x).trans hfM)
        ((abs_ratio_le hσ 0 x').trans hfM)).trans ?_)
      nlinarith [mul_nonneg hε.le hM]
    | succ i ih =>
      have hstep (x x' : sftOneSided A) :
          ratio φ ((i + 1) * (N + k)) f x - ratio φ ((i + 1) * (N + k)) f x' ≤
            (2 * (1 - δ) ^ (i + 1) + ε / 2) * M := by
        obtain ⟨y, hy, hyx⟩ := hN k x x
        obtain ⟨y', hy', hyx'⟩ := hN k x' x
        have hyy (l : ℕ) (hl : l ≤ k) : y.val l = y'.val l := (hyx l hl).trans (hyx' l hl).symm
        have ht := (le_abs_self _).trans <| (abs_ratio_sub_le hσ hθ₀ hθ₁ hK hfM hf
          (i * (N + k)) k (hyy 0 k.zero_le) fun l hl ↦ hyy l hl.le).trans
          (mul_le_mul_of_nonneg_right hk hM)
        rw [add_one_mul, add_comm (i * (N + k))]
        refine (ratio_add_sub_le hσ hδ₀.le ih (hδ _) hy hy' ht).trans_eq ?_
        ring
      exact fun x x' ↦ abs_sub_le_iff.2 ⟨hstep x x', hstep x' x⟩
  exact fun x x' ↦ (hosc j x x').trans (by gcongr; linarith)

/-- The oscillation of `L^n f / L^n 1` tends to `0` for every continuous `f`. -/
private theorem exists_abs_ratio_sub_le_of_continuous
    (hA : (sftTransitionMatrix ℝ A).IsPrimitive) (hθ₁ : θ < 1)
    (hφ : φ ∈ sftLipschitz A θ) (f : C(sftOneSided A, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, ∀ x x', |ratio φ n f x - ratio φ n f x'| ≤ ε := by
  have hσ := surjective_sftShift_of_isPrimitive hA
  -- Approximate `f` by a Lipschitz function `g` for `d_η`, where `η > 0`.
  set η := max θ (1 / 2)
  have hη₀ : 0 < η := lt_max_of_lt_right (by norm_num)
  have hη₁ : η < 1 := max_lt hθ₁ (by norm_num)
  obtain ⟨g, hg, hfg⟩ := Metric.dense_iff.1 (dense_sftLipschitz (A := A) hη₀) f (ε / 4)
    (by positivity)
  rw [Metric.mem_ball, dist_comm, dist_eq_norm] at hg
  obtain ⟨M, hM⟩ := mem_sftLipschitz_iff.1 hfg
  set M' := max (max ‖g‖ M) 1
  have hM' : 0 < M' := lt_max_of_lt_right one_pos
  obtain ⟨n, hn⟩ := exists_abs_ratio_sub_le hA hη₀.le hη₁ (sftLipschitz_mono (le_max_left _ _) hφ)
    (ε := ε / (2 * M')) (by positivity)
  refine ⟨n, fun x x' ↦ ?_⟩
  have h1 := hn g M' ((le_max_left _ _).trans (le_max_left _ _))
    (fun m x y hxy ↦ (hM m x y hxy).trans
      (by gcongr; exact (le_max_right _ _).trans (le_max_left _ _))) x x'
  have h2 := (abs_ratio_sub_ratio_le (φ := φ) hσ n g x).trans hg.le
  have h3 := (abs_ratio_sub_ratio_le (φ := φ) hσ n g x').trans hg.le
  rw [show ε / (2 * M') * M' = ε / 2 by field_simp] at h1
  rw [abs_le] at h1 h2 h3 ⊢
  constructor <;> linarith

variable [MeasurableSpace α] [MeasurableSingletonClass α]

/-- The eigenmeasure: there is a probability `ν` such that `L^n f / L^n 1` is within `s` of
`∫ f dν` as soon as its oscillation is at most `s`. -/
private theorem exists_isProbabilityMeasure_abs_ratio_sub_le [Nonempty (sftOneSided A)]
    (hA : (sftTransitionMatrix ℝ A).IsPrimitive) (hθ₁ : θ < 1)
    (hφ : φ ∈ sftLipschitz A θ) :
    ∃ ν : Measure (sftOneSided A), IsProbabilityMeasure ν ∧
      (∀ f : C(sftOneSided A, ℝ), ∫ x, ruelleOperator A φ f x ∂ν =
        (∫ x, ruelleOperator A φ 1 x ∂ν) * ∫ x, f x ∂ν) ∧
      ∀ (n : ℕ) (f : C(sftOneSided A, ℝ)) (s : ℝ),
        (∀ x x', |ratio φ n f x - ratio φ n f x'| ≤ s) →
          ∀ x, |ratio φ n f x - ∫ z, f z ∂ν| ≤ s := by
  have hσ := surjective_sftShift_of_isPrimitive hA
  let x₀ : sftOneSided A := Classical.arbitrary _
  have hlim (f : C(sftOneSided A, ℝ)) : ∃ l, Tendsto (fun n ↦ ratio φ n f x₀) atTop (𝓝 l) := by
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff'.2 fun ε hε ↦ ?_)
    obtain ⟨n, hn⟩ := exists_abs_ratio_sub_le_of_continuous hA hθ₁ hφ f (half_pos hε)
    refine ⟨n, fun m hm ↦ ?_⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hm
    rw [Real.dist_eq]
    exact (abs_ratio_add_sub_le hσ hn m x₀ x₀).trans_lt (half_lt_self hε)
  choose l hl using hlim
  let Λ : C(sftOneSided A, ℝ) →ₗ[ℝ] ℝ :=
    { toFun := l
      map_add' f g := tendsto_nhds_unique (hl (f + g)) <| ((hl f).add (hl g)).congr fun n ↦ by
        simp only [ratio, map_add, add_apply, add_div]
      map_smul' c f := tendsto_nhds_unique (hl (c • f)) <| ((hl f).const_mul c).congr fun n ↦ by
        simp only [ratio, map_smul, smul_apply, smul_eq_mul, mul_div_assoc] }
  have hΛ1 : Λ 1 = 1 := tendsto_nhds_unique (hl 1) <| tendsto_const_nhds.congr fun n ↦
    (div_self (pow_one_pos hσ n x₀).ne').symm
  have hΛ0 (f : C(sftOneSided A, ℝ)) (hf : 0 ≤ f) : 0 ≤ Λ f :=
    ge_of_tendsto' (hl f) fun n ↦
      div_nonneg (ruelleOperator_pow_nonneg φ n hf x₀) (pow_one_pos hσ n x₀).le
  obtain ⟨ν, hν, -, hνΛ⟩ := Λ.exists_isProbabilityMeasure_integral_eq_div
    (by rw [hΛ1]; exact one_pos) hΛ0
  simp only [hΛ1, div_one] at hνΛ
  refine ⟨ν, hν, fun f ↦ ?_, fun n f s hs x ↦ ?_⟩
  · -- `L^n (L f) / L^n 1` is the product of `L^(n+1) f / L^(n+1) 1` and `L^n (L 1) / L^n 1`.
    rw [hνΛ, hνΛ, hνΛ, mul_comm]
    refine tendsto_nhds_unique (hl _) <| (((tendsto_add_atTop_iff_nat 1).2 (hl f)).mul
      (hl (ruelleOperator A φ 1))).congr fun n ↦ ?_
    have h1 (g : C(sftOneSided A, ℝ)) : (ruelleOperator A φ ^ n) (ruelleOperator A φ g) =
        (ruelleOperator A φ ^ (n + 1)) g := by rw [pow_succ, mul_apply_eq_comp]
    rw [ratio, ratio, ratio, h1, h1]
    exact div_mul_div_cancel₀ (pow_one_pos hσ (n + 1) x₀).ne'
  · rw [hνΛ, abs_sub_comm]
    exact le_of_tendsto' ((((tendsto_add_atTop_iff_nat n).2 (hl f)).sub_const _).abs) fun m ↦
      abs_ratio_add_sub_le hσ hs m x₀ x

end Ratio

/-! ### Normalization by powers of the eigenvalue -/

/-- A bound for `L^n f / L^n 1 - I`, with `I` a constant, gives one for
`r^(-n) L^n f - I r^(-n) L^n 1`. -/
private theorem norm_inv_pow_smul_sub_le (hσ : Function.Surjective (sftShift A)) (hr : 0 < r)
    {n : ℕ} (hC : ‖(ruelleOperator A φ ^ n) 1‖ ≤ C * r ^ n) {s I : ℝ} (hs₀ : 0 ≤ s)
    (hs : ∀ x, |ratio φ n f x - I| ≤ s) :
    ‖(r ^ n)⁻¹ • (ruelleOperator A φ ^ n) f - I • (r ^ n)⁻¹ • (ruelleOperator A φ ^ n) 1‖ ≤
      s * C := by
  have hrn : 0 < r ^ n := pow_pos hr n
  have hC₀ : 0 ≤ C := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans hC) hrn
  refine (ContinuousMap.norm_le _ (mul_nonneg hs₀ hC₀)).2 fun x ↦ ?_
  have hu := pow_one_pos (φ := φ) hσ n x
  have hx : ((r ^ n)⁻¹ • (ruelleOperator A φ ^ n) f -
      I • (r ^ n)⁻¹ • (ruelleOperator A φ ^ n) 1) x =
      (ratio φ n f x - I) * ((ruelleOperator A φ ^ n) 1 x / r ^ n) := by
    simp only [ratio, sub_apply, smul_apply, smul_eq_mul]
    field_simp
  rw [hx, norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
  gcongr
  · exact hs x
  · rw [div_le_iff₀ hrn]
    exact (ContinuousMap.apply_le_norm _ x).trans hC

/-- The functions `r^(-n) L^n 1` are Lipschitz for `d_θ`, uniformly in `n`. -/
private theorem abs_inv_pow_smul_pow_one_sub_le [Nonempty (sftOneSided A)] (hθ₀ : 0 ≤ θ)
    (hθ₁ : θ < 1)
    (hφ : ∀ (m : ℕ) (x y : sftOneSided A), (∀ k < m, x.val k = y.val k) → |φ x - φ y| ≤ K * θ ^ m)
    (hr : 0 < r) {n : ℕ} {C : ℝ} (hC : ‖(ruelleOperator A φ ^ n) 1‖ ≤ C * r ^ n) (m : ℕ)
    {x y : sftOneSided A} (hxy : ∀ k < m, x.val k = y.val k) :
    |((r ^ n)⁻¹ • (ruelleOperator A φ ^ n) 1) x - ((r ^ n)⁻¹ • (ruelleOperator A φ ^ n) 1) y| ≤
      (2 + K / (1 - θ) * Real.exp (K / (1 - θ))) * C * θ ^ m := by
  have hrn : 0 < r ^ n := pow_pos hr n
  have hK : 0 ≤ K := by simpa using hφ 0 x x fun _ _ ↦ rfl
  have : 0 ≤ K / (1 - θ) := div_nonneg hK (sub_nonneg.2 hθ₁.le)
  have h1 := abs_ruelleOperator_pow_sub_le (f := 1) (M := 0) hθ₀ hθ₁ hφ (by simp) n m hxy
  rw [mul_zero, zero_add, norm_one, mul_one] at h1
  rw [smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, ← mul_sub, abs_mul,
    abs_of_pos (inv_pos.2 hrn), inv_mul_le_iff₀ hrn]
  refine h1.trans ?_
  calc _ ≤ (2 + K / (1 - θ) * Real.exp (K / (1 - θ))) * (C * r ^ n) * θ ^ m := by gcongr
    _ = _ := by ring

/-! ### Eigentriples -/

variable [MeasurableSpace α]

/-- `(r, h, ν)` is an **eigentriple** of the Ruelle operator `L` of the potential `φ`: `ν` is a
probability, `h` is a strictly positive continuous function, `L h = r h`, `L* ν = r ν` in the sense
that `∫ L f dν = r ∫ f dν` for every continuous `f`, and `∫ h dν = 1`. It follows that `r > 0`
(`TauCeti.IsRuelleEigentriple.eigenvalue_pos`). -/
structure IsRuelleEigentriple (φ : C(sftOneSided A, ℝ)) (r : ℝ) (h : C(sftOneSided A, ℝ))
    (ν : Measure (sftOneSided A)) : Prop where
  /-- The eigenmeasure is a probability. -/
  isProbabilityMeasure : IsProbabilityMeasure ν
  /-- The eigenfunction is strictly positive. -/
  eigenfunction_pos : ∀ x, 0 < h x
  /-- `h` is an eigenfunction of the Ruelle operator. -/
  ruelleOperator_eigenfunction : ruelleOperator A φ h = r • h
  /-- `ν` is an eigenmeasure of the adjoint of the Ruelle operator. -/
  integral_ruelleOperator : ∀ f : C(sftOneSided A, ℝ),
    ∫ x, ruelleOperator A φ f x ∂ν = r * ∫ x, f x ∂ν
  /-- The eigenfunction is normalized. -/
  integral_eigenfunction : ∫ x, h x ∂ν = 1

/-- If `∫ L f dν = r ∫ f dν` for every continuous `f`, then `∫ L^n f dν = r^n ∫ f dν`. -/
private theorem integral_pow_of_forall {ν : Measure (sftOneSided A)}
    (hν : ∀ f : C(sftOneSided A, ℝ), ∫ x, ruelleOperator A φ f x ∂ν = r * ∫ x, f x ∂ν) (n : ℕ)
    (f : C(sftOneSided A, ℝ)) :
    ∫ x, (ruelleOperator A φ ^ n) f x ∂ν = r ^ n * ∫ x, f x ∂ν := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, mul_apply_eq_comp, ih, hν, pow_succ, mul_assoc]

namespace IsRuelleEigentriple

variable {ν : Measure (sftOneSided A)}

/-- The eigenfunction equation for the iterates: `L^n h = r^n h`. -/
theorem ruelleOperator_pow_eigenfunction (H : IsRuelleEigentriple φ r h ν) (n : ℕ) :
    (ruelleOperator A φ ^ n) h = r ^ n • h :=
  ruelleOperator_pow_eq_smul_of_eq_smul H.ruelleOperator_eigenfunction n

/-- The eigenmeasure equation for the iterates: `∫ L^n f dν = r^n ∫ f dν`. -/
theorem integral_ruelleOperator_pow (H : IsRuelleEigentriple φ r h ν) (n : ℕ)
    (f : C(sftOneSided A, ℝ)) :
    ∫ x, (ruelleOperator A φ ^ n) f x ∂ν = r ^ n * ∫ x, f x ∂ν :=
  integral_pow_of_forall H.integral_ruelleOperator n f

/-- The underlying space of an eigentriple is nonempty. -/
theorem nonempty (H : IsRuelleEigentriple φ r h ν) : Nonempty (sftOneSided A) :=
  have := H.isProbabilityMeasure
  ν.nonempty_of_neZero

/-- The eigenvalue of an eigentriple is positive. -/
theorem eigenvalue_pos (H : IsRuelleEigentriple φ r h ν) : 0 < r :=
  have := H.nonempty
  eigenvalue_pos_of_ruelleOperator_eq_smul H.eigenfunction_pos H.ruelleOperator_eigenfunction

end IsRuelleEigentriple

/-! ### Existence -/

section Existence

variable [MeasurableSingletonClass α] {ν : Measure (sftOneSided A)} {C : ℝ}

/-- If the maximum of `L^n 1` is at most `C` times its minimum, then for an eigenmeasure `ν` with
eigenvalue `r` both are comparable to `r^n`. -/
private theorem norm_pow_one_le [IsProbabilityMeasure ν]
    (hC : ∀ (n : ℕ) (x : sftOneSided A),
      ‖(ruelleOperator A φ ^ n) 1‖ ≤ C * (ruelleOperator A φ ^ n) 1 x)
    (hν : ∀ f : C(sftOneSided A, ℝ), ∫ x, ruelleOperator A φ f x ∂ν = r * ∫ x, f x ∂ν) (n : ℕ) :
    ‖(ruelleOperator A φ ^ n) 1‖ ≤ C * r ^ n ∧ ∀ x, r ^ n ≤ C * (ruelleOperator A φ ^ n) 1 x := by
  have hint : ∫ x, (ruelleOperator A φ ^ n) 1 x ∂ν = r ^ n := by
    rw [integral_pow_of_forall hν]
    simp
  constructor
  · have := integral_mono (integrable_const (μ := ν) ‖(ruelleOperator A φ ^ n) 1‖)
      ((((ruelleOperator A φ ^ n) 1).integrable ν).const_mul C) (hC n)
    simpa [integral_const_mul, hint] using this
  · intro x
    refine le_trans ?_ (hC n x)
    have := integral_mono (((ruelleOperator A φ ^ n) 1).integrable ν)
      (integrable_const (μ := ν) ‖(ruelleOperator A φ ^ n) 1‖)
      fun z ↦ ((ruelleOperator A φ ^ n) 1).apply_le_norm z
    simpa [hint] using this

variable [DecidableEq α]

omit [MeasurableSingletonClass α] in
/-- The functions `r^(-n) L^n 1` converge uniformly. -/
private theorem exists_tendsto_inv_pow_smul_pow_one [Nonempty (sftOneSided A)]
    [IsProbabilityMeasure ν] (hA : (sftTransitionMatrix ℝ A).IsPrimitive) (hθ₀ : 0 ≤ θ)
    (hθ₁ : θ < 1) (hφ : φ ∈ sftLipschitz A θ) (hr : 0 < r)
    (hC : ∀ n : ℕ, ‖(ruelleOperator A φ ^ n) 1‖ ≤ C * r ^ n)
    (hν : ∀ f : C(sftOneSided A, ℝ), ∫ x, ruelleOperator A φ f x ∂ν = r * ∫ x, f x ∂ν)
    (hosc : ∀ (n : ℕ) (f : C(sftOneSided A, ℝ)) (s : ℝ),
      (∀ x x', |ratio φ n f x - ratio φ n f x'| ≤ s) → ∀ x, |ratio φ n f x - ∫ z, f z ∂ν| ≤ s) :
    ∃ h : C(sftOneSided A, ℝ),
      Tendsto (fun n : ℕ ↦ (r ^ n)⁻¹ • (ruelleOperator A φ ^ n) 1) atTop (𝓝 h) := by
  have hσ := surjective_sftShift_of_isPrimitive hA
  obtain ⟨K, hK⟩ := mem_sftLipschitz_iff.1 hφ
  set v : ℕ → C(sftOneSided A, ℝ) := fun n ↦ (r ^ n)⁻¹ • (ruelleOperator A φ ^ n) 1
  have hC₀ : 0 ≤ C := by simpa using (norm_nonneg _).trans (hC 0)
  have hK0 : 0 ≤ K := by
    simpa using hK 0 (Classical.arbitrary _) (Classical.arbitrary _) fun _ _ ↦ rfl
  have : 0 ≤ K / (1 - θ) := div_nonneg hK0 (sub_nonneg.2 hθ₁.le)
  set M := (2 + K / (1 - θ) * Real.exp (K / (1 - θ))) * C
  have : 0 ≤ M := by positivity
  have hvM (n : ℕ) : ‖v n‖ ≤ M := by
    have h1 : ‖v n‖ ≤ C := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ (pow_pos hr n), mul_comm]
      exact hC n
    refine h1.trans (le_mul_of_one_le_left hC₀ ?_)
    have : 0 ≤ K / (1 - θ) * Real.exp (K / (1 - θ)) := by positivity
    linarith
  have hvint (n : ℕ) : ∫ x, v n x ∂ν = 1 := by
    simp only [v, smul_apply, smul_eq_mul, integral_const_mul]
    rw [integral_pow_of_forall hν]
    simp [(pow_pos hr n).ne']
  refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff'.2 fun ε hε ↦ ?_)
  obtain ⟨n, hn⟩ := exists_abs_ratio_sub_le hA hθ₀ hθ₁ hφ (ε := ε / (M * C + 1)) (by positivity)
  refine ⟨n, fun m hm ↦ ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hm
  -- `v (n + m)` is `r^(-n) L^n (v m)`, which is close to `(∫ v m dν) v n = v n`.
  have h1 := norm_inv_pow_smul_sub_le hσ hr (hC n) (by positivity) (hosc n (v m) _
    (hn (v m) M (hvM m) fun k x y hxy ↦
      abs_inv_pow_smul_pow_one_sub_le hθ₀ hθ₁ hK hr (hC m) k hxy))
  have h2 : (r ^ n)⁻¹ • (ruelleOperator A φ ^ n) (v m) = v (n + m) := by
    simp only [v, map_smul, smul_smul, pow_add, mul_apply_eq_comp, mul_inv]
  rw [hvint, one_smul, h2] at h1
  rw [dist_eq_norm]
  refine h1.trans_lt ?_
  rw [mul_assoc, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
  linarith

omit [DecidableEq α] [MeasurableSingletonClass α] in
/-- Bound `r^(-(m+n)) L^(m+n) f - (∫ f dν) r^(-(m+n)) L^(m+n) 1` by the oscillation of
`L^n f / L^n 1`. -/
private theorem norm_inv_pow_smul_pow_add_sub_le (hσ : Function.Surjective (sftShift A))
    (hr : 0 < r) (hC : ∀ n : ℕ, ‖(ruelleOperator A φ ^ n) 1‖ ≤ C * r ^ n)
    (hosc : ∀ (n : ℕ) (f : C(sftOneSided A, ℝ)) (s : ℝ),
      (∀ x x', |ratio φ n f x - ratio φ n f x'| ≤ s) → ∀ x, |ratio φ n f x - ∫ z, f z ∂ν| ≤ s)
    {s : ℝ} (hs₀ : 0 ≤ s) {n : ℕ} (hs : ∀ x x', |ratio φ n f x - ratio φ n f x'| ≤ s) (m : ℕ) :
    ‖(r ^ (m + n))⁻¹ • (ruelleOperator A φ ^ (m + n)) f -
      (∫ x, f x ∂ν) • (r ^ (m + n))⁻¹ • (ruelleOperator A φ ^ (m + n)) 1‖ ≤ 2 * s * C := by
  refine norm_inv_pow_smul_sub_le hσ hr (hC _) (by positivity) (hosc _ f _ fun x x' ↦ ?_)
  have h1 := abs_ratio_add_sub_le hσ hs m x x
  have h2 := abs_ratio_add_sub_le hσ hs m x' x
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith

omit [DecidableEq α] in
/-- The limit of `r^(-n) L^n 1` completes an eigenmeasure `ν` with eigenvalue `r` to an
eigentriple. -/
private theorem isRuelleEigentriple_of_tendsto [IsProbabilityMeasure ν] (hr : 0 < r) (hC₀ : 0 < C)
    (hC : ∀ (n : ℕ) (x : sftOneSided A),
      ‖(ruelleOperator A φ ^ n) 1‖ ≤ C * (ruelleOperator A φ ^ n) 1 x)
    (hν : ∀ f : C(sftOneSided A, ℝ), ∫ x, ruelleOperator A φ f x ∂ν = r * ∫ x, f x ∂ν)
    (hh : Tendsto (fun n : ℕ ↦ (r ^ n)⁻¹ • (ruelleOperator A φ ^ n) 1) atTop (𝓝 h)) :
    IsRuelleEigentriple φ r h ν := by
  refine ⟨inferInstance, fun x ↦ ?_, ?_, hν, ?_⟩
  · -- `h ≥ 1 / C`
    refine (inv_pos.2 hC₀).trans_le
      (ge_of_tendsto' (((continuous_eval_const x).tendsto h).comp hh) fun n ↦ ?_)
    rw [Function.comp_apply, smul_apply, smul_eq_mul, inv_le_iff_one_le_mul₀' hC₀, ← mul_assoc,
      mul_comm C, mul_assoc, inv_mul_eq_div, one_le_div (pow_pos hr n)]
    exact (norm_pow_one_le hC hν n).2 x
  · -- `L (r^(-n) L^n 1) = r (r^(-(n+1)) L^(n+1) 1)`
    refine tendsto_nhds_unique (((ruelleOperator A φ).continuous.tendsto h).comp hh)
      ((((tendsto_add_atTop_iff_nat 1).2 hh).const_smul r).congr fun n ↦ ?_)
    have := hr.ne'
    rw [Function.comp_apply, map_smul, smul_smul, pow_succ' (ruelleOperator A φ),
      mul_apply_eq_comp]
    congr 1
    field_simp
    ring
  · refine tendsto_nhds_unique (((continuous_integral_continuousMap (μ := ν)).tendsto h).comp hh)
      (tendsto_const_nhds.congr fun n ↦ ?_)
    simp only [Function.comp_apply, smul_apply, smul_eq_mul, integral_const_mul]
    rw [integral_pow_of_forall hν]
    simp [(pow_pos hr n).ne']

/-- Existence of an eigentriple, together with the regularity of the eigenfunction and with the
convergence of the normalized iterates. -/
private theorem exists_isRuelleEigentriple_aux [Nonempty α]
    (hA : (sftTransitionMatrix ℝ A).IsPrimitive) (hθ₀ : 0 ≤ θ) (hθ₁ : θ < 1)
    (hφ : φ ∈ sftLipschitz A θ) :
    ∃ (r : ℝ) (h : C(sftOneSided A, ℝ)) (ν : Measure (sftOneSided A)),
      IsRuelleEigentriple φ r h ν ∧ h ∈ sftLipschitz A θ ∧
      (∀ f : C(sftOneSided A, ℝ), Tendsto (fun n : ℕ ↦ (r ^ n)⁻¹ • (ruelleOperator A φ ^ n) f)
        atTop (𝓝 ((∫ x, f x ∂ν) • h))) ∧
      ∀ ε > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (f : C(sftOneSided A, ℝ)) (M : ℝ), ‖f‖ ≤ M →
        (∀ (m : ℕ) (x y : sftOneSided A), (∀ k < m, x.val k = y.val k) →
          |f x - f y| ≤ M * θ ^ m) →
        ‖(r ^ n)⁻¹ • (ruelleOperator A φ ^ n) f - (∫ x, f x ∂ν) • h‖ ≤ ε * M := by
  have := nonempty_sftOneSided_of_isPrimitive hA
  have hσ := surjective_sftShift_of_isPrimitive hA
  obtain ⟨C, hC₀, hC⟩ := exists_norm_ruelleOperator_pow_one_le hA hθ₁ hφ
  obtain ⟨ν, hνP, hν, hosc⟩ := exists_isProbabilityMeasure_abs_ratio_sub_le hA hθ₁ hφ
  set r := ∫ x, ruelleOperator A φ 1 x ∂ν
  have hr : 0 < r := by
    have h0 := (norm_pow_one_le hC hν 1).1
    have h1 : 0 < ‖(ruelleOperator A φ ^ 1) 1‖ :=
      (pow_one_pos hσ 1 (Classical.arbitrary _)).trans_le (ContinuousMap.apply_le_norm _ _)
    rw [pow_one r] at h0
    exact pos_of_mul_pos_right (h1.trans_le h0) hC₀.le
  have hCr (n : ℕ) := (norm_pow_one_le hC hν n).1
  obtain ⟨h, hh⟩ := exists_tendsto_inv_pow_smul_pow_one hA hθ₀ hθ₁ hφ hr hCr hν hosc
  set v : ℕ → C(sftOneSided A, ℝ) := fun n ↦ (r ^ n)⁻¹ • (ruelleOperator A φ ^ n) 1
  have hclose {s : ℝ} (hs₀ : 0 ≤ s) {n : ℕ} {f : C(sftOneSided A, ℝ)}
      (hs : ∀ x x', |ratio φ n f x - ratio φ n f x'| ≤ s) (m : ℕ) :=
    norm_inv_pow_smul_pow_add_sub_le hσ hr hCr hosc hs₀ hs m
  refine ⟨r, h, ν, isRuelleEigentriple_of_tendsto hr hC₀ hC hν hh, ?_, fun f ↦ ?_, fun ε hε ↦ ?_⟩
  · obtain ⟨K, hK⟩ := mem_sftLipschitz_iff.1 hφ
    exact mem_sftLipschitz_iff.2 ⟨_, fun m x y hxy ↦ le_of_tendsto'
      (((((continuous_eval_const x).sub (continuous_eval_const y)).abs).tendsto h).comp hh)
      fun n ↦ abs_inv_pow_smul_pow_one_sub_le hθ₀ hθ₁ hK hr (hCr n) m hxy⟩
  · have h1 : Tendsto (fun n ↦ (∫ x, f x ∂ν) • v n) atTop (𝓝 ((∫ x, f x ∂ν) • h)) :=
      hh.const_smul _
    refine (tendsto_iff_of_dist (Metric.tendsto_atTop.2 fun ε hε ↦ ?_)).2 h1
    obtain ⟨n, hn⟩ := exists_abs_ratio_sub_le_of_continuous hA hθ₁ hφ f
      (ε := ε / (4 * C)) (by positivity)
    refine ⟨n, fun m hm ↦ ?_⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hm
    rw [Real.dist_0_eq_abs, abs_of_nonneg dist_nonneg, dist_eq_norm]
    refine (hclose (by positivity) hn m).trans_lt ?_
    rw [show 2 * (ε / (4 * C)) * C = ε / 2 by field_simp; norm_num]
    exact half_lt_self hε
  · obtain ⟨n, hn⟩ := exists_abs_ratio_sub_le hA hθ₀ hθ₁ hφ (ε := ε / (4 * C)) (by positivity)
    obtain ⟨n', hn'⟩ := Metric.tendsto_atTop.1 hh (ε / 2) (half_pos hε)
    refine ⟨max n n', fun m hm f M hfM hf ↦ ?_⟩
    have hM : 0 ≤ M := (norm_nonneg f).trans hfM
    have h1 := hn' m ((le_max_right _ _).trans hm)
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' ((le_max_left _ _).trans hm)
    have h2 := hclose (by positivity) (hn f M hfM hf) m
    rw [show 2 * (ε / (4 * C) * M) * C = ε / 2 * M by field_simp; norm_num] at h2
    have h3 : ‖∫ x, f x ∂ν‖ ≤ M :=
      ((BoundedContinuousFunction.mkOfCompact f).norm_integral_le_norm ν).trans (by simpa using hfM)
    rw [dist_eq_norm] at h1
    calc _ ≤ ‖(r ^ (m + n))⁻¹ • (ruelleOperator A φ ^ (m + n)) f - (∫ x, f x ∂ν) • v (m + n)‖ +
          ‖(∫ x, f x ∂ν) • v (m + n) - (∫ x, f x ∂ν) • h‖ := norm_sub_le_norm_sub_add_norm_sub ..
      _ ≤ ε / 2 * M + M * (ε / 2) := by
          rw [← smul_sub, norm_smul]
          gcongr
      _ = ε * M := by ring

/-- **Ruelle–Perron–Frobenius theorem, existence.** If the transition matrix is primitive and the
potential `φ` is Lipschitz for `d_θ`, `θ < 1`, then the Ruelle operator of `φ` has an
eigentriple. -/
theorem exists_isRuelleEigentriple [Nonempty α]
    (hA : (sftTransitionMatrix ℝ A).IsPrimitive) (hθ₁ : θ < 1) (hφ : φ ∈ sftLipschitz A θ) :
    ∃ (r : ℝ) (h : C(sftOneSided A, ℝ)) (ν : Measure (sftOneSided A)),
      IsRuelleEigentriple φ r h ν :=
  let ⟨_, hη₀, hη₁, hφ⟩ := exists_nonneg_mem_sftLipschitz hθ₁ hφ
  let ⟨r, h, ν, H, _⟩ := exists_isRuelleEigentriple_aux hA hη₀ hη₁ hφ
  ⟨r, h, ν, H⟩

end Existence

/-! ### Uniqueness and convergence -/

namespace IsRuelleEigentriple

variable [MeasurableSingletonClass α] {ν ν' : Measure (sftOneSided A)} {r' : ℝ}
  {h' : C(sftOneSided A, ℝ)}

omit [Fintype α] in
/-- The integral of a strictly positive continuous function against a probability is positive. -/
private theorem integral_pos_of_forall_pos [Finite α] [IsProbabilityMeasure ν] (hf : ∀ x, 0 < f x) :
    0 < ∫ x, f x ∂ν := by
  refine (integral_pos_iff_support_of_nonneg (fun x ↦ (hf x).le) (f.integrable ν)).2 ?_
  rw [Function.support_eq_univ fun x ↦ (hf x).ne', measure_univ]
  exact one_pos

/-- The eigenvalue of an eigentriple is the only eigenvalue of the Ruelle operator with a strictly
positive eigenfunction. -/
theorem eigenvalue_eq_of_forall_pos (H : IsRuelleEigentriple φ r h ν) (hpos : ∀ x, 0 < f x)
    (hf : ruelleOperator A φ f = r' • f) : r' = r := by
  have := H.isProbabilityMeasure
  refine mul_right_cancel₀ (integral_pos_of_forall_pos (ν := ν) hpos).ne' ?_
  rw [← H.integral_ruelleOperator, hf]
  simp only [smul_apply, smul_eq_mul, integral_const_mul]

/-- An eigentriple for which the normalized iterates converge is the only one. -/
private theorem eq_of_tendsto (H : IsRuelleEigentriple φ r h ν)
    (hlim : ∀ f : C(sftOneSided A, ℝ), Tendsto (fun n : ℕ ↦
      (r ^ n)⁻¹ • (ruelleOperator A φ ^ n) f) atTop (𝓝 ((∫ x, f x ∂ν) • h)))
    (H' : IsRuelleEigentriple φ r' h' ν') : r' = r ∧ h' = h ∧ ν' = ν := by
  have := H.isProbabilityMeasure
  have := H'.isProbabilityMeasure
  -- Integrate the convergence of the normalized iterates of `f` against `ν'`.
  have hint (f : C(sftOneSided A, ℝ)) : Tendsto (fun n : ℕ ↦ (r' / r) ^ n * ∫ x, f x ∂ν') atTop
      (𝓝 ((∫ x, f x ∂ν) * ∫ x, h x ∂ν')) := by
    have h1 := ((continuous_integral_continuousMap (μ := ν')).tendsto _).comp (hlim f)
    simp only [smul_apply, smul_eq_mul, integral_const_mul] at h1
    refine h1.congr fun n ↦ ?_
    simp only [Function.comp_apply, smul_apply, smul_eq_mul, integral_const_mul]
    rw [H'.integral_ruelleOperator_pow, div_pow]
    ring
  obtain rfl := H.eigenvalue_eq_of_forall_pos H'.eigenfunction_pos H'.ruelleOperator_eigenfunction
  have hint' (f : C(sftOneSided A, ℝ)) : ∫ x, f x ∂ν' = (∫ x, f x ∂ν) * ∫ x, h x ∂ν' :=
    tendsto_nhds_unique (by simp [div_self H.eigenvalue_pos.ne']) (hint f)
  have hone : ∫ x, h x ∂ν' = 1 := by simpa using (hint' 1).symm
  have hν : ν' = ν := ext_of_forall_integral_eq_of_IsFiniteMeasure fun f ↦ by
    simpa [hone] using hint' f.toContinuousMap
  subst hν
  refine ⟨rfl, ?_, rfl⟩
  have h1 := hlim h'
  rw [H'.integral_eigenfunction, one_smul] at h1
  refine tendsto_nhds_unique (tendsto_const_nhds.congr fun n ↦ ?_) h1
  rw [H'.ruelleOperator_pow_eigenfunction,
    inv_smul_smul₀ (pow_ne_zero n H.eigenvalue_pos.ne')]

variable [DecidableEq α]

/-- **Ruelle–Perron–Frobenius theorem, uniqueness.** If the transition matrix is primitive, a
potential that is Lipschitz for `d_θ`, `θ < 1`, has at most one eigentriple. -/
theorem unique (H : IsRuelleEigentriple φ r h ν) (H' : IsRuelleEigentriple φ r' h' ν')
    (hA : (sftTransitionMatrix ℝ A).IsPrimitive) (hθ₁ : θ < 1) (hφ : φ ∈ sftLipschitz A θ)
    : r = r' ∧ h = h' ∧ ν = ν' := by
  have : Nonempty α := H.nonempty.map fun x ↦ x.val 0
  obtain ⟨_, hη₀, hη₁, hφ⟩ := exists_nonneg_mem_sftLipschitz hθ₁ hφ
  obtain ⟨r₀, h₀, ν₀, H₀, -, hlim, -⟩ := exists_isRuelleEigentriple_aux hA hη₀ hη₁ hφ
  obtain ⟨rfl, rfl, rfl⟩ := eq_of_tendsto H₀ hlim H
  obtain ⟨rfl, rfl, rfl⟩ := eq_of_tendsto H₀ hlim H'
  exact ⟨rfl, rfl, rfl⟩

/-- The eigenfunction of a potential that is Lipschitz for `d_θ`, `0 ≤ θ`, is Lipschitz for `d_θ`.
For `θ < 0` this fails: `0` is Lipschitz, but its eigenfunction need not be constant. -/
theorem mem_sftLipschitz (H : IsRuelleEigentriple φ r h ν)
    (hA : (sftTransitionMatrix ℝ A).IsPrimitive) (hθ₀ : 0 ≤ θ) (hφ : φ ∈ sftLipschitz A θ) :
    h ∈ sftLipschitz A θ := by
  rcases lt_or_ge θ 1 with hθ₁ | hθ₁
  · have : Nonempty α := H.nonempty.map fun x ↦ x.val 0
    obtain ⟨r₀, h₀, ν₀, H₀, hmem, hlim, -⟩ := exists_isRuelleEigentriple_aux hA hθ₀ hθ₁ hφ
    obtain ⟨rfl, rfl, rfl⟩ := eq_of_tendsto H₀ hlim H
    exact hmem
  · -- For `1 ≤ θ` every continuous function is Lipschitz.
    refine mem_sftLipschitz_iff.2 ⟨2 * ‖h‖, fun m x y _ ↦ ?_⟩
    rw [← Real.dist_eq]
    exact (h.dist_le_two_norm x y).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hθ₁))

/-- **Ruelle–Perron–Frobenius theorem, convergence.** If the transition matrix is primitive and the
potential is Lipschitz for `d_θ`, `θ < 1`, then `r^(-n) L^n f` converges uniformly to
`(∫ f dν) h` for every continuous `f`. -/
theorem tendsto_inv_pow_smul_ruelleOperator_pow (H : IsRuelleEigentriple φ r h ν)
    (hA : (sftTransitionMatrix ℝ A).IsPrimitive) (hθ₁ : θ < 1) (hφ : φ ∈ sftLipschitz A θ)
    (f : C(sftOneSided A, ℝ)) :
    Tendsto (fun n : ℕ ↦ (r ^ n)⁻¹ • (ruelleOperator A φ ^ n) f) atTop
      (𝓝 ((∫ x, f x ∂ν) • h)) := by
  have : Nonempty α := H.nonempty.map fun x ↦ x.val 0
  obtain ⟨_, hη₀, hη₁, hφ⟩ := exists_nonneg_mem_sftLipschitz hθ₁ hφ
  obtain ⟨r₀, h₀, ν₀, H₀, -, hlim, -⟩ := exists_isRuelleEigentriple_aux hA hη₀ hη₁ hφ
  obtain ⟨rfl, rfl, rfl⟩ := eq_of_tendsto H₀ hlim H
  exact hlim f

/-- **The leading eigenvalue is simple.** If the transition matrix is primitive and the potential is
Lipschitz for `d_θ`, `θ < 1`, every continuous eigenfunction `f` of the Ruelle operator for the
eigenvalue `r` of the eigentriple is the multiple `(∫ f dν) h` of the eigenfunction `h`. -/
theorem eq_integral_smul_of_ruelleOperator_eq_smul (H : IsRuelleEigentriple φ r h ν)
    (hA : (sftTransitionMatrix ℝ A).IsPrimitive) (hθ₁ : θ < 1) (hφ : φ ∈ sftLipschitz A θ)
    (hf : ruelleOperator A φ f = r • f) :
    f = (∫ x, f x ∂ν) • h := by
  refine tendsto_nhds_unique (tendsto_const_nhds.congr fun n ↦ ?_)
    (H.tendsto_inv_pow_smul_ruelleOperator_pow hA hθ₁ hφ f)
  rw [ruelleOperator_pow_eq_smul_of_eq_smul hf, inv_smul_smul₀ (pow_ne_zero n H.eigenvalue_pos.ne')]

/-- The convergence of `r^(-n) L^n f` to `(∫ f dν) h` is uniform over the functions `f` with norm
and Lipschitz constant for `d_θ` at most `M`. -/
theorem exists_norm_inv_pow_smul_ruelleOperator_pow_sub_le (H : IsRuelleEigentriple φ r h ν)
    (hA : (sftTransitionMatrix ℝ A).IsPrimitive) (hθ₁ : θ < 1) (hφ : φ ∈ sftLipschitz A θ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (f : C(sftOneSided A, ℝ)) (M : ℝ), ‖f‖ ≤ M →
      (∀ (m : ℕ) (x y : sftOneSided A), (∀ k < m, x.val k = y.val k) → |f x - f y| ≤ M * θ ^ m) →
      ‖(r ^ n)⁻¹ • (ruelleOperator A φ ^ n) f - (∫ x, f x ∂ν) • h‖ ≤ ε * M := by
  rcases lt_or_ge θ 0 with hθ₀ | hθ₀
  · -- For `θ < 0` only `f = 0` and `M = 0` are left.
    have := H.nonempty
    refine ⟨0, fun n _ f M hfM hf ↦ ?_⟩
    obtain ⟨rfl, rfl⟩ := eq_zero_of_abs_sub_le_mul_pow_of_neg hθ₀ hfM hf
    simp
  have : Nonempty α := H.nonempty.map fun x ↦ x.val 0
  obtain ⟨r₀, h₀, ν₀, H₀, -, hlim, huni⟩ := exists_isRuelleEigentriple_aux hA hθ₀ hθ₁ hφ
  obtain ⟨rfl, rfl, rfl⟩ := eq_of_tendsto H₀ hlim H
  exact huni ε hε

end IsRuelleEigentriple

end TauCeti
