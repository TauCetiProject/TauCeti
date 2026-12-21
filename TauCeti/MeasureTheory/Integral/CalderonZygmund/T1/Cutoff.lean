/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.CalderonZygmund.T1.Frame
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Smooth dyadic cutoffs and derivative bounds for the `T(1)` theorem

This file constructs the smooth compactly supported radial cutoffs and proves the uniform
iterated-derivative, Lipschitz, and normalized-bump bounds used in the near-diagonal estimate of
the David–Journé almost-orthogonality theorem:

* `TauCeti.dyadicCutoffAt`: smooth compactly supported radial cutoff equal to `1` on
  `ball y (4 * s)` and supported in `ball y (8 * s)`.
* `TauCeti.exists_norm_iteratedFDeriv_dyadicCutoffAt_le`,
  `TauCeti.exists_norm_iteratedFDeriv_dyadicWaveletAt_le`, and
  `TauCeti.exists_norm_sub_dyadicWaveletAt_le`: scale-covariant derivative and Lipschitz bounds
  for `dyadicCutoffAt` and `dyadicWaveletAt`.
* `TauCeti.subMulDyadicCutoffAt` and
  `TauCeti.exists_isNormalizedBump_subMulDyadicCutoffAt`: the localized difference
  `u ↦ (ψ_j^x u - ψ_j^x y) * η_{y, s} u` as a Schwartz function with uniform `IsNormalizedBump`
  control at scale `8 * s`.

## References

* G. David and J.-L. Journé, *A boundedness criterion for generalized Calderón–Zygmund operators*,
  Ann. of Math. **120** (1984), 371–397.
* L. Grafakos, *Modern Fourier Analysis*, Chapter 4 (the `T(1)` theorem).
-/

public section

noncomputable section

open MeasureTheory Metric Set Filter SchwartzMap
open scoped ENNReal NNReal ContDiff Topology

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-! ### Smooth dyadic cutoffs -/

/-- A fixed smooth radial cutoff on `V` equal to `1` on `closedBall 0 4` and supported in
`closedBall 0 6`. -/
private def rawDyadicCutoff (V : Type*) [NormedAddCommGroup V] :
    ContDiffBump (0 : V) :=
  ⟨4, 6, by norm_num, by norm_num⟩

/-- Smooth radial cutoff `η ∈ 𝓢(V, ℂ)` centered at `y` of scale `s > 0`, equal to `1` on
`ball y (4 * s)` and supported in `closedBall y (6 * s) ⊆ ball y (8 * s)`. -/
noncomputable def dyadicCutoffAt (y : V) (s : ℝ) (hs : 0 < s) : 𝓢(V, ℂ) :=
  let b := rawDyadicCutoff V
  have hcs : HasCompactSupport (fun u : V ↦ (b (s⁻¹ • (u - y)) : ℂ)) := by
    have hs' : s⁻¹ ≠ 0 := inv_ne_zero hs.ne'
    exact ((b.hasCompactSupport.comp_homeomorph
      (Homeomorph.smulOfNeZero s⁻¹ hs')).comp_homeomorph
      (Homeomorph.subRight y)).comp_left Complex.ofReal_zero
  hcs.toSchwartzMap (Complex.ofRealCLM.contDiff.comp
    (b.contDiff.comp (contDiff_const.smul (contDiff_id.sub contDiff_const))))

omit [MeasurableSpace V] [BorelSpace V] in
/-- Pointwise evaluation of `dyadicCutoffAt`. -/
private theorem dyadicCutoffAt_apply (y : V) (s : ℝ) (hs : 0 < s) (u : V) :
    dyadicCutoffAt y s hs u = ((rawDyadicCutoff V (s⁻¹ • (u - y)) : ℝ) : ℂ) :=
  rfl

omit [MeasurableSpace V] [BorelSpace V] in
/-- `dyadicCutoffAt y s hs` has compact support. -/
theorem hasCompactSupport_dyadicCutoffAt (y : V) (s : ℝ) (hs : 0 < s) :
    HasCompactSupport (dyadicCutoffAt y s hs) := by
  have hs' : s⁻¹ ≠ 0 := inv_ne_zero hs.ne'
  exact (((rawDyadicCutoff V).hasCompactSupport.comp_homeomorph
    (Homeomorph.smulOfNeZero s⁻¹ hs')).comp_homeomorph
    (Homeomorph.subRight y)).comp_left Complex.ofReal_zero

omit [MeasurableSpace V] [BorelSpace V] in
/-- `dyadicCutoffAt y s hs` equals `1` on `ball y (4 * s)`. -/
theorem dyadicCutoffAt_eq_one_of_mem_ball {y u : V} {s : ℝ} (hs : 0 < s)
    (hu : u ∈ ball y (4 * s)) : dyadicCutoffAt y s hs u = 1 := by
  rw [dyadicCutoffAt_apply]
  have hmem : s⁻¹ • (u - y) ∈ closedBall (0 : V) 4 := by
    rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hs.le),
      ← dist_eq_norm]
    rw [mem_ball] at hu
    calc s⁻¹ * dist u y ≤ s⁻¹ * (4 * s) := mul_le_mul_of_nonneg_left hu.le (inv_nonneg.2 hs.le)
      _ = 4 := by field_simp [hs.ne']
  rw [(rawDyadicCutoff V).one_of_mem_closedBall hmem, Complex.ofReal_one]

omit [MeasurableSpace V] [BorelSpace V] in
/-- The support of `dyadicCutoffAt y s hs` is contained in `ball y (8 * s)`. -/
theorem tsupport_dyadicCutoffAt_subset_ball (y : V) (s : ℝ) (hs : 0 < s) :
    tsupport (dyadicCutoffAt y s hs) ⊆ ball y (8 * s) := by
  refine (closure_minimal (fun u hu ↦ ?_) isClosed_closedBall).trans
    (closedBall_subset_ball (by linarith : 6 * s < 8 * s))
  simp only [Function.mem_support, dyadicCutoffAt_apply, ne_eq, Complex.ofReal_eq_zero] at hu
  have hmem : s⁻¹ • (u - y) ∈ closedBall (0 : V) 6 := by
    have := subset_tsupport (rawDyadicCutoff V) hu
    rwa [(rawDyadicCutoff V).tsupport_eq] at this
  rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hs.le),
    ← dist_eq_norm] at hmem
  rw [mem_closedBall]
  calc dist u y = s * (s⁻¹ * dist u y) := by field_simp [hs.ne']
    _ ≤ s * 6 := mul_le_mul_of_nonneg_left hmem hs.le
    _ = 6 * s := mul_comm _ _

omit [MeasurableSpace V] [BorelSpace V] in
/-- `‖1 - dyadicCutoffAt y s hs u‖ ≤ 1` everywhere. -/
theorem norm_one_sub_dyadicCutoffAt_le (y : V) (s : ℝ) (hs : 0 < s) (u : V) :
    ‖(1 : ℂ) - dyadicCutoffAt y s hs u‖ ≤ 1 := by
  rw [dyadicCutoffAt_apply, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs]
  have h0 : 0 ≤ rawDyadicCutoff V (s⁻¹ • (u - y)) := (rawDyadicCutoff V).nonneg
  have h1 : rawDyadicCutoff V (s⁻¹ • (u - y)) ≤ 1 := (rawDyadicCutoff V).le_one
  rw [abs_of_nonneg (by linarith)]
  linarith

omit [MeasurableSpace V] [BorelSpace V] in
/-- Uniform `m`-th derivative bound for `dyadicCutoffAt y s hs`: `‖D^m η(u)‖ ≤ M * s ^ (-m)`. -/
theorem exists_norm_iteratedFDeriv_dyadicCutoffAt_le (m : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (y : V) (s : ℝ) (hs : 0 < s) (u : V),
      ‖iteratedFDeriv ℝ m (dyadicCutoffAt y s hs) u‖ ≤ M * s ^ (-(m : ℤ)) := by
  let φ₀ : 𝓢(V, ℂ) := ((rawDyadicCutoff V).hasCompactSupport.comp_left
    Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp (rawDyadicCutoff V).contDiff)
  obtain ⟨M, hM⟩ := φ₀.decay' 0 m
  refine ⟨max M 0, le_max_right _ _, fun y s hs u ↦ ?_⟩
  have hcd : ContDiff ℝ m (⇑φ₀) := (φ₀.smooth ⊤).of_le (by exact_mod_cast le_top)
  have hfn : (⇑(dyadicCutoffAt y s hs) : V → ℂ) = fun z ↦ φ₀ (s⁻¹ • (z - y)) := rfl
  have htr : iteratedFDeriv ℝ m (fun z : V ↦ φ₀ (s⁻¹ • (z - y))) u =
      iteratedFDeriv ℝ m (fun z : V ↦ φ₀ (s⁻¹ • z)) (u - y) := by
    simpa only [sub_eq_add_neg] using
      iteratedFDeriv_comp_add_right (f := fun z : V ↦ φ₀ (s⁻¹ • z)) m (-y) u
  rw [hfn, htr, iteratedFDeriv_comp_const_smul s⁻¹ hcd, norm_smul, norm_pow,
    Real.norm_of_nonneg (inv_nonneg.2 hs.le), zpow_neg, zpow_natCast, inv_pow, mul_comm]
  have hMu : ‖iteratedFDeriv ℝ m (⇑φ₀) (s⁻¹ • (u - y))‖ ≤ max M 0 := by
    have := hM (s⁻¹ • (u - y)); simp only [pow_zero, one_mul] at this
    exact this.trans (le_max_left _ _)
  exact mul_le_mul_of_nonneg_right hMu (by positivity)

/-! ### Derivative and Lipschitz bounds on `dyadicWaveletAt` -/

/-- Uniform `m`-th derivative bound for `dyadicWaveletAt j x`:
`‖D^m ψ_j^x(u)‖ ≤ M * 2 ^ (j * (n + m))`. -/
theorem exists_norm_iteratedFDeriv_dyadicWaveletAt_le (m : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (j : ℤ) (x u : V),
      ‖iteratedFDeriv ℝ m (dyadicWaveletAt j x) u‖ ≤
        M * (2 : ℝ) ^ (j * (Module.finrank ℝ V + m : ℤ)) := by
  obtain ⟨M, hM⟩ := (dyadicWavelet V).decay' 0 m
  refine ⟨max M 0, le_max_right _ _, fun j x u ↦ ?_⟩
  have h2j : 0 < (2 : ℝ) ^ j := zpow_pos (by norm_num) j
  have h2jn : 0 < (2 : ℝ) ^ (j * (Module.finrank ℝ V : ℤ)) := zpow_pos (by norm_num) _
  have hcd0 : ContDiff ℝ m (dyadicWavelet V) :=
    ((dyadicWavelet V).smooth ⊤).of_le (by exact_mod_cast le_top)
  have hcd1 : ContDiff ℝ m (fun z : V ↦ dyadicWavelet V ((2 : ℝ) ^ j • (z - x))) :=
    hcd0.comp (contDiff_const.smul (contDiff_id.sub contDiff_const))
  have hfn : (⇑(dyadicWaveletAt j x) : V → ℂ) =
      ((2 : ℝ) ^ (j * (Module.finrank ℝ V : ℤ))) •
        fun z ↦ dyadicWavelet V ((2 : ℝ) ^ j • (z - x)) := by
    ext z; simp [dyadicWaveletAt_apply, Complex.real_smul]
  have htr : iteratedFDeriv ℝ m (fun z : V ↦ dyadicWavelet V ((2 : ℝ) ^ j • (z - x))) u =
      iteratedFDeriv ℝ m (fun z : V ↦ dyadicWavelet V ((2 : ℝ) ^ j • z)) (u - x) := by
    simpa only [sub_eq_add_neg] using
      iteratedFDeriv_comp_add_right (f := fun z : V ↦ dyadicWavelet V ((2 : ℝ) ^ j • z)) m (-x) u
  rw [hfn, iteratedFDeriv_const_smul_apply hcd1.contDiffAt, norm_smul,
    Real.norm_of_nonneg h2jn.le, htr, iteratedFDeriv_comp_const_smul ((2 : ℝ) ^ j) hcd0,
    norm_smul, norm_pow, Real.norm_of_nonneg h2j.le]
  have hMu : ‖iteratedFDeriv ℝ m (dyadicWavelet V) ((2 : ℝ) ^ j • (u - x))‖ ≤ max M 0 := by
    have := hM ((2 : ℝ) ^ j • (u - x)); simp only [pow_zero, one_mul] at this
    exact this.trans (le_max_left _ _)
  have hpow : (2 : ℝ) ^ (j * (Module.finrank ℝ V : ℤ)) * ((2 : ℝ) ^ j) ^ m =
      (2 : ℝ) ^ (j * (Module.finrank ℝ V + m : ℤ)) := by
    rw [← zpow_natCast ((2 : ℝ) ^ j), ← zpow_mul, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    congr 1; ring
  calc (2 : ℝ) ^ (j * (Module.finrank ℝ V : ℤ)) *
        (((2 : ℝ) ^ j) ^ m * ‖iteratedFDeriv ℝ m (dyadicWavelet V) ((2 : ℝ) ^ j • (u - x))‖)
      = (2 : ℝ) ^ (j * (Module.finrank ℝ V + m : ℤ)) *
        ‖iteratedFDeriv ℝ m (dyadicWavelet V) ((2 : ℝ) ^ j • (u - x))‖ := by
        rw [← mul_assoc, hpow]
    _ ≤ (2 : ℝ) ^ (j * (Module.finrank ℝ V + m : ℤ)) * max M 0 :=
        mul_le_mul_of_nonneg_left hMu (zpow_nonneg (by norm_num) _)
    _ = max M 0 * (2 : ℝ) ^ (j * (Module.finrank ℝ V + m : ℤ)) := mul_comm _ _

/-- Mean-value Lipschitz bound for `dyadicWaveletAt j x`:
`‖ψ_j^x(u) - ψ_j^x(y)‖ ≤ L * 2 ^ (j * (n + 1)) * dist u y`. -/
theorem exists_norm_sub_dyadicWaveletAt_le :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (j : ℤ) (x u y : V),
      ‖dyadicWaveletAt j x u - dyadicWaveletAt j x y‖ ≤
        L * (2 : ℝ) ^ (j * (Module.finrank ℝ V + 1 : ℤ)) * dist u y := by
  obtain ⟨L, hL0, hL⟩ := exists_norm_iteratedFDeriv_dyadicWaveletAt_le (V := V) 1
  refine ⟨L, hL0, fun j x u y ↦ ?_⟩
  have hdiff : Differentiable ℝ (⇑(dyadicWaveletAt j x)) :=
    ((dyadicWaveletAt j x).smooth 1).differentiable (by simp)
  have hfderiv : ∀ z ∈ (univ : Set V),
      ‖fderiv ℝ (⇑(dyadicWaveletAt j x)) z‖ ≤
        L * (2 : ℝ) ^ (j * (Module.finrank ℝ V + 1 : ℤ)) := fun z _ ↦ by
    have := hL j x z
    rwa [norm_iteratedFDeriv_one] at this
  have hmv := convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ ↦ hdiff z) hfderiv (mem_univ y) (mem_univ u)
  simpa only [dist_eq_norm] using hmv

/-! ### Localized difference bump for the near-diagonal WBP term -/

/-- The localized difference `u ↦ (ψ_j^x(u) - ψ_j^x(y)) * η_{y, s}(u)` as a Schwartz function. -/
noncomputable def subMulDyadicCutoffAt (j : ℤ) (x y : V) (s : ℝ) (hs : 0 < s) : 𝓢(V, ℂ) :=
  ((hasCompactSupport_dyadicCutoffAt y s hs).mul_left
    (f := fun u ↦ dyadicWaveletAt j x u - dyadicWaveletAt j x y)).toSchwartzMap
    (ContDiff.mul (ContDiff.sub ((dyadicWaveletAt j x).smooth (⊤ : ℕ∞)) contDiff_const)
      ((dyadicCutoffAt y s hs).smooth (⊤ : ℕ∞)))

/-- Pointwise evaluation of `subMulDyadicCutoffAt`. -/
@[simp]
theorem subMulDyadicCutoffAt_apply (j : ℤ) (x y : V) (s : ℝ) (hs : 0 < s) (u : V) :
    subMulDyadicCutoffAt j x y s hs u =
      (dyadicWaveletAt j x u - dyadicWaveletAt j x y) * dyadicCutoffAt y s hs u := by
  rfl

/-- Helper: `i`-th derivative bound on `u ↦ ψ_j^x(u) - ψ_j^x(y)` inside `ball y (8 * s)`
for `s = 2 ^ (-k) ≤ 2 ^ (-j)`. -/
private theorem exists_norm_iteratedFDeriv_sub_dyadicWaveletAt_le (i : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (j k : ℤ), j ≤ k → ∀ (x y u : V),
      u ∈ ball y (8 * (2 : ℝ) ^ (-k)) →
        ‖iteratedFDeriv ℝ i (fun z ↦ dyadicWaveletAt j x z - dyadicWaveletAt j x y) u‖ ≤
          M * (2 : ℝ) ^ (j - k) * (2 : ℝ) ^ (j * (Module.finrank ℝ V : ℤ)) *
            ((2 : ℝ) ^ (-k)) ^ (-(i : ℤ)) := by
  cases i with
  | zero =>
    obtain ⟨L, hL0, hL⟩ := exists_norm_sub_dyadicWaveletAt_le (V := V)
    refine ⟨8 * L, by positivity, fun j k _ x y u hu ↦ ?_⟩
    rw [norm_iteratedFDeriv_zero, Nat.cast_zero, neg_zero, zpow_zero, mul_one]
    have hpow : (2 : ℝ) ^ (j * (Module.finrank ℝ V + 1 : ℤ)) * (2 : ℝ) ^ (-k) =
        (2 : ℝ) ^ (j - k) * (2 : ℝ) ^ (j * (Module.finrank ℝ V : ℤ)) := by
      rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      congr 1; ring
    calc ‖dyadicWaveletAt j x u - dyadicWaveletAt j x y‖
        ≤ L * (2 : ℝ) ^ (j * (Module.finrank ℝ V + 1 : ℤ)) * dist u y := hL j x u y
      _ ≤ L * (2 : ℝ) ^ (j * (Module.finrank ℝ V + 1 : ℤ)) * (8 * (2 : ℝ) ^ (-k)) := by
          gcongr; exact (mem_ball.1 hu).le
      _ = 8 * L * ((2 : ℝ) ^ (j * (Module.finrank ℝ V + 1 : ℤ)) * (2 : ℝ) ^ (-k)) := by ring
      _ = 8 * L * (2 : ℝ) ^ (j - k) * (2 : ℝ) ^ (j * (Module.finrank ℝ V : ℤ)) := by
          rw [hpow]; ring
  | succ m =>
    obtain ⟨M, hM0, hM⟩ := exists_norm_iteratedFDeriv_dyadicWaveletAt_le (V := V) (m + 1)
    refine ⟨M, hM0, fun j k hjk x y u _ ↦ ?_⟩
    have hsub : iteratedFDeriv ℝ (m + 1) (fun z ↦ dyadicWaveletAt j x z - dyadicWaveletAt j x y) u =
        iteratedFDeriv ℝ (m + 1) (dyadicWaveletAt j x) u := by
      have hcd : ContDiff ℝ (m + 1) (dyadicWaveletAt j x) :=
        ((dyadicWaveletAt j x).smooth ⊤).of_le (by exact_mod_cast le_top)
      -- Express the difference as pointwise function subtraction for `iteratedFDeriv_sub_apply`.
      change iteratedFDeriv ℝ (m + 1)
          (⇑(dyadicWaveletAt j x) - fun _ : V ↦ dyadicWaveletAt j x y) u = _
      rw [iteratedFDeriv_sub_apply hcd.contDiffAt contDiffAt_const]
      dsimp only
      rw [congr_fun (iteratedFDeriv_const_of_ne (n := m + 1) (Nat.succ_ne_zero m)
        (dyadicWaveletAt j x y)) u, Pi.zero_apply, sub_zero]
    rw [hsub]
    have hle : (2 : ℝ) ^ ((j - k) * (m + 1 : ℤ)) ≤ (2 : ℝ) ^ (j - k) := by
      refine zpow_le_zpow_right₀ (by norm_num) ?_
      have _hjk' : j - k ≤ 0 := sub_nonpos.2 hjk
      have _hm : (1 : ℤ) ≤ (m + 1 : ℤ) := by omega
      nlinarith
    have hpow : (2 : ℝ) ^ (j * (Module.finrank ℝ V + (m + 1) : ℤ)) =
        (2 : ℝ) ^ ((j - k) * (m + 1 : ℤ)) * (2 : ℝ) ^ (j * (Module.finrank ℝ V : ℤ)) *
          ((2 : ℝ) ^ (-k)) ^ (-((m + 1 : ℕ) : ℤ)) := by
      rw [← zpow_mul, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
        ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      congr 1; push_cast; ring
    calc ‖iteratedFDeriv ℝ (m + 1) (dyadicWaveletAt j x) u‖
        ≤ M * (2 : ℝ) ^ (j * (Module.finrank ℝ V + (m + 1) : ℤ)) := hM j x u
      _ = M * (2 : ℝ) ^ ((j - k) * (m + 1 : ℤ)) * (2 : ℝ) ^ (j * (Module.finrank ℝ V : ℤ)) *
            ((2 : ℝ) ^ (-k)) ^ (-((m + 1 : ℕ) : ℤ)) := by rw [hpow]; ring
      _ ≤ M * (2 : ℝ) ^ (j - k) * (2 : ℝ) ^ (j * (Module.finrank ℝ V : ℤ)) *
            ((2 : ℝ) ^ (-k)) ^ (-((m + 1 : ℕ) : ℤ)) := by gcongr


/-- Leibniz derivative bound for `subMulDyadicCutoffAt j x y (2 ^ (-k))` inside
`ball y (8 * 2 ^ (-k))`. -/
private theorem norm_iteratedFDeriv_subMulDyadicCutoffAt_le
    {M₁ M₂ : ℕ → ℝ} (hM₁0 : ∀ i, 0 ≤ M₁ i)
    (hM₁ : ∀ i (j k : ℤ), j ≤ k → ∀ (x y u : V), u ∈ ball y (8 * (2 : ℝ) ^ (-k)) →
      ‖iteratedFDeriv ℝ i (fun z ↦ dyadicWaveletAt j x z - dyadicWaveletAt j x y) u‖ ≤
        M₁ i * (2 : ℝ) ^ (j - k) * (2 : ℝ) ^ (j * (Module.finrank ℝ V : ℤ)) *
          ((2 : ℝ) ^ (-k)) ^ (-(i : ℤ)))
    (hM₂ : ∀ i (y : V) (s : ℝ) (hs : 0 < s) (u : V),
      ‖iteratedFDeriv ℝ i (dyadicCutoffAt y s hs) u‖ ≤ M₂ i * s ^ (-(i : ℤ)))
    {m : ℕ} {j k : ℤ} (hjk : j ≤ k) {x y u : V}
    (hu : u ∈ ball y (8 * (2 : ℝ) ^ (-k))) :
    let s : ℝ := (2 : ℝ) ^ (-k)
    let hs : 0 < s := zpow_pos (by norm_num) _
    ‖iteratedFDeriv ℝ m (⇑(subMulDyadicCutoffAt j x y s hs)) u‖ ≤
      (∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * M₁ i * M₂ (m - i)) *
        (2 : ℝ) ^ (j - k) * (2 : ℝ) ^ (j * (Module.finrank ℝ V : ℤ)) * s ^ (-(m : ℤ)) := by
  dsimp only
  set s : ℝ := (2 : ℝ) ^ (-k)
  have hs : 0 < s := zpow_pos (by norm_num) _
  have hcd1 : ContDiff ℝ m (fun z ↦ dyadicWaveletAt j x z - dyadicWaveletAt j x y) :=
    (((dyadicWaveletAt j x).smooth ⊤).of_le (by exact_mod_cast le_top)).sub contDiff_const
  have hcd2 : ContDiff ℝ m (dyadicCutoffAt y s hs) :=
    ((dyadicCutoffAt y s hs).smooth ⊤).of_le (by exact_mod_cast le_top)
  refine (norm_iteratedFDeriv_mul_le hcd1 hcd2 u (le_refl (m : ℕ∞ω))).trans ?_
  simp_rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  have him : i ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  have h1 := hM₁ i j k hjk x y u hu
  have h2 := hM₂ (m - i) y s hs u
  have hsp : s ^ (-(i : ℤ)) * s ^ (-((m - i : ℕ) : ℤ)) = s ^ (-(m : ℤ)) := by
    rw [← zpow_add₀ hs.ne']; congr 1; omega
  calc (m.choose i : ℝ) *
        ‖iteratedFDeriv ℝ i (fun z ↦ dyadicWaveletAt j x z - dyadicWaveletAt j x y) u‖ *
        ‖iteratedFDeriv ℝ (m - i) (dyadicCutoffAt y s hs) u‖
      ≤ (m.choose i : ℝ) *
        (M₁ i * (2 : ℝ) ^ (j - k) * (2 : ℝ) ^ (j * (Module.finrank ℝ V : ℤ)) *
          s ^ (-(i : ℤ))) * (M₂ (m - i) * s ^ (-((m - i : ℕ) : ℤ))) := by
        have := hM₁0 i; gcongr
    _ = (m.choose i : ℝ) * M₁ i * M₂ (m - i) * (2 : ℝ) ^ (j - k) *
        (2 : ℝ) ^ (j * (Module.finrank ℝ V : ℤ)) *
        (s ^ (-(i : ℤ)) * s ^ (-((m - i : ℕ) : ℤ))) := by ring
    _ = _ := by rw [hsp]

/-- For `j ≤ k`, rescaling `subMulDyadicCutoffAt j x y (2 ^ (-k))` by
`(C * 2 ^ (j - k) * 2 ^ (j * n))⁻¹` gives a normalized bump of order `N` at `y` of scale
`8 * 2 ^ (-k)`. -/
theorem exists_isNormalizedBump_subMulDyadicCutoffAt (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (j k : ℤ), j ≤ k → ∀ (x y : V),
      IsNormalizedBump
        ((((C * (2 : ℝ) ^ (j - k) * (2 : ℝ) ^ (j * (Module.finrank ℝ V : ℤ)))⁻¹ : ℝ) : ℂ) •
          subMulDyadicCutoffAt j x y ((2 : ℝ) ^ (-k)) (zpow_pos (by norm_num) _))
        N y (8 * (2 : ℝ) ^ (-k)) := by
  choose M₁ hM₁0 hM₁ using exists_norm_iteratedFDeriv_sub_dyadicWaveletAt_le (V := V)
  choose M₂ hM₂0 hM₂ using exists_norm_iteratedFDeriv_dyadicCutoffAt_le (V := V)
  let B : ℕ → ℝ := fun m ↦ (8 : ℝ) ^ m * ∑ i ∈ Finset.range (m + 1),
    (m.choose i : ℝ) * M₁ i * M₂ (m - i)
  let C : ℝ := 1 + ∑ m ∈ Finset.range (N + 1), B m
  have hB0 : ∀ m, 0 ≤ B m := fun m ↦ mul_nonneg (by positivity)
    (Finset.sum_nonneg fun i _ ↦ by positivity [hM₁0 i, hM₂0 (m - i)])
  have hC_pos : 0 < C := by linarith [Finset.sum_nonneg (s := Finset.range (N + 1)) fun m _ ↦ hB0 m]
  refine ⟨C, hC_pos, fun j k hjk x y ↦ ?_⟩
  set s : ℝ := (2 : ℝ) ^ (-k); have hs : 0 < s := zpow_pos (by norm_num) _
  set α : ℝ := C * (2 : ℝ) ^ (j - k) * (2 : ℝ) ^ (j * (Module.finrank ℝ V : ℤ))
  have hα : 0 < α := by positivity
  have hsupp : tsupport (⇑((((α⁻¹ : ℝ) : ℂ) • subMulDyadicCutoffAt j x y s hs))) ⊆
      ball y (8 * s) :=
    (tsupport_smul_subset_right (f := fun _ : V ↦ ((α⁻¹ : ℝ) : ℂ))
      (g := ⇑(subMulDyadicCutoffAt j x y s hs))).trans
      ((tsupport_mul_subset_right
        (f := fun z ↦ dyadicWaveletAt j x z - dyadicWaveletAt j x y)
        (g := ⇑(dyadicCutoffAt y s hs))).trans (tsupport_dyadicCutoffAt_subset_ball y s hs))
  refine ⟨by positivity, hsupp, fun m hm u ↦ ?_⟩
  by_cases hu : u ∈ ball y (8 * s)
  · have hfn : (⇑((((α⁻¹ : ℝ) : ℂ) • subMulDyadicCutoffAt j x y s hs)) : V → ℂ) =
        α⁻¹ • ⇑(subMulDyadicCutoffAt j x y s hs) := by
      ext z; simp [Complex.real_smul]
    have hcd : ContDiff ℝ m (⇑(subMulDyadicCutoffAt j x y s hs)) :=
      ((subMulDyadicCutoffAt j x y s hs).smooth ⊤).of_le (by exact_mod_cast le_top)
    rw [hfn, iteratedFDeriv_const_smul_apply hcd.contDiffAt, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.2 hα.le)]
    have hle := norm_iteratedFDeriv_subMulDyadicCutoffAt_le hM₁0 hM₁ hM₂ (m := m) (x := x) hjk hu
    have hBm : B m ≤ C := by
      linarith [Finset.single_le_sum (fun l _ ↦ hB0 l) (Finset.mem_range.2 (Nat.lt_succ_of_le hm))]
    have h4s : (8 * s) ^ (-(m : ℤ)) = ((8 : ℝ) ^ m)⁻¹ * s ^ (-(m : ℤ)) := by
      rw [zpow_neg, zpow_natCast, mul_pow, mul_inv, zpow_neg, zpow_natCast]
    rw [h4s]
    calc α⁻¹ * ‖iteratedFDeriv ℝ m (⇑(subMulDyadicCutoffAt j x y s hs)) u‖
        ≤ α⁻¹ * ((B m / (8 : ℝ) ^ m) * (2 : ℝ) ^ (j - k) *
            (2 : ℝ) ^ (j * (Module.finrank ℝ V : ℤ)) * s ^ (-(m : ℤ))) := by
          refine mul_le_mul_of_nonneg_left (hle.trans_eq ?_) (inv_nonneg.2 hα.le)
          dsimp only [B, s]; field_simp
      _ = (B m / C) * (((8 : ℝ) ^ m)⁻¹ * s ^ (-(m : ℤ))) := by
          simp only [α]; field_simp [hC_pos.ne']
      _ ≤ 1 * (((8 : ℝ) ^ m)⁻¹ * s ^ (-(m : ℤ))) := by gcongr; rwa [div_le_one hC_pos]
      _ = ((8 : ℝ) ^ m)⁻¹ * s ^ (-(m : ℤ)) := one_mul _
  · have hzero : (⇑((((α⁻¹ : ℝ) : ℂ) • subMulDyadicCutoffAt j x y s hs)) : V → ℂ) =ᶠ[𝓝 u] 0 :=
      notMem_tsupport_iff_eventuallyEq.1 fun hmem ↦ hu (hsupp hmem)
    rw [(Filter.EventuallyEq.iteratedFDeriv ℝ hzero m).eq_of_nhds]
    have h0 : iteratedFDeriv ℝ m (0 : V → ℂ) u = 0 := by
      cases m with | zero => ext; simp | succ m => simp
    rw [h0, norm_zero]; exact zpow_nonneg (by positivity) _

end TauCeti
