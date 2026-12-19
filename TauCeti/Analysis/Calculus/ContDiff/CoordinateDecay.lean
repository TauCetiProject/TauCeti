/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Complex.Exponential
import TauCeti.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear

/-!
# Composites with a map decaying in one coordinate, over a compact range of another

Let `b : E → B` and `n : E → Z` be continuous linear coordinates on a real normed space `E`, for
instance the base and normal coordinates of a product `ℂ × ℂ` or of a four-dimensional space split
into two complex planes. For a `C^s` map `P : B → X` and a smooth map `g : X × Z → F`, consider the
composite `y ↦ g (P (b y), n y)`: the first coordinate is read through `P`, the second is fed to
`g` directly. This file bounds its derivatives over the points `y` whose first coordinate `b y`
lies in a compact set `T`.

* The derivatives of positive order at most `s` of `y ↦ (P (b y), n y)` are bounded over `T`,
  uniformly in `n y` (`ContDiff.exists_forall_norm_iteratedFDeriv_prodMk_le`): the second
  coordinate enters linearly, and the derivatives of `P` are bounded on the compact `T`.
* If every derivative of `g` is `O(exp (-κ ‖z‖))` uniformly over every bounded window of `X`,
  then so is every derivative of order at most `s` of the composite, in the coordinate `z = n y`,
  over the points with `b y ∈ T` (`ContDiff.exists_forall_norm_iteratedFDeriv_comp_le_mul_exp`):
  `P` keeps the window bounded over `T`, and the Faà di Bruno bound
  (`norm_iteratedFDeriv_comp_le_factorial_mul_pow`) combines the decay of `g` with the bounded
  derivatives of the inner map.

This is the shape of the profiles of moving plane vortices near a curve: a profile decaying in the
normal plane, whose parameters move with the base point, over a compact part of the base.

## Main results

* `ContDiff.exists_forall_norm_iteratedFDeriv_prodMk_le`: bounded derivatives of the inner map.
* `ContDiff.exists_forall_norm_iteratedFDeriv_comp_le_mul_exp`: decay of the derivatives of the
  composite.
-/

public section

open scoped ContDiff Topology

variable {E B Z X F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup B]
  [NormedSpace ℝ B] [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup X]
  [NormedSpace ℝ X] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Bounded derivatives of the inner map over a compact range of the first coordinate.** For
`P : B → X` of class `C^s`, continuous linear `b : E → B`, `n : E → Z` and a compact set `T`, the
derivatives of positive order at most `s` of `y ↦ (P (b y), n y)` are bounded at the points with
`b y ∈ T`, uniformly in `n y`: the second coordinate enters linearly, and the derivatives of `P` are
bounded on `T`. The bound is normalized to be at least `1`. -/
theorem ContDiff.exists_forall_norm_iteratedFDeriv_prodMk_le {P : B → X} {s : ℕ}
    (hP : ContDiff ℝ s P) (b : E →L[ℝ] B) (n : E →L[ℝ] Z) {T : Set B} (hT : IsCompact T) :
    ∃ D, 1 ≤ D ∧ ∀ y, b y ∈ T → ∀ k, 1 ≤ k → k ≤ s →
      ‖iteratedFDeriv ℝ k (fun y ↦ (P (b y), n y)) y‖ ≤ D := by
  -- The point `(P (b y), n y)`, split as a linear part and a part through `b`.
  set ι := ContinuousLinearMap.inl ℝ X Z
  set ℓ : E →L[ℝ] X × Z := (ContinuousLinearMap.inr ℝ X Z).comp n
  have hq : (fun y ↦ (P (b y), n y)) = fun y ↦ ℓ y + ι (P (b y)) := by
    funext y
    simp [ℓ, ι]
  have hPb : ContDiff ℝ s (P ∘ b) := hP.comp b.contDiff
  obtain ⟨C, hC₀, hC⟩ := TauCeti.exists_forall_norm_iteratedFDeriv_le_of_isCompact {()}
    (f := fun _ ↦ P) (n := s) (fun _ _ ↦ hP) hT
  have hD₀ : 0 ≤ ‖ι‖ * (C * max 1 ‖b‖ ^ s) :=
    mul_nonneg (norm_nonneg ι) (mul_nonneg hC₀ (pow_nonneg (le_max_of_le_left zero_le_one) s))
  refine ⟨1 + ‖ℓ‖ + ‖ι‖ * (C * max 1 ‖b‖ ^ s), by linarith [norm_nonneg ℓ],
    fun y hy k hk₁ hk ↦ ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk₁
  have hk' : ((k + 1 : ℕ) : WithTop ℕ∞) ≤ s := by exact_mod_cast hk
  have hι : ‖iteratedFDeriv ℝ (k + 1) (fun y ↦ ι (P (b y))) y‖ ≤
      ‖ι‖ * (C * max 1 ‖b‖ ^ s) := by
    refine (ι.norm_iteratedFDeriv_comp_left hPb.contDiffAt hk').trans ?_
    gcongr
    refine (b.norm_iteratedFDeriv_comp_right_le hP y hk').trans ?_
    gcongr
    · exact hC () (Finset.mem_singleton_self ()) (k + 1) hk _ hy
    · exact (pow_le_pow_left₀ (norm_nonneg _) (le_max_right 1 _) _).trans
        (pow_le_pow_right₀ (le_max_left 1 _) hk)
  rw [hq, ℓ.iteratedFDeriv_succ_add_apply (f := fun y ↦ ι (P (b y)))
    (Filter.Eventually.of_forall fun y ↦
      ((ι.contDiff.comp hPb).differentiable (by exact_mod_cast (show s ≠ 0 by omega))) y) k]
  calc _ ≤ ‖iteratedFDeriv ℝ (k + 1) ℓ y‖ +
        ‖iteratedFDeriv ℝ (k + 1) (fun y ↦ ι (P (b y))) y‖ := norm_add_le _ _
    _ ≤ ‖ℓ‖ + ‖ι‖ * (C * max 1 ‖b‖ ^ s) :=
        add_le_add (ℓ.norm_iteratedFDeriv_le_norm (by omega) y) hι
    _ ≤ _ := by linarith

/-- **Decay of composites over a compact range of the first coordinate.** Let `g : X × Z → F` be
smooth with all its derivatives `O(exp (-κ ‖z‖))` uniformly over every bounded window of `X`, let
`P : B → X` be `C^s`, and let `b : E → B`, `n : E → Z` be continuous linear. Then the derivatives
of order at most `s` of `y ↦ g (P (b y), n y)` are at most `K exp (-κ ‖n y‖)` at every `y` with
`b y` in a compact set `T`: `P` keeps the window bounded over `T`, and the Faà di Bruno bound
combines the decay of `g` with the bounded derivatives of `y ↦ (P (b y), n y)`. -/
theorem ContDiff.exists_forall_norm_iteratedFDeriv_comp_le_mul_exp {g : X × Z → F}
    (hg : ContDiff ℝ ∞ g) {κ : ℝ}
    (hdec : ∀ (r : ℝ) (i : ℕ), ∃ K, ∀ p : X, ‖p‖ ≤ r → ∀ z : Z,
      ‖iteratedFDeriv ℝ i g (p, z)‖ ≤ K * Real.exp (-(κ * ‖z‖)))
    {P : B → X} {s : ℕ} (hP : ContDiff ℝ s P) (b : E →L[ℝ] B) (n : E →L[ℝ] Z) {T : Set B}
    (hT : IsCompact T) :
    ∃ K, ∀ j ≤ s, ∀ y, b y ∈ T →
      ‖iteratedFDeriv ℝ j (fun y ↦ g (P (b y), n y)) y‖ ≤ K * Real.exp (-(κ * ‖n y‖)) := by
  have hqc : ContDiff ℝ s fun y ↦ (P (b y), n y) := (hP.comp b.contDiff).prodMk n.contDiff
  -- Over `T` the window is bounded, so `g` decays uniformly in every order `≤ s`.
  obtain ⟨r, hr⟩ := hT.exists_bound_of_continuousOn hP.continuous.continuousOn
  choose Kd hKd using hdec r
  set A := ∑ i ∈ Finset.range (s + 1), |Kd i|
  have hA (i : ℕ) (hi : i ≤ s) (p : X) (hp : ‖p‖ ≤ r) (z : Z) :
      ‖iteratedFDeriv ℝ i g (p, z)‖ ≤ A * Real.exp (-(κ * ‖z‖)) :=
    (hKd i p hp z).trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans
      (Finset.single_le_sum (fun i _ ↦ abs_nonneg (Kd i)) (Finset.mem_range_succ_iff.2 hi)))
        (Real.exp_pos _).le)
  obtain ⟨D, hD, hqD⟩ := hP.exists_forall_norm_iteratedFDeriv_prodMk_le b n hT
  -- The composition bound gives the decay over `T`.
  refine ⟨s.factorial * A * D ^ s, fun j hj y hy ↦ ?_⟩
  exact (TauCeti.norm_iteratedFDeriv_comp_le_factorial_mul_pow (g := g)
    (hg.of_le (by exact_mod_cast le_top)) hqc hj y (A := A * Real.exp (-(κ * ‖n y‖))) hD
    (fun i hi ↦ hA i hi _ (hr _ hy) _) (hqD y hy)).trans_eq (by ring)
