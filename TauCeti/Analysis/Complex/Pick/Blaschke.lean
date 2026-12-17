/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Conformal.BlaschkeProduct
public import TauCeti.Analysis.Complex.Pick.Parameters

/-!
# Finite Blaschke products and Schur parameters

A finite Blaschke product of degree `n` on the open unit disc (`TauCeti.IsFiniteBlaschkeProduct`)
is a Schur function. For positive degree `n`, its Schur step is a finite Blaschke product of
degree `n - 1`, and the inverse Schur step at a point of the open disc raises the degree by one.
Hence a Schur function is a finite Blaschke product of degree `n` exactly when its Schur parameters
`γ₀, …, γₙ₋₁` lie in the open unit disc and `γₙ` has modulus one. In particular the degree of a
finite Blaschke product is determined by the function on the disc.

## Main statements

* `TauCeti.IsFiniteBlaschkeProduct.isSchurFunction`: a finite Blaschke product is a Schur function.
* `TauCeti.IsFiniteBlaschkeProduct.schurStep`: the Schur step of a finite Blaschke product of
  degree `n + 1` is a finite Blaschke product of degree `n`.
* `TauCeti.IsFiniteBlaschkeProduct.schurUnstep`: for `‖γ‖ < 1`, the inverse Schur step at `γ` of a
  finite Blaschke product of degree `n` is a finite Blaschke product of degree `n + 1`.
* `TauCeti.IsSchurFunction.isFiniteBlaschkeProduct_iff_schurParam`: a Schur function is a finite
  Blaschke product of degree `n` if and only if `‖γₙ‖ = 1` and `‖γₖ‖ < 1` for `k < n`.
* `TauCeti.IsFiniteBlaschkeProduct.unique`: the degree of a finite Blaschke product is unique.

## References

* B. Simon, *OPUC on one foot*, arXiv:math/0502485, version 1 (February 2005), published in
  Bull. Amer. Math. Soc. 42 (2005): the Schur algorithm (3.1), p. 7, and the finite Blaschke
  products as the Schur functions of measures with finite support, (2.9), p. 4.
-/

public section

open Metric Set Filter Topology

namespace TauCeti

variable {f g : ℂ → ℂ} {n : ℕ}

/-- A finite Blaschke product is a Schur function. -/
theorem IsFiniteBlaschkeProduct.isSchurFunction (hf : IsFiniteBlaschkeProduct f n) :
    IsSchurFunction f :=
  ⟨hf.differentiableOn, hf.mapsTo⟩

/-- The Schur step of a finite Blaschke product of degree `n + 1` is a finite Blaschke product of
degree `n`. -/
theorem IsFiniteBlaschkeProduct.schurStep (hf : IsFiniteBlaschkeProduct f (n + 1)) :
    IsFiniteBlaschkeProduct (TauCeti.schurStep f) n := by
  have h0 : (0 : ℂ) ∈ ball 0 1 := mem_ball_self zero_lt_one
  have hγ : ‖f 0‖ < 1 := hf.norm_apply_lt_one n.succ_ne_zero h0
  -- The Moebius normalization of `f` at `f 0` vanishes at `0`, so it is `z` times some `g`.
  obtain ⟨g, hg, hfg⟩ := (hf.blaschkeFactor_comp hγ).exists_eqOn_blaschkeFactor_mul h0
    (by simp [blaschkeFactor_of_norm_lt_one hγ])
  have hne : ∀ z ∈ ball (0 : ℂ) 1, z ≠ 0 → TauCeti.schurStep f z = g z := by
    intro z hz hz0
    have hz := hfg hz
    simp only [blaschkeFactor_zero, blaschkeFactor_of_norm_lt_one hγ] at hz
    rw [schurStep_apply_of_ne hz0, hz, mul_div_cancel_left₀ _ hz0]
  refine hg.congr fun z hz ↦ ?_
  rcases eq_or_ne z 0 with rfl | hz0
  · -- At `0`, both sides are continuous and agree on a punctured neighbourhood.
    have hs : ContinuousAt (TauCeti.schurStep f) 0 :=
      hf.isSchurFunction.schurStep.differentiableOn.continuousOn.continuousAt
        (ball_mem_nhds 0 one_pos)
    have hgc : ContinuousAt g 0 :=
      hg.differentiableOn.continuousOn.continuousAt (ball_mem_nhds 0 one_pos)
    refine ((hgc.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE hs).mp ?_).eq_of_nhds
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (ball_mem_nhds (0 : ℂ) one_pos)]
      with w hw hw1
    exact (hne w hw1 hw).symm
  · exact (hne z hz hz0).symm

/-- For `‖γ‖ < 1`, the inverse Schur step at `γ` of a finite Blaschke product of degree `n` is a
finite Blaschke product of degree `n + 1`. -/
theorem IsFiniteBlaschkeProduct.schurUnstep (hg : IsFiniteBlaschkeProduct g n) {γ : ℂ}
    (hγ : ‖γ‖ < 1) : IsFiniteBlaschkeProduct (TauCeti.schurUnstep γ g) (n + 1) := by
  have hγ' : ‖-γ‖ < 1 := by rwa [norm_neg]
  have hmul : IsFiniteBlaschkeProduct (fun z ↦ z * g z) (n + 1) :=
    (hg.mul (isFiniteBlaschkeProduct_blaschkeFactor (a := 0) (by simp))).congr fun z _ ↦ by
      simp [mul_comm]
  rw [schurUnstep_eq_unitDiscMoebiusFormula]
  simpa only [blaschkeFactor_of_norm_lt_one hγ'] using hmul.blaschkeFactor_comp hγ'

/-- The Schur parameters of a finite Blaschke product of degree `n`: `γₙ` has modulus one and
`γₖ` lies in the open unit disc for `k < n`. -/
theorem IsFiniteBlaschkeProduct.norm_schurParam_eq_one_and_lt_one
    (hf : IsFiniteBlaschkeProduct f n) :
    ‖schurParam f n‖ = 1 ∧ ∀ k < n, ‖schurParam f k‖ < 1 := by
  induction n generalizing f with
  | zero =>
    obtain ⟨c, hc, hf⟩ := isFiniteBlaschkeProduct_zero_iff.mp hf
    refine ⟨?_, fun k hk ↦ absurd hk (Nat.not_lt_zero k)⟩
    rw [schurParam_zero, hf (mem_ball_self zero_lt_one), hc]
  | succ n ih =>
    obtain ⟨h₁, h₂⟩ := ih hf.schurStep
    refine ⟨by rwa [schurParam_succ], fun k hk ↦ ?_⟩
    cases k with
    | zero =>
      rw [schurParam_zero]
      exact hf.norm_apply_lt_one n.succ_ne_zero (mem_ball_self zero_lt_one)
    | succ k =>
      rw [schurParam_succ]
      exact h₂ k (by omega)

/-- A Schur function whose Schur parameters `γ₀, …, γₙ₋₁` lie in the open unit disc and whose
parameter `γₙ` has modulus one is a finite Blaschke product of degree `n`. -/
theorem IsSchurFunction.isFiniteBlaschkeProduct_of_norm_schurParam (hf : IsSchurFunction f)
    (h₁ : ‖schurParam f n‖ = 1) (h₂ : ∀ k < n, ‖schurParam f k‖ < 1) :
    IsFiniteBlaschkeProduct f n := by
  induction n generalizing f with
  | zero =>
    rw [schurParam_zero] at h₁
    exact isFiniteBlaschkeProduct_zero_iff.mpr
      ⟨f 0, h₁, hf.eqOn_const_of_norm_apply_zero_eq_one h₁⟩
  | succ n ih =>
    have h₀ : ‖f 0‖ < 1 := by simpa using h₂ 0 n.succ_pos
    have hs := ih hf.schurStep (by rwa [← schurParam_succ]) fun k hk ↦ by
      rw [← schurParam_succ]
      exact h₂ _ (by omega)
    exact (hs.schurUnstep h₀).congr (eqOn_schurUnstep_schurStep hf.mapsTo h₀)

/-- A Schur function is a finite Blaschke product of degree `n` if and only if its Schur parameters
`γ₀, …, γₙ₋₁` lie in the open unit disc and `γₙ` has modulus one. -/
theorem IsSchurFunction.isFiniteBlaschkeProduct_iff_schurParam (hf : IsSchurFunction f) (n : ℕ) :
    IsFiniteBlaschkeProduct f n ↔ ‖schurParam f n‖ = 1 ∧ ∀ k < n, ‖schurParam f k‖ < 1 :=
  ⟨IsFiniteBlaschkeProduct.norm_schurParam_eq_one_and_lt_one,
    fun h ↦ hf.isFiniteBlaschkeProduct_of_norm_schurParam h.1 h.2⟩

/-- The degree of a finite Blaschke product is determined by the function on the open unit disc. -/
theorem IsFiniteBlaschkeProduct.unique {m : ℕ} (hm : IsFiniteBlaschkeProduct f m)
    (hn : IsFiniteBlaschkeProduct f n) : m = n := by
  obtain ⟨hm₁, hm₂⟩ := hm.norm_schurParam_eq_one_and_lt_one
  obtain ⟨hn₁, hn₂⟩ := hn.norm_schurParam_eq_one_and_lt_one
  rcases lt_trichotomy m n with h | h | h
  · exact absurd hm₁ (hn₂ m h).ne
  · exact h
  · exact absurd hn₁ (hm₂ n h).ne

end TauCeti
