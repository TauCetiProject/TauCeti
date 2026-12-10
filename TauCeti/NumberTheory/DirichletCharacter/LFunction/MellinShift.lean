/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.MellinShift
public import TauCeti.NumberTheory.DirichletCharacter.LFunction.PoleClearedGrowth
import TauCeti.Analysis.Contour.Residue.ChangeOfVariables
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Residue

/-!
# The Gamma contour shift for Dirichlet L-functions

A shift from `Re (z + ρ) = 2` to `Re (z + ρ) = 1/2` gives a formula for the exponentially
smoothed product of a Dirichlet L-function and a holomorphic weight, such as a finite Dirichlet
polynomial. The pole of `Γ(z)` at zero gives the value at `ρ` and hence contributes nothing
at a zero of the L-function. The L-function pole contributes only for the principal character,
with residue `∏ p ∣ N, (1 - 1/p)` over distinct primes.

This is the contour step of the zero detector in Bombieri, *Le grand crible dans la théorie
analytique des nombres*, §10, Théorème 20.
-/

public section

open Complex Set Filter TauCeti
open scoped Topology

namespace DirichletCharacter

open Classical in
private theorem residue_gamma_weight_LFunction {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    {f : ℂ → ℂ} {ρ : ℂ} (hρ : ∀ n : ℕ, 1 - ρ ≠ -n) (hf : AnalyticAt ℂ f 1)
    {x : ℝ} (hx : 0 < x) :
    Contour.residue (fun z ↦ (x : ℂ) ^ (-z) * (Gamma z * (χ.LFunction (z + ρ) * f (z + ρ))))
        (1 - ρ) =
      if χ = 1 then LFunctionTrivChar₁ N 1 * f 1 * Gamma (1 - ρ) * (x : ℂ) ^ (ρ - 1) else 0 := by
  let w : ℂ → ℂ := fun s ↦ f s * Gamma (s - ρ) * (x : ℂ) ^ (ρ - s)
  have hw : AnalyticAt ℂ w 1 := by
    have hΓ := (analyticAt_Gamma hρ).comp (f := fun s ↦ s - ρ) (by fun_prop)
    exact (hf.mul hΓ).mul (analyticAt_const.cpow (by fun_prop) (ofReal_mem_slitPlane.mpr hx))
  have heq : (fun z ↦ (x : ℂ) ^ (-z) * (Gamma z * (χ.LFunction (z + ρ) * f (z + ρ)))) =
      fun z ↦ χ.LFunction (z + ρ) * w (z + ρ) := by
    funext z
    simp only [w, add_sub_cancel_right, sub_add_eq_sub_sub_swap, sub_self, zero_sub]
    ring
  rw [heq, Contour.residue_comp_add_const (fun s ↦ χ.LFunction s * w s) ρ, sub_add_cancel]
  split_ifs with hχ
  · subst χ
    have hlim := (LFunctionTrivChar_residue_one (N := N)).mul
      (hw.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    have hres := Contour.residue_eq_of_tendsto_sub_mul
      (((1 : DirichletCharacter ℂ N).meromorphic_LFunction 1).mul hw.meromorphicAt)
      (hlim.congr fun s ↦ mul_assoc _ _ _)
    have he : LFunctionTrivChar N * w = fun s ↦ LFunctionTrivChar N s * w s :=
      funext fun _ ↦ Pi.mul_apply ..
    have hvalue : LFunctionTrivChar₁ N 1 = ∏ p ∈ N.primeFactors, (1 - (p : ℂ)⁻¹) :=
      Function.update_self ..
    rw [← LFunctionTrivChar, ← he, hvalue]
    simpa only [w, mul_assoc] using hres
  · exact Contour.residue_eq_zero_of_analyticAt ((χ.analyticAt_LFunction (.inr hχ)).mul hw)

open Classical in
/-- Move the right-hand line of the Gamma-smoothed Dirichlet L-function with holomorphic weight
`f` to the critical line of `L(z + ρ, χ)`. The weight must grow at most polynomially on vertical
strips. The Gamma contribution is `L(ρ, χ) f(ρ)`; the principal-character contribution is the
residue of `L(s, χ)` at `1` times the other factors evaluated there. The bounds on `Re ρ` ensure
that the shift crosses no other Gamma poles. -/
theorem mellinInv_Gamma_mul_LFunction_eq_mellinInv_add {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f {s : ℂ | s.re ∈ Icc (1 / 2) 2})
    (hg : HasVerticalStripGrowth f) {ρ : ℂ} (hρ₀ : 1 / 2 < ρ.re) (hρ₁ : ρ.re < 3 / 2)
    (hρ : ρ ≠ 1) {x : ℝ} (hx : 0 < x) :
    let F : ℂ → ℂ := fun z ↦ Gamma z * (χ.LFunction (z + ρ) * f (z + ρ))
    mellinInv (2 - ρ.re) F x = mellinInv (1 / 2 - ρ.re) F x + χ.LFunction ρ * f ρ +
      (if χ = 1 then LFunctionTrivChar₁ N 1 * f 1 * Gamma (1 - ρ) * (x : ℂ) ^ (ρ - 1) else 0) := by
  classical
  intro F
  let g : ℂ → ℂ := fun z ↦ χ.LFunction (z + ρ) * f (z + ρ)
  have hg' : HasVerticalStripGrowth g := by
    simpa [g] using (χ.hasVerticalStripGrowth_LFunction.mul hg).comp_ofReal_mul_add 1 ρ
  have h₁ : (1 : ℂ) - ρ ≠ 0 := sub_ne_zero.mpr hρ.symm
  have hfa {z : ℂ} (hz : z.re ∈ Icc (1 / 2 - ρ.re) (2 - ρ.re)) :
      AnalyticAt ℂ (fun w : ℂ ↦ f (w + ρ)) z := by
    refine (hf (z + ρ) ?_).comp (f := fun w : ℂ ↦ w + ρ) (by fun_prop)
    simp only [Set.mem_ofPred_eq, add_re, mem_Icc]
    exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have hS (z : ℂ) (hz : z ∈ ({0, 1 - ρ} : Finset ℂ)) :
      z.re ∈ Ioo (1 / 2 - ρ.re) (2 - ρ.re) := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact ⟨by simp only [zero_re]; linarith, by simp only [zero_re]; linarith⟩
    · simp only [mem_Ioo, sub_re, one_re]
      constructor <;> linarith
  have hshift := hg'.mellinInv_Gamma_mul_eq_mellinInv_add_sum_residue
    (by linarith) hx.le hS
    (fun n hn ↦ by
      have hn0 : n = 0 := by
        by_contra hn0
        have : 1 ≤ (n : ℝ) := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hn0)
        linarith [hn.1]
      simp [hn0])
    (fun z hz hnot ↦ by
      have hne : z + ρ ≠ 1 := fun h ↦
        hnot (Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (eq_sub_of_add_eq h)))
      exact ((χ.analyticAt_LFunction (.inl hne)).comp (f := fun w : ℂ ↦ w + ρ)
        (by fun_prop)).mul (hfa hz))
    (fun z hz ↦ ((χ.meromorphic_LFunction (z + ρ)).comp_analyticAt (x := z)
      (g := fun w : ℂ ↦ w + ρ) (by fun_prop)).mul
      (hfa (Ioo_subset_Icc_self (hS z hz))).meromorphicAt)
  have h0 : Contour.residue (fun z ↦ (x : ℂ) ^ (-z) * (Gamma z * g z)) 0 = χ.LFunction ρ * f ρ := by
    have ha : AnalyticAt ℂ g 0 := by
      exact ((χ.analyticAt_LFunction (.inl (by simpa using hρ))).comp
        (f := fun w : ℂ ↦ w + ρ) (by fun_prop)).mul
        (hfa (Ioo_subset_Icc_self (hS 0 (Finset.mem_insert_self ..))))
    have hxg : AnalyticAt ℂ (fun z : ℂ ↦ (x : ℂ) ^ (-z) * g z) 0 :=
      (analyticAt_const.cpow (by fun_prop) (ofReal_mem_slitPlane.mpr hx)).mul ha
    have hcomm : (fun z ↦ (x : ℂ) ^ (-z) * (Gamma z * g z)) =
        fun z ↦ Gamma z * ((x : ℂ) ^ (-z) * g z) := funext fun _ ↦ mul_left_comm ..
    rw [hcomm, residue_Gamma_mul_zero hxg]
    simp [g]
  have hΓ := ne_neg_natCast_of_neg_one_lt_re_of_ne_zero (z := 1 - ρ) (by simp; linarith) h₁
  simpa only [F, g, Finset.sum_pair h₁.symm, h0, add_assoc,
    residue_gamma_weight_LFunction χ hΓ (hf 1 (by norm_num)) hx] using hshift

end DirichletCharacter
