/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.ConjGL
public import TauCeti.NumberTheory.ModularForms.WeakForm.Basic
import TauCeti.NumberTheory.ModularForms.Cusps.LevelRaise

/-!
# Scaling weak forms

The level raise `τ ↦ f (d τ)` preserves weak holomorphy in every integral weight. At each
cusp the change of scaling matrix is upper triangular, so it multiplies the imaginary part
by a positive constant. Thus a pole is allowed both before and after the level raise.

This gives the analytic part of the scaling operation in F. Calegari, V. Dimitrov and
Y. Tang, *The unbounded denominators conjecture*, Theorem 4.3.1.
-/

public section

open Asymptotics Matrix Matrix.SpecialLinearGroup UpperHalfPlane CongruenceSubgroup ModularForm
open scoped MatrixGroups ModularForm

namespace TauCeti

/-- An upper triangular slash preserves exponential growth at infinity, with the exponent
rescaled by the dilation of the imaginary part. -/
theorem isBigO_exp_slash_of_upperTriangular {f : ℍ → ℂ} {C : ℝ} (k : ℤ)
    (g : GL (Fin 2) ℝ) (hg : g 1 0 = 0)
    (hf : f =O[atImInfty] fun τ ↦ Real.exp (C * τ.im)) :
    (f ∣[k] g) =O[atImInfty] fun τ ↦
      Real.exp (C * |g.det.val| / Complex.normSq (g 1 1 : ℂ) * τ.im) := by
  have h := (hf.comp_tendsto (tendsto_smul_atImInfty hg)).norm_left
  refine isBigO_norm_left.mp ((h.const_mul_left
    (‖((|g.det.val| : ℝ) : ℂ) ^ (k - 1)‖ * ‖(g 1 1 : ℂ) ^ (-k)‖)).congr ?_ ?_)
  · intro τ
    simp [slash_apply, denom, hg, mul_comm, mul_left_comm]
  · intro τ
    simp only [Function.comp_apply, im_smul_eq_div_normSq, denom, hg, Complex.ofReal_zero,
      zero_mul, zero_add]
    ring_nf

/-- The level raise `τ ↦ f (d τ)` of a weak form is a weak form on
`diag(d, 1)⁻¹ Γ diag(d, 1) ∩ SL₂(ℤ)` of the same weight. -/
theorem IsWeakForm.scaleGL {Γ : Subgroup SL(2, ℤ)} {k : ℤ} {f : ℍ → ℂ}
    (hf : IsWeakForm Γ k f) (d : ℕ) [NeZero d] :
    IsWeakForm (conjGL Γ (scaleGL d)) k fun τ ↦ f (scaleGL d • τ) := by
  rw [← smul_slash_scaleGL_eq (d := d) k f]
  apply IsWeakForm.smul
  refine ⟨hf.mdifferentiable.slash k _, ?_, ?_⟩
  · intro γ hγ
    obtain ⟨c, hc, hδ⟩ := mem_conjGL_scaleGL_iff.mp hγ
    rw [SL_slash, coe_GL_eq_mapGL, slash_scaleGL_slash_mapGL f γ hc,
      ← coe_GL_eq_mapGL, ← SL_slash, hf.slash_eq _ hδ]
  · intro γ
    obtain ⟨δ, ha, hc⟩ := γ.exists_scaled_cusp_reduction (t := d)
    obtain ⟨-, h10, -⟩ := γ.scaled_cusp_upperTriangular δ ha hc
    obtain ⟨C, hC⟩ := hf.exists_isBigO_exp δ
    have h := isBigO_exp_slash_of_upperTriangular k _ h10 hC
    rw [SL_slash, coe_GL_eq_mapGL, ← SlashAction.slash_mul, mul_inv_cancel_left] at h
    rw [SL_slash, coe_GL_eq_mapGL, ← SlashAction.slash_mul]
    exact ⟨_, h⟩

end TauCeti
