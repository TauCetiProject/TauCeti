/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# A Hermitian core from a positive real form

A positive real symmetric bilinear form on a complex module gives a Hermitian core by
adding its pullback under multiplication by `I` and the corresponding alternating part.
This is explicit metric data, used on the original projective line-bundle carriers.
-/

public section

noncomputable section

open ComplexConjugate

namespace TauCeti

section Form

variable {W : Type*} [AddCommMonoid W] [Module ℂ W] [Module ℝ W] [IsScalarTower ℝ ℂ W]
  (g : W →ₗ[ℝ] W →ₗ[ℝ] ℝ)

/-- The Hermitian form induced by a real form and the complex structure. -/
@[expose] def realFormHermitian (v w : W) : ℂ :=
  (g v w + g (Complex.I • v) (Complex.I • w) : ℝ) +
    Complex.I * (g (Complex.I • v) w - g v (Complex.I • w) : ℝ)

omit [IsScalarTower ℝ ℂ W] in
/-- The induced form is additive in the first entry. -/
theorem realFormHermitian_add (v w u : W) :
    realFormHermitian g (v + w) u = realFormHermitian g v u + realFormHermitian g w u := by
  simp [realFormHermitian, smul_add]
  ring

private theorem realFormHermitian_real_smul (r : ℝ) (v w : W) :
    realFormHermitian g (r • v) w = (r : ℂ) * realFormHermitian g v w := by
  simp [realFormHermitian, smul_comm Complex.I r, LinearMap.smul_apply]
  ring

omit [IsScalarTower ℝ ℂ W] in
private theorem realFormHermitian_I_smul (v w : W) :
    realFormHermitian g (Complex.I • v) w = -Complex.I * realFormHermitian g v w := by
  have hn (u t : W) : g ((-1 : ℂ) • u) t = -g u t := by
    apply eq_neg_of_add_eq_zero_left
    have hz : (-1 : ℂ) • u + u = 0 := by
      simpa using (add_smul (-1 : ℂ) 1 u).symm
    simpa only [map_add, LinearMap.add_apply, map_zero, LinearMap.zero_apply] using
      congrArg (fun a : W ↦ g a t) hz
  apply Complex.ext <;>
    simp [realFormHermitian, smul_smul, Complex.I_mul_I, hn] <;> ring

/-- The induced form is conjugate-linear in the first entry. -/
theorem realFormHermitian_smul (c : ℂ) (v w : W) :
    realFormHermitian g (c • v) w = conj c * realFormHermitian g v w := by
  have hc : c • v = c.re • v + c.im • (Complex.I • v) := by
    conv_lhs => rw [← Complex.re_add_im c]
    rw [add_smul, mul_smul, ← algebraMap_smul ℂ c.re v,
      ← algebraMap_smul ℂ c.im (Complex.I • v)]
    simp
  rw [hc, realFormHermitian_add, realFormHermitian_real_smul,
    realFormHermitian_real_smul, realFormHermitian_I_smul]
  conv_rhs => rw [← Complex.re_add_im c]
  simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
  ring

omit [IsScalarTower ℝ ℂ W] in
/-- Nonnegativity of the real form suffices for the diagonal real part of the induced form. -/
theorem realFormHermitian_re_self_nonneg (hnonneg : ∀ v : W, 0 ≤ g v v) (v : W) :
    0 ≤ (realFormHermitian g v v).re := by
  simp only [realFormHermitian, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
    Complex.I_re, Complex.I_im, Complex.ofReal_im, zero_mul, mul_zero, sub_self, add_zero]
  exact add_nonneg (hnonneg v) (hnonneg (Complex.I • v))

omit [IsScalarTower ℝ ℂ W] in
/-- Positive definiteness of the original real form implies definiteness of the Hermitian form. -/
theorem realFormHermitian_definite (hpos : ∀ v : W, v ≠ 0 → 0 < g v v)
    (v : W) (hv : realFormHermitian g v v = 0) : v = 0 := by
  have h := congrArg Complex.re hv
  simp only [realFormHermitian, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
    Complex.I_re, Complex.I_im, Complex.ofReal_im, zero_mul, mul_zero, sub_self,
    add_zero, Complex.zero_re] at h
  by_contra hn
  have hp := hpos v hn
  have hI : 0 ≤ g (Complex.I • v) (Complex.I • v) :=
    QuadraticMap.PosDef.nonneg (Q := LinearMap.BilinMap.toQuadraticMap g) hpos (Complex.I • v)
  linarith

end Form

variable {W : Type*} [AddCommGroup W] [Module ℂ W] [Module ℝ W] [IsScalarTower ℝ ℂ W]
  (g : W →ₗ[ℝ] W →ₗ[ℝ] ℝ)

/-- A positive real symmetric form gives a Hermitian core on the same complex module. -/
@[expose, instance_reducible] def hermitianCoreOfRealForm (hsymm : ∀ v w, g v w = g w v)
    (hpos : ∀ v : W, v ≠ 0 → 0 < g v v) : InnerProductSpace.Core ℂ W where
  inner := realFormHermitian g
  conj_inner_symm v w := by
    apply Complex.ext <;> simp [realFormHermitian, hsymm]
  re_inner_nonneg v := realFormHermitian_re_self_nonneg g
    (QuadraticMap.PosDef.nonneg (Q := LinearMap.BilinMap.toQuadraticMap g) hpos) v
  add_left v w u := realFormHermitian_add g v w u
  smul_left v w c := realFormHermitian_smul g c v w
  definite v hv := realFormHermitian_definite g hpos v hv

end TauCeti
