/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.LFunction.FunctionalEquation
public import TauCeti.NumberTheory.ModularForms.Newforms.AnalyticInvariants
public import TauCeti.NumberTheory.ModularForms.Newforms.Fricke
import TauCeti.Analysis.Analytic.IsolatedZeros

/-!
# Reflection of ratios of newform L-functions

For newforms `f` and `g` of the same weight and arbitrary positive levels `N` and `M`,
the common archimedean factors cancel from their functional equations. Writing `λ_f` and `λ_g`
for the Fricke pseudo-eigenvalues, the resulting identity is

`L(k-s,f) / L(k-s,g) = (λ_f N^(s-k/2)) / (λ_g M^(s-k/2)) · L(s,f.conj) / L(s,g.conj)`.

This is an identity of punctured germs at every point, including zeros of the denominators.
It cannot in general be an identity of totalized quotient values at every point: at a common
trivial zero the quotient on one side is zero, while the other side need not vanish.
The cross-multiplied identity `L_sub_mul_L_conj_eq` does hold everywhere.

These comparisons allow a ratio obtained from Euler products to be reflected without Gamma
factors, while retaining both the primitive levels and the general nebentypes. No agreement
of the nebentypes is assumed.

## References

* [T. Miyake, *Modular forms*][miyake1989], §4.3 for the functional equation and
  Theorem 4.6.19 for the comparison of newforms through their L-functions.
-/

public section

open Filter UpperHalfPlane
open scoped Topology

namespace HeckeRing.GL2.Newform

variable {N M : ℕ} [NeZero N] [NeZero M] {k : ℤ}

/-- The functional equation of a newform in Mathlib's normalization, with the conjugate
newform as companion. The level factor is `N^(s-k/2)` and the scalar is `i^k λ_N(f)`;
no self-duality or character hypothesis is required. -/
theorem Λ_sub_eq_mul_conj (f : Newform N k) (hk : 0 < k) (s : ℂ) :
    ModularForm.Λ hk f.toCuspForm ((k : ℂ) - s) =
      Complex.I ^ k * f.frickePseudoEigenvalue * (N : ℂ) ^ (s - (k : ℂ) / 2) *
        ModularForm.Λ hk f.conj.toCuspForm s := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have h := CuspForm.frickeCompletedL_functional_equation_gamma1 f.toCuspForm s
  rw [f.normalizedFrickeOperatorCusp_eq_frickePseudoEigenvalue_smul,
    CuspForm.frickeCompletedL_smul,
    CuspForm.frickeCompletedL_eq_cpow_mul_Λ _ _ hk,
    CuspForm.frickeCompletedL_eq_cpow_mul_Λ _ _ hk] at h
  -- The coercion of `Nat.toPNat` back to `ℕ` is definitional.
  rw [show ((N.toPNat (NeZero.pos N) : ℕ+) : ℕ) = N from rfl] at h
  have hpow : (N : ℂ) ^ (s / 2) =
      (N : ℂ) ^ (((k : ℂ) - s) / 2) * (N : ℂ) ^ (s - (k : ℂ) / 2) := by
    rw [← Complex.cpow_add _ _ hN]
    congr 1
    ring
  apply mul_left_cancel₀ (by simp [hN] :
    (N : ℂ) ^ (((k : ℂ) - s) / 2) ≠ 0)
  rw [h, hpow]
  ring

/-- The common Gamma factors cancel from the functional equations of two newforms of the
same weight. This cross-multiplied form holds at every point, including trivial zeros and
zeros of either L-function. -/
theorem L_sub_mul_L_conj_eq (f : Newform N k) (g : Newform M k) (hk : 0 < k) (s : ℂ) :
    ModularForm.L hk f.toCuspForm ((k : ℂ) - s) * ModularForm.L hk g.conj.toCuspForm s *
        (g.frickePseudoEigenvalue * (M : ℂ) ^ (s - (k : ℂ) / 2)) =
      ModularForm.L hk g.toCuspForm ((k : ℂ) - s) * ModularForm.L hk f.conj.toCuspForm s *
        (f.frickePseudoEigenvalue * (N : ℂ) ^ (s - (k : ℂ) / 2)) := by
  by_cases hs : s = 0
  · subst s
    simp only [sub_zero, ModularForm.L_apply_zero,
      (CuspFormClass.zero_at_infty f.conj.toCuspForm).valueAtInfty_eq_zero,
      (CuspFormClass.zero_at_infty g.conj.toCuspForm).valueAtInfty_eq_zero,
      neg_zero, mul_zero, zero_mul]
  by_cases hks : (k : ℂ) - s = 0
  · simp only [hks, ModularForm.L_apply_zero,
      (CuspFormClass.zero_at_infty f.toCuspForm).valueAtInfty_eq_zero,
      (CuspFormClass.zero_at_infty g.toCuspForm).valueAtInfty_eq_zero,
      neg_zero, zero_mul]
  rw [ModularForm.L_apply_of_ne_zero hk _ hks,
    ModularForm.L_apply_of_ne_zero hk _ hs,
    ModularForm.L_apply_of_ne_zero hk _ hks,
    ModularForm.L_apply_of_ne_zero hk _ hs,
    f.Λ_sub_eq_mul_conj hk, g.Λ_sub_eq_mul_conj hk]
  ring

/-- Reflection of the ratio of two newform L-functions as an identity of punctured germs.
The equality is valid near every point after omitting that point, even when it is a zero
of a denominator. -/
theorem eventuallyEq_L_sub_div_L_sub (f : Newform N k) (g : Newform M k) (hk : 0 < k)
    (s : ℂ) :
    (fun z : ℂ ↦ ModularForm.L hk f.toCuspForm ((k : ℂ) - z) /
        ModularForm.L hk g.toCuspForm ((k : ℂ) - z)) =ᶠ[𝓝[≠] s]
      (fun z : ℂ ↦
        (f.frickePseudoEigenvalue * (N : ℂ) ^ (z - (k : ℂ) / 2)) /
          (g.frickePseudoEigenvalue * (M : ℂ) ^ (z - (k : ℂ) / 2)) *
          (ModularForm.L hk f.conj.toCuspForm z / ModularForm.L hk g.conj.toCuspForm z)) := by
  obtain ⟨x, hx⟩ := Function.ne_iff.mp (g.L_ne_zero hk)
  obtain ⟨y, hy⟩ := Function.ne_iff.mp (g.conj.L_ne_zero hk)
  have hreflect : AnalyticOnNhd ℂ
      (fun z : ℂ ↦ ModularForm.L hk g.toCuspForm ((k : ℂ) - z)) Set.univ := by
    intro z _
    exact ((CuspForm.differentiable_L hk g.toCuspForm).comp
      (differentiable_const _ |>.sub differentiable_id)).analyticAt z
  have hconj : AnalyticOnNhd ℂ (ModularForm.L hk g.conj.toCuspForm) Set.univ :=
    fun z _ ↦ (CuspForm.differentiable_L hk g.conj.toCuspForm).analyticAt z
  have h₁ := hreflect.eventually_ne_zero_nhdsNE_of_preconnected isPreconnected_univ
    (x := (k : ℂ) - x) (Set.mem_univ _) (by simpa using hx) (Set.mem_univ s)
  have h₂ := hconj.eventually_ne_zero_nhdsNE_of_preconnected isPreconnected_univ
    (Set.mem_univ y) hy (Set.mem_univ s)
  have hscalar : g.frickePseudoEigenvalue ≠ 0 := by
    intro hzero
    simpa [hzero] using g.norm_frickePseudoEigenvalue
  filter_upwards [h₁, h₂] with z hz₁ hz₂
  have hM : (M : ℂ) ^ (z - (k : ℂ) / 2) ≠ 0 := by simp [NeZero.ne M]
  have h := f.L_sub_mul_L_conj_eq g hk z
  rw [div_mul_div_comm, div_eq_div_iff hz₁ (mul_ne_zero (mul_ne_zero hscalar hM) hz₂)]
  linear_combination h

end HeckeRing.GL2.Newform
