/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Analysis.Calculus.Deriv.Second
import Mathlib.Analysis.Analytic.Order
import TauCeti.NumberTheory.ModularForms.WeakForm.RhoJet
public import TauCeti.Analysis.Complex.UpperHalfPlane.Disc.Pullback
public import TauCeti.NumberTheory.ModularForms.WeakForm.Basic
import TauCeti.Analysis.Complex.UpperHalfPlane.Rho
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.MapGL
import TauCeti.RingTheory.RootsOfUnity.ZMod

/-!
# Disc pullbacks at the level-one elliptic points

For `z ∈ ℍ`, the weight-`k` disc pullback of `f` is
`w ↦ (1 - w) ^ (-k) • f ((z - conj z * w) / (1 - w))`.

If `f ∣[k] S = f`, its `n`-th disc-pullback coefficient at `i` vanishes unless
`4 ∣ k - 2n` (`iteratedDeriv_discPullback_I_eq_zero_of_not_dvd`). If
`f ∣[k] (S * T) = f`, its `n`-th coefficient at `ρ` vanishes unless `6 ∣ k + 2n`
(`iteratedDeriv_discPullback_ρ_eq_zero_of_not_dvd`). Both statements apply in particular to
level-one weak forms through the corresponding `IsWeakForm` theorems.

For a weight-two weak form, the actual complex extension has analytic order at least one
at `i` and at least two at `ρ`. These bounds consume the native forced-value and first-jet
results and provide the local numerator orders for the analytic extension of `f / ω` in
PrincipalPartsOfVectorValuedModularForms §3.1, with `ω = E₄² E₆ / Δ`.

The normalization of `UpperHalfPlane.discPullback` agrees, up to the constant
`(z - conj z) ^ (-k)`, with
`Subgroup.LinearizingCoordinate.automorphyUntwist` in the general elliptic-descent API.

## References

* H. Larson and G. Smith, *Congruence Properties of Taylor Coefficients of Modular Forms*,
  arXiv:1406.2999v1, equation (1) and Example 1.4.
-/

public section

noncomputable section

open Complex Filter Matrix.SpecialLinearGroup Metric ModularGroup UpperHalfPlane
open scoped ComplexConjugate Manifold MatrixGroups ModularForm Topology

namespace TauCeti

private theorem discPullback_eventuallyEq_smul_of_int_slash {γ : SL(2, ℤ)} {z : ℍ}
    (hg : γ • z = z) {k : ℤ} {f : ℍ → ℂ} (hslash : f ∣[k] mapGL ℝ γ = f) :
    (fun w ↦ z.discPullback k f (denom (mapGL ℝ γ) z ^ (-2 : ℤ) * w)) =ᶠ[𝓝 0]
      fun w ↦ denom (mapGL ℝ γ) z ^ k • z.discPullback k f w := by
  let g : SL(2, ℝ) := Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ
  have hGL : mapGL ℝ g = mapGL ℝ γ := by
    simpa only [g, algebraMap_int_eq] using
      Matrix.SpecialLinearGroup.mapGL_map_algebraMap (S := ℝ) γ
  have hfix : g • z = z := by
    rw [Matrix.SpecialLinearGroup.map_intCastRingHom_smul]
    exact hg
  have hslashR : f ∣[k] mapGL ℝ g = f := by rw [hGL]; exact hslash
  simpa only [hGL] using UpperHalfPlane.discPullback_eventuallyEq_smul hfix
    ((Matrix.SpecialLinearGroup.slash_mapGL_eq_self_iff g k f).mp hslashR)

/-- If `f ∣[k] S = f`, the disc pullback `F` at `i` satisfies
`F (-w) = I ^ k • F w` near `0`. -/
theorem discPullback_I_eventuallyEq_smul {k : ℤ} {f : ℍ → ℂ}
    (hslash : f ∣[k] mapGL ℝ S = f) :
    (fun w ↦ UpperHalfPlane.I.discPullback k f (-w)) =ᶠ[𝓝 0]
      fun w ↦ Complex.I ^ k • UpperHalfPlane.I.discPullback k f w := by
  simpa only [denom_S_I,
    show Complex.I ^ (-2 : ℤ) = -1 by norm_num [Complex.I_sq], neg_one_mul] using
    discPullback_eventuallyEq_smul_of_int_slash (stabilizer_I.mpr (by simp)) hslash

/-- If `f ∣[k] (S * T) = f`, the disc pullback `F` at `ρ` satisfies
`F ((ρ + 1) ^ (-2) * w) = (ρ + 1) ^ k • F w` near `0`. -/
theorem discPullback_ρ_eventuallyEq_smul {k : ℤ} {f : ℍ → ℂ}
    (hslash : f ∣[k] mapGL ℝ (S * T) = f) :
    (fun w ↦ (ρ : ℍ).discPullback k f ((ρ + 1 : ℂ) ^ (-2 : ℤ) * w)) =ᶠ[𝓝 0]
      fun w ↦ (ρ + 1 : ℂ) ^ k • (ρ : ℍ).discPullback k f w := by
  simpa only [denom_S_mul_T_ρ] using
    discPullback_eventuallyEq_smul_of_int_slash (stabilizer_ρ.mpr (by simp)) hslash

/-- If `f ∣[k] S = f`, the `n`-th disc-pullback coefficient at `i` vanishes unless
`(-1 : ℂ) ^ n = Complex.I ^ k`. -/
theorem iteratedDeriv_discPullback_I_eq_zero_of_pow_ne {k : ℤ} {f : ℍ → ℂ}
    (hslash : f ∣[k] mapGL ℝ S = f) {n : ℕ} (hn : (-1 : ℂ) ^ n ≠ Complex.I ^ k) :
    iteratedDeriv n (UpperHalfPlane.I.discPullback k f) 0 = 0 := by
  exact iteratedDeriv_eq_zero_of_eventuallyEq_smul_of_pow_ne
    (by simpa only [neg_one_mul] using discPullback_I_eventuallyEq_smul hslash) hn

/-- **Disc-pullback support at `i`.** The `n`-th coefficient of a function satisfying the
weight-`k` `S`-slash equation vanishes if `4 ∤ k - 2n`. -/
theorem iteratedDeriv_discPullback_I_eq_zero_of_not_dvd {k : ℤ} {f : ℍ → ℂ}
    (hslash : f ∣[k] mapGL ℝ S = f) {n : ℕ} (hn : ¬(4 : ℤ) ∣ k - 2 * (n : ℤ)) :
    iteratedDeriv n (UpperHalfPlane.I.discPullback k f) 0 = 0 := by
  apply iteratedDeriv_discPullback_I_eq_zero_of_pow_ne hslash
  intro heq
  have heqz : Complex.I ^ (2 * (n : ℤ)) = Complex.I ^ k := by
    rw [← heq, show (-1 : ℂ) = Complex.I ^ (2 : ℤ) by norm_num [Complex.I_sq],
      ← zpow_natCast, ← zpow_mul]
  exact hn ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp
    ((Complex.isPrimitiveRoot_I.zpow_eq_zpow_iff_intCast_eq (by norm_num) _ _).mp heqz))

/-- If `f ∣[k] (S * T) = f`, the `n`-th disc-pullback coefficient at `ρ` vanishes unless
`(((ρ : ℂ) + 1) ^ (-2 : ℤ)) ^ n = ((ρ : ℂ) + 1) ^ k`. -/
theorem iteratedDeriv_discPullback_ρ_eq_zero_of_pow_ne {k : ℤ} {f : ℍ → ℂ}
    (hslash : f ∣[k] mapGL ℝ (S * T) = f) {n : ℕ}
    (hn : (((ρ : ℂ) + 1) ^ (-2 : ℤ)) ^ n ≠ ((ρ : ℂ) + 1) ^ k) :
    iteratedDeriv n ((ρ : ℍ).discPullback k f) 0 = 0 :=
  iteratedDeriv_eq_zero_of_eventuallyEq_smul_of_pow_ne
    (discPullback_ρ_eventuallyEq_smul hslash) hn

/-- **Disc-pullback support at `ρ`.** The `n`-th coefficient of a function satisfying the
weight-`k` `(S * T)`-slash equation vanishes if `6 ∤ k + 2n`. -/
theorem iteratedDeriv_discPullback_ρ_eq_zero_of_not_dvd {k : ℤ} {f : ℍ → ℂ}
    (hslash : f ∣[k] mapGL ℝ (S * T) = f) {n : ℕ}
    (hn : ¬(6 : ℤ) ∣ k + 2 * (n : ℤ)) :
    iteratedDeriv n ((ρ : ℍ).discPullback k f) 0 = 0 := by
  apply iteratedDeriv_discPullback_ρ_eq_zero_of_pow_ne hslash
  intro heq
  have heqz : ((ρ : ℂ) + 1) ^ (-2 * (n : ℤ)) = ((ρ : ℂ) + 1) ^ k := by
    rw [← heq, ← zpow_natCast, ← zpow_mul]
  have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp
    ((isPrimitiveRoot_ρ_add_one.zpow_eq_zpow_iff_intCast_eq (by norm_num) _ _).mp heqz)
  exact hn (by simpa [neg_mul, sub_neg_eq_add] using hd)

/-- For a level-one weak form of weight `k`, the `n`-th disc-pullback coefficient at `i`
vanishes unless `4 ∣ k - 2n`. -/
theorem IsWeakForm.iteratedDeriv_discPullback_I_eq_zero_of_not_dvd {k : ℤ} {f : ℍ → ℂ}
    (hf : IsWeakForm ⊤ k f) {n : ℕ} (hn : ¬(4 : ℤ) ∣ k - 2 * (n : ℤ)) :
    iteratedDeriv n (UpperHalfPlane.I.discPullback k f) 0 = 0 :=
  _root_.TauCeti.iteratedDeriv_discPullback_I_eq_zero_of_not_dvd
    ((ModularForm.SL_slash ..).symm.trans (hf.slash_eq S (by simp))) hn

/-- For a level-one weak form of weight `k`, the `n`-th disc-pullback coefficient at `ρ`
vanishes unless `6 ∣ k + 2n`. -/
theorem IsWeakForm.iteratedDeriv_discPullback_ρ_eq_zero_of_not_dvd {k : ℤ} {f : ℍ → ℂ}
    (hf : IsWeakForm ⊤ k f) {n : ℕ} (hn : ¬(6 : ℤ) ∣ k + 2 * (n : ℤ)) :
    iteratedDeriv n ((ρ : ℍ).discPullback k f) 0 = 0 :=
  _root_.TauCeti.iteratedDeriv_discPullback_ρ_eq_zero_of_not_dvd
    ((ModularForm.SL_slash ..).symm.trans (hf.slash_eq (S * T) (by simp))) hn

/-- The complex extension of a weight-two weak form vanishes to order at least one at `i`.
This is the local numerator order required for division by `E₄² E₆ / Δ`. -/
theorem IsWeakForm.one_le_analyticOrderAt_comp_ofComplex_I
    {Γ : Subgroup SL(2, ℤ)} {f : ℍ → ℂ} (hf : IsWeakForm Γ 2 f) (hS : S ∈ Γ) :
    1 ≤ analyticOrderAt (f ∘ ofComplex) (UpperHalfPlane.I : ℂ) := by
  have hfa := UpperHalfPlane.analyticAt_comp_ofComplex hf.mdifferentiable
    UpperHalfPlane.I.im_pos
  have hfI : f UpperHalfPlane.I = 0 := ModularForm.apply_I_eq_zero_of_slash_apply_eq
    (congrFun (hf.slash_eq S hS) UpperHalfPlane.I) (by norm_num)
  rw [← Nat.cast_one, natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hfa]
  intro n hn
  have hn0 : n = 0 := Nat.eq_zero_of_lt_one hn
  subst n
  simpa only [iteratedDeriv_zero, Function.comp_apply, ofComplex_apply] using hfI

/-- The complex extension of a weight-two weak form vanishes to order at least two at `ρ`.
This is the local numerator order required for division by `E₄² E₆ / Δ`. -/
theorem IsWeakForm.two_le_analyticOrderAt_comp_ofComplex_ρ
    {Γ : Subgroup SL(2, ℤ)} {f : ℍ → ℂ} (hf : IsWeakForm Γ 2 f) (hST : S * T ∈ Γ) :
    2 ≤ analyticOrderAt (f ∘ ofComplex) (ρ : ℂ) := by
  have hfa := UpperHalfPlane.analyticAt_comp_ofComplex hf.mdifferentiable (ρ : ℍ).im_pos
  have hfρ : f ρ = 0 := ModularForm.apply_ρ_eq_zero_of_slash_apply_eq
    (congrFun (hf.slash_eq (S * T) hST) ρ) (by norm_num)
  have hD := hf.normalizedDerivOfComplex_apply_ρ_eq_zero_of_weight_two hST
  have hc : (2 * Real.pi * Complex.I : ℂ)⁻¹ ≠ 0 := by
    simp [mul_ne_zero, Real.pi_ne_zero]
  have hd : deriv (f ∘ ofComplex) (ρ : ℂ) = 0 :=
    (mul_eq_zero.mp hD).resolve_left hc
  rw [show (2 : ℕ∞) = (2 : ℕ) by rfl,
    natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hfa]
  intro n hn
  have hn01 : n = 0 ∨ n = 1 := by omega
  rcases hn01 with rfl | rfl
  · simpa only [iteratedDeriv_zero, Function.comp_apply, ofComplex_apply] using hfρ
  · simpa only [iteratedDeriv_one] using hd

end TauCeti

end
