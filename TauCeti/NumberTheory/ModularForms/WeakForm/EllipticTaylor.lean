/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.RootsOfUnity.TwistedDescent
public import TauCeti.Analysis.Complex.UpperHalfPlane.DiscPullback
public import TauCeti.NumberTheory.ModularForms.WeakForm.Basic
import TauCeti.Analysis.Complex.UpperHalfPlane.Rho
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.MapGL

/-!
# Disc pullbacks at the level-one elliptic points

For `z ∈ ℍ`, the weight-`k` disc pullback of `f` is
`w ↦ (1 - w) ^ (-k) • f ((z - conj z * w) / (1 - w))`.

If `f ∣[k] S = f`, its `n`-th disc-pullback coefficient at `i` vanishes unless
`4 ∣ k - 2n` (`iteratedDeriv_discPullback_I_eq_zero_of_not_dvd`). If
`f ∣[k] (S * T) = f`, its `n`-th coefficient at `ρ` vanishes unless `6 ∣ k + 2n`
(`iteratedDeriv_discPullback_ρ_eq_zero_of_not_dvd`). Both statements apply in particular to
level-one weak forms through the corresponding `IsWeakForm` theorems.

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

private theorem dvd_sub_of_primitiveRoot_zpow_eq {ζ : ℂ} {m : ℕ}
    (hζ : IsPrimitiveRoot ζ m) (hm : m ≠ 0) {a b : ℤ} (h : ζ ^ a = ζ ^ b) :
    (m : ℤ) ∣ a - b := by
  have hne := hζ.ne_zero hm
  apply (hζ.zpow_eq_one_iff_dvd _).mp
  rw [zpow_sub₀ hne, h, div_self (zpow_ne_zero _ hne)]

/-- The disc pullback at `i` transforms under `S` by the weight character. -/
theorem discPullback_I_eventuallyEq_smul {k : ℤ} {f : ℍ → ℂ}
    (hslash : f ∣[k] mapGL ℝ S = f) :
    (fun w ↦ UpperHalfPlane.I.discPullback k f (-w)) =ᶠ[𝓝 0]
      fun w ↦ Complex.I ^ k • UpperHalfPlane.I.discPullback k f w := by
  simpa only [denom_S_I,
    show Complex.I ^ (-2 : ℤ) = -1 by norm_num [Complex.I_sq], neg_one_mul] using
    discPullback_eventuallyEq_smul_of_int_slash (stabilizer_I.mpr (by simp)) hslash

/-- The disc pullback at `ρ` transforms under `S * T` by the weight character. -/
theorem discPullback_ρ_eventuallyEq_smul {k : ℤ} {f : ℍ → ℂ}
    (hslash : f ∣[k] mapGL ℝ (S * T) = f) :
    (fun w ↦ (ρ : ℍ).discPullback k f ((ρ + 1 : ℂ) ^ (-2 : ℤ) * w)) =ᶠ[𝓝 0]
      fun w ↦ (ρ + 1 : ℂ) ^ k • (ρ : ℍ).discPullback k f w := by
  simpa only [denom_S_mul_T_ρ] using
    discPullback_eventuallyEq_smul_of_int_slash (stabilizer_ρ.mpr (by simp)) hslash

/-- The `n`-th disc-pullback coefficient at `i` vanishes unless
`(-1 : ℂ) ^ n = Complex.I ^ k`. -/
theorem iteratedDeriv_discPullback_I_eq_zero_of_pow_ne {k : ℤ} {f : ℍ → ℂ}
    (hslash : f ∣[k] mapGL ℝ S = f) {n : ℕ} (hn : (-1 : ℂ) ^ n ≠ Complex.I ^ k) :
    iteratedDeriv n (UpperHalfPlane.I.discPullback k f) 0 = 0 := by
  apply iteratedDeriv_eq_zero_of_eventuallyEq_smul_of_pow_ne
    (show (fun u ↦ UpperHalfPlane.I.discPullback k f ((-1 : ℂ) * u)) =ᶠ[𝓝 0]
      fun u ↦ Complex.I ^ k • UpperHalfPlane.I.discPullback k f u by
        simpa only [neg_one_mul] using discPullback_I_eventuallyEq_smul hslash) hn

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
  have hd := dvd_sub_of_primitiveRoot_zpow_eq Complex.isPrimitiveRoot_I (by norm_num) heqz
  apply hn
  rcases hd with ⟨c, hc⟩
  exact ⟨-c, by linear_combination -hc⟩

/-- The `n`-th disc-pullback coefficient at `ρ` vanishes unless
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
  have hd := dvd_sub_of_primitiveRoot_zpow_eq isPrimitiveRoot_ρ_add_one (by norm_num) heqz
  apply hn
  rcases hd with ⟨c, hc⟩
  exact ⟨-c, by linear_combination -hc⟩

/-- For a level-one weak form of weight `k`, the `n`-th disc-pullback coefficient at `i`
vanishes unless `4 ∣ k - 2n`. -/
theorem IsWeakForm.iteratedDeriv_discPullback_I_eq_zero_of_not_dvd {k : ℤ} {f : ℍ → ℂ}
    (hf : IsWeakForm ⊤ k f) {n : ℕ} (hn : ¬(4 : ℤ) ∣ k - 2 * (n : ℤ)) :
    iteratedDeriv n (UpperHalfPlane.I.discPullback k f) 0 = 0 :=
  _root_.TauCeti.iteratedDeriv_discPullback_I_eq_zero_of_not_dvd
    (hf.slash_eq S (by simp)) hn

/-- For a level-one weak form of weight `k`, the `n`-th disc-pullback coefficient at `ρ`
vanishes unless `6 ∣ k + 2n`. -/
theorem IsWeakForm.iteratedDeriv_discPullback_ρ_eq_zero_of_not_dvd {k : ℤ} {f : ℍ → ℂ}
    (hf : IsWeakForm ⊤ k f) {n : ℕ} (hn : ¬(6 : ℤ) ∣ k + 2 * (n : ℤ)) :
    iteratedDeriv n ((ρ : ℍ).discPullback k f) 0 = 0 :=
  _root_.TauCeti.iteratedDeriv_discPullback_ρ_eq_zero_of_not_dvd
    (hf.slash_eq (S * T) (by simp)) hn

end TauCeti

end
