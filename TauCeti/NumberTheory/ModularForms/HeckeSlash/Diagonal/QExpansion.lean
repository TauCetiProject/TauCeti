/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Degeneracy
public import TauCeti.NumberTheory.ModularForms.HeckeSlash.Diagonal.Basic
import TauCeti.NumberTheory.ModularForms.Cusps.Basic
import TauCeti.NumberTheory.ModularForms.QExpansion.Order
import TauCeti.Topology.Algebra.InfiniteSum.Basic

/-!
# The `q`-expansion of a rational diagonal slash

The coprime-prime Hecke operator has, besides its upper-triangular sum, a term obtained by
slashing by the rational matrix `diag(d, 1)`. The same real matrix already defines the
level-raising degeneracy map `V_d`; this file identifies the two constructions and transfers the
existing `q ↦ q ^ d` formula for `V_d` to the rational slash action.

With the arithmetic normalization of the slash action, the unnormalised diagonal term is

`f ∣[k] diag(d, 1) = d ^ (k - 1) V_d f`.

Consequently its `n`-th Fourier coefficient is `d ^ (k - 1) a_(n / d)` when `d ∣ n`, and zero
otherwise. This is the second term in the classical recurrence
`a_n(T_p f) = a_(p n)(f) + χ(p) p ^ (k - 1) a_(n / p)(f)`; the factor `χ(p)` comes separately
from the diamond operator and is not part of the diagonal slash.

## Main results

* `TauCeti.slash_natDiagGL_d_one_eq_smul_levelRaise`: the rational diagonal slash is
  `d ^ (k - 1)` times the degeneracy map.
* `TauCeti.hasSum_slash_natDiagGL_d_one`: the expansion of the slash at any period `N`, for a
  raw `N`-periodic function.
* `TauCeti.qExpansion_coeff_eq_of_coe_eq_slash_scaleGL`: the coefficients of a modular form
  equal to `G ∣[k] diag(d, 1)` for a periodic function `G`, read off its width-`N` expansion.
* `ModularForm.qExpansion_slash_natDiagGL_d_one`: the resulting power-series identity.
* The corresponding `_coeff` lemmas give the divisibility-conditional coefficient formula.

## Provenance

The pointwise prime case corresponds to the private theorem `slash_T_p_lower_eval` in the
AINTLIB `LeanModularForms` project
([`LeanModularForms/Modularforms/QExpansionSlash.lean`](https://github.com/CBirkbeck/AINTLIB),
commit `112d12d95`, Apache-2.0, LeanModularForms contributors). No code is transcribed: the
result here is stated for every positive `d` and proved by identifying the rational matrix with
Tau Ceti's existing `scaleGL`, after which the degeneracy-map and `q`-expansion APIs supply the
formula without repeating AINTLIB's direct analytic argument.

## References

* [F. Diamond and J. Shurman, *A first course in modular forms*][diamondshurman2005],
  §5.2--5.3.
-/

public noncomputable section

open Matrix Matrix.SpecialLinearGroup UpperHalfPlane Function HeckeRing.GLn CongruenceSubgroup

open scoped MatrixGroups ModularForm Pointwise Manifold

namespace TauCeti

variable {k : ℤ} {d : ℕ}

/-- Slashing by the rational matrix `diag(d, 1)` is the same as slashing by `scaleGL d`, its
real image. In particular it rescales the argument by `d` and contributes the arithmetic
normalizing factor `d ^ (k - 1)`. -/
@[simp]
lemma slash_natDiagGL_d_one_apply [NeZero d] (k : ℤ) (f : ℍ → ℂ) (τ : ℍ) :
    (f ∣[k] (natDiagGL 2 ![d, 1] : GL (Fin 2) ℚ)) τ =
      (d : ℂ) ^ (k - 1) * f (scaleGL d • τ) := by
  rw [ModularForm.rat_slash, map_natDiagGL_d_one_eq_scaleGL, slash_scaleGL_apply]

/-- **The expansion of the rational diagonal slash at any period.** Slashing an `N`-periodic `f`
by `diag(d, 1)` spreads its expansion at period `N` along `d ℕ`, scaled by `d ^ (k - 1)`. Unlike
`ModularForm.qExpansion_slash_natDiagGL_d_one`, this needs no group containing the translate,
only the analytic hypotheses on `f`. -/
theorem hasSum_slash_natDiagGL_d_one [NeZero d] (k : ℤ) {N : ℕ} (hN : 0 < N) {f : ℍ → ℂ}
    (hfper : Periodic (f ∘ ofComplex) N) (hfhol : MDiff f) (hfbdd : IsBoundedAtImInfty f)
    (τ : ℍ) :
    HasSum (fun j : ℕ ↦ (if d ∣ j then (d : ℂ) ^ (k - 1) * (qExpansion N f).coeff (j / d)
        else 0) • Function.Periodic.qParam N (τ : ℂ) ^ j)
      ((f ∣[k] (natDiagGL 2 ![d, 1] : GL (Fin 2) ℚ)) τ) := by
  have hd : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [slash_natDiagGL_d_one_apply]
  have hs := (UpperHalfPlane.hasSum_qExpansion hN' hfper hfhol hfbdd (scaleGL d • τ)).mul_left
    ((d : ℂ) ^ (k - 1))
  rw [qParam_scaleGL_smul] at hs
  have h := (TauCeti.hasSum_ite_dvd_iff hd.ne'
    (fun m ↦ ((d : ℂ) ^ (k - 1) * (qExpansion N f).coeff (m / d)) *
      Function.Periodic.qParam N (τ : ℂ) ^ m) _).mp (hs.congr_fun fun j ↦ by
        simp [pow_mul, hd.ne', mul_assoc, smul_eq_mul])
  simpa only [ite_mul, zero_mul, smul_eq_mul] using h

/-- **The coefficients of a form given as a slash by `diag(d, 1)`.** Let `φ` be a modular form on
a group `Γ` with strict period `1`, equal to `G ∣[k] diag(d, 1)` for an `N`-periodic, holomorphic
function `G` bounded at infinity, where `d * R = N`. Then `aₘ(φ) = d ^ (k - 1) b_{R m}`, where
`bₙ` are the coefficients of the width-`N` expansion of `G`. -/
theorem qExpansion_coeff_eq_of_coe_eq_slash_scaleGL [NeZero d] {Γ : Subgroup (GL (Fin 2) ℝ)}
    {F : Type*} [FunLike F ℍ ℂ] [ModularFormClass F Γ k] (hΓ : (1 : ℝ) ∈ Γ.strictPeriods)
    {N R : ℕ} (hN : 0 < N) (hdR : d * R = N) {φ : F} {G : ℍ → ℂ}
    (hGper : Periodic (G ∘ ofComplex) N) (hGhol : MDiff G) (hGbdd : IsBoundedAtImInfty G)
    (hφ : ⇑φ = G ∣[k] scaleGL d) (m : ℕ) :
    (qExpansion 1 φ).coeff m = (d : ℂ) ^ (k - 1) * (qExpansion N G).coeff (R * m) := by
  have : NeZero N := ⟨hN.ne'⟩
  have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hNΓ : (N : ℝ) ∈ Γ.strictPeriods := by simpa using nsmul_mem hΓ N
  have hsum (τ : ℍ) := hasSum_slash_natDiagGL_d_one (d := d) k hN hGper hGhol hGbdd τ
  simp only [ModularForm.rat_slash, map_natDiagGL_d_one_eq_scaleGL, ← hφ] at hsum
  have hcoeff := qExpansion_coeff_unique hN'
    (ModularFormClass.analyticAt_cuspFunction_zero φ hN' hNΓ) hsum (N * m)
  have hNm : N * m = d * (R * m) := by rw [← hdR, mul_assoc]
  simp only [ModularFormClass.qExpansion_natCast_eq_expand φ hΓ, PowerSeries.coeff_expand,
    dvd_mul_right, ↓reduceIte, Nat.mul_div_cancel_left m hN] at hcoeff
  simp only [hNm, dvd_mul_right, ↓reduceIte, Nat.mul_div_cancel_left _ (NeZero.pos d)] at hcoeff
  exact hcoeff.symm

/-- **The rational diagonal slash is a scaled degeneracy map.** The target group hypothesis is
exactly the one needed to package `τ ↦ f (dτ)` as `V_d f`; the equality itself is pointwise and
contains no group-theoretic argument. -/
lemma slash_natDiagGL_d_one_eq_smul_levelRaise {𝒢 𝒢' : Subgroup (GL (Fin 2) ℝ)}
    [𝒢'.HasDetOne] [NeZero d]
    (hle : 𝒢' ≤ ConjAct.toConjAct (scaleGL d)⁻¹ • 𝒢) (f : ModularForm 𝒢 k) :
    ⇑f ∣[k] (natDiagGL 2 ![d, 1] : GL (Fin 2) ℚ) =
      (d : ℂ) ^ (k - 1) • ⇑(ModularForm.levelRaise d hle f) := by
  ext τ
  rw [slash_natDiagGL_d_one_apply, Pi.smul_apply, smul_eq_mul, ModularForm.levelRaise_apply]

/-- **The `q`-expansion of the rational diagonal slash.** Slashing by `diag(d, 1)` multiplies
the level-raised expansion by `d ^ (k - 1)`, so the result is
`d ^ (k - 1) • (qExpansion f).expand d`. -/
theorem _root_.ModularForm.qExpansion_slash_natDiagGL_d_one
    {𝒢 : Subgroup (GL (Fin 2) ℝ)} [NeZero d]
    (h𝒢 : (1 : ℝ) ∈ 𝒢.strictPeriods) (f : ModularForm 𝒢 k) :
    qExpansion 1 (⇑f ∣[k] (natDiagGL 2 ![d, 1] : GL (Fin 2) ℚ)) =
      (d : ℂ) ^ (k - 1) • (qExpansion 1 f).expand d (NeZero.ne d) := by
  -- the trivial group is a target group for the level raise
  have hle : (⊥ : Subgroup SL(2, ℤ)).map (mapGL ℝ) ≤ ConjAct.toConjAct (scaleGL d)⁻¹ • 𝒢 := by
    rw [Subgroup.map_bot]
    exact bot_le
  rw [slash_natDiagGL_d_one_eq_smul_levelRaise hle f,
    UpperHalfPlane.qExpansion_smul
      (ModularForm.analyticAt_cuspFunction_levelRaise (by simpa using nsmul_mem h𝒢 d) hle f),
    ModularForm.qExpansion_levelRaise h𝒢 hle]

/-- The coefficient form of `qExpansion_slash_natDiagGL_d_one`: the diagonal term contributes
`d ^ (k - 1) a_(n / d)` on indices divisible by `d`, and zero elsewhere. -/
theorem _root_.ModularForm.qExpansion_slash_natDiagGL_d_one_coeff
    {𝒢 : Subgroup (GL (Fin 2) ℝ)} [NeZero d]
    (h𝒢 : (1 : ℝ) ∈ 𝒢.strictPeriods) (f : ModularForm 𝒢 k) (n : ℕ) :
    (qExpansion 1 (⇑f ∣[k] (natDiagGL 2 ![d, 1] : GL (Fin 2) ℚ))).coeff n =
      if d ∣ n then (d : ℂ) ^ (k - 1) * (qExpansion 1 f).coeff (n / d) else 0 := by
  rw [ModularForm.qExpansion_slash_natDiagGL_d_one h𝒢 f, PowerSeries.coeff_smul,
    PowerSeries.coeff_expand]
  split_ifs <;> simp

/-- **The diagonal-slash coefficient formula at `Γ₁`.** For a form of level `M`, the period `1`
lies in the strict periods of `Γ₁(M)`, so the coefficient formula holds with no further hypothesis;
this is the form needed by the coprime Hecke recurrence. -/
theorem _root_.ModularForm.qExpansion_slash_natDiagGL_d_one_coeff_Gamma1
    (M d : ℕ) [NeZero d]
    (f : ModularForm ((Gamma1 M).map (mapGL ℝ)) k) (n : ℕ) :
    (qExpansion 1 (⇑f ∣[k] (natDiagGL 2 ![d, 1] : GL (Fin 2) ℚ))).coeff n =
      if d ∣ n then (d : ℂ) ^ (k - 1) * (qExpansion 1 f).coeff (n / d) else 0 := by
  exact ModularForm.qExpansion_slash_natDiagGL_d_one_coeff
    (one_mem_strictPeriods_Gamma1_map _) f n

end TauCeti

end
