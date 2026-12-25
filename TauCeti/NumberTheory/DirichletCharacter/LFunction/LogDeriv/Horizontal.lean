/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.LSeries.Nonvanishing
import TauCeti.NumberTheory.DirichletCharacter.LFunction.Basic
import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogDeriv.Local

/-!
# Horizontal logarithmic-derivative bounds for Dirichlet L-functions

Separation from the absolute ordinates of the nontrivial zeros bounds `L′/L` on both horizontal
edges of a Perron contour in the strip `-1 ≤ Re s ≤ 2`. A separation of order `1 / log(q(|t|+2))`
gives a bound of order `log²(q(|t|+2))`. No conjugation symmetry for the zeros of the given
character is needed.

The bound is derived from `Real.exists_norm_logDeriv_entireLFunction_le_of_separation`, which
requires `s` to be separated only from the zeros in a disc. For the use of such estimates on
contours, see Koukoulopoulos, *The Distribution of Prime Numbers*, Lemma 11.4 and the proof of
Theorem 5.1.
-/

public section

open Complex

namespace TauCeti

private theorem le_norm_sub_of_ordinate_separation {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) {s ρ : ℂ} {δ : ℝ}
    (hδt : δ ≤ |s.im|) (hρ : χ.LFunction ρ = 0)
    (hsep : ∀ z : ℂ, 0 < z.re → z.re < 1 → χ.LFunction z = 0 → δ ≤ |(|s.im| - |z.im|)|) :
    δ ≤ ‖s - ρ‖ := by
  have hdist : |s.im - ρ.im| ≤ ‖s - ρ‖ := by simpa using abs_im_le_norm (s - ρ)
  rcases eq_or_ne ρ 1 with rfl | hρ₁
  · exact hδt.trans (by simpa using hdist)
  rcases lt_or_ge 0 ρ.re with hpos | hnonpos
  · have hre : ρ.re < 1 := lt_of_not_ge fun h ↦
      χ.LFunction_ne_zero_of_one_le_re (.inr hρ₁) h hρ
    exact (hsep ρ hpos hre hρ).trans ((abs_abs_sub_abs_le_abs_sub _ _).trans hdist)
  have hgamma := ((χ.LFunction_eq_zero_iff_of_re_nonpos hχ hnonpos).mp hρ).1
  have him : ρ.im = 0 := by
    rcases χ.even_or_odd with heven | hodd
    · obtain ⟨n, rfl⟩ := (DirichletCharacter.gammaFactor_eq_zero_iff_of_even heven).mp hgamma
      simp
    · obtain ⟨n, hn⟩ := (DirichletCharacter.gammaFactor_eq_zero_iff_of_odd hodd).mp hgamma
      simpa using congrArg Complex.im hn
  exact hδt.trans (by simpa [him] using hdist)

/-- For primitive nonprincipal `χ` modulo `q`, on `-1 ≤ Re s ≤ 2` suppose `|Im s| ≥ δ > 0`
and the absolute ordinate of every nontrivial zero differs from `|Im s|` by at least `δ`.
Then `L(s,χ)` is nonzero and `‖L′/L(s,χ)‖ ≤ C (1 + δ⁻¹) log(q (|Im s| + 2))` for an absolute
constant `C`. -/
theorem exists_norm_logDeriv_LFunction_le_of_ordinate_separation :
    ∃ C : ℝ, 0 < C ∧ ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → χ ≠ 1 → ∀ {s : ℂ} {δ : ℝ},
      -1 ≤ s.re → s.re ≤ 2 → 0 < δ → δ ≤ |s.im| →
      (∀ ρ : ℂ, 0 < ρ.re → ρ.re < 1 → χ.LFunction ρ = 0 → δ ≤ |(|s.im| - |ρ.im|)|) →
      χ.LFunction s ≠ 0 ∧
        ‖logDeriv χ.LFunction s‖ ≤ C * (1 + δ⁻¹) * Real.log (q * (|s.im| + 2)) := by
  obtain ⟨C, hC₀, hC⟩ :=
    Real.exists_norm_logDeriv_entireLFunction_le_of_separation 2 (r := 3) (r' := 4) (by norm_num)
  refine ⟨C, hC₀, fun {q} _ χ hχ hne {s δ} hs₁ hs₂ hδ hδt hsep ↦ ?_⟩
  let c : ℂ := 2 + s.im * I
  have hc : c.re = 2 := by simp [c]
  have hcim : c.im = s.im := by simp [c]
  have hs : ‖s - c‖ ≤ 3 := by
    rw [← dist_eq_norm, Complex.dist_of_im_eq hcim.symm, hc, Real.dist_eq,
      abs_of_nonpos (sub_nonpos.mpr hs₂)]
    linarith
  simpa only [χ.entireLFunction_of_ne_one hne, hcim] using hC χ hc hs hδ fun ρ _ hρ ↦
    le_norm_sub_of_ordinate_separation χ hχ hδt (χ.entireLFunction_of_ne_one hne ▸ hρ) hsep

end TauCeti
