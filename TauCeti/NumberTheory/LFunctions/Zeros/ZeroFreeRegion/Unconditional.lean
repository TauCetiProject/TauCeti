/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Meromorphic.Order
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import TauCeti.Analysis.SpecialFunctions.Log.GrowthScale
import TauCeti.NumberTheory.DirichletCharacter.LFunction.DerivBound
import TauCeti.NumberTheory.DirichletCharacter.LFunction.Primitive
import TauCeti.NumberTheory.LFunctions.Zeros.ZeroFreeRegion.Dirichlet
import TauCeti.NumberTheory.LSeries.Quadratic.LandauSiegel

/-!
# The Dirichlet zero-free region without exceptional zeros

The classical zero-free region for Dirichlet L-functions admits only real quadratic zeros.
Uniform Landau–Siegel exclusion rules these out at a smaller absolute width. One consequence
is a common zero-free strip for all primitive characters whose moduli and zero heights are
bounded by the same parameter.
-/

public section

namespace TauCeti.LFunctions

/-- At some absolute positive width, the closed classical Dirichlet region contains no zeros.
Zeros are measured by meromorphic order, so this includes principal characters and their pole
at one. The width is the minimum of the classical width and half the Landau–Siegel gap. -/
theorem dirichletLFunction_zeroFreeRegion_unconditional :
    ∃ c : ℝ, 0 < c ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (ρ : ℂ),
      1 - c / Real.log (q * (|ρ.im| + 3)) ≤ ρ.re →
      meromorphicOrderAt χ.LFunction ρ ≤ 0 := by
  obtain ⟨a, ha, -, hclassical⟩ := dirichletLFunction_zeroFreeRegion
  obtain ⟨b, hb, hlandau⟩ := exists_pos_le_one_sub_mul_log_of_LFunction_eq_zero
  let c := min a (b / 2)
  refine ⟨c, by positivity, fun q _ χ ρ hre ↦ le_of_not_gt fun hord ↦ ?_⟩
  have hq : (1 : ℝ) ≤ q := Nat.one_le_cast.mpr NeZero.one_le
  let L := Real.log (q * (|ρ.im| + 3))
  have hL : 0 < L := zero_lt_one.trans_le (Real.one_le_log_mul_add_three hq (abs_nonneg _))
  have hregion : 1 - a / L ≤ ρ.re :=
    (sub_le_sub_left (div_le_div_of_nonneg_right (min_le_left _ _) hL.le) 1).trans hre
  obtain ⟨him, hsq, hχ, -⟩ := (hclassical q χ).1 ρ hregion hord
  have hρ : (ρ.re : ℂ) = ρ := Complex.ext (by simp) (by simp [him])
  have hzero : χ.LFunction (ρ.re : ℂ) = 0 := by
    rw [hρ]
    exact (χ.meromorphicOrderAt_LFunction_pos_iff.mp hord).1
  have hgap := hlandau q χ (MulChar.isQuadratic_iff_sq_eq_one.mpr hsq) hχ ρ.re hzero
  have hlogq : 0 < Real.log q := zero_lt_one.trans (χ.one_lt_log_level_of_ne_one hχ)
  have hlog : Real.log q ≤ L :=
    Real.log_le_log (by positivity) (by nlinarith [abs_nonneg ρ.im])
  have hwidth : c / L ≤ (b / 2) / Real.log q :=
    (div_le_div_of_nonneg_right (min_le_right _ _) hL.le).trans
      (div_le_div_of_nonneg_left (by positivity) hlogq hlog)
  have hstrict : (b / 2) / Real.log q < b / Real.log q :=
    div_lt_div_of_pos_right (by linarith) hlogq
  have hsep := (div_le_iff₀ hlogq).2 hgap
  linarith

/-- **Bounded-height Landau–Page theorem.** For `T ≥ 2` one absolute width `c / log T` works
simultaneously for all primitive Dirichlet characters of modulus at most `T` and all zeros of
height at most `T`. The principal primitive character has modulus one, where Mathlib's
assigned value of the zeta function at the pole is nonzero. -/
theorem landau_page_bounded_height :
    ∃ c : ℝ, 0 < c ∧ ∀ T : ℝ, 2 ≤ T → ∀ (q : ℕ) [NeZero q], (q : ℝ) ≤ T →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive → ∀ ρ : ℂ,
        χ.LFunction ρ = 0 → |ρ.im| ≤ T → ρ.re ≤ 1 - c / Real.log T := by
  obtain ⟨c, hc, hregion⟩ := dirichletLFunction_zeroFreeRegion_unconditional
  refine ⟨c / 6, by positivity, fun T hT q _ hq χ hχ ρ hz him ↦ ?_⟩
  have hord : 0 < meromorphicOrderAt χ.LFunction ρ := by
    refine χ.meromorphicOrderAt_LFunction_pos_iff.mpr ⟨hz, ?_⟩
    by_contra! h
    obtain ⟨rfl, rfl⟩ := h
    have hq₁ : q = 1 := hχ.symm.trans DirichletCharacter.conductor_one
    rw [DirichletCharacter.LFunction_eq_riemannZeta_of_eq_one hq₁] at hz
    exact riemannZeta_one_ne_zero hz
  have hTpos : 0 < T := by linarith
  have hlogT : 0 < Real.log T := Real.log_pos (by linarith)
  have hscale := Real.log_mul_add_three_le_two_mul_add_two hlogT.le
    (Nat.cast_pos.mpr (NeZero.pos q)) (by rwa [Real.exp_log hTpos])
    (abs_nonneg ρ.im) (by rwa [Real.exp_log hTpos])
  have hlog₂ : Real.log 2 ≤ Real.log T := Real.log_le_log (by norm_num) hT
  have hL : 0 < Real.log (q * (|ρ.im| + 3)) :=
    zero_lt_one.trans_le (Real.one_le_log_mul_add_three
      (Nat.one_le_cast.mpr NeZero.one_le) (abs_nonneg _))
  have hwidth : c / 6 / Real.log T ≤ c / Real.log (q * (|ρ.im| + 3)) := by
    rw [div_le_div_iff₀ hlogT hL]
    have hbound : Real.log (q * (|ρ.im| + 3)) ≤ 6 * Real.log T := by
      linarith [Real.log_two_gt_d9]
    nlinarith [mul_le_mul_of_nonneg_left hbound hc.le]
  by_contra! hre
  exact (not_lt_of_ge (hregion q χ ρ (by linarith))) hord

end TauCeti.LFunctions
