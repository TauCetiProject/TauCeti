/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.DirichletCharacter.LFunction.Basic
import TauCeti.Analysis.SpecialFunctions.Log.GrowthScale
import TauCeti.Analysis.SpecialFunctions.Log.TwoAdd
import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogDeriv.CoefficientBound
import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogDeriv.Local
import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogDeriv.Repulsion
import TauCeti.NumberTheory.DirichletCharacter.LFunction.Principal
import TauCeti.NumberTheory.LFunctions.Zeros.ZeroFreeRegion.Dirichlet

/-!
# Deuring–Heilbronn repulsion for Dirichlet L-functions

A real zero close to `1` pushes the other zeros of the Dirichlet L-functions at the same
modulus away from the line `Re s = 1`. The width is uniform at every height and retains its
logarithmic dependence on the distance of the real zero from `1`. This is the repulsion input
in Linnik's proof of a relative prime-counting estimate.

The single-modulus repulsion is due to Knapowski (*On Linnik's theorem concerning exceptional
L-zeros*, 1962). The proof uses the four-character Taylor and power-sum argument of Levent
Alpöge's [formalization of Dirichlet GRH][alpoege], via
`DirichletCharacter.one_sub_re_ge_of_exceptional_zero_of_taylor_bounds`.

[alpoege]: https://github.com/leanprover-community/riemann-hypothesis/tree/40e56bab026552e089d7afcfeff08d2defb9c005
-/

public section

open DirichletCharacter Real
open Complex (I)

namespace TauCeti.LFunctions

-- Instantiate the power-sum argument with the same divisor and Taylor budget at both centres.
private theorem exists_repulsion_scale_of_quadratic :
    ∃ K : ℝ, 0 < K ∧ ∀ {q : ℕ} [NeZero q] (χ ψ : DirichletCharacter ℂ q),
      ψ ≠ 1 → ψ.IsQuadratic → ∀ {β : ℝ} {ρ : ℂ},
      0 ≤ β → ψ.entireLFunction β = 0 → 1 / 2 ≤ ρ.re → χ.entireLFunction ρ = 0 →
      (χ = ψ → ρ = (β : ℂ) → 1 < analyticOrderAt χ.entireLFunction ρ) →
      ∀ {L : ℝ}, log (q * (|ρ.im| + 2)) ≤ L →
        log (1 / (K * L * (1 - β))) / (K * L) ≤ 1 - ρ.re := by
  classical
  obtain ⟨D, hD⟩ := exists_sum_divisor_entireLFunction_le 2 3
  obtain ⟨E, hE⟩ := exists_norm_negLogDerivTaylorCoeff_sub_pole_add_divisor_le_log
    (σ := 2) (a := 2) (b := 3) (by norm_num) (by norm_num) (by norm_num)
  let A := max 1 (max D E)
  have hA : 1 ≤ A := le_max_left ..
  let K := 2016 * (8 * A + 4)
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨K, hK, fun {q} _ χ ψ hψ hquad {β ρ} hβ hβz hρ hρz hm {L} hL ↦ ?_⟩
  have hq : (1 : ℝ) ≤ q := Nat.one_le_cast.mpr NeZero.one_le
  have hlog {t : ℝ} (ht : |t| ≤ |ρ.im|) : log (q * (|t| + 2)) ≤ L :=
    (log_le_log (by positivity) (by gcongr)).trans hL
  have hlog₂ : log 2 ≤ L := (log_le_log two_pos (by nlinarith [abs_nonneg ρ.im])).trans hL
  have hLhalf : 1 / 2 ≤ L := (by simpa using one_half_le_log_two_add (r := 0) le_rfl :
    1 / 2 ≤ log 2).trans hlog₂
  -- Absorb the additive 2 in the power-sum constant without changing the logarithmic scale.
  let B := (A + 1 / 2) * L - 1 / 4
  have hAL : A * L ≤ B := by dsimp [B]; linarith
  have hre {z : ℂ} (hz : z = 2 ∨ z = 2 + (ρ.im : ℂ) * I) : z.re = 2 := by
    rcases hz with rfl | rfl <;> simp
  have hB {z : ℂ} (hz : z = 2 ∨ z = 2 + (ρ.im : ℂ) * I) {C : ℝ} (hC : C ≤ max D E) :
      C * log (q * (|z.im| + 2)) ≤ B := by
    have ht : |z.im| ≤ |ρ.im| := by rcases hz with rfl | rfl <;> simp
    calc
      _ ≤ A * log (q * (|z.im| + 2)) := mul_le_mul_of_nonneg_right (hC.trans (le_max_right ..))
        (log_nonneg (by nlinarith [abs_nonneg z.im]))
      _ ≤ A * L := mul_le_mul_of_nonneg_left (hlog ht) (zero_le_one.trans hA)
      _ ≤ B := hAL
  have h := χ.one_sub_re_ge_of_exceptional_zero_of_taylor_bounds ψ hψ hquad hβ hβz hρ hρz hm
    (B := B)
    (fun φ _ hz ↦ (hD φ (hre (hz.imp And.left And.left))).trans
      (hB (hz.imp And.left And.left) (le_max_left D E)))
    (fun φ z hz k ↦ by
      have hz' := hz.imp And.left And.left
      simpa only [ite_div, one_div, zero_div, inv_pow, ← div_eq_mul_inv] using
        (hE φ (hre hz') k).trans
          (div_le_div_of_nonneg_right (hB hz' (le_max_right D E)) (by positivity)))
  have hscale : 2016 * (8 * B + 2) = K * L := by dsimp [K, B]; ring
  simpa only [hscale] using h

-- A positive repulsion term puts `β` in the classical near-one region, where the zero is simple
-- and its character is nonprincipal and quadratic.
private theorem pos_and_quadratic_and_simple_of_mul_lt {d c : ℝ} (hd : d ≤ log 3 / 2)
    (hc : c ≤ d / 2) {q : ℕ} [NeZero q] {ψ : DirichletCharacter ℂ q}
    (hregion : ∀ ρ : ℂ, 1 - d / log (q * (|ρ.im| + 3)) ≤ ρ.re →
      0 < meromorphicOrderAt ψ.LFunction ρ →
        ρ.im = 0 ∧ ψ ^ 2 = 1 ∧ meromorphicOrderAt ψ.LFunction ρ = 1)
    {β L : ℝ} (hβ : 0 < meromorphicOrderAt ψ.LFunction (β : ℂ)) (hδ : 0 < 1 - β)
    (hL : log ((q : ℝ) * 2) ≤ L) (hgap : (1 - β) * L < c) :
    0 < β ∧ ψ ≠ 1 ∧ ψ.IsQuadratic ∧ meromorphicOrderAt ψ.LFunction (β : ℂ) = 1 := by
  have hq : (1 : ℝ) ≤ q := Nat.one_le_cast.mpr NeZero.one_le
  have h₃₂ : log ((q : ℝ) * 3) ≤ 2 * log ((q : ℝ) * 2) := by
    convert log_mul_two_mul_add_le hq (r := 1) (c := 1) (by norm_num) le_rfl using 3 <;> norm_num
  have h₃ : log 3 ≤ log ((q : ℝ) * 3) := log_le_log (by norm_num) (by linarith)
  have hlog₀ := (log_pos (by norm_num : (1 : ℝ) < 3)).trans_le h₃
  have hnear : 1 - d / log ((q : ℝ) * 3) ≤ β := by
    rw [sub_le_comm, le_div_iff₀ hlog₀]
    have hlog := h₃₂.trans (mul_le_mul_of_nonneg_left hL (by norm_num))
    linarith only [mul_le_mul_of_nonneg_left hlog hδ.le, hgap, hc]
  have hβ₀ : 0 < β := by
    linarith only [hnear, (div_le_iff₀ hlog₀).mpr (by linarith only [hd, h₃] : d ≤ 1 / 2 * _)]
  obtain ⟨_, hsq, hsimple⟩ := hregion (β : ℂ) (by simpa using hnear) hβ
  exact ⟨hβ₀, ψ.ne_one_of_meromorphicOrderAt_LFunction_pos_ofReal hβ₀ hβ,
    MulChar.isQuadratic_iff_sq_eq_one.mpr hsq, hsimple⟩

-- Shrinking the constant to `c ≤ K⁻¹` turns the power-sum bound into the stated scale.
private theorem mul_log_div_le_of_le_inv {K L c δ x : ℝ} (hK : 0 < K) (hL : 0 < L)
    (hc : 0 < c) (hcK : c ≤ K⁻¹) (hδ : 0 < δ) (hx : 0 ≤ x)
    (h : log (1 / (K * L * δ)) / (K * L) ≤ x) : c * log (c / (δ * L)) / L ≤ x := by
  have hcKL : c * (K * L) ≤ L := by
    simpa [← mul_assoc, hK.ne'] using mul_le_mul_of_nonneg_right hcK (mul_nonneg hK.le hL.le)
  have hlogle : log (c / (δ * L)) ≤ log (1 / (K * L * δ)) := by
    refine log_le_log (by positivity) ((div_le_div_iff₀ (by positivity) (by positivity)).2 ?_)
    convert mul_le_mul_of_nonneg_right hcKL hδ.le using 1 <;> ring
  rw [div_le_iff₀ hL]
  calc
    _ ≤ c * log (1 / (K * L * δ)) := mul_le_mul_of_nonneg_left hlogle hc.le
    _ ≤ c * (x * (K * L)) := mul_le_mul_of_nonneg_left ((div_le_iff₀ (mul_pos hK hL)).mp h) hc.le
    _ = x * (c * (K * L)) := by ring
    _ ≤ x * L := mul_le_mul_of_nonneg_left hcKL hx

/-- **Deuring–Heilbronn repulsion.** There is an absolute `c > 0` such that a real zero `β`
of `L(·, ψ)` repels every zero `ρ` of `L(·, χ)` with `1 / 2 ≤ ρ.re`, for characters at the same
level `q`. At any scale `L ≥ log(q (|ρ.im| + 2))` the repulsion bound is
`c * log(c / ((1 - β) * L)) / L ≤ 1 - ρ.re`. The real zero itself may be tested only if it is
multiple. Poles do not count as zeros. If the bound is positive, the classical zero-free
region already forces `ψ` to be quadratic. -/
theorem deuring_heilbronn_repulsion :
    ∃ c : ℝ, 0 < c ∧ ∀ {q : ℕ} [NeZero q] (χ ψ : DirichletCharacter ℂ q) {β : ℝ} {ρ : ℂ},
      0 < meromorphicOrderAt ψ.LFunction (β : ℂ) → 0 < meromorphicOrderAt χ.LFunction ρ →
      1 / 2 ≤ ρ.re → (χ = ψ → ρ = (β : ℂ) → 1 < meromorphicOrderAt χ.LFunction ρ) →
      ∀ {L : ℝ}, log (q * (|ρ.im| + 2)) ≤ L →
        c * log (c / ((1 - β) * L)) / L ≤ 1 - ρ.re := by
  obtain ⟨K, hK, hrep⟩ := exists_repulsion_scale_of_quadratic
  obtain ⟨d, hd, hdsmall, hregion⟩ := dirichletLFunction_zeroFreeRegion
  let c := min (d / 2) K⁻¹
  have hc : 0 < c := lt_min (by positivity) (inv_pos.mpr hK)
  refine ⟨c, hc, fun {q} _ χ ψ {β ρ} hβ hρ hρ₀ hm {L} hL ↦ ?_⟩
  obtain ⟨hβz, hβreg⟩ := ψ.meromorphicOrderAt_LFunction_pos_iff.mp hβ
  obtain ⟨hρz, hρreg⟩ := χ.meromorphicOrderAt_LFunction_pos_iff.mp hρ
  have hδ : 0 < 1 - β := by simpa using sub_pos.mpr (ψ.re_lt_one_of_LFunction_eq_zero hβreg hβz)
  have hx : 0 ≤ 1 - ρ.re := sub_nonneg.mpr (χ.re_lt_one_of_LFunction_eq_zero hρreg hρz).le
  have hq : (1 : ℝ) ≤ q := Nat.one_le_cast.mpr NeZero.one_le
  have h₂ : log ((q : ℝ) * 2) ≤ L := hL.trans' <| log_le_log (by positivity) <|
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (abs_nonneg ρ.im)) (Nat.cast_nonneg q)
  have hL₀ : 0 < L := (log_pos (by linarith : 1 < (q : ℝ) * 2)).trans_le h₂
  by_cases hgap : c ≤ (1 - β) * L
  · refine (div_nonpos_of_nonpos_of_nonneg ?_ hL₀.le).trans hx
    exact mul_nonpos_of_nonneg_of_nonpos hc.le <|
      log_nonpos (by positivity) ((div_le_one (by positivity)).mpr hgap)
  obtain ⟨hβ₀, hψ, hquad, hsimple⟩ := pos_and_quadratic_and_simple_of_mul_lt hdsmall
    (min_le_left _ _) (hregion q ψ).1 hβ hδ h₂ (lt_of_not_ge hgap)
  have hρe : χ.entireLFunction ρ = 0 := by
    obtain rfl | hχ := eq_or_ne χ 1
    · simp [entireLFunction_one_apply (hρreg.resolve_right (not_ne_iff.mpr rfl)), hρz]
    · simpa only [entireLFunction_of_ne_one hχ] using hρz
  -- The multiplicity guard is vacuous here: `β` is a simple zero of `L(·, ψ)`.
  refine mul_log_div_le_of_le_inv hK hL₀ hc (min_le_right _ _) hδ hx <|
    hrep χ ψ hψ hquad hβ₀.le (by simpa only [entireLFunction_of_ne_one hψ] using hβz) hρ₀ hρe
      (fun hχ hρβ ↦ (ne_of_gt (hm hχ hρβ) (by rw [hχ, hρβ]; exact hsimple)).elim) hL

end TauCeti.LFunctions
