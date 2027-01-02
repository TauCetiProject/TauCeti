/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Incompressible.StrongEnergyInequality
public import TauCeti.Analysis.PDE.Incompressible.StrongSolution
import Mathlib.MeasureTheory.Integral.Average
import TauCeti.Analysis.PDE.Incompressible.LerayExistence
import TauCeti.Analysis.PDE.Incompressible.MildSolution.Strong
import TauCeti.Analysis.PDE.Incompressible.WeakStrongUniqueness

/-!
# Eventual regularity of Leray–Hopf solutions

Let `E` have dimension three and `ν > 0`. A Leray–Hopf solution `u` of the Navier–Stokes equations
on `(0, ∞)` with no force and initial value `u₀ ∈ L²_σ(E)` that satisfies the strong energy
inequality (`TauCeti.SatisfiesStrongEnergyInequality`) is eventually a strong solution. There is a
constant `C > 0`, independent of `ν` and `u₀`, such that for every `T₀ > 0` with
`T₀ ≥ C ν⁻⁵ ‖u₀‖₂⁴` there is `t₀ ∈ (0, T₀)` such that
`u` is a strong solution on `(t₀, b)`, with initial value `u(t₀)`, for every `b`
(`TauCeti.exists_mem_Ioo_forall_isNavierStokesStrongSolution`). This is Leray's eventual
regularity theorem (Ozanski–Pooley, *Leray's fundamental work on the Navier–Stokes equations: a
modern review of "Sur le mouvement d'un liquide visqueux emplissant l'espace"*, Theorem 4.12,
p. 53, at `ν = 1` and for the solutions constructed there; the proof uses only the strong energy
inequality). The Leray–Hopf solutions on `(0, ∞)` constructed by regularization
(`TauCeti.exists_forall_isLerayHopfSolution`) satisfy the strong energy inequality, so every
initial value in `L²_σ(E)` has a Leray–Hopf solution that is eventually strong
(`TauCeti.exists_forall_isLerayHopfSolution_and_isNavierStokesStrongSolution`).

The proof follows Leray. Let `T₀ > 0`. The energy inequality gives
`2ν ∫₀^{T₀} ‖∇u‖₂² ≤ ‖u₀‖₂²`, so
`‖∇u(t₀)‖₂² ≤ ‖u₀‖₂² / (2ν T₀)` at some `t₀ ∈ (0, T₀)` with `‖u(t₀)‖₂ ≤ ‖u₀‖₂` from which the
strong energy inequality holds. Then `‖u(t₀)‖₂ ‖∇u(t₀)‖₂ ≤ ‖u₀‖₂² (2ν T₀)^{-1/2} ≤ c ν²` once
`T₀ ≥ ‖u₀‖₂⁴ / (2c² ν⁵)`, so the existence theorem for small initial values in `H¹_σ`
(`TauCeti.exists_isNavierStokesStrongSolution_of_norm_mul_sqrt_le`) gives a strong solution from
`u(t₀)` on every bounded interval, and weak–strong uniqueness
(`TauCeti.IsNavierStokesStrongSolution.ae_eq_of_isLerayHopfSolution`) identifies it with `u`.
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory Module Set Filter SolenoidalW1p
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The arithmetic of Leray's choice of the time `t₀`: if `c, ν, T₀ > 0`, `y ≥ 0`, `0 ≤ m ≤ N`,
`y (2 ν T₀) ≤ N²` and `N⁴ ≤ 2 c² ν⁵ T₀`, then `m √y ≤ c ν²`. -/
private theorem mul_sqrt_le_of_mul_le {m N y c ν T₀ : ℝ} (hm : m ≤ N) (hy : 0 ≤ y) (hc : 0 < c)
    (hν : 0 < ν) (hT₀ : 0 < T₀) (hyT : y * (2 * ν * T₀) ≤ N ^ 2)
    (hN : N ^ 4 ≤ 2 * c ^ 2 * (ν ^ 5 * T₀)) (hm₀ : 0 ≤ m := by positivity) :
    m * √y ≤ c * ν ^ 2 := by
  have h₁ : N ^ 2 * y * (2 * ν * T₀) ≤ (c * ν ^ 2) ^ 2 * (2 * ν * T₀) := by
    calc _ = N ^ 2 * (y * (2 * ν * T₀)) := by ring
      _ ≤ N ^ 2 * N ^ 2 := mul_le_mul_of_nonneg_left hyT (sq_nonneg _)
      _ ≤ (c * ν ^ 2) ^ 2 * (2 * ν * T₀) := by linarith
  have h₂ := le_of_mul_le_mul_right h₁ (by positivity)
  have h₃ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hm₀ hm 2) hy
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  rw [mul_pow, Real.sq_sqrt hy]
  exact h₃.trans h₂

variable (E) in
/-- **Eventual regularity of Leray–Hopf solutions.** Let `E` have dimension three. There is a
constant `C > 0`, independent of `ν` and `u₀`, with the following property. Let `ν > 0` and let `u`
be a Leray–Hopf solution with no force and initial value `u₀ ∈ L²_σ(E)` on `(0, b)` for every
`b`, which satisfies the strong energy inequality there. If `T₀ > 0` and `C ‖u₀‖₂⁴ ≤ ν⁵ T₀`, then
there is `t₀ ∈ (0, T₀)` such that `u` is a strong solution with initial value `u(t₀)` on `(t₀, b)`
for every `b`. (Ozanski–Pooley, Theorem 4.12, p. 53, at `ν = 1`.) -/
theorem exists_mem_Ioo_forall_isNavierStokesStrongSolution (hE : finrank ℝ E = 3) :
    ∃ C, 0 < C ∧ ∀ ⦃ν : ℝ⦄, 0 < ν →
      ∀ (u₀ : (solenoidalLp E 2 (volume : Measure E)).toSubmodule)
        (u : ℝ → SolenoidalW1p E 2 (volume : Measure E)),
      (∀ b, IsLerayHopfSolution ν 0 u₀ 0 b u) →
      (∀ b, SatisfiesStrongEnergyInequality ν 0 u₀ 0 b u) →
      ∀ T₀ : ℝ, 0 < T₀ → C * ‖u₀‖ ^ 4 ≤ ν ^ 5 * T₀ →
      ∃ t₀ ∈ Ioo 0 T₀, ∀ b,
        IsNavierStokesStrongSolution ν 0 (toLpL E 2 volume (u t₀)) t₀ b u := by
  obtain ⟨c, hc, h⟩ := exists_isNavierStokesStrongSolution_of_norm_mul_sqrt_le E hE
  refine ⟨(2 * c ^ 2)⁻¹, by positivity, fun ν hν u₀ u hu hS T₀ hT₀ hsmall ↦ ?_⟩
  rw [inv_mul_le_iff₀ (by positivity)] at hsmall
  have hLH := hu T₀
  -- Almost every `t ∈ (0, T₀)` has `‖u(t)‖₂ ≤ ‖u₀‖₂`, and `u` is a Leray–Hopf solution with initial
  -- value `u(t)` on `(t, T₀ + n)` for every `n`.
  have hgood : ∀ᵐ t ∂volume.restrict (Ioo 0 T₀), t ∈ Ioo 0 T₀ ∧
      ‖toLpL E 2 volume (u t)‖ ≤ ‖u₀‖ ∧
      ∀ n : ℕ, IsLerayHopfSolution ν 0 (toLpL E 2 volume (u t)) t (T₀ + n) u := by
    have h₀ := hLH.ae_norm_le_add_integral hν.le integrableOn_zero
    have hn (n : ℕ) := ae_restrict_of_ae_restrict_of_subset
      (Ioo_subset_Ioo_right (le_add_of_nonneg_right (Nat.cast_nonneg n)))
      ((hS (T₀ + n)).ae_isLerayHopfSolution (hu _).toIsNavierStokesWeakSolution integrableOn_zero)
    simp only [Pi.zero_apply, norm_zero, intervalIntegral.integral_zero, add_zero] at h₀
    filter_upwards [ae_restrict_mem measurableSet_Ioo, h₀, ae_all_iff.2 hn] with t ht h₁ h₂
    exact ⟨ht, h₁, h₂⟩
  -- Choose such a `t₀` at which `‖∇u(t₀)‖₂²` is at most its average over `(0, T₀)`.
  obtain ⟨t₀, ht₀N, ht₀⟩ := exists_notMem_null_le_average
    (Measure.restrict_eq_zero.not.2 (by simp [hT₀])) hLH.memLp.integrable_gradientForm_self
    (ae_iff.1 hgood)
  obtain ⟨ht₀I, hnorm, hLHt⟩ := of_not_not ht₀N
  set y := gradientForm volume (u t₀) (u t₀)
  have hy : 0 ≤ y := gradientForm_self_nonneg _
  -- The energy inequality bounds `2 ν T₀ ‖∇u(t₀)‖₂²` by `‖u₀‖₂²`.
  have hint := hLH.two_mul_integral_gradientForm_le_sq hν.le integrableOn_zero
    ⟨hT₀.le, le_rfl⟩
  simp only [Pi.zero_apply, norm_zero, intervalIntegral.integral_of_le hT₀.le,
    integral_Ioc_eq_integral_Ioo, integral_zero, add_zero] at hint
  rw [setAverage_eq, Real.volume_real_Ioo_of_le hT₀.le, sub_zero, smul_eq_mul,
    le_inv_mul_iff₀ hT₀] at ht₀
  have hyT : y * (2 * ν * T₀) ≤ ‖u₀‖ ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left ht₀ (by positivity : (0 : ℝ) ≤ 2 * ν)]
  -- Hence `‖u(t₀)‖₂ ‖∇u(t₀)‖₂ ≤ c ν²`.
  have hprod := mul_sqrt_le_of_mul_le
    (m := ‖(toLpL E 2 volume (u t₀) : Lp E 2 (volume : Measure E))‖) hnorm hy hc hν hT₀ hyT hsmall
  -- The strong solution from `u(t₀)` agrees with `u` on `(t₀, T₀ + n)` for every `n`.
  refine ⟨t₀, ht₀I, fun b ↦ ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_ge (b - T₀)
  have hlt : t₀ < T₀ + n := ht₀I.2.trans_le (le_add_of_nonneg_right (Nat.cast_nonneg n))
  obtain ⟨v, hv⟩ := h hν (u t₀) hprod (T₀ + n - t₀) (sub_pos.2 hlt)
  have hv' : IsNavierStokesStrongSolution ν 0 (toLpL E 2 volume (u t₀)) t₀ (T₀ + n)
      fun t ↦ v (t - t₀) := by
    simpa only [zero_add, sub_add_cancel, Pi.zero_def] using hv.comp_sub_right t₀
  exact ((hv'.congr_ae hlt
    (hv'.ae_eq_of_isLerayHopfSolution hE hν (hLHt n) integrableOn_zero).symm).mono
    (by linarith))

variable (E) in
/-- **Eventually strong Leray–Hopf solutions.** Let `E` have dimension three. There is a constant
`C > 0`, independent of `ν` and `u₀`, such that for `ν > 0` and `u₀ ∈ L²_σ(E)` there is a
Leray–Hopf solution `u` with no force and initial value `u₀` on `(0, b)` for every `b` with the
following property: if `T₀ > 0` and `C ‖u₀‖₂⁴ ≤ ν⁵ T₀`, then there is `t₀ ∈ (0, T₀)` such that
`u` is a strong solution with initial value `u(t₀)` on `(t₀, b)` for every `b`. The solution is the
one constructed by regularization (`TauCeti.exists_forall_isLerayHopfSolution`), which satisfies
the strong energy inequality, so this is
`TauCeti.exists_mem_Ioo_forall_isNavierStokesStrongSolution`. -/
theorem exists_forall_isLerayHopfSolution_and_isNavierStokesStrongSolution
    (hE : finrank ℝ E = 3) :
    ∃ C, 0 < C ∧ ∀ ⦃ν : ℝ⦄, 0 < ν → ∀ u₀ : (solenoidalLp E 2 (volume : Measure E)).toSubmodule,
      ∃ u : ℝ → SolenoidalW1p E 2 (volume : Measure E),
        (∀ b, IsLerayHopfSolution ν 0 u₀ 0 b u) ∧
        ∀ T₀ : ℝ, 0 < T₀ → C * ‖u₀‖ ^ 4 ≤ ν ^ 5 * T₀ →
          ∃ t₀ ∈ Ioo 0 T₀, ∀ b,
            IsNavierStokesStrongSolution ν 0 (toLpL E 2 volume (u t₀)) t₀ b u := by
  obtain ⟨C, hC, h⟩ := exists_mem_Ioo_forall_isNavierStokesStrongSolution E hE
  refine ⟨C, hC, fun ν hν u₀ ↦ ?_⟩
  obtain ⟨u, hu⟩ := exists_forall_isLerayHopfSolution (a := 0) (by simp [hE]) hν
    (fun _ ↦ MemLp.zero) u₀
  exact ⟨u, fun b ↦ (hu b).1, h hν u₀ u (fun b ↦ (hu b).1) fun b ↦ (hu b).2⟩

end TauCeti
