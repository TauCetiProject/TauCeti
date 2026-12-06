/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LSeries.SummatoryMellin
public import TauCeti.Order.Northcott.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Order.Filter.AtTopBot.Monoid

/-!
# Logarithmic summatory functions and finite changes

Standard reductions for Dirichlet summatory functions, as in Delange, Généralisation du
théorème de Ikehara, p. 213 and §5.2.1.
-/

public section

open Filter Set
open scoped Topology

namespace TauCeti.LSeries

/-- The logarithmic summatory function of nonnegative coefficients is nonnegative and
nondecreasing, starts at the coefficient at one, and has Laplace transform `F(s) / s`. -/
theorem logSummatory_hasLaplace {c : ℕ → ℝ} {F : ℂ → ℂ} {s : ℂ}
    (hc : ∀ n, 0 ≤ c n) (hs : 0 < s.re)
    (hF : LSeriesHasSum (fun n ↦ (c n : ℂ)) s (F s)) :
    HasLaplace (fun t ↦ Complex.ofReal (logSummatory c t)) s (F s / s) ∧
      (∀ t ∈ Ici (0 : ℝ), 0 ≤ logSummatory c t) ∧
      MonotoneOn (logSummatory c) (Ici 0) ∧ logSummatory c 0 = c 1 :=
  ⟨hasLaplace_logSummatory_ofReal hs hF, fun t _ ↦ logSummatory_nonneg (fun n _ ↦ hc n) t,
    (logSummatory_mono fun n _ ↦ hc n).monotoneOn _, logSummatory_apply_zero c⟩

/-- Finitely many coefficient changes preserve a summatory asymptotic with a denominator
tending to infinity. -/
theorem tendsto_summatory_div_of_eventuallyEq {c d : ℕ → ℝ} {D : ℝ → ℝ} {C : ℝ}
    (hD : Tendsto D atTop atTop) (hcd : c =ᶠ[cofinite] d)
    (hc : Tendsto (fun X ↦ summatory id c X / D X) atTop (𝓝 C)) :
    Tendsto (fun X ↦ summatory id d X / D X) atTop (𝓝 C) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (Nat.cofinite_eq_atTop ▸ hcd)
  let u := Finset.range N
  let K := ∑ i ∈ u, (d i - c i)
  have he : ∀ᶠ X in atTop, summatory id d X - summatory id c X = K :=
    eventually_summatory_sub_eq id d c u fun i hi ↦ (hN i (by simpa [u] using hi)).symm
  have hK : Tendsto (fun X ↦ K / D X) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hD
  have hlim : Tendsto (fun X ↦ summatory id c X / D X + K / D X) atTop (𝓝 C) := by
    simpa only [add_zero] using hc.add hK
  apply hlim.congr'
  filter_upwards [he] with X hX
  rw [← add_div, ← hX, add_comm, sub_add_cancel]

/-- Finite changes of Dirichlet coefficients preserve the leading power-log asymptotic. -/
theorem finiteChange_asymptotic {c d : ℕ → ℝ} {a C : ℝ} {k : ℕ}
    (ha : 0 < a) (hcd : c =ᶠ[cofinite] d)
    (hc : Tendsto (fun X : ℝ ↦ summatory id (fun n ↦ if n = 0 then 0 else c n) X /
      (X ^ a * Real.log X ^ k)) atTop (𝓝 C)) :
    Tendsto (fun X : ℝ ↦ summatory id (fun n ↦ if n = 0 then 0 else d n) X /
      (X ^ a * Real.log X ^ k)) atTop (𝓝 C) := by
  have hlog : 1 ≤ᶠ[atTop] fun X : ℝ ↦ Real.log X ^ k :=
    (Real.tendsto_log_atTop.eventually_ge_atTop 1).mono fun _ h ↦ one_le_pow₀ h
  have hp := tendsto_rpow_atTop ha
  have hD : Tendsto (fun X : ℝ ↦ X ^ a * Real.log X ^ k) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [hp.eventually_ge_atTop (max b 0), hlog] with X hX hlogX
    exact ((le_max_left b 0).trans hX).trans
      (le_mul_of_one_le_right ((le_max_right b 0).trans hX) hlogX)
  exact tendsto_summatory_div_of_eventuallyEq hD
    (hcd.mono fun n h ↦ by rw [h]) hc

end TauCeti.LSeries
