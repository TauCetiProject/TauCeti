/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Order.Northcott.Basic
public import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Summatory functions with dominated coefficient changes

A coefficientwise majorant bounds the difference of two inclusive summatory functions.
Consequently, a majorant of size `O(X^a (log X)^l)` gives a negligible change at scale
`X^a (log X)^k` for `l < k`. This comparison allows signed coefficients and requires no
analytic assumptions on their Dirichlet series. It applies to any natural-valued Northcott
height, including the identity height on natural numbers.
-/

public section

open Filter Asymptotics
open scoped Topology

namespace TauCeti

variable {ι E : Type*} [SeminormedAddCommGroup E] (N : ι → ℕ) [Northcott N]

/-- A coefficientwise majorant bounds the difference of the corresponding summatory functions.
The majorant is real-valued; the two weights may take values in any seminormed additive group. -/
theorem norm_summatory_sub_le {c d : ι → E} {b : ι → ℝ}
    (h : ∀ i, ‖d i - c i‖ ≤ b i) (X : ℝ) :
    ‖summatory N d X - summatory N c X‖ ≤ summatory N b X := by
  rw [← summatory_sub, summatory_apply, summatory_apply]
  exact norm_sum_le_of_le _ fun i _ ↦ h i

/-- A growth bound for a coefficientwise majorant also bounds the summatory error. -/
theorem isBigO_summatory_sub_of_norm_sub_le {c d : ι → E} {b : ι → ℝ} {g : ℝ → ℝ}
    (h : ∀ i, ‖d i - c i‖ ≤ b i) (hb : summatory N b =O[atTop] g) :
    (fun X ↦ summatory N d X - summatory N c X) =O[atTop] g := by
  refine (IsBigO.of_bound' (Filter.Eventually.of_forall fun X ↦ ?_)).trans hb
  exact (norm_summatory_sub_le N h X).trans (le_abs_self _)

/-- A coefficient change dominated by a majorant of logarithmic order `l` is negligible at
every strictly higher logarithmic order `k`, with the same power of the cutoff. The exponent
`a` may be any real number: the comparison only uses the logarithmic gap. -/
theorem isLittleO_summatory_sub_of_isBigO_rpow_mul_log_pow
    {c d : ι → E} {b : ι → ℝ} {a : ℝ} {l k : ℕ} (hlk : l < k)
    (h : ∀ i, ‖d i - c i‖ ≤ b i)
    (hb : summatory N b =O[atTop] (fun X ↦ X ^ a * Real.log X ^ l)) :
    (fun X ↦ summatory N d X - summatory N c X)
      =o[atTop] (fun X ↦ X ^ a * Real.log X ^ k) := by
  have hlog : (fun X : ℝ ↦ Real.log X ^ l) =o[atTop] (fun X ↦ Real.log X ^ k) :=
    (isLittleO_pow_pow_atTop_of_lt hlk).comp_tendsto Real.tendsto_log_atTop
  exact (isBigO_summatory_sub_of_norm_sub_le N h hb).trans_isLittleO
    ((isBigO_refl (fun X : ℝ ↦ X ^ a) atTop).mul_isLittleO hlog)

/-- Signed coefficient changes dominated by a lower logarithmic order preserve the limiting
constant of a normalized summatory function. An asymptotic formula for the majorant is not
needed: a big-O estimate at the lower order suffices. -/
theorem tendsto_summatory_div_rpow_mul_log_pow_of_abs_sub_le
    {c d b : ι → ℝ} {a C : ℝ} {l k : ℕ} (hlk : l < k)
    (h : ∀ i, |d i - c i| ≤ b i)
    (hb : summatory N b =O[atTop] (fun X ↦ X ^ a * Real.log X ^ l))
    (hc : Tendsto (fun X ↦ summatory N c X / (X ^ a * Real.log X ^ k)) atTop (𝓝 C)) :
    Tendsto (fun X ↦ summatory N d X / (X ^ a * Real.log X ^ k)) atTop (𝓝 C) := by
  have herr := (isLittleO_summatory_sub_of_isBigO_rpow_mul_log_pow N hlk
    (by simpa only [Real.norm_eq_abs] using h) hb).tendsto_div_nhds_zero
  simpa only [sub_div, sub_add_cancel, zero_add] using herr.add hc

end TauCeti

