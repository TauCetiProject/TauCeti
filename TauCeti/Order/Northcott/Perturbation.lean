/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Order.Northcott.Basic
public import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

/-!
# Summatory functions with changed coefficients

Changing finitely many coefficients preserves the limit of a normalized summatory function whenever
the reciprocal of the denominator tends to zero.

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

/-! ### Finitely many coefficient changes -/

/-- Finitely many weight changes preserve the normalized summatory limit whenever the reciprocal
of the denominator tends to zero. -/
theorem tendsto_summatory_div_of_eventuallyEq {𝕜 : Type*} [DivisionRing 𝕜] [TopologicalSpace 𝕜]
    [ContinuousAdd 𝕜] [ContinuousConstSMul 𝕜 𝕜] {c d : ι → 𝕜} {D : ℝ → 𝕜} {C : 𝕜}
    (hD : Tendsto (fun X ↦ (D X)⁻¹) atTop (𝓝 0)) (hcd : c =ᶠ[cofinite] d)
    (hc : Tendsto (fun X ↦ summatory N c X / D X) atTop (𝓝 C)) :
    Tendsto (fun X ↦ summatory N d X / D X) atTop (𝓝 C) := by
  classical
  have hfinite : {i | c i ≠ d i}.Finite := mem_cofinite.mp hcd
  let u := hfinite.toFinset
  let K := ∑ i ∈ u, (d i - c i)
  have he : ∀ᶠ X in atTop, summatory N d X - summatory N c X = K :=
    eventually_summatory_sub_eq N d c u fun i hi ↦
      (not_not.mp fun h ↦ hi (hfinite.mem_toFinset.mpr h)).symm
  have hK : Tendsto (fun X ↦ K / D X) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, smul_eq_mul, mul_zero] using hD.const_smul K
  have hlim : Tendsto (fun X ↦ summatory N c X / D X + K / D X) atTop (𝓝 C) := by
    simpa only [add_zero] using hc.add hK
  apply hlim.congr'
  filter_upwards [he] with X hX
  rw [← add_div, ← hX, add_comm, sub_add_cancel]

/-! ### Dominated coefficient changes -/

/-- A coefficientwise majorant on the indices in the cutoff `normLE N X` bounds the difference of
the corresponding summatory functions at `X`. The majorant is real-valued; the two weights may take
values in any seminormed additive commutative group. -/
theorem norm_summatory_sub_le {c d : ι → E} {b : ι → ℝ} {X : ℝ}
    (h : ∀ i ∈ normLE N X, ‖d i - c i‖ ≤ b i) :
    ‖summatory N d X - summatory N c X‖ ≤ summatory N b X := by
  rw [← summatory_sub, summatory_apply, summatory_apply]
  exact norm_sum_le_of_le _ h

/-- A growth bound for a coefficientwise majorant also bounds the summatory error, along any filter
on the cutoffs. The majorant only has to dominate the coefficient change on the indices in the
cutoff, eventually along the filter. -/
theorem isBigO_summatory_sub_of_norm_sub_le {F : Type*} [Norm F] {c d : ι → E} {b : ι → ℝ}
    {g : ℝ → F} {l : Filter ℝ} (h : ∀ᶠ X in l, ∀ i ∈ normLE N X, ‖d i - c i‖ ≤ b i)
    (hb : summatory N b =O[l] g) :
    (fun X ↦ summatory N d X - summatory N c X) =O[l] g :=
  (IsBigO.of_bound' <| h.mono fun _ hX ↦
    (norm_summatory_sub_le N hX).trans (Real.le_norm_self _)).trans hb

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
  exact (isBigO_summatory_sub_of_norm_sub_le N (.of_forall fun _ i _ ↦ h i) hb).trans_isLittleO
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

