/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import Mathlib.Analysis.Normed.Group.Basic
import TauCeti.MeasureTheory.Function.Lp.Complete
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral
import TauCeti.Topology.UniformSpace.UniformConvergence.ENorm

/-!
# Almost sure uniform convergence from `Lᵖ` bounds on suprema

Let `Y n : T → α → E` be a sequence of families of functions on a measure space `(α, μ)`, indexed by
an arbitrary set `T`, and let `S x ⊆ T` be a set of indices which may depend on the point `x`. The
size of a family `Z` on `S` is measured by the `Lᵖ` seminorm of its maximal function
`x ↦ ⨆ t ∈ S x, ‖Z t x‖ₑ`. If these seminorms are summable for the increments `Y (n + 1) - Y n`,
then for almost every `x` the functions `t ↦ Y n t x` converge uniformly on `S x`. For stochastic
processes, `T` is the set of times and `S` is for example a deterministic interval of times, or the
random interval of the times before a stopping time.

The supremum is over an arbitrary, possibly uncountable, set. No measurability of the maximal
functions has to be checked separately: the `Lᵖ` seminorm of a function which is not almost
everywhere strongly measurable is `∞`, so that a finite bound contains the measurability.

## Main statements

* `TauCeti.eLpNorm_two_iSup_sq_eq_lintegral`: for `p = 2`, the seminorm of the maximal function in
  terms of the integral of the supremum of the squares.
* `TauCeti.ae_tendstoUniformlyOn_of_tsum_eLpNorm_iSup_sub_ne_top`: summable distances to `Z` give
  almost everywhere uniform convergence to `Z`.
* `TauCeti.ae_tendstoUniformlyOn_of_tsum_eLpNorm_iSup_ne_top`: if the increments are summable,
  almost everywhere pointwise convergence is uniform.
* `TauCeti.ae_tendstoUniformlyOn_limUnder_of_tsum_eLpNorm_iSup_ne_top`: with values in a complete
  space, summable increments give almost everywhere uniform convergence.
* `TauCeti.eLpNorm_iSup_le_of_ae_tendstoUniformlyOn`: Fatou's lemma for maximal functions.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TauCeti

variable {α T E : Type*} {mα : MeasurableSpace α} {μ : Measure α} [SeminormedAddCommGroup E]
  {p : ℝ≥0∞} {Y : ℕ → T → α → E} {Z : T → α → E} {S : α → Set T}

/-- For `p = 2`, the square of the `Lᵖ` seminorm of the maximal function of `Z` is the integral of
the supremum of the squares. This translates maximal inequalities for `∫⁻ sup ‖Z‖²` into bounds on
the seminorm. -/
theorem eLpNorm_two_iSup_sq_eq_lintegral
    (hZ : AEMeasurable (fun x ↦ ⨆ t ∈ S x, ‖Z t x‖ₑ) μ) :
    eLpNorm (fun x ↦ ⨆ t ∈ S x, ‖Z t x‖ₑ) 2 μ ^ 2 = ∫⁻ x, ⨆ t ∈ S x, ‖Z t x‖ₑ ^ 2 ∂μ := by
  simp_rw [eLpNorm_two_sq_eq_lintegral_sq hZ, ENNReal.iSup_pow_of_ne_zero two_ne_zero]

/-- **Uniform convergence from summable distances.** If the `Lᵖ` seminorms of the maximal functions
`⨆ t ∈ S x, ‖Y n t x - Z t x‖ₑ` are summable, `1 ≤ p`, then for almost every `x` the functions
`t ↦ Y n t x` converge to `t ↦ Z t x` uniformly on `S x`. -/
theorem ae_tendstoUniformlyOn_of_tsum_eLpNorm_iSup_sub_ne_top (hp : 1 ≤ p)
    (h : ∑' n, eLpNorm (fun x ↦ ⨆ t ∈ S x, ‖Y n t x - Z t x‖ₑ) p μ ≠ ∞) :
    ∀ᵐ x ∂μ, TendstoUniformlyOn (fun n t ↦ Y n t x) (fun t ↦ Z t x) atTop (S x) := by
  filter_upwards [ae_tsum_lt_top_of_eLpNorm_le hp h fun n ↦ le_rfl] with x hx
  refine EMetric.tendstoUniformlyOn_iff.2 fun ε hε ↦ ?_
  filter_upwards [(ENNReal.tendsto_atTop_zero_of_tsum_ne_top hx.ne).eventually_lt_const hε]
    with n hn t ht
  rw [edist_comm, eDist_eq_eNorm_sub]
  exact (le_iSup₂ (f := fun t (_ : t ∈ S x) ↦ ‖Y n t x - Z t x‖ₑ) t ht).trans_lt hn

/-- **Uniform convergence from summable increments.** If the `Lᵖ` seminorms of the maximal functions
`⨆ t ∈ S x, ‖Y (n + 1) t x - Y n t x‖ₑ` are summable, `1 ≤ p`, and `Y n t x → Z t x` for almost
every `x` and all `t ∈ S x`, then for almost every `x` this convergence is uniform on `S x`. -/
theorem ae_tendstoUniformlyOn_of_tsum_eLpNorm_iSup_ne_top (hp : 1 ≤ p)
    (h : ∑' n, eLpNorm (fun x ↦ ⨆ t ∈ S x, ‖Y (n + 1) t x - Y n t x‖ₑ) p μ ≠ ∞)
    (hZ : ∀ᵐ x ∂μ, ∀ t ∈ S x, Tendsto (fun n ↦ Y n t x) atTop (𝓝 (Z t x))) :
    ∀ᵐ x ∂μ, TendstoUniformlyOn (fun n t ↦ Y n t x) (fun t ↦ Z t x) atTop (S x) := by
  filter_upwards [ae_tsum_lt_top_of_eLpNorm_le hp h fun n ↦ le_rfl, hZ] with x hx hZx
  refine EMetric.tendstoUniformlyOn_iff.2 fun ε hε ↦ ?_
  -- The distance to the limit is at most the tail of the series of the maximal functions.
  filter_upwards [(ENNReal.tendsto_sum_nat_add _ hx.ne).eventually_lt_const hε] with n hn t ht
  rw [edist_comm]
  refine (edist_le_tsum_of_edist_le_of_tendsto
    (fun n ↦ ⨆ t ∈ S x, ‖Y (n + 1) t x - Y n t x‖ₑ) (fun m ↦ ?_) (hZx t ht) n).trans_lt ?_
  · rw [Nat.succ_eq_add_one, edist_comm, eDist_eq_eNorm_sub]
    exact le_iSup₂ (f := fun t (_ : t ∈ S x) ↦ ‖Y (m + 1) t x - Y m t x‖ₑ) t ht
  · simpa only [add_comm n] using hn

/-- **Uniform convergence from summable increments**, with values in a complete space. If the `Lᵖ`
seminorms of the maximal functions `⨆ t ∈ S x, ‖Y (n + 1) t x - Y n t x‖ₑ` are summable, `1 ≤ p`,
then for almost every `x` the functions `t ↦ Y n t x` converge uniformly on `S x` to their pointwise
limit. -/
theorem ae_tendstoUniformlyOn_limUnder_of_tsum_eLpNorm_iSup_ne_top [CompleteSpace E] (hp : 1 ≤ p)
    (h : ∑' n, eLpNorm (fun x ↦ ⨆ t ∈ S x, ‖Y (n + 1) t x - Y n t x‖ₑ) p μ ≠ ∞) :
    ∀ᵐ x ∂μ, TendstoUniformlyOn (fun n t ↦ Y n t x) (fun t ↦ limUnder atTop fun n ↦ Y n t x)
      atTop (S x) := by
  refine ae_tendstoUniformlyOn_of_tsum_eLpNorm_iSup_ne_top
    (Z := fun t x ↦ limUnder atTop fun n ↦ Y n t x) hp h ?_
  filter_upwards [ae_tsum_lt_top_of_eLpNorm_le hp h fun n ↦ le_rfl] with x hx t ht
  refine (cauchySeq_of_edist_le_of_tsum_ne_top
    (fun n ↦ ⨆ t ∈ S x, ‖Y (n + 1) t x - Y n t x‖ₑ) (fun n ↦ ?_) hx.ne).tendsto_limUnder
  rw [Nat.succ_eq_add_one, edist_comm, eDist_eq_eNorm_sub]
  exact le_iSup₂ (f := fun t (_ : t ∈ S x) ↦ ‖Y (n + 1) t x - Y n t x‖ₑ) t ht

/-- **Fatou's lemma for maximal functions.** If for almost every `x` the functions `t ↦ Y n t x`
converge to `t ↦ Z t x` uniformly on `S x`, and the `Lᵖ` seminorms of the maximal functions of `Y n`
are at most `c n` with `c n → C`, then the `Lᵖ` seminorm of the maximal function of `Z` is at most
`C`. -/
theorem eLpNorm_iSup_le_of_ae_tendstoUniformlyOn {c : ℕ → ℝ≥0∞} {C : ℝ≥0∞}
    (hYZ : ∀ᵐ x ∂μ, TendstoUniformlyOn (fun n t ↦ Y n t x) (fun t ↦ Z t x) atTop (S x))
    (hY : ∀ n, eLpNorm (fun x ↦ ⨆ t ∈ S x, ‖Y n t x‖ₑ) p μ ≤ c n) (hc : Tendsto c atTop (𝓝 C)) :
    eLpNorm (fun x ↦ ⨆ t ∈ S x, ‖Z t x‖ₑ) p μ ≤ C := by
  rcases eq_or_ne C ∞ with rfl | hC
  · exact le_top
  -- Past some index the bounds are finite, so the maximal functions are measurable.
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hc.eventually_lt_const hC.lt_top)
  have hc' : Tendsto (fun n ↦ c (n + N)) atTop (𝓝 C) := hc.comp (tendsto_add_atTop_nat N)
  rw [← hc'.liminf_eq]
  refine (eLpNorm_le_liminf_eLpNorm_of_ae_tendsto
    (h := fun n x ↦ ⨆ t ∈ S x, ‖Y (n + N) t x‖ₑ) (fun n ↦ ?_) ?_).trans
    (liminf_le_liminf (.of_forall fun n ↦ hY (n + N)))
  · exact (aestronglyMeasurable_of_eLpNorm_ne_top
      ((hY _).trans_lt (hN _ (Nat.le_add_left N n))).ne).aemeasurable
  · filter_upwards [hYZ] with x hx
    exact hx.tendsto_iSup_eNorm.comp (tendsto_add_atTop_nat N)

end TauCeti
