/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Analysis.Asymptotics.Expansion.Basic
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Integral.Asymptotics
import TauCeti.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Integrability and asymptotic expansions at zero

In an expansion in complex powers with strictly increasing real parts, the first nonzero
term controls the norm near zero. Integrability therefore rules out every nonzero term
whose exponent has real part at most `-1`.
-/

public section

open Filter MeasureTheory TauCeti
open scoped Topology

namespace Asymptotics

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : ℝ → E}

/-- If `f` is integrable near `0` and `f(t) ∼ ∑ c_n t^{ν_n}` as `t → 0+` with `Re ν_n` strictly
increasing, then `c_n = 0` whenever `Re ν_n ≤ -1`. -/
theorem HasAsymptoticExpansion.coeff_eq_zero_of_re_le_neg_one {ν : ℕ → ℂ} {c : ℕ → E}
    (hexp : HasAsymptoticExpansion (𝓝[>] 0) (fun n (t : ℝ) ↦ (t : ℂ) ^ ν n) c f)
    (hf : IntegrableAtFilter f (𝓝[>] 0)) (hν : StrictMono fun n ↦ (ν n).re) {n : ℕ}
    (hn : (ν n).re ≤ -1) : c n = 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  by_contra hc
  have ht0 : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  -- otherwise `f(t)` is equivalent to its first nonzero term `t^{ν_n} c_n`
  have hterm : (fun t : ℝ ↦ t ^ (ν n).re) =O[𝓝[>] 0] fun t : ℝ ↦ (t : ℂ) ^ ν n • c n :=
    (isTheta_ofReal_cpow_rpow ht0 _).symm.isBigO.trans <|
      IsBigO.of_bound ‖c n‖⁻¹ <| Eventually.of_forall fun t ↦ by
        rw [norm_smul, mul_comm, mul_inv_cancel_right₀ (norm_ne_zero_iff.mpr hc)]
  have hlt : (fun t : ℝ ↦ t ^ (ν (n + 1)).re) =o[𝓝[>] 0] fun t ↦ t ^ (ν n).re := by
    refine (((isLittleO_one_iff ℝ).mpr (tendsto_rpow_nhdsGT_zero
      (sub_pos.mpr (hν n.lt_succ_self)))).mul_isBigO (isBigO_refl _ _)).congr' ?_
      (Eventually.of_forall fun t ↦ one_mul _)
    filter_upwards [ht0] with t ht
    rw [← Real.rpow_add ht, sub_add_cancel]
  have hequiv : IsEquivalent (𝓝[>] 0) f fun t : ℝ ↦ (t : ℂ) ^ ν n • c n := by
    refine ((((hexp.isBigO (n + 1)).trans (isTheta_ofReal_cpow_rpow ht0 _).isBigO).trans_isLittleO
      hlt).trans_isBigO hterm).congr_left fun t ↦ ?_
    rw [Finset.sum_range_succ, Finset.sum_eq_zero fun k hk ↦ ?_, zero_add, Pi.sub_apply]
    have hk := Finset.mem_range.mp hk
    rw [ih k hk ((hν hk).le.trans hn), smul_zero]
  obtain ⟨s, hs, hint⟩ := (hterm.trans hequiv.isBigO_symm).integrableAtFilter
    (measurable_id.pow_const _).stronglyMeasurable.stronglyMeasurableAtFilter hf
  obtain ⟨ε, hε, hεs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hs
  exact hn.not_gt ((intervalIntegral.integrableOn_Ioo_rpow_iff hε).mp (hint.mono_set hεs))

end Asymptotics
