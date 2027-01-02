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
import TauCeti.Analysis.MellinTransform.Basic
import TauCeti.Analysis.MellinTransform.Continued

/-!
# Integrability and asymptotic expansions at zero

In an expansion in complex powers with strictly increasing real parts, the first nonzero
term controls the norm near zero. Integrability therefore rules out every nonzero term
whose exponent has real part at most `-1`.
-/

public section

open Filter MeasureTheory Set TauCeti
open scoped Topology

namespace Asymptotics

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : ℝ → E}

/-- If `f` is integrable near `0` and `f(t) ∼ ∑ c_n t^{ν_n}` as `t → 0+` with `Re ν_n` strictly
increasing, then `c_n = 0` whenever `Re ν_n ≤ -1`. -/
theorem HasAsymptoticExpansion.coeff_eq_zero_of_re_le_neg_one {ν : ℕ → ℂ} {c : ℕ → E}
    (hexp : HasAsymptoticExpansion (𝓝[>] 0) (fun n (t : ℝ) ↦ (t : ℂ) ^ ν n) c f)
    (hf : IntegrableAtFilter f (𝓝[>] 0)) (hν : StrictMono fun n ↦ (ν n).re) {n : ℕ}
    (hn : (ν n).re ≤ -1) : c n = 0 := by
  obtain ⟨s, hs, hint⟩ := hf
  obtain ⟨ε, hε, hεs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hs
  have hg : MellinConvergent ((Ioo 0 ε).indicator f) 1 := by
    rw [mellinConvergent_indicator_iff_of_subset_Ioi measurableSet_Ioo Ioo_subset_Ioi_self]
    simpa using hint.mono_set hεs
  have heq : f =ᶠ[𝓝[>] 0] (Ioo 0 ε).indicator f := by
    filter_upwards [Ioo_mem_nhdsGT hε] with t ht
    exact (indicator_of_mem ht f).symm
  by_contra hc
  have h := add_re_pos_of_mellinConvergent (hexp.congr' heq) hν hg hc
  rw [Complex.add_re, Complex.one_re] at h
  linarith

end Asymptotics
