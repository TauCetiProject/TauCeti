/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module

public import TauCeti.NumberTheory.LFunctions.Hecke.Basic
import TauCeti.Analysis.SpecialFunctions.Log.Bounds

/-!
# Changing the presentation in a Hecke zero-free region

`TauCeti.LFunctions.logDeriv_heckeLFunctionC_bound_induced` transfers a classical
logarithmic zero-free region and the bound on the regular part of the negative
logarithmic derivative to any multiple of the modulus. Taking the inducing character
to be the primitive character reduces the presented case to the primitive one via
`TauCeti.LFunctions.PrimitiveRayClassCharacter.induced_character_of`.

The region is narrowed to stay in `Re s ≥ 1/2`. There the deleted Euler factors are
nonzero and contribute a bounded holomorphic term, including at the possible pole.

## References

* H. L. Montgomery and R. C. Vaughan, *Multiplicative Number Theory I*, §6.1.
* E. C. Titchmarsh, *The Theory of the Riemann Zeta-Function*, Chapter III.
-/

public section

open Set

namespace TauCeti.LFunctions

open GlobalNumberFields

variable {K : Type*} [Field K] [NumberField K] {𝔪 𝔫 : Modulus K}

open Classical in
/-- A logarithmic zero-free region with a single-logarithm bound on the holomorphic
remainder of `-L'/L` survives induction. The width constant becomes `min c (1/2)`
and the pole coefficient is unchanged. -/
theorem logDeriv_heckeLFunctionC_bound_induced (h : 𝔪 ∣ 𝔫) (χ : RayClassCharacter 𝔪)
    {c C : ℝ} {U : Set ℂ} (hU : IsOpen U)
    (hR : {s : ℂ | 1 - c / Real.log (|s.im| + 3) ≤ s.re} ⊆ U)
    {G : ℂ → ℂ} (hG : DifferentiableOn ℂ G U)
    (hL : ∀ s : ℂ, 1 - c / Real.log (|s.im| + 3) ≤ s.re → s ≠ 1 →
      heckeLFunctionC χ s ≠ 0 ∧
        -logDeriv (heckeLFunctionC χ) s = G s + (if χ = 1 then 1 else 0) / (s - 1))
    (hB : ∀ s : ℂ, 1 - c / Real.log (|s.im| + 3) ≤ s.re →
      ‖G s‖ ≤ C * Real.log (|s.im| + 3)) :
    ∃ C' : ℝ, ∃ V : Set ℂ, IsOpen V ∧
      {s : ℂ | 1 - min c (1 / 2) / Real.log (|s.im| + 3) ≤ s.re} ⊆ V ∧
      ∃ F : ℂ → ℂ, DifferentiableOn ℂ F V ∧
        (∀ s : ℂ, 1 - min c (1 / 2) / Real.log (|s.im| + 3) ≤ s.re → s ≠ 1 →
          heckeLFunctionC (χ.induced h) s ≠ 0 ∧
            -logDeriv (heckeLFunctionC (χ.induced h)) s =
              F s + (if χ.induced h = 1 then 1 else 0) / (s - 1)) ∧
        ∀ s : ℂ, 1 - min c (1 / 2) / Real.log (|s.im| + 3) ≤ s.re →
          ‖F s‖ ≤ C' * Real.log (|s.im| + 3) := by
  have hlog (s : ℂ) : 1 ≤ Real.log (|s.im| + 3) :=
    (Real.one_lt_log_of_three_le (le_add_of_nonneg_left (abs_nonneg _))).le
  have narrow (s : ℂ) (hs : 1 - min c (1 / 2) / Real.log (|s.im| + 3) ≤ s.re) :
      1 - c / Real.log (|s.im| + 3) ≤ s.re ∧ 1 / 2 ≤ s.re := by
    have hp := zero_le_one.trans (hlog s)
    refine ⟨le_trans (sub_le_sub_left (div_le_div_of_nonneg_right (min_le_left _ _) hp) _) hs, ?_⟩
    have hdiv := (div_le_div_of_nonneg_right (min_le_right c (1 / 2)) hp).trans
      (div_le_self (by norm_num) (hlog s))
    linarith
  let V := U ∩ {s : ℂ | 0 < s.re}
  have ho : IsOpen V := hU.inter (isOpen_lt continuous_const Complex.continuous_re)
  have he (s : ℂ) (hs : s ∈ V) := χ.eulerCorrection_ne_zero 𝔫 (s := s) (ne_of_gt hs.2)
  let D := Real.log (Ideal.absNorm 𝔫.finitePart) / (2 ^ (1 / 2 : ℝ) - 1)
  refine ⟨C + D, V, ho, ?_, G - logDeriv (χ.eulerCorrection 𝔫), ?_, ?_, ?_⟩
  · intro s hs
    obtain ⟨hr, hh⟩ := narrow s hs
    exact ⟨hR hr, lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) hh⟩
  · exact (hG.mono inter_subset_left).sub
      ((χ.differentiable_eulerCorrection 𝔫).differentiableOn.logDeriv ho he)
  · intro s hs hs1
    obtain ⟨hr, hh⟩ := narrow s hs
    have hn := he s ⟨hR hr, lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) hh⟩
    obtain ⟨hz, hl⟩ := hL s hr hs1
    constructor
    · rw [(heckeLFunctionC_induced_eventuallyEq_of_eulerCorrection_ne_zero h χ hn).eq_of_nhds,
        Pi.mul_apply]
      exact mul_ne_zero hz hn
    · rw [logDeriv_heckeLFunctionC_induced h χ hz hn, neg_add, hl, Pi.sub_apply,
        RayClassCharacter.induced_eq_one_iff]
      abel
  · intro s hs
    obtain ⟨hr, hh⟩ := narrow s hs
    have hd : ‖logDeriv (χ.eulerCorrection 𝔫) s‖ ≤ D :=
      χ.norm_logDeriv_eulerCorrection_le_div 𝔫 (by norm_num) hh
    rw [Pi.sub_apply, add_mul]
    exact (norm_sub_le _ _).trans (add_le_add (hB s hr)
      (hd.trans (le_mul_of_one_le_right ((norm_nonneg _).trans hd) (hlog s))))

end TauCeti.LFunctions
