/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Asymptotics.Gevrey.Ramification
public import TauCeti.Analysis.Complex.Summability.KSummable

/-!
# Ramification and `k`-summability

The ramification `x = t ^ r`, `r > 0`, turns the series `∑ aₙ xⁿ` into `∑ aₙ t^(r n)`, whose
coefficients are `TauCeti.ramify r a`. In the logarithmic coordinates `x = exp ζ` and `t = exp ω`
of `TauCeti.logSector` it is the dilation `ζ = r ω`, and it divides Gevrey orders by `r`
(`TauCeti.IsGevreyAsymp.ramify`, `TauCeti.IsGevreyAsymp.of_ramify`). Hence `f` is a `k`-sum of `a`
on the closed arc `[α, β]` exactly when `ω ↦ f (r ω)` is an `r k`-sum of `ramify r a` on
`[α / r, β / r]` (`TauCeti.isKSumOn_ramify_iff`), and `a` is `k`-summable on `[α, β]` exactly when
`ramify r a` is `r k`-summable on `[α / r, β / r]` (`TauCeti.isKSummableOn_ramify_iff`).
Ramification is how summability at one level is transported to another, and it is the first step
of the definition of multisummability.

## Main results

* `TauCeti.isKSumOn_ramify_iff`, `TauCeti.isKSummableOn_ramify_iff`,
  `TauCeti.isKSummable_ramify_iff`: ramification of `k`-sums and of `k`-summability.

## References

* M. Loday-Richaud, *Divergent Series, Summability and Resurgence II. Simple and Multiple
  Summability*, Lecture Notes in Mathematics 2154, Springer, 2016, Proposition 5.1.11, p. 138.
-/

public section

open Complex
open scoped Real

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- **Ramification of `k`-sums.** For `r > 0`, `ω ↦ f (r ω)` is an `r k`-sum of the ramified
series `∑ aₙ t^(r n)` on the closed arc `[α / r, β / r]` exactly when `f` is a `k`-sum of
`∑ aₙ xⁿ` on `[α, β]` (Loday-Richaud, Proposition 5.1.11). -/
theorem isKSumOn_ramify_iff {k α β : ℝ} {a : ℕ → E} {f : ℂ → E} {r : ℕ} (hr : 0 < r) :
    IsKSumOn (r * k) (α / r) (β / r) (ramify r a) (fun ω ↦ f (r * ω)) ↔ IsKSumOn k α β a f := by
  have hr' : (0 : ℝ) < r := Nat.cast_pos.2 hr
  have hw : π / (r * k) ≤ β / r - α / r ↔ π / k ≤ β - α := by
    rw [← sub_div, mul_comm, ← div_div, div_le_div_iff_of_pos_right hr']
  have hs : 1 / (r * k) = 1 / k / r := by rw [mul_comm, div_div]
  constructor
  · intro h
    obtain ⟨α₁, β₁, ρ₁, hα, hβ, hρ, hg⟩ := h.exists_isGevreyAsymp
    rw [hs] at hg
    have hf := hg.of_ramify hρ
    simp only [mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hr.ne' : (r : ℂ) ≠ 0)] at hf
    exact hf.isKSumOn (hw.1 h.pi_div_le) ((lt_div_iff₀' hr').1 hα) ((div_lt_iff₀' hr').1 hβ)
      (pow_pos hρ r)
  · intro h
    obtain ⟨α₁, β₁, ρ₁, hα, hβ, hρ, hf⟩ := h.exists_isGevreyAsymp
    -- The radius `min ρ₁ 1` satisfies `(min ρ₁ 1) ^ r ≤ min ρ₁ 1 ≤ ρ₁`.
    have hρ₂ : 0 < min ρ₁ 1 := lt_min hρ one_pos
    have hg := hf.ramify hρ₂
      ((pow_le_of_le_one hρ₂.le (min_le_right _ _) hr.ne').trans (min_le_left _ _))
    rw [← hs] at hg
    exact hg.isKSumOn (hw.2 h.pi_div_le) (div_lt_div_of_pos_right hα hr')
      (div_lt_div_of_pos_right hβ hr') hρ₂

/-- **Ramification of `k`-summability.** For `r > 0`, the ramified series `∑ aₙ t^(r n)` is
`r k`-summable on the closed arc `[α / r, β / r]` exactly when `∑ aₙ xⁿ` is `k`-summable on
`[α, β]` (Loday-Richaud, Proposition 5.1.11). -/
theorem isKSummableOn_ramify_iff {k α β : ℝ} {a : ℕ → E} {r : ℕ} (hr : 0 < r) :
    IsKSummableOn (r * k) (α / r) (β / r) (ramify r a) ↔ IsKSummableOn k α β a := by
  simp only [isKSummableOn_iff]
  refine ⟨fun ⟨g, hg⟩ ↦ ⟨fun ζ ↦ g (ζ / r), (isKSumOn_ramify_iff hr).1 ?_⟩,
    fun ⟨_, hf⟩ ↦ ⟨_, (isKSumOn_ramify_iff hr).2 hf⟩⟩
  have hgr : (fun ω ↦ g (r * ω / r)) = g :=
    funext fun ω ↦ by rw [mul_div_cancel_left₀ ω (Nat.cast_ne_zero.2 hr.ne')]
  rwa [hgr]

/-- **Ramification of `k`-summability in a direction.** For `r > 0`, the ramified series
`∑ aₙ t^(r n)` is `r k`-summable in the direction `θ / r` exactly when `∑ aₙ xⁿ` is `k`-summable
in the direction `θ` (Loday-Richaud, Proposition 5.1.11). -/
theorem isKSummable_ramify_iff {k θ : ℝ} {a : ℕ → E} {r : ℕ} (hr : 0 < r) :
    IsKSummable (r * k) (θ / r) (ramify r a) ↔ IsKSummable k θ a := by
  have h : π / (2 * (r * k)) = π / (2 * k) / r := by rw [div_div]; ring_nf
  rw [isKSummable_iff, isKSummable_iff, h, ← sub_div, ← add_div, isKSummableOn_ramify_iff hr]

end TauCeti
