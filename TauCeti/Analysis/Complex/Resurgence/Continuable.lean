/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Conformal.Continuation.Basic
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Continuable germs

A function `ϕ : ℂ → ℂ` is `Ω`-continuable (`TauCeti.IsOmegaContinuable`), for a set `Ω ⊆ ℂ` of
singular points, when it is holomorphic on a disc `|ξ| < r` that meets `Ω` at most in `0` and
its germ continues analytically (`TauCeti.ContinuesAlong`) along every continuous path
`c : [0, 1] → ℂ \ Ω` that starts in that disc. When `Ω` is closed and discrete, these are the germs
of resurgence theory: the Borel transforms of `Ω`-resurgent series. The definition itself puts no
condition on `Ω`; for a general `Ω`, an `Ω`-continuable germ may have a natural boundary contained
in `Ω`.

Continuability depends only on the germ at `0` (`TauCeti.isOmegaContinuable_congr`). If some disc
about `0` meets `Ω` at most in `0`, then a function holomorphic on an open set containing `ℂ \ Ω`
and `0` is `Ω`-continuable
(`TauCeti.IsOmegaContinuable.of_differentiableOn`); for instance `1/(1 - ξ)` is
`{1}`-continuable. Enlarging `Ω` keeps a germ continuable, provided the larger set still leaves a
punctured disc about `0` free (`TauCeti.IsOmegaContinuable.mono`).

## Main definitions

* `TauCeti.IsOmegaContinuable`: `Ω`-continuability of a germ at `0`.

## Main results

* `TauCeti.IsOmegaContinuable.of_differentiableOn`: if some disc about `0` meets `Ω` at most in `0`,
  then a function holomorphic on an open set containing both `ℂ \ Ω` and `0` is `Ω`-continuable.
* `TauCeti.isOmegaContinuable_congr`, `TauCeti.IsOmegaContinuable.congr`: invariance under equality
  near `0`.
* `TauCeti.IsOmegaContinuable.mono`: monotonicity in `Ω`.

## References

* E. Delabaere, *Divergent Series, Summability and Resurgence III: Resurgent Methods and the First
  Painlevé Equation*, Lecture Notes in Mathematics 2155, Springer, 2016, Definition 3.7, p. 39.
-/

public section

open Metric Set unitInterval
open scoped Topology

namespace TauCeti

/-- `ϕ` is `Ω`-continuable: holomorphic on a disc about `0` that meets `Ω` at most in `0`, and
continuable (`TauCeti.ContinuesAlong`) along every path in `ℂ \ Ω` that starts in that disc
(Delabaere, Definition 3.7). -/
def IsOmegaContinuable (Ω : Set ℂ) (ϕ : ℂ → ℂ) : Prop :=
  ∃ r > (0 : ℝ), Disjoint (Metric.ball (0 : ℂ) r) (Ω \ {0}) ∧
    DifferentiableOn ℂ ϕ (Metric.ball 0 r) ∧
    ∀ c : unitInterval → ℂ, Continuous c → c 0 ∈ Metric.ball (0 : ℂ) r → (∀ t, c t ∉ Ω) →
      TauCeti.ContinuesAlong ϕ c

/-- The defining property of `TauCeti.IsOmegaContinuable`. -/
theorem isOmegaContinuable_iff {Ω : Set ℂ} {ϕ : ℂ → ℂ} :
    IsOmegaContinuable Ω ϕ ↔ ∃ r > (0 : ℝ), Disjoint (ball (0 : ℂ) r) (Ω \ {0}) ∧
      DifferentiableOn ℂ ϕ (ball 0 r) ∧
      ∀ c : I → ℂ, Continuous c → c 0 ∈ ball (0 : ℂ) r → (∀ t, c t ∉ Ω) → ContinuesAlong ϕ c :=
  (Iff.rfl)

namespace IsOmegaContinuable

variable {Ω Ω' U : Set ℂ} {ϕ ψ : ℂ → ℂ}

/-- A function holomorphic on an open set `U` that contains `ℂ \ Ω` and `0` is `Ω`-continuable if
some disc `|ξ| < r` meets `Ω` at most in `0`: along a path in `ℂ \ Ω ⊆ U` it continues as itself. -/
theorem of_differentiableOn {r : ℝ} (hU : IsOpen U) (hϕ : DifferentiableOn ℂ ϕ U)
    (hΩU : Ωᶜ ⊆ U) (h0 : (0 : ℂ) ∈ U) (hr : 0 < r)
    (hdisj : Disjoint (ball (0 : ℂ) r) (Ω \ {0})) : IsOmegaContinuable Ω ϕ := by
  have hrU : ball 0 r ⊆ U := fun x hx ↦ by
    by_cases hx0 : x = 0
    · exact hx0 ▸ h0
    · exact hΩU fun hxΩ ↦ disjoint_left.1 hdisj hx ⟨hxΩ, hx0⟩
  exact ⟨r, hr, hdisj, hϕ.mono hrU, fun _ hc _ hcΩ ↦
    ContinuesAlong.of_differentiableOn hU hϕ hc fun t ↦ hΩU (hcΩ t)⟩

/-- **Monotonicity in `Ω`.** An `Ω`-continuable germ is `Ω'`-continuable for every `Ω' ⊇ Ω` that
leaves some punctured disc `0 < |ξ| < r'` free. -/
theorem mono (h : IsOmegaContinuable Ω ϕ) (hΩ : Ω ⊆ Ω') {r' : ℝ} (hr' : 0 < r')
    (hdisj : Disjoint (ball (0 : ℂ) r') (Ω' \ {0})) : IsOmegaContinuable Ω' ϕ := by
  obtain ⟨r, hr, -, hd, hc⟩ := h
  have hsub : ball (0 : ℂ) (min r r') ⊆ ball 0 r := ball_subset_ball (min_le_left _ _)
  exact ⟨min r r', lt_min hr hr', hdisj.mono_left (ball_subset_ball (min_le_right _ _)),
    hd.mono hsub, fun c hcc hc0 hcΩ ↦ hc c hcc (hsub hc0) fun t ht ↦ hcΩ t (hΩ ht)⟩

/-- An `Ω`-continuable germ is holomorphic on a disc about `0`. -/
theorem exists_differentiableOn_ball (h : IsOmegaContinuable Ω ϕ) :
    ∃ r > (0 : ℝ), DifferentiableOn ℂ ϕ (ball 0 r) :=
  let ⟨r, hr, _, hd, _⟩ := h
  ⟨r, hr, hd⟩

/-- An `Ω`-continuable germ is analytic at `0`. -/
theorem analyticAt_zero (h : IsOmegaContinuable Ω ϕ) : AnalyticAt ℂ ϕ 0 :=
  let ⟨_, hr, _, hd, _⟩ := h
  hd.analyticOnNhd isOpen_ball 0 (mem_ball_self hr)

/-- `Ω`-continuability passes to a function with the same germ at `0`. -/
theorem congr (hϕ : IsOmegaContinuable Ω ϕ) (h : ϕ =ᶠ[𝓝 0] ψ) : IsOmegaContinuable Ω ψ := by
  obtain ⟨r, hr, hdisj, hd, hc⟩ := hϕ
  obtain ⟨ε, hε, hball⟩ := eventually_nhds_iff_ball.1 h
  have hsub : ball (0 : ℂ) (min r ε) ⊆ ball 0 r := ball_subset_ball (min_le_left _ _)
  have heq : EqOn ϕ ψ (ball 0 (min r ε)) := fun x hx ↦
    hball x (ball_subset_ball (min_le_right _ _) hx)
  exact ⟨min r ε, lt_min hr hε, hdisj.mono_left hsub, (hd.mono hsub).congr heq.symm,
    fun c hcc hc0 hcΩ ↦ (hc c hcc (hsub hc0) hcΩ).congr
      (heq.eventuallyEq_of_mem (isOpen_ball.mem_nhds hc0))⟩

end IsOmegaContinuable

/-- `Ω`-continuability is a property of the germ at `0`. -/
theorem isOmegaContinuable_congr {Ω : Set ℂ} {ϕ ψ : ℂ → ℂ} (h : ϕ =ᶠ[𝓝 0] ψ) :
    IsOmegaContinuable Ω ϕ ↔ IsOmegaContinuable Ω ψ :=
  ⟨fun hϕ ↦ hϕ.congr h, fun hψ ↦ hψ.congr h.symm⟩

end TauCeti
