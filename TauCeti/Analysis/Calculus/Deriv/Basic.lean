/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Tactic.Linarith

/-!
# Total derivative and derivative of a function of one variable

For a function `f : 𝕜 → F`, the total derivative `fderiv 𝕜 f x` is
`toSpanSingleton 𝕜 (deriv f x)`, so it vanishes exactly when `deriv f x` does.

For a map from `ℝ` with a right derivative, the linear-approximation error and the displacement
from the base point admit bounds on a common right interval. These bounds allow comparison of
nearby secants using the derivative.

## Main results

* `TauCeti.fderiv_eq_zero_iff_deriv_eq_zero`: `fderiv 𝕜 f x = 0` if and only if `deriv f x = 0`.
* `TauCeti.eqOn_iterate_apply_deriv`: the iterates of an operator `f ↦ (w ↦ Φ w (f' w))` on an open
  set, computed from a sequence of functions that the operator shifts.
* `HasDerivWithinAt.exists_pos_norm_sub_smul_le_and_norm_sub_le`: a right derivative gives
  simultaneous bounds on the linear-approximation error and the displacement.
-/

public section

namespace TauCeti

/-- The total derivative of a function of one variable vanishes exactly when its derivative does,
since `fderiv 𝕜 f x` is `toSpanSingleton 𝕜 (deriv f x)`. -/
theorem fderiv_eq_zero_iff_deriv_eq_zero {𝕜 F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : 𝕜 → F} {x : 𝕜} :
    fderiv 𝕜 f x = 0 ↔ deriv f x = 0 := by
  rw [← toSpanSingleton_deriv, ← ContinuousLinearMap.toSpanSingleton_zero,
    ContinuousLinearMap.toSpanSingleton_inj]

/-- Let the first-order operator `D f = (w ↦ Φ w (f' w))` send `u k` to `u (k + 1)` on the open
set `s`, for every `k < m`. Then `D^m g = u m` on `s` for every `g` that agrees with `u 0` on `s`.
The derivatives are `deriv`, so no differentiability is required. -/
theorem eqOn_iterate_apply_deriv {𝕜 F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] {s : Set 𝕜} (hs : IsOpen s) {Φ : 𝕜 → F → F}
    {u : ℕ → 𝕜 → F} {g : 𝕜 → F} (hg : Set.EqOn g (u 0) s) {m : ℕ}
    (hu : ∀ k < m, ∀ w ∈ s, Φ w (deriv (u k) w) = u (k + 1) w) :
    Set.EqOn ((fun (f : 𝕜 → F) w => Φ w (deriv f w))^[m] g) (u m) s := by
  induction m with
  | zero => exact hg
  | succ m ih =>
    intro w hw
    have h := (ih fun k hk => hu k (hk.trans m.lt_succ_self)).eventuallyEq_of_mem (hs.mem_nhds hw)
    rw [Function.iterate_succ_apply', h.deriv_eq, hu m m.lt_succ_self w hw]

end TauCeti

open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- For every positive error tolerance, a right derivative gives a common right interval on
which the linear-approximation error is bounded by the tolerance times the parameter increment
and the displacement is bounded by `(‖v‖ + ε) * (s - x)`.

Adapted from Ayush Khaitan's Meeks–Yau corner formalization. -/
theorem HasDerivWithinAt.exists_pos_norm_sub_smul_le_and_norm_sub_le {γ : ℝ → E} {v : E} {x ε : ℝ}
    (h : HasDerivWithinAt γ v (Ici x) x) (hε : 0 < ε) :
    ∃ δ > 0, ∀ s ∈ Icc x (x + δ),
      ‖γ s - γ x - (s - x) • v‖ ≤ ε * (s - x) ∧
      ‖γ s - γ x‖ ≤ (‖v‖ + ε) * (s - x) := by
  obtain ⟨u, hu, hb⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp (h.isLittleO.bound hε)
  refine ⟨u - x, sub_pos.2 hu, fun s hs ↦ ?_⟩
  have hsx : 0 ≤ s - x := sub_nonneg.2 hs.1
  have he : ‖γ s - γ x - (s - x) • v‖ ≤ ε * ‖s - x‖ :=
    hb ⟨hs.1, by simpa using hs.2⟩
  rw [Real.norm_eq_abs, abs_of_nonneg hsx] at he
  refine ⟨he, ?_⟩
  have hn := norm_le_insert' (γ s - γ x) ((s - x) • v)
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hsx] at hn
  nlinarith
