/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Tactic.Linarith

/-!
# Derivatives of functions of one variable

For a function `f : 𝕜 → F`, the total derivative `fderiv 𝕜 f x` is
`toSpanSingleton 𝕜 (deriv f x)`, so it vanishes exactly when `deriv f x` does.

For a map from `ℝ` with a right derivative, the linear-approximation error and the displacement
from the base point admit bounds on a common right interval. These bounds allow comparison of
nearby secants using the derivative.

A derivative within `[a, b]` at an endpoint gives the corresponding one-sided derivative
for any function agreeing on that interval, provided `a < b`.

## Main results

* `TauCeti.fderiv_eq_zero_iff_deriv_eq_zero`: `fderiv 𝕜 f x = 0` if and only if `deriv f x = 0`.
* `HasDerivWithinAt.exists_pos_norm_sub_smul_le_and_norm_sub_le`: a right derivative gives
  simultaneous bounds on the linear-approximation error and the displacement.
* `HasDerivWithinAt.Ici_of_eqOn_Icc`, `HasDerivWithinAt.Iic_of_eqOn_Icc`: transfer the right
  derivative at `a` and the left derivative at `b` to a function agreeing on `[a, b]`.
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

namespace HasDerivWithinAt

open Set

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : ℝ → F} {a b : ℝ} {v : F}

/-- For `a < b`, a right derivative within `[a, b]` at `a` transfers to any function agreeing
on the interval, and is a right derivative within `[a, ∞)`. -/
theorem Ici_of_eqOn_Icc (hg : HasDerivWithinAt g v (Icc a b) a) (hab : a < b)
    (h : EqOn f g (Icc a b)) : HasDerivWithinAt f v (Ici a) a :=
  (hg.congr (fun _ hx ↦ h hx) (h (left_mem_Icc.2 hab.le))).mono_of_mem_nhdsWithin
    (Icc_mem_nhdsGE hab)

/-- For `a < b`, a left derivative within `[a, b]` at `b` transfers to any function agreeing
on the interval, and is a left derivative within `(-∞, b]`. -/
theorem Iic_of_eqOn_Icc (hg : HasDerivWithinAt g v (Icc a b) b) (hab : a < b)
    (h : EqOn f g (Icc a b)) : HasDerivWithinAt f v (Iic b) b :=
  (hg.congr (fun _ hx ↦ h hx) (h (right_mem_Icc.2 hab.le))).mono_of_mem_nhdsWithin
    (Icc_mem_nhdsLE hab)

end HasDerivWithinAt
