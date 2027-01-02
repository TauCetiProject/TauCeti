/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import TauCeti.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Vanishing derivatives of locally constant functions

A function from `ℝ` to a normed space that is constant on `[b, ∞)` has vanishing (total)
derivative on `[b, ∞)`; one that is constant on `(-∞, a]` and on `[b, ∞)` has vanishing
derivative at every point outside `(a, b)`; one that is constant on the interval between two
distinct points has vanishing derivative on that closed interval, all with no regularity
assumption. Similarly, a function on `X × 𝕜` that is independent of the last coordinate near a
point has zero derivative in that coordinate there. Consequently a `C¹` monotone function on `ℝ`
constant on `[b, ∞)`, such as a smooth cutoff, has derivative bounded on every half line `[a, ∞)`.

## Main results

* `HasDerivAt.eq_zero_of_eventually_const`: a derivative of a locally constant function is zero.
* `TauCeti.deriv_eq_zero_of_forall_le_eq`: a function `ℝ → E` constant on `[b, ∞)` has zero
  derivative there.
* `TauCeti.deriv_eq_zero_of_not_mem_Ioo`: a function `ℝ → E` constant on `(-∞, a]` and on `[b, ∞)`
  has zero derivative outside `(a, b)`.
* `TauCeti.deriv_eq_zero_of_forall_mem_uIcc_eq`: a function `ℝ → E` constant on `uIcc s t`, for
  `s ≠ t`, has zero derivative there.
* `TauCeti.deriv_prodMk_eq_zero_of_eventually_eq`: a function on `X × 𝕜` locally independent of
  the last coordinate has zero derivative in that coordinate.
* `Monotone.exists_forall_deriv_mem_Icc_of_eqOn_Ici`: a `C¹` monotone function constant on
  `[b, ∞)` has derivative in an interval `[0, K]` on `[a, ∞)`.
-/

public section

open Filter Set Topology

/-- A derivative of a function constant on a neighbourhood of the point is zero. -/
theorem HasDerivAt.eq_zero_of_eventually_const {𝕜 E : Type*}
    [NontriviallyNormedField 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    [ContinuousAdd E] [ContinuousSMul 𝕜 E] [T2Space E]
    {f : 𝕜 → E} {f' : E} {t : 𝕜} {c : E} (hf : HasDerivAt f f' t)
    (h : f =ᶠ[𝓝 t] fun _ ↦ c) : f' = 0 := by
  simpa using DFunLike.congr_fun (hf.hasFDerivAt.eq_zero_of_eventually_const h) 1

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A function `ℝ → E` that is constant on `[b, ∞)` has vanishing derivative at every point of
`[b, ∞)`, including `b` itself, with no regularity assumption. -/
theorem deriv_eq_zero_of_forall_le_eq {μ : ℝ → E} {b r : ℝ} {c : E}
    (hhigh : ∀ t, b ≤ t → μ t = c) (hr : b ≤ r) : deriv μ r = 0 :=
  ((hasDerivWithinAt_const r (Ici b) c).congr (fun t ht ↦ hhigh t ht)
    (hhigh r hr)).deriv_eq_zero (uniqueDiffOn_Ici b r hr)

/-- A function `ℝ → E` that is constant on `(-∞, b)` has vanishing derivative at every point of
`(-∞, b)`, with no regularity assumption. -/
theorem deriv_eq_zero_of_forall_lt_eq {μ : ℝ → E} {b r : ℝ} {c : E}
    (hlow : ∀ t < b, μ t = c) (hr : r < b) : deriv μ r = 0 := by
  have h : μ =ᶠ[𝓝 r] fun _ ↦ c := Filter.eventually_of_mem (Iio_mem_nhds hr) hlow
  rw [h.deriv_eq, deriv_const]

/-- A function `ℝ → E` that is constant on `(-∞, a]` and on `[b, ∞)` has vanishing derivative
outside `(a, b)`. This is a statement about Lean's total `deriv`, which is zero wherever the
function is not differentiable; it does not assert that the function is differentiable at the
endpoints `a` and `b`. -/
theorem deriv_eq_zero_of_not_mem_Ioo {μ : ℝ → E} {a b : ℝ} {c : E}
    (hlow : ∀ r ≤ a, μ r = μ a) (hhigh : ∀ r, b ≤ r → μ r = c) :
    ∀ r ∉ Ioo a b, deriv μ r = 0 := by
  intro r hr
  rcases not_and_or.1 (by simpa only [mem_Ioo] using hr) with h | h
  · have hr' : r ≤ a := not_lt.1 h
    exact ((hasDerivWithinAt_const r (Iic a) (μ a)).congr (fun x hx ↦ hlow x hx)
      (hlow r hr')).deriv_eq_zero (uniqueDiffOn_Iic a r hr')
  · exact deriv_eq_zero_of_forall_le_eq hhigh (not_lt.1 h)

/-- A function `ℝ → E` that is constant on the interval `uIcc s t` between two distinct points
has vanishing derivative at every point of it, including `s` and `t` themselves, with no
regularity assumption. -/
theorem deriv_eq_zero_of_forall_mem_uIcc_eq {μ : ℝ → E} {s t r : ℝ} {c : E} (hst : s ≠ t)
    (h : ∀ σ ∈ uIcc s t, μ σ = c) (hr : r ∈ uIcc s t) : deriv μ r = 0 :=
  ((hasDerivWithinAt_const r (uIcc s t) c).congr h (h r hr)).deriv_eq_zero
    (uniqueDiffOn_uIcc hst r hr)

/-- A function on `X × 𝕜` independent of the last coordinate near `(x, t₀)` has zero derivative
in that coordinate at `(x, t₀)`. -/
theorem deriv_prodMk_eq_zero_of_eventually_eq {𝕜 F X : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [TopologicalSpace X] {f : X × 𝕜 → F} {x : X}
    {t₀ : 𝕜} (hf : ∀ᶠ z in 𝓝 (x, t₀), f z = f (z.1, t₀)) : deriv (fun s ↦ f (x, s)) t₀ = 0 := by
  have h : (fun s ↦ f (x, s)) =ᶠ[𝓝 t₀] fun _ ↦ f (x, t₀) :=
    ((continuous_const.prodMk continuous_id).tendsto t₀).eventually hf
  rw [h.deriv_eq, deriv_const]

end TauCeti

/-- A `C¹` monotone function which is constant on `[b, ∞)` has derivative in an interval `[0, K]` on
every half line `[a, ∞)`. -/
theorem Monotone.exists_forall_deriv_mem_Icc_of_eqOn_Ici {f : ℝ → ℝ} {b c : ℝ} (hf : Monotone f)
    (hfd : ContDiff ℝ 1 f) (hfc : EqOn f (fun _ ↦ c) (Ici b)) (a : ℝ) :
    ∃ K ≥ 0, ∀ x, a ≤ x → deriv f x ∈ Icc 0 K := by
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn
    (hfd.continuous_deriv le_rfl).continuousOn
  refine ⟨max K 0, le_max_right _ _, fun x hx ↦ ⟨hf.deriv_nonneg, ?_⟩⟩
  rcases le_or_gt x b with hxb | hxb
  · exact le_max_of_le_left ((Real.le_norm_self _).trans (hK x ⟨hx, hxb⟩))
  · rw [TauCeti.deriv_eq_zero_of_forall_le_eq (c := c) (fun t ht ↦ hfc (mem_Ici.2 ht)) hxb.le]
    exact le_max_right _ _
