/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import TauCeti.Analysis.Calculus.Deriv.Indicator

/-!
# Iterated derivatives of indicators and local selectors

Cutting a function off outside an open set `s` does not change its iterated derivatives at points
of `s`, since the indicator agrees with the function near such a point
(`TauCeti.iteratedDeriv_indicator_of_mem`). A local selector of any smooth vector-valued branch
and zero has at each order either
the branch's iterated derivative or zero
(`TauCeti.iteratedDeriv_eq_or_zero_of_eventually_eq_or_zero`).
-/

public section

open scoped Topology

namespace TauCeti

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- On an open set `s`, the iterated derivatives of the indicator `s.indicator f` at a point of `s`
are those of `f`. -/
theorem iteratedDeriv_indicator_of_mem {s : Set 𝕜} (hs : IsOpen s) {f : 𝕜 → E} {x : 𝕜}
    (hx : x ∈ s) (j : ℕ) : iteratedDeriv j (s.indicator f) x = iteratedDeriv j f x := by
  refine Filter.EventuallyEq.iteratedDeriv_eq j ?_
  filter_upwards [hs.mem_nhds hx] with y hy
  exact Set.indicator_of_mem hy f

/-- A local selector of a smooth vector-valued branch and zero has at each order either
that branch's iterated derivative or zero. Order `n` needs only local `C^(n - 1)` regularity
of the branch, and order zero needs none. No regularity of the selector is required. -/
theorem iteratedDeriv_eq_or_zero_of_eventually_eq_or_zero {f p : 𝕜 → E} {x : 𝕜}
    (n : ℕ) (hp : n = 0 ∨ ContDiffAt 𝕜 (n - 1 : ℕ) p x) (h : ∀ᶠ z in 𝓝 x, f z = p z ∨ f z = 0) :
    iteratedDeriv n f x = iteratedDeriv n p x ∨ iteratedDeriv n f x = 0 := by
  induction n generalizing f p x with
  | zero => simpa using Filter.Eventually.self_of_nhds h
  | succ n ih =>
    have hpn : ContDiffAt 𝕜 n p x := by
      simpa only [Nat.succ_sub_one] using hp.resolve_left (Nat.succ_ne_zero n)
    have hd : ∀ᶠ z in 𝓝 x, iteratedDeriv n f z = iteratedDeriv n p z ∨
        iteratedDeriv n f z = 0 := by
      filter_upwards [eventually_eventually_nhds.mpr h, hpn.eventually (by simp)] with z hz hpz
      exact ih (Or.inr (hpz.of_le (by exact_mod_cast Nat.sub_le n 1))) hz
    have hc : ContinuousAt (iteratedDeriv n p) x := by
      obtain ⟨U, hU, hx, hUp⟩ := hpn.contDiffOn' le_rfl (by simp)
      have hUp' : ContDiffOn 𝕜 n p U := by simpa using hUp
      have hcont := hUp'.continuousOn_iteratedDerivWithin le_rfl hU.uniqueDiffOn
      have hgerm : iteratedDerivWithin n p U =ᶠ[𝓝 x] iteratedDeriv n p := by
        filter_upwards [hU.mem_nhds hx] with z hz
        exact iteratedDerivWithin_of_isOpen hU hz
      exact (hcont.continuousAt (hU.mem_nhds hx)).congr_of_eventuallyEq hgerm.symm
    simpa only [iteratedDeriv_succ, id_eq] using
      TauCeti.deriv_eq_or_zero_of_eventually_eq_or_zero hc hd

end TauCeti
