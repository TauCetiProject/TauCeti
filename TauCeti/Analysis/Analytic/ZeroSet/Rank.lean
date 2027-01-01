/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-!
# Rank of parametrizations of analytic zero sets

Let `f` be analytic on a preconnected set `G` of a finite-dimensional space `E` over a complete
nontrivially normed field, and not identically zero on `G`. A map `Ψ` that sends a point `q` into
`G`, has a strict derivative at `q`, and along which `f` vanishes near `q`, has rank less than
`finrank 𝕜 E` at `q` (`AnalyticOnNhd.finrank_range_lt_of_comp_eventuallyEq_zero`). Otherwise `Ψ`
would be open at `q` by the inverse function theorem, so `f` would vanish on a neighbourhood of a
point of `G`, and hence on all of `G` by the identity theorem.
-/

public section

open Filter Module Topology

variable {𝕜 E F Q : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup Q] [NormedSpace 𝕜 Q]
  {f : E → F} {G : Set E}

/-- **Parametrizations of analytic zero sets drop rank.** Let `f` be analytic on a preconnected
set `G` and not identically zero there. If a map `Ψ` with strict derivative `Ψ'` at `q` sends `q`
into `G`, and `f ∘ Ψ` vanishes near `q`, then `Ψ'` has rank less than `finrank 𝕜 E`. -/
theorem AnalyticOnNhd.finrank_range_lt_of_comp_eventuallyEq_zero (hf : AnalyticOnNhd 𝕜 f G)
    (hG : IsPreconnected G) (hne : ∃ x ∈ G, f x ≠ 0) {Ψ : Q → E} {Ψ' : Q →L[𝕜] E} {q : Q}
    (hΨ : HasStrictFDerivAt Ψ Ψ' q) (hq : Ψ q ∈ G) (h0 : f ∘ Ψ =ᶠ[𝓝 q] 0) :
    finrank 𝕜 (LinearMap.range (Ψ' : Q →ₗ[𝕜] E)) < finrank 𝕜 E := by
  have : CompleteSpace E := FiniteDimensional.completeSpace 𝕜 E
  -- Otherwise `Ψ` would be open at `q`, and `f` would vanish on a neighbourhood of a point of `G`.
  refine lt_of_le_of_ne (Submodule.finrank_le _) fun heq ↦ ?_
  have hsurj : Ψ'.range = ⊤ := by simpa using Submodule.eq_top_of_finrank_eq heq
  -- Restrict `Ψ` to the copy `e ↦ q + g e` of `E`, for a right inverse `g` of `Ψ'`.
  obtain ⟨g, hg⟩ := Ψ'.exists_rightInverse_of_surjective hsurj
  have hφ : HasStrictFDerivAt (fun e ↦ q + g e) g 0 := g.hasStrictFDerivAt.const_add q
  have hΨφ : HasStrictFDerivAt (Ψ ∘ fun e ↦ q + g e) (ContinuousLinearMap.id 𝕜 E) 0 := by
    have hΨ₀ : HasStrictFDerivAt Ψ Ψ' (q + g 0) := by simpa using hΨ
    rw [← hg]
    exact hΨ₀.comp 0 hφ
  have hmap := hΨφ.map_nhds_eq_of_surj (by simp)
  have hf0 : f =ᶠ[𝓝 (Ψ q)] 0 := by
    rw [show Ψ q = (Ψ ∘ fun e ↦ q + g e) 0 by simp, ← hmap]
    exact Filter.eventually_map.2 ((by simpa using hφ.continuousAt.tendsto :
      Tendsto (fun e ↦ q + g e) (𝓝 0) (𝓝 q)).eventually h0)
  obtain ⟨x, hx, hfx⟩ := hne
  exact hfx (hf.eqOn_zero_of_preconnected_of_eventuallyEq_zero hG hq hf0 hx)
