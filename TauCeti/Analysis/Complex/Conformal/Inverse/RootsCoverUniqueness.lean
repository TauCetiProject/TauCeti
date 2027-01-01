/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import TauCeti.Analysis.Analytic.Inverse
public import TauCeti.Analysis.Complex.Conformal.Inverse.RootsCover

/-!
# Uniqueness and derivative of normalized local inverses of `J_N`

Let `J_N = TauCeti.inverseRatio N` (`N ≥ 2`). A normalized local inverse germ at `0` is an analytic
function `f` with `f 0 = 0` and `J_N (f x) = x` near `0`. This file proves that such germs are
unique and have derivative `1` at `0`:

* `TauCeti.localInverse_inverseRatio_unique`: two analytic right inverses of `J_N` at `0` agree
  eventually near `0`.
* `TauCeti.hasDerivAt_one_of_inverseRatio_localInverse`: every such right inverse has derivative
  `1` at `0`.

The proof uses the analytic inverse function theorem for `J_N` at `0` (`J_N(0) = 0`,
`J_N'(0) = 1`): its local inverse `Θ.symm` has derivative `1` at `0` by
`OpenPartialHomeomorph.hasDerivAt_symm`, and any analytic right inverse `f` with `f 0 = 0` lands in
`Θ.source` near `0`, where `Θ (f x) = x`, so `f = Θ.symm` near `0`.

This is independent of the unmerged companion PRs `RootsCoverLocal.lean` (#78179) and
`RootsCoverDeriv.lean` (#78186); it does not import them and introduces no public `rootsCoverLocal`
name. Once they are merged, these statements become corollaries of their local inverse API.

## Main results

* `TauCeti.localInverse_inverseRatio_unique`
* `TauCeti.hasDerivAt_one_of_inverseRatio_localInverse`
-/

public section

noncomputable section

open Complex Filter Metric Set Topology
open scoped Topology

namespace TauCeti

/-- The analytic inverse theorem applied to `J_N = inverseRatio N` at `0`. -/
private lemma localInverseHomeomorph_exists (N : ℕ) :
    ∃ Θ : OpenPartialHomeomorph ℂ ℂ,
      (⇑Θ : ℂ → ℂ) = inverseRatio N ∧ (0 : ℂ) ∈ Θ.source ∧
        Θ.source ⊆ ball 0 1 ∧
        AnalyticOnNhd ℂ (inverseRatio N) Θ.source ∧
        AnalyticOnNhd ℂ Θ.symm Θ.target := by
  have hana : AnalyticAt ℂ (inverseRatio N) 0 := analyticAt_inverseRatio_zero N
  have hfderiv : fderiv ℂ (inverseRatio N) 0 =
      (ContinuousLinearEquiv.refl ℂ ℂ : ℂ →L[ℂ] ℂ) := by
    apply ContinuousLinearMap.ext
    intro y
    rw [fderiv_eq_deriv_mul, deriv_inverseRatio_zero N]
    simp
  exact hana.exists_openPartialHomeomorph (L := ContinuousLinearEquiv.refl ℂ ℂ) hfderiv
    (s := ball 0 1) (ball_mem_nhds (0 : ℂ) zero_lt_one)

/-- The chosen open local homeomorphism giving the inverse of `J_N` at `0`. -/
private noncomputable def localInverseHomeomorph (N : ℕ) : OpenPartialHomeomorph ℂ ℂ :=
  Classical.choose (localInverseHomeomorph_exists N)

private lemma localInverseHomeomorph_spec (N : ℕ) :
    (⇑(localInverseHomeomorph N) : ℂ → ℂ) = inverseRatio N ∧
      (0 : ℂ) ∈ (localInverseHomeomorph N).source ∧
      (localInverseHomeomorph N).source ⊆ ball 0 1 ∧
      AnalyticOnNhd ℂ (inverseRatio N) (localInverseHomeomorph N).source ∧
      AnalyticOnNhd ℂ (localInverseHomeomorph N).symm (localInverseHomeomorph N).target :=
  Classical.choose_spec (localInverseHomeomorph_exists N)

/-- An analytic right inverse `f` of `J_N` at `0` with `f 0 = 0` agrees eventually near `0` with
the local inverse `Θ.symm` from the inverse function theorem. -/
private lemma localInverse_eventuallyEq_symm {N : ℕ} {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (hf0 : f 0 = 0) (hfright : (fun x => inverseRatio N (f x)) =ᶠ[𝓝 0] id) :
    f =ᶠ[𝓝 0] (localInverseHomeomorph N).symm := by
  obtain ⟨hΘeq, h0src, -, -, -⟩ := localInverseHomeomorph_spec N
  set Θ := localInverseHomeomorph N
  have hcont : ContinuousAt f 0 := hf.continuousAt
  have hmem : ∀ᶠ x in 𝓝 0, f x ∈ Θ.source :=
    hcont.preimage_mem_nhds (Θ.open_source.mem_nhds (by rw [hf0]; exact h0src))
  filter_upwards [hmem, hfright] with x hx hfx
  have hΘf : Θ (f x) = x := by
    rw [hΘeq]
    exact hfx
  calc f x = Θ.symm (Θ (f x)) := (Θ.left_inv hx).symm
    _ = Θ.symm x := by rw [hΘf]

/-- **Uniqueness of normalized local inverses of `J_N`.** Two analytic functions at `0` with
`f 0 = g 0 = 0` which are right inverses of `J_N` near `0` agree eventually near `0`. -/
theorem localInverse_inverseRatio_unique {N : ℕ} {f g : ℂ → ℂ}
    (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) (hf0 : f 0 = 0) (hg0 : g 0 = 0)
    (hfright : (fun x => inverseRatio N (f x)) =ᶠ[𝓝 0] id)
    (hgright : (fun x => inverseRatio N (g x)) =ᶠ[𝓝 0] id) :
    f =ᶠ[𝓝 0] g :=
  (localInverse_eventuallyEq_symm hf hf0 hfright).trans
    (localInverse_eventuallyEq_symm hg hg0 hgright).symm

/-- **Derivative of a normalized local inverse of `J_N`.** Every analytic right inverse `f` of
`J_N` near `0` with `f 0 = 0` has derivative `1` at `0`. -/
theorem hasDerivAt_one_of_inverseRatio_localInverse {N : ℕ} {f : ℂ → ℂ}
    (hf : AnalyticAt ℂ f 0) (hf0 : f 0 = 0)
    (hfright : (fun x => inverseRatio N (f x)) =ᶠ[𝓝 0] id) :
    HasDerivAt f 1 0 := by
  obtain ⟨hΘeq, h0src, -, -, -⟩ := localInverseHomeomorph_spec N
  set Θ := localInverseHomeomorph N
  have hΘ0 : Θ 0 = 0 := by
    rw [hΘeq, inverseRatio_zero]
  have h0target : (0 : ℂ) ∈ Θ.target := by
    rw [← hΘ0]
    exact Θ.map_source h0src
  have hΘsymm0 : Θ.symm 0 = 0 := by
    simpa [hΘ0] using Θ.left_inv h0src
  have hΘana0 : AnalyticAt ℂ Θ 0 := by
    rw [hΘeq]
    exact analyticAt_inverseRatio_zero N
  have hderivΘ : deriv Θ 0 = 1 := by
    rw [hΘeq, deriv_inverseRatio_zero N]
  have hΘderiv : HasDerivAt Θ 1 0 := by
    have h := hΘana0.differentiableAt.hasDerivAt
    simpa [hderivΘ] using h
  have hsymm : HasDerivAt Θ.symm 1 0 := by
    have h := Θ.hasDerivAt_symm h0target one_ne_zero (by simpa [hΘsymm0] using hΘderiv)
    simpa using h
  have hfeq : f =ᶠ[𝓝 0] Θ.symm := localInverse_eventuallyEq_symm hf hf0 hfright
  exact hsymm.congr_of_eventuallyEq hfeq

end TauCeti
