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
# Existence of a normalized local roots-of-unity cover germ with derivative one

`ConformalMappingPartII` Layer 1 needs the normalized roots-of-unity covering
`F_N : 𝔻 → ℂ ∖ μ_N`. Its full construction is not in main. This file proves the independent
existence statement for the local inverse germ of `J_N = TauCeti.inverseRatio N` at `0`:

there is `f : ℂ → ℂ` analytic at `0`, with `f 0 = 0`, `HasDerivAt f 1 0`, which is a two-sided
local inverse of `J_N` near `0` and omits all `N`th roots of unity near `0` (for `N ≥ 2`).

The proof applies the analytic inverse function theorem to `J_N` at `0` (`J_N(0) = 0`,
`J_N'(0) = 1`) and then `OpenPartialHomeomorph.hasDerivAt_symm` gives derivative
`(1)⁻¹ = 1` for the inverse. The actual normalized cover germ is `x ↦ f (gammaRadius N * x)`;
in particular its derivative at `0` is `gammaRadius N`, but this file does not import
`GammaRadius` and states only the normalized (derivative-one) local inverse.

This is an independent restatement of the local inverse construction; it does not import the
companion `RootsCoverLocal.lean` PR (#78179) and introduces no public `rootsCoverLocal` name, so
once #78179 is merged the local inverse and its derivative can be derived from that API.

## Main result

* `TauCeti.exists_hasDerivAt_one_of_inverseRatio_localInverse`: existence of a normalized local
  inverse `f` of `J_N` at `0` with all the stated properties.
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

/-- **A normalized local roots-of-unity cover germ.** For `N ≥ 2`, there exists an analytic
germ `f` at `0` with `f 0 = 0`, derivative `1` at `0`, inverse to `J_N = inverseRatio N` on both
sides near `0`, and omitting all `N`th roots of unity near `0`. -/
theorem exists_hasDerivAt_one_of_inverseRatio_localInverse (N : ℕ) (hN : 2 ≤ N) :
    ∃ f : ℂ → ℂ, AnalyticAt ℂ f 0 ∧ f 0 = 0 ∧ HasDerivAt f 1 0 ∧
      (fun x => inverseRatio N (f x)) =ᶠ[𝓝 0] id ∧
      (fun z => f (inverseRatio N z)) =ᶠ[𝓝 0] id ∧
      ∀ᶠ x in 𝓝 0, f x ^ N ≠ 1 := by
  obtain ⟨hΘeq, h0src, -, hΘana, hsymmana⟩ := localInverseHomeomorph_spec N
  set Θ := localInverseHomeomorph N
  have hΘ0 : Θ 0 = 0 := by
    rw [hΘeq, inverseRatio_zero]
  have h0target : (0 : ℂ) ∈ Θ.target := by
    rw [← hΘ0]
    exact Θ.map_source h0src
  have hΘsymm0 : Θ.symm 0 = 0 := by
    have h := Θ.left_inv h0src
    simpa [hΘ0] using h
  have hΘana0 : AnalyticAt ℂ Θ 0 := by
    rw [hΘeq]
    exact analyticAt_inverseRatio_zero N
  have hderivΘ : deriv Θ 0 = 1 := by
    rw [hΘeq, deriv_inverseRatio_zero N]
  have hΘderiv : HasDerivAt Θ 1 0 := by
    have h := hΘana0.differentiableAt.hasDerivAt
    simpa [hderivΘ] using h
  have hsymm : HasDerivAt Θ.symm (1 : ℂ)⁻¹ 0 :=
    Θ.hasDerivAt_symm h0target one_ne_zero (by simpa [hΘsymm0] using hΘderiv)
  have hsymm' : HasDerivAt Θ.symm 1 0 := by simpa using hsymm
  refine ⟨⇑Θ.symm, hsymmana 0 h0target, hΘsymm0, hsymm', ?_, ?_, ?_⟩
  · filter_upwards [Θ.open_target.mem_nhds h0target] with x hx
    change inverseRatio N (Θ.symm x) = x
    rw [← hΘeq]
    exact Θ.right_inv hx
  · filter_upwards [Θ.open_source.mem_nhds h0src] with z hz
    change Θ.symm (inverseRatio N z) = z
    rw [← hΘeq]
    exact Θ.left_inv hz
  · have h0pow : (0 : ℂ) ^ N ≠ 1 := by
      rw [zero_pow (by omega)]
      norm_num
    have hopen : IsOpen {x : ℂ | x ^ N ≠ 1} :=
      isOpen_compl_singleton.preimage (continuous_pow N)
    have hmem : Θ.symm 0 ∈ {x : ℂ | x ^ N ≠ 1} := by
      change Θ.symm 0 ^ N ≠ 1
      rw [hΘsymm0]
      exact h0pow
    exact (hsymmana 0 h0target).continuousAt.preimage_mem_nhds (hopen.mem_nhds hmem)

end TauCeti
