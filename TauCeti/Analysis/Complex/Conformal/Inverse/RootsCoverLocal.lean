/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Analytic.Inverse
public import TauCeti.Analysis.Complex.Conformal.Inverse.RootsCover

/-!
# A local inverse of the roots-of-unity inverse germ

`ConformalMappingPartII` Layer 1 needs the normalized roots-of-unity covering
`F_N : 𝔻 → ℂ \ μ_N`. Its full construction requires noncompact uniformization and is not yet in
main. This file supplies the local inverse germ of `J_N = TauCeti.inverseRatio N` at `0`, which is
the normalized local inverse of `F_N`.

`J_N` is analytic at `0`, satisfies `J_N(0) = 0` and `J_N'(0) = 1`; the analytic inverse theorem
(`AnalyticAt.exists_openPartialHomeomorph`) therefore gives an open local homeomorphism
whose source and target are neighbourhoods of `0`, whose underlying map is `J_N`, and whose inverse
is analytic on its target. `TauCeti.rootsCoverLocal N` is that local inverse (and `0` for `N < 2`).

The actual normalized cover is `x ↦ rootsCoverLocal N (gammaRadius N * x)` (with `gammaRadius N` the
positive real Gamma radius), because `J_N` is `gammaRadius N` times the inverse of `F_N`; since
`gammaRadius` is not needed for the local inverse properties, this file does not import it.

## Main results

* `TauCeti.rootsCoverLocal`: the local inverse of `J_N` at `0`.
* `TauCeti.rootsCoverLocal_zero`: `rootsCoverLocal N 0 = 0` for `N ≥ 2`.
* `TauCeti.analyticAt_rootsCoverLocal_zero`: `rootsCoverLocal N` is analytic at `0`.
* `TauCeti.rootsCoverLocal_inverseRatio_eventuallyEq`:
  `rootsCoverLocal N (J_N z) = z` near `0`.
* `TauCeti.inverseRatio_rootsCoverLocal_eventuallyEq`:
  `J_N (rootsCoverLocal N x) = x` near `0`.
* `TauCeti.rootsCoverLocal_pow_ne_one_eventually`:
  `rootsCoverLocal N x ^ N ≠ 1` near `0` (with `N ≥ 2`), so the local branch omits all `N`th
  roots of unity.
-/

public section

noncomputable section

open Complex Filter Metric Set Topology
open scoped Topology

namespace TauCeti

/-- The analytic inverse theorem applied to `J_N = inverseRatio N` at `0`. -/
private lemma rootsLocalHomeomorph_exists (N : ℕ) :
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

/-- The chosen open local homeomorphism realizing the local inverse of `J_N` at `0`. -/
private noncomputable def rootsLocalHomeomorph (N : ℕ) (_hN : 2 ≤ N) :
    OpenPartialHomeomorph ℂ ℂ :=
  Classical.choose (rootsLocalHomeomorph_exists N)

private lemma rootsLocalHomeomorph_spec (N : ℕ) (hN : 2 ≤ N) :
    (⇑(rootsLocalHomeomorph N hN) : ℂ → ℂ) = inverseRatio N ∧
      (0 : ℂ) ∈ (rootsLocalHomeomorph N hN).source ∧
      (rootsLocalHomeomorph N hN).source ⊆ ball 0 1 ∧
      AnalyticOnNhd ℂ (inverseRatio N) (rootsLocalHomeomorph N hN).source ∧
      AnalyticOnNhd ℂ (rootsLocalHomeomorph N hN).symm (rootsLocalHomeomorph N hN).target :=
  Classical.choose_spec (rootsLocalHomeomorph_exists N)

/-- The local inverse of `J_N = TauCeti.inverseRatio N` at `0`; `0` for `N < 2`. -/
noncomputable def rootsCoverLocal (N : ℕ) (x : ℂ) : ℂ :=
  if hN : 2 ≤ N then (rootsLocalHomeomorph N hN).symm x else 0

private lemma rootsCoverLocal_eq_symm {N : ℕ} (hN : 2 ≤ N) :
    rootsCoverLocal N = (rootsLocalHomeomorph N hN).symm := by
  funext x
  simp only [rootsCoverLocal, dite_eq_left hN]

/-- The local inverse of `J_N` sends `0` to `0`. -/
theorem rootsCoverLocal_zero {N : ℕ} (hN : 2 ≤ N) : rootsCoverLocal N 0 = 0 := by
  rw [rootsCoverLocal_eq_symm hN]
  have hspec := rootsLocalHomeomorph_spec N hN
  have hΘ0 : rootsLocalHomeomorph N hN 0 = 0 := by
    rw [hspec.1, inverseRatio_zero]
  have h := (rootsLocalHomeomorph N hN).left_inv hspec.2.1
  simpa [hΘ0] using h

/-- The local inverse `rootsCoverLocal N` is analytic at `0`. -/
theorem analyticAt_rootsCoverLocal_zero {N : ℕ} (hN : 2 ≤ N) :
    AnalyticAt ℂ (rootsCoverLocal N) 0 := by
  rw [rootsCoverLocal_eq_symm hN]
  have hspec := rootsLocalHomeomorph_spec N hN
  have hΘ0 : rootsLocalHomeomorph N hN 0 = 0 := by
    rw [hspec.1, inverseRatio_zero]
  have h0target : (0 : ℂ) ∈ (rootsLocalHomeomorph N hN).target := by
    rw [← hΘ0]
    exact (rootsLocalHomeomorph N hN).map_source hspec.2.1
  exact hspec.2.2.2.2 0 h0target

/-- Near `0`, the local inverse is a right inverse of `J_N`:
`inverseRatio N (rootsCoverLocal N x) = x`. -/
theorem inverseRatio_rootsCoverLocal_eventuallyEq {N : ℕ} (hN : 2 ≤ N) :
    (fun x => inverseRatio N (rootsCoverLocal N x)) =ᶠ[𝓝 0] id := by
  have hspec := rootsLocalHomeomorph_spec N hN
  have hΘ0 : rootsLocalHomeomorph N hN 0 = 0 := by
    rw [hspec.1, inverseRatio_zero]
  have h0target : (0 : ℂ) ∈ (rootsLocalHomeomorph N hN).target := by
    rw [← hΘ0]
    exact (rootsLocalHomeomorph N hN).map_source hspec.2.1
  filter_upwards [(rootsLocalHomeomorph N hN).open_target.mem_nhds h0target] with x hx
  rw [rootsCoverLocal_eq_symm hN]
  rw [← hspec.1]
  exact (rootsLocalHomeomorph N hN).right_inv hx

/-- Near `0`, the local inverse is a left inverse of `J_N`:
`rootsCoverLocal N (inverseRatio N z) = z`. -/
theorem rootsCoverLocal_inverseRatio_eventuallyEq {N : ℕ} (hN : 2 ≤ N) :
    (fun z => rootsCoverLocal N (inverseRatio N z)) =ᶠ[𝓝 0] id := by
  have hspec := rootsLocalHomeomorph_spec N hN
  filter_upwards [(rootsLocalHomeomorph N hN).open_source.mem_nhds hspec.2.1] with z hz
  rw [rootsCoverLocal_eq_symm hN]
  rw [← hspec.1]
  exact (rootsLocalHomeomorph N hN).left_inv hz

/-- Near `0`, the local inverse omits all `N`th roots of unity:
`rootsCoverLocal N x ^ N ≠ 1` for `N ≥ 2`. -/
theorem rootsCoverLocal_pow_ne_one_eventually {N : ℕ} (hN : 2 ≤ N) :
    ∀ᶠ x in 𝓝 0, (rootsCoverLocal N x) ^ N ≠ 1 := by
  have h0 : (0 : ℂ) ^ N ≠ 1 := by
    rw [zero_pow (by omega)]
    norm_num
  have hopen : IsOpen {x : ℂ | x ^ N ≠ 1} :=
    isOpen_compl_singleton.preimage (continuous_pow N)
  have hmem : rootsCoverLocal N 0 ∈ {x : ℂ | x ^ N ≠ 1} := by
    change rootsCoverLocal N 0 ^ N ≠ 1
    rw [rootsCoverLocal_zero hN]
    exact h0
  exact (analyticAt_rootsCoverLocal_zero hN).continuousAt.preimage_mem_nhds
    (hopen.mem_nhds hmem)

end TauCeti
