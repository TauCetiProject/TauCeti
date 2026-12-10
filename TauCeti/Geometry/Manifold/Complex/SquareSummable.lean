/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Geometry.Manifold.MFDeriv.Defs
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Geometry.Manifold.ContMDiff.Analytic

/-!
# Holomorphic maps into `ℓ²`

Let `M` be a complex manifold modelled on a finite-dimensional complex normed space `E`, and let
`h k : M → ℂ`, for `k` in an arbitrary index type `κ`, be global holomorphic functions which are
locally dominated by summable constants: every point has a neighbourhood `U` and a summable family
`u` with `‖h k y‖ ≤ u k` for all `k` and all `y ∈ U`. Then `y ↦ (h k y)ₖ` is a holomorphic map from
`M` to the Hilbert space `ℓ²(κ, ℂ)` (`TauCeti.exists_mdifferentiable_lp_apply_eq`). Reindexing
along an injection `κ → ℕ` gives a holomorphic map into `ℓ²(ℕ, ℂ)`
(`TauCeti.exists_mdifferentiable_lp_nat_apply_eq`).

In coordinates the map is the series `∑ₖ h k y • δₖ` of the basis vectors `δₖ` of `ℓ²`, which is
dominated on `U` by `∑ₖ u k`, so it is analytic by Osgood's lemma
(`TauCeti.analyticOnNhd_tsum_of_summable_norm_of_finiteDimensional`). Squared norms of such maps
are the classical source of smooth plurisubharmonic functions `∑ₖ ‖h k‖²` on complex manifolds.
-/

public section

open Filter Set Topology
open scoped Manifold ENNReal

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) 1 M]
  {κ : Type*} {h : κ → M → ℂ}

/-- **Holomorphic maps into `ℓ²`.** A family of global holomorphic functions `h k : M → ℂ` on a
complex manifold modelled on a finite-dimensional space, locally dominated by summable families of
constants, is the family of coordinates of a holomorphic map `M → ℓ²(κ, ℂ)`. -/
theorem exists_mdifferentiable_lp_apply_eq (hh : ∀ k, MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ) (h k))
    (hdom : ∀ x, ∃ U ∈ 𝓝 x, ∃ u : κ → ℝ, Summable u ∧ ∀ k, ∀ y ∈ U, ‖h k y‖ ≤ u k) :
    ∃ G : M → lp (fun _ : κ ↦ ℂ) 2,
      MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, lp (fun _ : κ ↦ ℂ) 2) G ∧ ∀ x k, G x k = h k x := by
  classical
  -- The coordinates at each point are summable, so they lie in `ℓ¹ ⊆ ℓ²`.
  have hmem (x : M) : Memℓp (fun k ↦ h k x) 2 := by
    obtain ⟨U, hU, u, hu, hhu⟩ := hdom x
    have hs : Summable fun k ↦ ‖h k x‖ :=
      hu.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ hhu k x (mem_of_mem_nhds hU)
    exact (memℓp_gen (p := 1) (by simpa using hs)).of_exponent_ge (by norm_num)
  set G : M → lp (fun _ : κ ↦ ℂ) 2 := fun x ↦ ⟨fun k ↦ h k x, hmem x⟩
  have hG (y : M) : G y = ∑' k, h k y • lp.single (E := fun _ : κ ↦ ℂ) 2 k 1 := by
    refine ((lp.hasSum_single (by norm_num) (G y)).tsum_eq.symm.trans (tsum_congr fun k ↦ ?_))
    rw [← lp.single_smul, smul_eq_mul, mul_one]
  refine ⟨G, fun x ↦ ?_, fun _ _ ↦ rfl⟩
  obtain ⟨U, hU, u, hu, hhu⟩ := hdom x
  -- In the preferred chart at `x`, `G` is a dominated series of holomorphic functions on the open
  -- set `W` of coordinates of points of `interior U`.
  set W := (extChartAt 𝓘(ℂ, E) x).target ∩ (extChartAt 𝓘(ℂ, E) x).symm ⁻¹' interior U
  have hW : IsOpen W := (continuousOn_extChartAt_symm x).isOpen_inter_preimage
    (isOpen_extChartAt_target x) isOpen_interior
  have hxW : extChartAt 𝓘(ℂ, E) x x ∈ W :=
    ⟨mem_extChartAt_target x, by simpa using mem_interior_iff_mem_nhds.2 hU⟩
  have hdiff (k : κ) : DifferentiableOn ℂ
      (fun z ↦ h k ((extChartAt 𝓘(ℂ, E) x).symm z) • lp.single (E := fun _ : κ ↦ ℂ) 2 k 1) W := by
    have := ((mdifferentiableOn_iff.1 ((hh k).mdifferentiableOn (s := univ))).2 x (h k x)).mono
      fun z (hz : z ∈ W) ↦ ⟨hz.1, by simp⟩
    exact (by simpa [Function.comp_def] using this : DifferentiableOn ℂ _ W).smul_const _
  have hbound (k : κ) (z : E) (hz : z ∈ W) :
      ‖h k ((extChartAt 𝓘(ℂ, E) x).symm z) • lp.single (E := fun _ : κ ↦ ℂ) 2 k 1‖ ≤ u k := by
    rw [norm_smul, lp.norm_single (by norm_num), norm_one, mul_one]
    exact hhu k _ (interior_subset (s := U) (by simpa using hz.2))
  have han := analyticOnNhd_tsum_of_summable_norm_of_finiteDimensional hu hdiff hW hbound _ hxW
  refine (contMDiffAt_omega_iff_analyticAt.2 ?_).mdifferentiableAt (by simp)
  simpa only [Function.comp_def, hG] using han

/-- **Holomorphic maps into `ℓ²(ℕ)`.** A family of global holomorphic functions `h k : M → ℂ`,
locally dominated by summable families of constants and reindexed along an injection
`ι : κ → ℕ`, is the family of coordinates `ι k` of a holomorphic map `M → ℓ²(ℕ, ℂ)`, whose other
coordinates vanish. -/
theorem exists_mdifferentiable_lp_nat_apply_eq (hh : ∀ k, MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ) (h k))
    (hdom : ∀ x, ∃ U ∈ 𝓝 x, ∃ u : κ → ℝ, Summable u ∧ ∀ k, ∀ y ∈ U, ‖h k y‖ ≤ u k)
    {ι : κ → ℕ} (hι : Function.Injective ι) :
    ∃ G : M → lp (fun _ : ℕ ↦ ℂ) 2,
      MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, lp (fun _ : ℕ ↦ ℂ) 2) G ∧ ∀ x k, G x (ι k) = h k x := by
  -- Extend the family by zero along `ι`; local domination extends in the same way.
  have hext (n : ℕ) (hn : ¬∃ k, ι k = n) : Function.extend ι h 0 n = 0 :=
    Function.extend_apply' _ _ _ hn
  refine (exists_mdifferentiable_lp_apply_eq (h := Function.extend ι h 0) (fun n ↦ ?_)
    fun x ↦ ?_).imp fun G hG ↦ ⟨hG.1, fun x k ↦ by rw [hG.2, hι.extend_apply]⟩
  · by_cases hn : ∃ k, ι k = n
    · obtain ⟨k, rfl⟩ := hn
      simpa [hι.extend_apply] using hh k
    · rw [hext n hn]
      exact mdifferentiable_const (c := (0 : ℂ))
  · obtain ⟨U, hU, u, hu, hhu⟩ := hdom x
    refine ⟨U, hU, Function.extend ι u 0, (summable_extend_zero hι).2 hu, fun n y hy ↦ ?_⟩
    by_cases hn : ∃ k, ι k = n
    · obtain ⟨k, rfl⟩ := hn
      simpa [hι.extend_apply] using hhu k y hy
    · simp [hext n hn, Function.extend_apply' _ _ _ hn]

end TauCeti
