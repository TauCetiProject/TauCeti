/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.Support
import TauCeti.Analysis.Calculus.BumpFunction.UniformCutoff
import TauCeti.Analysis.Calculus.IteratedFDeriv.Cutoff
import TauCeti.Analysis.Distribution.Order

/-!
# Distributions vanish on test functions flat along their support

The value of a distribution `T` on a test function `φ` depends only on `φ` near the support of `T`.
It need not depend only on the restriction of `φ` to the support, as the derivatives of a point mass
show, but it does depend only on the derivatives of `φ` there. On test functions `φ` whose support
meets that of `T` inside a fixed compact set `K`, finitely many derivatives suffice: there is an
`N`, depending on `T` and `K`, such that `T φ = 0` if the derivatives of `φ` of order at most `N`
vanish on the support of `T`. A single `N` for all `φ` need not exist, since `T` can have infinite
order.

For the proof, multiply `φ` by a cutoff `χ` which is `1` near the support and vanishes at distance
more than `ε` from it. This does not change `T φ`. The derivatives of `χ` of order `j` are of size
`ε⁻¹ ^ j`, but `φ` is so flat along the support that the derivatives of `χ φ`, up to the order of
`T` on a compact neighbourhood of `K`, are `O(ε)`. So `T φ = O(ε)` for every `ε > 0`.

## Main statements

* `Distribution.exists_apply_eq_zero_of_iteratedFDeriv_eq_zero`: for every compact set `K` there is
  an order such that a distribution vanishes on the test functions which meet its support inside `K`
  and whose derivatives up to that order vanish there.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, Theorem 2.3.3.
-/

public section

open Filter Metric Set TopologicalSpace
open scoped ContDiff Distributions Topology

namespace Distribution

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {Ω : Opens E}

/-- **A distribution kills the test functions flat along its support.** Let `T` be a distribution on
`Ω` with values in a normed space and let `K ⊆ Ω` be compact. There is an `N` such that `T φ = 0`
for every test function `φ` whose support meets that of `T` inside `K` and whose iterated
derivatives of order at most `N` vanish at every point of `tsupport φ ∩ dsupport T`. The set `K`
makes `N` independent of `φ`: a distribution need not have finite order on all of `Ω`. -/
theorem exists_apply_eq_zero_of_iteratedFDeriv_eq_zero (T : 𝓓'(Ω, F)) {K : Set E}
    (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    ∃ N : ℕ, ∀ φ : 𝓓(Ω, ℝ), tsupport φ ∩ dsupport T ⊆ K →
      (∀ x ∈ tsupport φ ∩ dsupport T, ∀ i ≤ N, iteratedFDeriv ℝ i φ x = 0) → T φ = 0 := by
  by_cases hE : FiniteDimensional ℝ E
  swap
  · -- In infinite dimension the only test function is zero.
    refine ⟨0, fun φ _ _ ↦ ?_⟩
    have h : φ = 0 := TestFunction.ext fun x ↦ congrFun
      ((φ.hasCompactSupport.eq_zero_or_finiteDimensional ℝ φ.continuous).resolve_right hE) x
    rw [h, map_zero]
  -- `T` has some finite order `N` on a compact neighbourhood of `K`.
  obtain ⟨r, hr, hrΩ⟩ := hK.exists_cthickening_subset_open Ω.isOpen hKΩ
  obtain ⟨N, C, -, -, hN⟩ := T.exists_norm_apply_le (K := ⟨cthickening r K, hK.cthickening⟩) hrΩ
  obtain ⟨D, hD0, hD⟩ := TauCeti.exists_forall_contDiff_cutoff_scale E N
  refine ⟨N, fun φ hφK hφ ↦ ?_⟩
  set A := tsupport φ ∩ dsupport T
  have hφs : ContDiff ℝ (N + 1 : ℕ) φ := φ.contDiff.of_le (mod_cast le_top)
  obtain ⟨M, -, hM⟩ := φ.hasCompactSupport.exists_bound_iteratedFDeriv (𝕜 := ℝ) φ.contDiff (N + 1)
  -- Cutting `φ` off to the `ε`-neighbourhood of `A` does not change the value of `T`, and makes
  -- the derivatives of order at most `N` of size `O(ε)`.
  have hle : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ‖T φ‖ ≤ C * (2 ^ N * D * |M| * ε) := by
    filter_upwards [Ioo_mem_nhdsGT (lt_min one_pos hr)] with ε ⟨hε, hεr⟩
    have hε1 : ε ≤ 1 := (hεr.trans_le (min_le_left _ _)).le
    obtain ⟨χ, hχ, -, hχ1, hχs, hχD⟩ := hD A ε hε
    set ψ := TestFunction.smulLeftCLM Ω ℝ ⊤ χ φ
    have hψ : (ψ : E → ℝ) = fun z ↦ χ z • φ z := TestFunction.smulLeftCLM_apply hχ φ
    have hψs : tsupport ψ ⊆ cthickening r K :=
      (TestFunction.tsupport_smulLeftCLM_subset_left _ φ).trans <| hχs.trans <|
        (thickening_subset_cthickening ε A).trans <|
          (cthickening_mono (hεr.trans_le (min_le_right _ _)).le A).trans <|
            cthickening_subset_of_subset r hφK
    have hTψ : T φ = T ψ := by
      refine map_eq_map_of_eventuallyEq T (mem_nhdsSet_iff_forall.2 fun x hx ↦ ?_)
      by_cases hxφ : x ∈ tsupport φ
      · filter_upwards [mem_nhdsSet_iff_forall.1 hχ1 x ⟨hxφ, hx⟩] with z (hz : χ z = 1)
        simp [hψ, hz]
      · filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hxφ] with z hz
        simp [hψ, hz]
    rw [hTψ]
    refine hN ψ hψs _ (by positivity) fun i hi z ↦ ?_
    rw [hψ]
    refine (TauCeti.norm_iteratedFDeriv_smul_le_of_iteratedFDeriv_eq_zero hε.le
      (hχ.of_le (by simp)) (fun z hz ↦ ?_) hχD hφs hφ (fun _ _ z _ ↦ hM _ le_rfl z) hi z).trans ?_
    · obtain ⟨y, hy, hzy⟩ := mem_thickening_iff.1 (hχs hz)
      exact ⟨y, hy, hzy.le⟩
    · gcongr
      exact pow_le_of_le_one hε.le hε1 (by omega)
  have hlim : Tendsto (fun ε : ℝ ↦ C * (2 ^ N * D * |M| * ε)) (𝓝[>] 0) (𝓝 0) :=
    (Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds
  exact norm_le_zero_iff.1 (ge_of_tendsto hlim hle)

end Distribution
