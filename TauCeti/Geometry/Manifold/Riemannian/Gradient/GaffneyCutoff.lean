/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic
import Mathlib.Topology.MetricSpace.ThickenedIndicator
import TauCeti.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Minimizing.Compactness
import TauCeti.Geometry.Manifold.Riemannian.Gradient.ChainRule
import TauCeti.Geometry.Manifold.Riemannian.Gradient.Lipschitz.SmoothApproximation

/-!
# Gaffney cutoffs on a complete Riemannian manifold

On a complete Riemannian manifold there are smooth compactly supported cutoffs whose gradients are
uniformly as small as one likes and which equal one on any prescribed compact set. The manifold may
have several components, so its Riemannian distance is an extended metric. The cutoffs are obtained
from the Lipschitz function which equals one on a compact set `K` and vanishes at distance `δ` from
`K`, by smooth approximation of Lipschitz functions; by completeness the closed `δ`-neighbourhood of
`K` is compact.

On an incomplete manifold such cutoffs need not exist: they do not exist on a bounded open interval
(`TauCeti.Manifold.not_exists_contMDiff_hasCompactSupport_norm_mgradient_le_one_Ioo`).

## Main results

* `TauCeti.Manifold.exists_contMDiff_hasCompactSupport_norm_mgradient_le`: for a compact set `K` and
  `ε > 0`, a smooth compactly supported cutoff which is one near `K` with gradient at most `ε`.
* `TauCeti.Manifold.exists_seq_contMDiff_hasCompactSupport_norm_mgradient_le`: a sequence of such
  cutoffs which on every compact set is eventually one, with prescribed bounds of the gradients.

## References

* A. Grigor'yan, *Heat Kernel and Analysis on Manifolds*, AMS/IP Studies in Advanced
  Mathematics 47 (2009), Chapter 11.
* M. Braverman, O. Milatovic, M. Shubin, *Essential self-adjointness of Schrödinger type
  operators on manifolds*, Russian Math. Surveys 57 (2002), arXiv:math/0201231.
-/

public section

open Bundle Filter Metric Set
open scoped ContDiff Manifold NNReal Topology

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  {M : Type*} [EMetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M] [SigmaCompactSpace M]

/-- **Gaffney cutoffs.** On a complete Riemannian manifold, for every compact set `K` and every
`ε > 0` there is a smooth compactly supported function with values in `[0, 1]`, equal to one near
`K`, whose gradient has length at most `ε` everywhere. -/
theorem exists_contMDiff_hasCompactSupport_norm_mgradient_le {K : Set M} (hK : IsCompact K)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ χ : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ χ ∧ HasCompactSupport χ ∧ (∀ x, χ x ∈ Icc 0 1) ∧
      χ =ᶠ[𝓝ˢ K] 1 ∧ ∀ x, ‖mgradient I χ x‖ ≤ ε := by
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  obtain ⟨L, hL⟩ := Real.smoothTransition.exists_forall_norm_deriv_le
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL 0)
  obtain ⟨K', hK', hKK'⟩ := exists_compact_superset hK
  -- The Lipschitz cutoff `f` is one on `K'` and vanishes at distance `δ` from `K'`.
  let δ : ℝ := 4 * (L + 1) / ε
  have hδ : 0 < δ := by positivity
  let f : M → ℝ := fun x ↦ thickenedIndicator hδ K' x
  have hf : LipschitzWith δ.toNNReal⁻¹ f := lipschitzWith_thickenedIndicator hδ K'
  obtain ⟨g, hg, hgf, hdg⟩ := hf.exists_contMDiff_abs_sub_le_norm_mvfderiv_le (I := I)
    (η := fun _ ↦ 1 / 4) continuous_const (fun _ ↦ by norm_num) (inv_pos.2 hδ)
  have hdg' (x : M) : ‖mgradient I g x‖ ≤ 2 * δ⁻¹ := by
    rw [norm_mgradient_eq_norm_mvfderiv, two_mul]
    simpa [Real.coe_toNNReal _ hδ.le] using hdg x
  let φ : ℝ → ℝ := fun t ↦ Real.smoothTransition (2 * t - 1 / 2)
  have hφ (t : ℝ) : HasDerivAt φ (deriv Real.smoothTransition (2 * t - 1 / 2) * 2) t :=
    ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt.comp t
      (by simpa using ((hasDerivAt_id t).const_mul 2).sub_const (1 / 2))
  have hφs : ContDiff ℝ ∞ φ :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  refine ⟨φ ∘ g, hφs.contMDiff.comp hg, ?_,
    fun x ↦ ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩, ?_, fun x ↦ ?_⟩
  · refine HasCompactSupport.intro (isCompact_cthickening_of_completeSpace I hK' δ) fun x hx ↦ ?_
    have hfx : f x = 0 := by
      simp only [f, NNReal.coe_eq_zero]
      exact thickenedIndicator_zero hδ K' fun h ↦ hx (thickening_subset_cthickening _ _ h)
    refine Real.smoothTransition.zero_of_nonpos ?_
    linarith [(abs_le.1 (hgf x)).2]
  · filter_upwards [mem_nhdsSet_iff_forall.2 fun x hx ↦ mem_interior_iff_mem_nhds.1 (hKK' hx)]
      with x hx
    have hfx : f x = 1 := by
      simp only [f, NNReal.coe_eq_one]
      exact thickenedIndicator_one hδ K' hx
    refine Real.smoothTransition.one_of_one_le ?_
    linarith [(abs_le.1 (hgf x)).1]
  · rw [mgradient_comp_hasDerivAt (hφ (g x)) (hg.mdifferentiable (by simp) x), norm_smul, norm_mul,
      Real.norm_two]
    calc _ ≤ L * 2 * (2 * δ⁻¹) := by
          gcongr
          exacts [hL _, hdg' x]
      _ = ε * (L / (L + 1)) := by
          simp only [δ]
          field_simp
          ring
      _ ≤ ε := mul_le_of_le_one_right hε.le ((div_le_one (by positivity)).2 (by linarith))

/-- **A Gaffney cutoff sequence.** On a complete Riemannian manifold, for every sequence of positive
numbers `ε k` there are smooth compactly supported functions `χ k` with values in `[0, 1]` whose
gradients have length at most `ε k`, such that near every compact set the `χ k` are eventually equal
to one. -/
theorem exists_seq_contMDiff_hasCompactSupport_norm_mgradient_le {ε : ℕ → ℝ} (hε : ∀ k, 0 < ε k) :
    ∃ χ : ℕ → M → ℝ, (∀ k, ContMDiff I 𝓘(ℝ) ∞ (χ k)) ∧ (∀ k, HasCompactSupport (χ k)) ∧
      (∀ k x, χ k x ∈ Icc 0 1) ∧ (∀ k x, ‖mgradient I (χ k) x‖ ≤ ε k) ∧
      ∀ K : Set M, IsCompact K → ∀ᶠ k in atTop, χ k =ᶠ[𝓝ˢ K] 1 := by
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  let e : CompactExhaustion M := default
  choose χ hχ hχc hχI hχ1 hχd using fun k ↦
    exists_contMDiff_hasCompactSupport_norm_mgradient_le I (e.isCompact k) (hε k)
  refine ⟨χ, hχ, hχc, hχI, hχd, fun K hK ↦ ?_⟩
  obtain ⟨n, hn⟩ := e.exists_superset_of_isCompact hK
  filter_upwards [eventually_ge_atTop n] with k hk
  exact (hχ1 k).filter_mono (nhdsSet_mono (hn.trans (e.subset hk)))

end TauCeti.Manifold
