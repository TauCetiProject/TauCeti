/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.ContinuousQuantization
import TauCeti.Analysis.Pseudodifferential.Symbol.Topology.Spatial

/-!
# Multiplication by smooth families of functions on the Sobolev scale of a manifold

Let `M` be a manifold modelled on `ℝⁿ`, with the Sobolev spaces `H^s(M)` of a chart partition
(`TauCeti.chartSobolevSpace`): charts `cᵢ` with cutoffs `ψᵢ` whose readings `ψᵢ ∘ cᵢ` on `M` add up
to `1`. Multiplication by a complex-valued smooth function `g` is a classical pseudodifferential
operator of order `0` (`TauCeti.mulLeft_mem_classicalPseudodifferentialOperators`), so it extends to
a bounded operator `H^s(M) → H^t(M)` for `t ≤ s` (`TauCeti.chartSobolevExtension`). This file shows
that the extension depends continuously on `g` in the operator norm, along families `g p` that are
jointly smooth in a parameter `p` of a real normed space and the point of `M`
(`TauCeti.continuous_chartSobolevExtension_mulLeft`). Restricting `p` to a subset, for instance a
compact set of coefficients, keeps the extensions continuous.

## The argument

Choose cutoffs `θᵢ` in the chart targets equal to `1` near the supports of the `ψᵢ`. Multiplication
by `g` is the sum of the chart quantizations `Op_{cᵢ}(aᵢ)`, localized by `θᵢ`, of the symbols
`aᵢ(y, η) = ψᵢ(y) g(cᵢ⁻¹ y)` of order `0`, which do not depend on the frequency: on the source of
`cᵢ`, `Op_{cᵢ}(aᵢ) u = (ψᵢ ∘ cᵢ) g u`, and `∑ᵢ ψᵢ ∘ cᵢ = 1`. For a jointly smooth family `g p`,
the readings `(p, y) ↦ ψᵢ(y) g_p(cᵢ⁻¹ y)` are jointly smooth on the parameter space times `ℝⁿ`
(`OpenPartialHomeomorph.contDiff_cutoffPushforwardSchwartz_of_contMDiff`), so
the symbols `aᵢ` depend continuously on `p` (`TauCeti.Symbol.continuous_ofSpatial_of_contDiff`),
all vanishing at positions outside the support of `ψᵢ`. The extension of a chart quantization is
continuous in its symbol
(`OpenPartialHomeomorph.continuous_chartSobolevExtension_chartQuantization`), which gives the
continuity of the extension of multiplication by `g p`.

## Main results

* `OpenPartialHomeomorph.contDiff_cutoffPushforwardSchwartz_of_contMDiff`: the readings in a chart
  of a jointly smooth family of functions are jointly smooth in the parameter and the position.
* `TauCeti.continuous_chartSobolevExtension_mulLeft`: for a family `g p` of complex-valued smooth
  functions jointly smooth in `p` and the point of `M`, the extensions `H^s(M) → H^t(M)`, `t ≤ s`,
  of multiplication by `g p` depend continuously on `p` in the operator norm.

## References

* M. E. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI* (2008), Lecture I, §8
  (pseudodifferential operators on manifolds through chart quantizations).
-/

public section

noncomputable section

open Set OpenPartialHomeomorph
open scoped ContDiff Manifold Distributions Topology

namespace OpenPartialHomeomorph

open TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  {e : OpenPartialHomeomorph M (CoordinateSpace n)}
  (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  {ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)}

/-- For a family `g p` of complex-valued smooth functions on `M`, jointly smooth in a parameter `p`
of a real normed space and the point of `M`, the readings `(p, y) ↦ ψ(y) g_p(e⁻¹ y)` in a chart are
jointly smooth on the parameter space times `ℝⁿ`. -/
theorem contDiff_cutoffPushforwardSchwartz_of_contMDiff {P : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] {g : P → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
    (hg : ContMDiff (𝓘(ℝ, P).prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, ℂ) ∞
      fun q : P × M ↦ g q.1 q.2) :
    ContDiff ℝ ∞ fun q : P × CoordinateSpace n ↦ e.cutoffPushforwardSchwartz he ψ (g q.1) q.2 := by
  simp_rw [cutoffPushforwardSchwartz_apply]
  -- On the parameter space times the chart target, `(p, y) ↦ g_p(e⁻¹ y)` is smooth.
  have hG : ContDiffOn ℝ ∞ (fun q : P × CoordinateSpace n ↦ g q.1 (e.symm q.2))
      (univ ×ˢ e.target) := by
    have h := hg.comp_contMDiffOn ((contMDiffOn_id (s := univ)).prodMap
      (contMDiffOn_symm_of_mem_maximalAtlas he))
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
    exact contMDiffOn_iff_contDiffOn.1 h
  refine contDiff_iff_contDiffAt.2 fun q ↦ ?_
  by_cases hq : q.2 ∈ tsupport ψ
  · have hU : univ ×ˢ e.target ∈ 𝓝 q :=
      prod_mem_nhds Filter.univ_mem (e.open_target.mem_nhds (ψ.tsupport_subset hq))
    exact (ψ.contDiff.comp contDiff_snd).contDiffAt.smul (hG.contDiffAt hU)
  · -- Near `q` the cutoff `ψ` vanishes.
    refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
      (notMem_tsupport_iff_eventuallyEq.1 hq)] with q' hq'
    -- `hq'` is the membership of `q'.2` in the zero set of `ψ`.
    have hψq' : ψ q'.2 = 0 := hq'
    simp [hψq']

end OpenPartialHomeomorph

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M]

/-! ### Multiplication operators read in a chart -/

section Chart

variable {e : OpenPartialHomeomorph M (CoordinateSpace n)}
  (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ))

/-- The symbol `y ↦ ψ(y) g(e⁻¹ y)` of order `0`, independent of the frequency, of multiplication by
`g` read in the chart `e` through the cutoff `ψ`. -/
private def chartMulSymbol (g : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) :
    ClassicalSymbol n ℂ ℂ 0 :=
  ClassicalSymbol.ofSpatial
    (fun y ↦ e.cutoffPushforwardSchwartz he ψ g y • ContinuousLinearMap.id ℂ ℂ)
    (((e.cutoffPushforwardSchwartz he ψ g).smooth ⊤).smul contDiff_const)

/-- The chart quantization of `y ↦ ψ(y) g(e⁻¹ y)`, localized by a cutoff `θ` equal to `1` on the
support of `ψ`, is multiplication by `(ψ ∘ e) g`. -/
private theorem chartQuantization_chartMulSymbol_apply {θ : 𝓓(⟨e.target, e.open_target⟩, ℝ)}
    (hθ : EqOn θ 1 (tsupport ψ)) (g u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) (p : M) :
    e.chartQuantization he θ θ (chartMulSymbol he ψ g) u p =
      (e.cutoffPullback he ψ 1 p : ℂ) * (g p * u p) := by
  by_cases hp : p ∈ e.source
  · rw [chartQuantization_apply_of_mem he θ θ _ u (cutoffPushforwardSchwartz_apply he θ u) hp,
      chartMulSymbol, ClassicalSymbol.toSymbol_ofSpatial, Symbol.quantizeSchwartzValue_ofSpatial,
      cutoffPullback_one_apply_of_mem he _ hp]
    simp only [cutoffPushforwardSchwartz_apply, e.left_inv hp, smul_apply,
      ContinuousLinearMap.id_apply, Complex.real_smul, smul_eq_mul]
    by_cases hψ : ψ (e p) = 0
    · simp [hψ]
    · rw [hθ (subset_tsupport _ hψ), Pi.one_apply, Complex.ofReal_one]
      ring
  · rw [chartQuantization_apply_of_notMem he θ θ _ u hp, cutoffPullback_apply_of_notMem he _ _ hp,
      Complex.ofReal_zero, zero_mul]

end Chart

/-! ### Continuity of multiplication on the Sobolev scale -/

section Sobolev

variable [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  {ι κ : Type*} [Fintype ι] [Fintype κ] {c : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  {hc : ∀ i, c i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {ψ : ∀ i, 𝓓(⟨(c i).target, (c i).open_target⟩, ℝ)}
  {c' : κ → OpenPartialHomeomorph M (CoordinateSpace n)}
  {hc' : ∀ j, c' j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {φ : ∀ j, 𝓓(⟨(c' j).target, (c' j).open_target⟩, ℝ)}

omit [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] in
/-- Multiplication by `g` is the sum over the charts `cᵢ` of the chart quantizations, localized by
cutoffs `θᵢ` equal to `1` on the supports of the `ψᵢ`, of the symbols `y ↦ ψᵢ(y) g(cᵢ⁻¹ y)`, when
the `ψᵢ ∘ cᵢ` add up to `1`. -/
private theorem mulLeft_eq_sum_chartQuantization
    (hψ : ∀ x, ∑ i, (c i).cutoffPullback (hc i) (ψ i) 1 x = 1)
    {θ : ∀ i, 𝓓(⟨(c i).target, (c i).open_target⟩, ℝ)} (hθ : ∀ i, EqOn (θ i) 1 (tsupport (ψ i)))
    (g : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) :
    LinearMap.mulLeft ℂ g =
      ∑ i, (c i).chartQuantization (hc i) (θ i) (θ i) (chartMulSymbol (hc i) (ψ i) g) := by
  ext u p
  simp only [LinearMap.mulLeft_apply, LinearMap.sum_apply, ContMDiffMap.coe_sum,
    Finset.sum_apply, chartQuantization_chartMulSymbol_apply (hc _) (ψ _) (hθ _),
    ← Finset.sum_mul, ← Complex.ofReal_sum, hψ p, Complex.ofReal_one, one_mul,
    ContMDiffMap.coe_mul, Pi.mul_apply]

/-- **Multiplication by a smooth family of functions is continuous on the Sobolev scale.** Let
`g p` be complex-valued smooth functions on `M`, depending on a parameter `p` of a real normed
space, jointly smooth in `p` and the point of `M`. For the Sobolev spaces of chart partitions, the
extensions `H^s(M) → H^t(M)`, `t ≤ s`, of the multiplications by `g p` depend continuously on `p`
in the operator norm. -/
theorem continuous_chartSobolevExtension_mulLeft {P : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] {g : P → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
    (hg : ContMDiff (𝓘(ℝ, P).prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, ℂ) ∞
      fun q : P × M ↦ g q.1 q.2)
    (hψ : ∀ x, ∑ i, (c i).cutoffPullback (hc i) (ψ i) 1 x = 1) {s t : ℝ} (ht : t ≤ s) :
    Continuous fun p ↦ chartSobolevExtension hc ψ hc' φ (LinearMap.mulLeft ℂ (g p)) s t := by
  choose θ hθ using fun i ↦ TestFunction.exists_eventually_eq_one (n := ⊤)
    (ψ i).hasCompactSupport.isCompact (ψ i).tsupport_subset
  have hθ' (i : ι) : EqOn (θ i) 1 (tsupport (ψ i)) := fun y hy ↦ (hθ i).1.self_of_nhdsSet y hy
  have ht' : t ≤ s - 0 := by rwa [sub_zero]
  simp_rw [mulLeft_eq_sum_chartQuantization hψ hθ']
  simp_rw [chartSobolevExtension_sum_of_mem _ (fun i _ ↦
    (c i).chartQuantization_mem_classicalPseudodifferentialOperators (hc i) _ _ _) hψ ht']
  refine continuous_finsetSum _ fun i _ ↦ ?_
  refine (c i).continuous_chartSobolevExtension_chartQuantization (hc i) (θ i) (θ i)
    ⟨tsupport (ψ i), (ψ i).hasCompactSupport.isCompact⟩ hψ ht' ?_ fun p x hx ξ ↦ ?_
  · simp_rw [chartMulSymbol, ClassicalSymbol.toSymbol_ofSpatial]
    exact Symbol.continuous_ofSpatial_of_contDiff
      ((contDiff_cutoffPushforwardSchwartz_of_contMDiff (hc i) hg).smul contDiff_const)
  · rw [chartMulSymbol, ClassicalSymbol.toSymbol_ofSpatial, Symbol.coefficient_ofSpatial,
      cutoffPushforwardSchwartz_apply, image_eq_zero_of_notMem_tsupport hx]
    simp

end Sobolev

end TauCeti
