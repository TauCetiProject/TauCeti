/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.CompactOperator
public import TauCeti.Analysis.Pseudodifferential.Manifold.Smoothing
import TauCeti.Analysis.Pseudodifferential.Manifold.SmoothKernel
import TauCeti.Analysis.Sobolev.BesselPotential.Duality
import TauCeti.Analysis.Sobolev.BesselPotential.RankOneApproximation
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.SmoothDensity
import TauCeti.Geometry.Manifold.Sobolev.Pairing

/-!
# Compact operators between Sobolev spaces as limits of pseudodifferential operators

Let `M` be a compact manifold modelled on `ℝⁿ`, with Sobolev spaces `H^s(M)` defined through chart
partitions (`TauCeti.chartSobolevSpace`). An operator of order `-∞` on the smooth functions of `M`
extends to a compact operator `H^s(M) → H^q(M)` for all real `s` and `q`. This file proves that
these extensions are dense in the compact operators in operator norm:

* a bounded operator `H^s(M) → H^q(M)` is compact if and only if it is an operator-norm limit of
  extensions of operators of order `-∞`
  (`TauCeti.isCompactOperator_iff_mem_closure_smoothingPseudodifferentialOperators`);
* a bounded operator `H^s(M) → H^{s - m}(M)` is compact if and only if it is an operator-norm limit
  of extensions of classical pseudodifferential operators `P` of order `m` with principal symbol
  `σ_m(P) = 0` (`TauCeti.isCompactOperator_iff_mem_closure_classicalPrincipalSymbol_eq_zero`).

Compactness is preserved by operator-norm limits, so the content is that compact operators can be
approximated. An element `x ∈ H^s(M)` is determined by its components `xᵢ ∈ H^s(ℝⁿ)`, and these by
their `L²` pairings `⟪c, xᵢ⟫` with the Schwartz functions `c`. So the functionals `x ↦ ⟪c, xᵢ⟫`
separate the points of `H^s(M)`. On a smooth function `u` the functional is
`∫ ⟪c, ψᵢ · (u ∘ cᵢ⁻¹)⟫ dy`, the integral of `u` against a smooth function on `M` for a smooth
positive density, so that `u ↦ ⟪c, uᵢ⟫ w` has a smooth kernel, and order `-∞`, for every smooth
function `w` (`TauCeti.exists_mem_smoothingPseudodifferentialOperators_apply_eq_integral_inner`).
Since smooth functions are dense in `H^q(M)`, every compact operator is a limit of sums of such
rank-one operators
(`IsCompactOperator.mem_closure_rangeClosureExtension_of_inner_toLp_smul`).

## References

* M. F. Atiyah and I. M. Singer, *The index of elliptic operators I*, Ann. of Math. 87 (1968),
  (5.2) (on a compact manifold, the norm closure of the operators of order `m`, the operators with
  vanishing principal symbol and the compact operators `H^s → H^{s - m}`).
* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, §18.1 (operators of
  order `-∞` and their smooth kernels).
-/

public section

open MeasureTheory OpenPartialHomeomorph
open scoped ContDiff Manifold Distributions SchwartzMap BesselPotentialSpace InnerProductSpace

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]

/-- **Integration in a chart against a Schwartz function has order `-∞`.** On a compact manifold,
let `ψ` be a cutoff in a chart `e` and `c` a Schwartz function on `ℝⁿ`. For a smooth function `f`
on `M`, the operator `u ↦ (∫ ⟪c, ψ · (u ∘ e⁻¹)⟫ dy) f` has order `-∞`: in terms of a smooth positive
density on `M` it is given by a smooth kernel. -/
theorem exists_mem_smoothingPseudodifferentialOperators_apply_eq_integral_inner
    [CompactSpace M] {e : OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) (c : 𝓢(CoordinateSpace n, ℂ))
    (f : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) :
    ∃ A ∈ smoothingPseudodifferentialOperators (n := n) (M := M), ∀ u,
      A u = (∫ y, ⟪c y, e.cutoffPushforwardSchwartz he ψ u y⟫_ℂ) • f := by
  borelize M
  obtain ⟨μ, hμ, _⟩ := exists_hasSmoothPositiveDensity (E := CoordinateSpace n) (M := M)
  obtain ⟨w, hw⟩ := exists_integral_inner_eq_integral_inner_cutoffPushforwardSchwartz he hμ ψ c
  -- The smooth function `conj w`.
  set g : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ :=
    ⟨fun x ↦ (starRingEnd ℂ) (w x), Complex.conjCLE.contDiff.contMDiff.comp w.contMDiff⟩
  have hcont (u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) :
      Integrable (fun x ↦ ⟪w x, u x⟫_ℂ) μ :=
    (w.contMDiff.continuous.inner u.contMDiff.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  let A : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
      C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ :=
    { toFun u := (∫ x, ⟪w x, u x⟫_ℂ ∂μ) • f
      map_add' u v := by
        simp only [ContMDiffMap.coe_add, Pi.add_apply, inner_add_right]
        rw [integral_add (hcont u) (hcont v), add_smul]
      map_smul' a u := by
        simp only [ContMDiffMap.complex_smul_apply, ← smul_eq_mul, inner_smul_right]
        rw [integral_smul, smul_assoc, RingHom.id_apply] }
  refine ⟨A, mem_smoothingPseudodifferentialOperators_of_forall_apply_eq_integral_smul (μ := μ)
    (f := f) (g := g) (fun _ he ↦ hμ.exists_contDiffOn_integral_eq he)
    (HasCompactSupport.of_compactSpace _) (HasCompactSupport.of_compactSpace _) fun u ↦ ?_,
    fun u ↦ by rw [← hw]; rfl⟩
  simp [A, show ⇑g = fun x ↦ (starRingEnd ℂ) (w x) from rfl, mul_comm]

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {c : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  {hc : ∀ i, c i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {ψ : ∀ i, 𝓓(⟨(c i).target, (c i).open_target⟩, ℝ)}
  {c' : κ → OpenPartialHomeomorph M (CoordinateSpace n)}
  {hc' : ∀ j, c' j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {φ : ∀ j, 𝓓(⟨(c' j).target, (c' j).open_target⟩, ℝ)}

/-- **Compact operators between Sobolev spaces are the limits of the operators of order `-∞`.**
Let `ψᵢ` be a chart partition: the cutoffs read on `M` add up to `1`, which forces `M` to be
compact. For all real `s` and `q`, a bounded operator `H^s(M) → H^q(M)` is compact if and only if it
is an operator-norm limit of extensions of operators of order `-∞`. -/
theorem isCompactOperator_iff_mem_closure_smoothingPseudodifferentialOperators
    (hψ : ∀ x, ∑ i, (c i).cutoffPullback (hc i) (ψ i) 1 x = 1) {s q : ℝ}
    {T : chartSobolevSpace hc ψ s →L[ℂ] chartSobolevSpace hc' φ q} :
    IsCompactOperator T ↔
      T ∈ closure ((fun Q ↦ chartSobolevExtension hc ψ hc' φ Q s q) ''
        ((smoothingPseudodifferentialOperators : Submodule ℂ
          (C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
            C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯)) : Set _)) := by
  have := compactSpace_of_forall_sum_cutoffPullback_eq_one hc ψ hψ
  refine ⟨fun hT ↦ ?_, fun hT ↦ closure_minimal ?_ isClosed_setOfPred_isCompactOperator hT⟩
  · refine hT.mem_closure_rangeClosureExtension_of_inner_toLp_smul fun i f w ↦ ?_
    obtain ⟨Q, hQ, h⟩ :=
      exists_mem_smoothingPseudodifferentialOperators_apply_eq_integral_inner (hc i) (ψ i) f w
    exact ⟨Q, hQ, fun u ↦ by
      rw [chartReading_apply, SchwartzMap.inner_toLp_toBesselPotentialSpaceCLM_neg, h]⟩
  · rintro _ ⟨Q, hQ, rfl⟩
    exact isCompactOperator_chartSobolevExtension_of_mem
      (smoothingPseudodifferentialOperators_le_classicalPseudodifferentialOperators (s - q - 1) hQ)
      hψ (by linarith)

/-- **Compact operators are the limits of the operators with vanishing principal symbol.** Let `ψᵢ`
be a chart partition. For all real `m` and `s`, a bounded operator `H^s(M) → H^{s - m}(M)` is
compact if and only if it is an operator-norm limit of extensions of classical pseudodifferential
operators `P` of order `m` with `σ_m(P) = 0`. -/
theorem isCompactOperator_iff_mem_closure_classicalPrincipalSymbol_eq_zero
    (hψ : ∀ x, ∑ i, (c i).cutoffPullback (hc i) (ψ i) 1 x = 1) {m s : ℝ}
    {T : chartSobolevSpace hc ψ s →L[ℂ] chartSobolevSpace hc' φ (s - m)} :
    IsCompactOperator T ↔
      T ∈ closure ((fun P ↦ chartSobolevExtension hc ψ hc' φ P s (s - m)) ''
        {P : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
            C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ |
          P ∈ classicalPseudodifferentialOperators m ∧
            ∀ x ξ, classicalPrincipalSymbol m P x ξ = 0}) := by
  refine ⟨fun hT ↦ ?_, fun hT ↦ closure_minimal ?_ isClosed_setOfPred_isCompactOperator hT⟩
  · refine closure_mono (Set.image_mono fun Q hQ ↦ ?_)
      ((isCompactOperator_iff_mem_closure_smoothingPseudodifferentialOperators hψ).1 hT)
    have hQm (m : ℝ) :=
      smoothingPseudodifferentialOperators_le_classicalPseudodifferentialOperators m hQ
    exact ⟨hQm m, (classicalPrincipalSymbol_eq_zero_iff (hQm m)).2 (hQm (m - 1))⟩
  · rintro _ ⟨P, ⟨hP, hσ⟩, rfl⟩
    exact isCompactOperator_chartSobolevExtension_of_classicalPrincipalSymbol_eq_zero hP hψ hσ s

end TauCeti
