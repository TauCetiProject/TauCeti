/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Curvature.Norm.CoordinateCompactness
public import Mathlib.Topology.Sets.Opens
import TauCeti.Order.Filter.AtTopBot
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence
import TauCeti.Topology.UniformSpace.UniformConvergence.Comp

/-!
# Smooth metric compactness on countably many coordinate domains

Suppose that on each compact subset of each coordinate domain, the metric coefficients
and their derivatives of every order are eventually uniformly bounded, and the metrics
eventually have a uniform positive lower bound. Then one subsequence gives uniform
convergence of the coefficient derivatives and curvature norms on compact subsets of
every chart.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Theorem 5.6.
* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions).
* [Poincaré Conjecture in Lean](https://github.com/frenzymath/PoincareConjecture).
-/

public noncomputable section

open Bundle Filter Set TopologicalSpace
open scoped ContDiff Manifold Topology

namespace Bundle.ContMDiffRiemannianMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

-- Use the canonical norms for the coefficient spaces and their derivatives.
private local instance : SeminormedAddCommGroup (E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toSeminormedAddCommGroup
private local instance : NormedAddCommGroup (E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ (E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
private local instance : SeminormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toSeminormedAddCommGroup
private local instance : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace

/-- On each compact subset of each of countably many open coordinate domains, assume
that the metric coefficient derivatives of every order are eventually uniformly bounded
and that the metrics eventually dominate a positive multiple of the squared norm.
The constants can depend on the domain and compact set, and the upper bounds can also
depend on the derivative order. One subsequence gives smooth convergence of the metrics
and locally uniform convergence of the full curvature norms on every domain. -/
theorem exists_strictMono_forall_tendsto_coordinateDerivatives
    {ι : Type*} [Countable ι] {U : ι → Opens E} {g : ι → ℕ → E → E →L[ℝ] E →L[ℝ] ℝ}
    (r : ∀ i, ℕ → ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E
      (TangentSpace 𝓘(ℝ, E) : U i → Type _))
    (hr : ∀ i n (x : U i), (r i n).inner x = g i n x)
    (hbound :
      letI : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) :=
        ContinuousLinearMap.toNormedAddCommGroup
      letI : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
      ∀ i (K : Set E), IsCompact K → K ⊆ U i → ∀ m : ℕ,
        ∃ C : ℝ, ∀ᶠ n in atTop, ∀ x ∈ K, ‖iteratedFDeriv ℝ m (g i n) x‖ ≤ C)
    (hpos : ∀ i (K : Set E), IsCompact K → K ⊆ U i →
      ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ x ∈ K, ∀ v, c * ‖v‖ ^ 2 ≤ g i n x v v) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ i,
      ∃ g₀ : E → E →L[ℝ] E →L[ℝ] ℝ,
      ∃ r₀ : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E
          (TangentSpace 𝓘(ℝ, E) : U i → Type _),
        ContDiffOn ℝ ∞ g₀ (U i : Set E) ∧ (∀ x : U i, r₀.inner x = g₀ x) ∧
        (∀ m K, IsCompact K → K ⊆ U i → TendstoUniformlyOn
          (fun n ↦ iteratedFDeriv ℝ m (g i (σ n))) (iteratedFDeriv ℝ m g₀) atTop K) ∧
        TendstoLocallyUniformly (fun n ↦ (r i (σ n)).riemannCurvatureNorm)
          r₀.riemannCurvatureNorm atTop := by
  classical
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨id, strictMono_id, fun i ↦ isEmptyElim i⟩
  obtain ⟨e, he⟩ := exists_surjective_nat ι
  let P (i : ι) (l : Filter ℕ) := ∃ g₀ : E → E →L[ℝ] E →L[ℝ] ℝ,
    ∃ r₀ : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E
        (TangentSpace 𝓘(ℝ, E) : U i → Type _),
      ContDiffOn ℝ ∞ g₀ (U i : Set E) ∧ (∀ x : U i, r₀.inner x = g₀ x) ∧
      (∀ m K, IsCompact K → K ⊆ U i → TendstoUniformlyOn
        (fun n ↦ iteratedFDeriv ℝ m (g i n)) (iteratedFDeriv ℝ m g₀) l K)
  have hmono : ∀ i ⦃l l' : Filter ℕ⦄, l' ≤ l → P i l → P i l' := by
    intro i l l' hl
    rintro ⟨g₀, r₀, hsmooth, hr₀, hjets⟩
    exact ⟨g₀, r₀, hsmooth, hr₀,
      fun m K hK hKU ↦ (hjets m K hK hKU).comp_tendsto (tendsto_id'.2 hl)⟩
  have hextract (i : ι) (ψ : ℕ → ℕ) (hψ : StrictMono ψ) :
      ∃ ψ' : ℕ → ℕ, StrictMono ψ' ∧ P i (map (ψ ∘ ψ') atTop) := by
    obtain ⟨ψ', hψ', g₀, r₀, hsmooth, hr₀, hjets, _⟩ :=
      exists_strictMono_tendsto_riemannCurvatureNorm_of_coordinateDerivatives (r i ∘ ψ)
        (fun n ↦ hr i (ψ n))
        (fun K hK hKU m ↦ (hbound i K hK hKU m).imp fun _ hC ↦ hψ.tendsto_atTop.eventually hC)
        (fun K hK hKU ↦ (hpos i K hK hKU).imp fun _ ⟨hc, h⟩ ↦ ⟨hc, hψ.tendsto_atTop.eventually h⟩)
    exact ⟨ψ', hψ', g₀, r₀, hsmooth, hr₀,
      fun m K hK hKU ↦ TauCeti.tendstoUniformlyOn_map_iff.2 (hjets m K hK hKU)⟩
  obtain ⟨σ, hσ, hP⟩ := TauCeti.extraction_forall_of_antitone
    (P := fun n ↦ P (e n)) (fun n ↦ hmono (e n)) (fun n ↦ hextract (e n))
  refine ⟨σ, hσ, fun i ↦ ?_⟩
  obtain ⟨j, rfl⟩ := he i
  obtain ⟨g₀, r₀, hsmooth, hr₀, hjets⟩ := hP j
  have hjets' m K hK hKU := TauCeti.tendstoUniformlyOn_map_iff.1 (hjets m K hK hKU)
  refine ⟨g₀, r₀, hsmooth, hr₀, hjets', ?_⟩
  refine tendstoLocallyUniformly_riemannCurvatureNorm_of_coordinateDerivatives
    (fun n ↦ r (e j) (σ n)) r₀ (fun n ↦ hr (e j) (σ n)) hr₀ fun m _ ↦ ?_
  exact (tendstoLocallyUniformlyOn_iff_forall_isCompact (U (e j)).isOpen).2
    fun K hKU hK ↦ hjets' m K hK hKU

end Bundle.ContMDiffRiemannianMetric
