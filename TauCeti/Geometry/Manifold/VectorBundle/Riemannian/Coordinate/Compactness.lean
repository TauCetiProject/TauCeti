/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Coordinate.Metric
import TauCeti.Analysis.Calculus.ContDiff.Bilinear.Compactness

/-!
# Compactness of smooth metric coefficients

A sequence of smooth symmetric bilinear forms on an open coordinate domain, with locally
uniform bounds for all derivatives and locally uniform positive lower bounds, has a smooth
positive-definite subsequential limit. Both the coefficients and all their derivatives converge
uniformly on each compact subset.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Theorem 5.6.
* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
-/

public noncomputable section

open Bundle Filter Set TopologicalSpace
open scoped ContDiff Manifold Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

-- Keep instance search through the two layers of operator norms short.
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

namespace Bundle.ContMDiffRiemannianMetric

variable [FiniteDimensional ℝ E] {U : Opens E}

/-- Uniformly positive coordinate metrics with derivative bounds have a subsequence converging
in every order on each compact subset to the coefficients of a smooth Riemannian metric. -/
theorem exists_strictMono_tendstoUniformlyOn_iteratedFDeriv_of_bilinear
    {g : ℕ → E → E →L[ℝ] E →L[ℝ] ℝ}
    (hsmooth : ∀ i, ContDiffOn ℝ ∞ (g i) (U : Set E))
    (hsymm : ∀ i, ∀ x ∈ U, ∀ u v, g i x u v = g i x v u)
    (hbound :
      letI : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) :=
        ContinuousLinearMap.toNormedAddCommGroup
      letI : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
      ∀ K : Set E, IsCompact K → K ⊆ U →
      ∀ m : ℕ, ∃ C : ℝ, ∀ᶠ i : ℕ in atTop,
        ∀ x ∈ K, ‖iteratedFDeriv ℝ m (g i) x‖ ≤ C)
    (hpos : ∀ K : Set E, IsCompact K → K ⊆ U →
      ∃ c : ℝ, 0 < c ∧ ∀ᶠ i : ℕ in atTop, ∀ x ∈ K, ∀ v,
        c * ‖v‖ ^ 2 ≤ g i x v v) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ g₀ : E → E →L[ℝ] E →L[ℝ] ℝ,
      ∃ r : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (TangentSpace 𝓘(ℝ, E) : U → Type _),
      ContDiffOn ℝ ∞ g₀ (U : Set E) ∧ (∀ x : U, r.inner x = g₀ x) ∧
      (∀ K : Set E, IsCompact K → K ⊆ U →
        ∃ c : ℝ, 0 < c ∧ ∀ x ∈ K, ∀ v, c * ‖v‖ ^ 2 ≤ g₀ x v v) ∧
      (∀ m K, IsCompact K → K ⊆ U → TendstoUniformlyOn
        (fun i ↦ iteratedFDeriv ℝ m (g (σ i))) (iteratedFDeriv ℝ m g₀) atTop K) := by
  obtain ⟨σ, hσ, g₀, hg₀, hsymm₀, hlower, hlimit⟩ :=
    U.isOpen.exists_strictMono_tendstoUniformlyOn_iteratedFDeriv_bilinear
      hsmooth hsymm hbound hpos
  have hstrict (x : E) (hx : x ∈ U) (v : E) (hv : v ≠ 0) : 0 < g₀ x v v := by
    obtain ⟨c, hc, h⟩ := hlower {x} isCompact_singleton (singleton_subset_iff.mpr hx)
    exact (mul_pos hc (pow_pos (norm_pos_iff.mpr hv) _)).trans_le (h x (mem_singleton x) v)
  exact ⟨σ, hσ, g₀, ofContDiffOnBilin hg₀ hsymm₀ hstrict,
    hg₀, ofContDiffOnBilin_inner_eq hg₀ hsymm₀ hstrict, hlower, hlimit⟩

end Bundle.ContMDiffRiemannianMetric
