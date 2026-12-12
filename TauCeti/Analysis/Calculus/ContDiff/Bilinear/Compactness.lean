/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Analysis.Calculus.ContDiff.Compactness
import TauCeti.Analysis.Calculus.IteratedFDeriv.PointwiseConvergence

/-!
# Compactness of smooth bilinear coefficients

Smooth compact-subset convergence preserves symmetry and eventual uniform
quadratic lower bounds. This applies the smooth subsequence theorem to
bilinear coefficients.
-/

public noncomputable section

open Filter Set
open scoped ContDiff Topology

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

namespace IsOpen

variable [FiniteDimensional ℝ E] {Ω : Set E}
  {g : ℕ → E → E →L[ℝ] E →L[ℝ] ℝ}

/-- An eventually uniformly positive lower bound and symmetry survive smooth
compact-subset convergence of a sequence of bilinear forms. -/
theorem exists_strictMono_tendstoUniformlyOn_iteratedFDeriv_bilinear
    (hΩ : IsOpen Ω) (hsmooth : ∀ i, ContDiffOn ℝ ∞ (g i) Ω)
    (hsymm : ∀ i, ∀ x ∈ Ω, ∀ u v, g i x u v = g i x v u)
    (hbound :
      letI : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) :=
        ContinuousLinearMap.toNormedAddCommGroup
      letI : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
      ∀ K : Set E, IsCompact K → K ⊆ Ω →
      ∀ m : ℕ, ∃ C : ℝ, ∀ᶠ i : ℕ in atTop,
        ∀ x ∈ K, ‖iteratedFDeriv ℝ m (g i) x‖ ≤ C)
    (hpos : ∀ K : Set E, IsCompact K → K ⊆ Ω →
      ∃ c : ℝ, 0 < c ∧ ∀ᶠ i : ℕ in atTop, ∀ x ∈ K, ∀ v,
        c * ‖v‖ ^ 2 ≤ g i x v v) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ g₀ : E → E →L[ℝ] E →L[ℝ] ℝ,
      ContDiffOn ℝ ∞ g₀ Ω ∧ (∀ x ∈ Ω, ∀ u v, g₀ x u v = g₀ x v u) ∧
      (∀ K : Set E, IsCompact K → K ⊆ Ω →
        ∃ c : ℝ, 0 < c ∧ ∀ x ∈ K, ∀ v, c * ‖v‖ ^ 2 ≤ g₀ x v v) ∧
      (∀ m K, IsCompact K → K ⊆ Ω → TendstoUniformlyOn
        (fun i ↦ iteratedFDeriv ℝ m (g (σ i))) (iteratedFDeriv ℝ m g₀) atTop K) := by
  obtain ⟨σ, hσ, g₀, hg₀, hlimit⟩ :=
    hΩ.exists_strictMono_tendstoUniformlyOn_iteratedFDeriv hsmooth hbound
  have hvalue (x : E) (hx : x ∈ Ω) : Tendsto (fun i ↦ g (σ i) x) atTop (𝓝 (g₀ x)) :=
    Filter.Tendsto.of_iteratedFDeriv_zero
      ((hlimit 0 {x} isCompact_singleton (singleton_subset_iff.mpr hx)).tendsto_at
        (mem_singleton x))
  have heval (x : E) (hx : x ∈ Ω) (u v : E) :
      Tendsto (fun i ↦ g (σ i) x u v) atTop (𝓝 (g₀ x u v)) := by
    have hc : Continuous (fun B : E →L[ℝ] E →L[ℝ] ℝ ↦ B u v) :=
      (continuous_id.clm_apply continuous_const).clm_apply continuous_const
    exact (hc.tendsto _).comp (hvalue x hx)
  refine ⟨σ, hσ, g₀, hg₀, ?_, ?_, hlimit⟩
  · intro x hx u v
    exact tendsto_nhds_unique_of_eventuallyEq
      (heval x hx u v)
      (heval x hx v u)
      (Eventually.of_forall fun i ↦ hsymm (σ i) x hx u v)
  · intro K hK hKΩ
    obtain ⟨c, hc, hineq⟩ := hpos K hK hKΩ
    refine ⟨c, hc, fun x hx v ↦ ?_⟩
    apply ge_of_tendsto (heval x (hKΩ hx) v v)
    exact (hσ.tendsto_atTop.eventually hineq).mono fun i hi ↦ hi x hx v

end IsOpen
