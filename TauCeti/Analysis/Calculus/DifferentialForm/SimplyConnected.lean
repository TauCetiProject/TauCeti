/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import TauCeti.Analysis.Calculus.DifferentialForm.Gradient
import TauCeti.Geometry.Manifold.DeRham.SimplyConnected
import TauCeti.Geometry.Manifold.DifferentialForm.Opens.ModelSpace

/-!
# Gradient fields on simply connected sets

On a simply connected open subset `D` of a real normed space, a `Cʳ` covector field `L`, `r ≥ 1`,
with symmetric derivative, `dL(v)(w) = dL(w)(v)`, is the gradient of a `Cʳ⁺¹` function
(`IsSimplyConnected.exists_contDiffOn_forall_hasFDerivAt_of_fderiv_symmetric`). In coordinates,
a map `h : ℝ^ι → ℝ^ι` with `∂ⱼ hᵢ = ∂ᵢ hⱼ` is a gradient
(`IsSimplyConnected.exists_contDiffOn_forall_hasFDerivAt_of_fderiv_dotProduct_comm`). These extend
the star-convex Poincaré lemmas
`StarConvex.exists_contDiffOn_forall_hasFDerivAt_of_fderiv_symmetric` and
`StarConvex.exists_contDiffOn_forall_hasFDerivAt_of_fderiv_dotProduct_comm`.

The star-convex lemma gives `L` a local gradient on every ball in `D`. These local gradients are
local primitives of the `1`-form `(RoughForm.flatOneFormEquiv U).symm L` on the manifold `D`, and
on a simply connected manifold a `1`-form with local primitives has a global primitive
(`TauCeti.exists_isPrimitiveOn_univ_of_simplyConnectedSpace`). No finite dimensionality is needed.

## References

* John M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Chapter 11, section *Conservative
  Covector Fields* (closed covector fields on simply connected manifolds are exact).
-/

public section

open Set Filter TauCeti TopologicalSpace
open scoped Manifold ContDiff Topology

namespace IsSimplyConnected

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {D : Set E}

/-- **Covector fields with symmetric derivative on simply connected sets are gradients.** Let `D`
be a simply connected open set and let `L : E → E →L[ℝ] F` be `Cʳ` on `D`, `r ≥ 1`, with
symmetric derivative: `dL(v)(w) = dL(w)(v)` on `D`. Then `L` is the gradient of a `Cʳ⁺¹` function
`S` on `D`: `dS = L`. This extends
`StarConvex.exists_contDiffOn_forall_hasFDerivAt_of_fderiv_symmetric` from star-convex sets. -/
theorem exists_contDiffOn_forall_hasFDerivAt_of_fderiv_symmetric (hD : IsSimplyConnected D)
    (hDo : IsOpen D) {L : E → E →L[ℝ] F} {r : ℕ∞} (hr : 1 ≤ r) (hL : ContDiffOn ℝ r L D)
    (hsym : ∀ c ∈ D, ∀ v w, fderiv ℝ L c v w = fderiv ℝ L c w v) :
    ∃ S : E → F, ContDiffOn ℝ (r + 1) S D ∧ ∀ c ∈ D, HasFDerivAt S (L c) c := by
  -- On a ball around each point of `D`, `L` is the gradient of a function, by the star-convex
  -- Poincaré lemma.
  have hball : ∀ c ∈ D, ∃ ε > 0, ∃ S : E → F,
      ContDiffOn ℝ (r + 1) S (Metric.ball c ε) ∧
        ∀ c' ∈ Metric.ball c ε, HasFDerivAt S (L c') c' := by
    intro c hc
    obtain ⟨ε, hε, hεD⟩ := Metric.isOpen_iff.1 hDo c hc
    exact ⟨ε, hε, ((convex_ball c ε).starConvex (Metric.mem_ball_self hε)
      ).exists_contDiffOn_forall_hasFDerivAt_of_fderiv_symmetric Metric.isOpen_ball hr
      (hL.mono hεD) fun c' hc' ↦ hsym c' (hεD hc')⟩
  choose! ε hε S₀ hS₀ hS₀d using hball
  -- These local gradients are local primitives of the `1`-form of `L` on the manifold `D`.
  let U : Opens E := ⟨D, hDo⟩
  have : SimplyConnectedSpace U := hD.simplyConnectedSpace
  let φ : RoughForm 𝓘(ℝ, E) U F 1 := (RoughForm.flatOneFormEquiv U).symm fun x ↦ L x
  have hprim (c : E) (hc : c ∈ D) :
      IsPrimitiveOn φ (fun y : U ↦ S₀ c y) {y : U | (y : E) ∈ Metric.ball c (ε c)} := by
    refine ⟨Metric.isOpen_ball.preimage continuous_subtypeVal, fun y hy ↦ ?_, fun y hy ↦ ?_⟩
    · exact ((hS₀d c hc y hy).differentiableAt.mdifferentiableAt.comp y
        ((contMDiff_subtypeVal (n := 1)).mdifferentiableAt one_ne_zero)).mdifferentiableWithinAt
    · rw [← (RoughForm.flatOneFormEquiv U).symm_apply_apply
        (mextDeriv (RoughForm.ofFunction 𝓘(ℝ, E) fun y : U ↦ S₀ c y))]
      -- Both sides evaluate their flat covector at `y` on the unique vector of the tuple.
      ext v
      exact (RoughForm.flatOneFormEquiv_symm_apply _ y v).trans <|
        (congrArg (· (v 0)) <| (RoughForm.flatOneFormEquiv_mextDeriv_ofFunction _ y).trans
          (hS₀d c hc y hy).fderiv).trans
          (RoughForm.flatOneFormEquiv_symm_apply (fun x : U ↦ L x) y v).symm
  -- Since `D` is simply connected, they glue to a global primitive `f`.
  obtain ⟨f, hf⟩ := exists_isPrimitiveOn_univ_of_simplyConnectedSpace (φ := φ) fun y ↦
    ⟨_, _, Metric.mem_ball_self (hε y y.property), hprim y y.property⟩
  classical
  let S : E → F := fun x ↦ if hx : x ∈ D then f ⟨x, hx⟩ else 0
  -- Near each point `c` of `D`, `S` is a translate of the local gradient on the ball around `c`.
  have hloc (c : E) (hc : c ∈ D) : S =ᶠ[𝓝 c] fun x ↦ S₀ c x + (f ⟨c, hc⟩ - S₀ c c) := by
    have h := hf.eventuallyEq_add_const (hprim c hc) (mem_univ (⟨c, hc⟩ : U))
      (Metric.mem_ball_self (hε c hc))
    rw [← hDo.isOpenEmbedding_subtypeVal.map_nhds_eq ⟨c, hc⟩]
    refine Filter.eventually_map.2 (h.mono fun z hz ↦ ?_)
    simpa [S, z.property] using hz
  refine ⟨S, fun c hc ↦ ?_, fun c hc ↦ ?_⟩
  · exact (((hS₀ c hc).contDiffAt (Metric.ball_mem_nhds c (hε c hc))).add contDiffAt_const
      |>.congr_of_eventuallyEq (hloc c hc)).contDiffWithinAt
  · exact ((hS₀d c hc c (Metric.mem_ball_self (hε c hc))).add_const _).congr_of_eventuallyEq
      (hloc c hc)

/-- **Closed coordinate one-forms on simply connected sets are exact.** Let `D` be a simply
connected open set and let `h : (ι → ℝ) → (ι → ℝ)` be `Cʳ` on `D`, `r ≥ 1`, with symmetric
derivative: `dh(v) ⬝ w = dh(w) ⬝ v` on `D`. Then `h` is the gradient of a `Cʳ⁺¹` function `S` on
`D`: `dS = ∑ⱼ hⱼ dcⱼ`. This is
`IsSimplyConnected.exists_contDiffOn_forall_hasFDerivAt_of_fderiv_symmetric` in coordinates. -/
theorem exists_contDiffOn_forall_hasFDerivAt_of_fderiv_dotProduct_comm {ι : Type*} [Fintype ι]
    {h : (ι → ℝ) → ι → ℝ} {D : Set (ι → ℝ)} (hD : IsSimplyConnected D) (hDo : IsOpen D) {r : ℕ∞}
    (hr : 1 ≤ r) (hh : ContDiffOn ℝ r h D)
    (hsym : ∀ c ∈ D, ∀ v w, fderiv ℝ h c v ⬝ᵥ w = fderiv ℝ h c w ⬝ᵥ v) :
    ∃ S : (ι → ℝ) → ℝ, ContDiffOn ℝ (r + 1) S D ∧
      ∀ c ∈ D, HasFDerivAt S (∑ j, h c j • (ContinuousLinearMap.proj j : (ι → ℝ) →L[ℝ] ℝ)) c := by
  have hr' : (r : ℕ∞ω) ≠ 0 := (lt_of_lt_of_le zero_lt_one (by exact_mod_cast hr)).ne'
  refine hD.exists_contDiffOn_forall_hasFDerivAt_of_fderiv_symmetric
    (L := fun c ↦ ∑ j, h c j • (ContinuousLinearMap.proj j : (ι → ℝ) →L[ℝ] ℝ)) hDo hr
    (ContDiffOn.sum fun j _ ↦ (contDiffOn_pi.1 hh j).smul_const _) fun c hcD v w ↦ ?_
  have hhd := (hh.differentiableOn hr' c hcD).differentiableAt (hDo.mem_nhds hcD)
  rw [fderiv_sum_smul_proj_apply hhd, fderiv_sum_smul_proj_apply hhd, hsym c hcD]

end IsSimplyConnected
