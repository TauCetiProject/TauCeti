/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DeRham.Wedge
public import TauCeti.Geometry.Manifold.DifferentialForm.LocalPrimitive
public import TauCeti.Geometry.Manifold.Topology
public import Mathlib.Topology.Homotopy.Lifting
import TauCeti.Analysis.Calculus.DifferentialForm.Gradient
import TauCeti.Geometry.Manifold.DifferentialForm.Opens.ModelSpace

/-!
# `1`-forms on simply connected manifolds are exact

On a simply connected manifold every `1`-form with local primitives, that is, every `1`-form `φ`
such that each point lies in an open set carrying a function with differential `φ` there, has a
global primitive (`TauCeti.exists_isPrimitiveOn_univ_of_simplyConnectedSpace`). In particular every
closed `1`-form is the differential of a function
(`TauCeti.exists_mextDeriv_eq_of_simplyConnectedSpace`), so the first de Rham cohomology vanishes
(`TauCeti.subsingleton_deRhamCohomology_one_of_simplyConnectedSpace`).

The proof is the monodromy argument. Two primitives of `φ` on a common open set differ by a locally
constant function. Pairs `(x, a)` of a point and a value are topologized so that the graphs
`{(y, g y) | y ∈ U}` of the primitives `g` of `φ` on open sets `U` form a basis. Projecting to the
point is a covering map: over an open set carrying a primitive `g`, the sheets are the graphs of the
translates `g + c`. A simply connected, locally path-connected base lifts the identity through
every covering map, and the second coordinate of such a lift is a global primitive of `φ`, since
near each point it agrees with a translate of a local primitive.

For forms with local primitives this needs only a `C¹` manifold over a real model with corners:
nothing else is assumed of the form, and the manifold need be neither finite-dimensional nor
Hausdorff, nor the coefficient space complete. For closed forms, the local primitives come from the
Poincaré lemma (`TauCeti.exists_mextDeriv_eq_nhds`), which is where finite dimensionality, the
Hausdorff property and completeness of the coefficient space are used. Manifolds with boundary or
corners are included.

On a simply connected open subset `D` of a real normed space, the same argument, applied to the
manifold `D` with local primitives on balls from the star-convex Poincaré lemma
(`StarConvex.exists_contDiffOn_forall_hasFDerivAt_of_fderiv_symmetric`), shows that a `Cʳ` covector
field `L` with symmetric derivative, `dL(v)(w) = dL(w)(v)`, is the gradient of a `Cʳ⁺¹` function
(`IsSimplyConnected.exists_contDiffOn_forall_hasFDerivAt_of_fderiv_symmetric`); in coordinates,
a map `h : ℝ^ι → ℝ^ι` with `∂ⱼ hᵢ = ∂ᵢ hⱼ` is a gradient
(`IsSimplyConnected.exists_contDiffOn_forall_hasFDerivAt_of_fderiv_dotProduct_comm`). No
finite dimensionality is needed here.

## Main declarations

* `TauCeti.exists_isPrimitiveOn_univ_of_simplyConnectedSpace`: a `1`-form with local primitives on
  a simply connected `C¹` manifold has a global primitive.
* `TauCeti.exists_mextDeriv_eq_of_simplyConnectedSpace`: a closed `C^r` `1`-form (`1 ≤ r`) with
  values in a complete space on a simply connected manifold has a `C^r` primitive.
* `TauCeti.exactForms_one_eq_closedForms_of_simplyConnectedSpace`: on a simply connected manifold
  every closed smooth real `1`-form is exact.
* `TauCeti.subsingleton_deRhamCohomology_one_of_simplyConnectedSpace`: `H¹_dR(M) = 0` for simply
  connected `M`.
* `TauCeti.SmoothForm.wedge_mem_exactForms_of_simplyConnectedSpace`: on a simply connected
  manifold the wedge of a closed `1`-form with a closed form is exact.
* `IsSimplyConnected.exists_contDiffOn_forall_hasFDerivAt_of_fderiv_symmetric`: on a simply
  connected open subset of a normed space, a covector field with symmetric derivative is a
  gradient.
* `IsSimplyConnected.exists_contDiffOn_forall_hasFDerivAt_of_fderiv_dotProduct_comm`: the same
  in coordinates on `ℝ^ι`.

## References

* John M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Chapter 11, section *Conservative
  Covector Fields* (closed covector fields on simply connected manifolds are exact), and
  Chapter 17.
* Allen Hatcher, *Algebraic Topology*, Proposition 1.33 (the lifting criterion).
-/

public section

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace TauCeti

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-! ### `1`-forms with local primitives -/

/-- **`1`-forms with local primitives on simply connected manifolds have global primitives.** On a
simply connected `C¹` manifold over any real model with corners, a `1`-form `φ` such that every
point lies in an open set carrying a primitive of `φ` is the differential of a function
differentiable on the whole manifold. Nothing else is assumed of `φ`, and neither finite
dimensionality, the Hausdorff property nor completeness of the coefficients is needed. -/
theorem exists_isPrimitiveOn_univ_of_simplyConnectedSpace [IsManifold I 1 M]
    [SimplyConnectedSpace M] {φ : RoughForm I M F 1}
    (hφ : ∀ x, ∃ g : M → F, ∃ U, x ∈ U ∧ IsPrimitiveOn φ g U) :
    ∃ g : M → F, IsPrimitiveOn φ g univ := by
  have := I.locallyPathConnectedSpace
  have := ChartedSpace.locallyPathConnectedSpace H M
  obtain ⟨x₀⟩ := (inferInstance : Nonempty M)
  -- lift the identity of `M` through the covering space of local primitives
  obtain ⟨s, ⟨-, hs⟩, -⟩ :=
    (PrimitiveSpace.isCoveringMap_proj_of_forall_exists_isPrimitiveOn
      hφ).existsUnique_continuousMap_lifts (ContinuousMap.id M) x₀ (PrimitiveSpace.graph φ 0 x₀)
      (PrimitiveSpace.proj_graph x₀)
  have hps (y : M) : PrimitiveSpace.proj φ (s y) = y := congrFun hs y
  -- Near each point `x`, the value of `s` differs by a constant from a local primitive of `φ`.
  refine ⟨fun y ↦ PrimitiveSpace.value φ (s y),
    isPrimitiveOn_of_forall_eventuallyEq_add_const isOpen_univ fun x _ ↦ ?_⟩
  obtain ⟨g, U, hxU, hgU⟩ := hφ x
  refine ⟨g, U, hxU, hgU, PrimitiveSpace.value φ (s x) - g x, ?_⟩
  filter_upwards [PrimitiveSpace.eventually_value_eq_add_const (s.continuous.continuousAt (x := x))
    hgU ((hps x).symm ▸ hxU)] with y hy
  rw [hy.2, hps, hps]

/-! ### Closed `1`-forms -/

variable [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M] [CompleteSpace F]

/-- **Closed `1`-forms on simply connected manifolds are exact.** A closed `C^r` `1`-form
(`1 ≤ r`) with values in a complete space on a simply connected manifold is the exterior
derivative of a `C^r` function. -/
theorem exists_mextDeriv_eq_of_simplyConnectedSpace [SimplyConnectedSpace M] {r : ℕ∞}
    (hr : 1 ≤ r) {φ : RoughForm I M F 1} (hφ : IsSmoothForm I r φ) (hclosed : mextDeriv φ = 0) :
    ∃ ψ : RoughForm I M F 0, IsSmoothForm I r ψ ∧ mextDeriv ψ = φ := by
  obtain ⟨f, hf⟩ := exists_isPrimitiveOn_univ_of_simplyConnectedSpace
    (forall_exists_isPrimitiveOn hr hφ hclosed)
  -- Near each point, the global primitive differs by a constant from a local `C^r` primitive.
  refine exists_mextDeriv_eq_of_forall_eventuallyEq_add_const (f := f) fun x ↦ ?_
  obtain ⟨g, hg, U, hxU, hgU⟩ := exists_contMDiff_isPrimitiveOn hr hφ hclosed x
  exact ⟨g, _, hg x, hf.eventuallyEq_add_const hgU (mem_univ x) hxU, hgU.mextDeriv_eq x hxU⟩

variable (I M) in
/-- On a simply connected manifold every closed smooth real `1`-form is exact. -/
theorem exactForms_one_eq_closedForms_of_simplyConnectedSpace [SimplyConnectedSpace M] :
    exactForms I M 1 = closedForms I M 1 := by
  refine le_antisymm (exactForms_le_closedForms I 1) fun φ hφ ↦ ?_
  obtain ⟨ψ, hψ, hdψ⟩ := exists_mextDeriv_eq_of_simplyConnectedSpace (r := ⊤) le_top
    φ.isSmoothForm ((mem_closedForms I φ).mp hφ)
  rw [exactForms_succ]
  exact ⟨⟨ψ, hψ.mem_smoothBundleForms⟩, Subtype.ext ((mextDerivₗ_apply I 0 _).trans hdψ)⟩

variable (I M) in
/-- **The first de Rham cohomology of a simply connected manifold vanishes.** -/
theorem subsingleton_deRhamCohomology_one_of_simplyConnectedSpace [SimplyConnectedSpace M] :
    Subsingleton (deRhamCohomology I M 1) := by
  refine subsingleton_of_forall_eq 0 fun c ↦ ?_
  obtain ⟨φ, rfl⟩ := deRhamCohomology.mk_surjective _ _ c
  rw [deRhamCohomology.mk_eq_zero_iff, exactForms_one_eq_closedForms_of_simplyConnectedSpace]
  exact φ.property

/-- On a simply connected manifold, the wedge `α ∧ β` of a closed `1`-form `α` with a closed form
`β` is exact: `α = dg` for a function `g`, and then `α ∧ β = d (g β)`. -/
theorem SmoothForm.wedge_mem_exactForms_of_simplyConnectedSpace [SimplyConnectedSpace M] {l : ℕ}
    {α : SmoothForm I M ℝ 1} {β : SmoothForm I M ℝ l} (hα : α ∈ closedForms I M 1)
    (hβ : β ∈ closedForms I M l) : SmoothForm.wedge α β ∈ exactForms I M (1 + l) :=
  SmoothForm.wedge_mem_exactForms_of_left_mem
    ((exactForms_one_eq_closedForms_of_simplyConnectedSpace (I := I) (M := M)).ge hα) hβ

end TauCeti

/-! ### Gradients on simply connected open subsets of a normed space -/

namespace IsSimplyConnected

open TauCeti TopologicalSpace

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
    · have h : RoughForm.flatOneFormEquiv U
          (mextDeriv (RoughForm.ofFunction 𝓘(ℝ, E) fun y : U ↦ S₀ c y)) y =
          RoughForm.flatOneFormEquiv U φ y := by
        rw [RoughForm.flatOneFormEquiv_mextDeriv_ofFunction, (hS₀d c hc y hy).fderiv]
        simp [φ]
      have key (w : E) : mextDeriv (RoughForm.ofFunction 𝓘(ℝ, E) fun y : U ↦ S₀ c y) y ![w] =
          φ y ![w] := by
        rw [← RoughForm.flatOneFormEquiv_apply, ← RoughForm.flatOneFormEquiv_apply φ, h]
      ext v
      have hv : v = ![v 0] := funext fun i ↦ by fin_cases i; rfl
      rw [hv]
      exact key (v 0)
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
