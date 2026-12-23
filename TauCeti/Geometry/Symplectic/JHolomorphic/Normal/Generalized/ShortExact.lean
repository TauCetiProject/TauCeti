/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.ShortExact
public import TauCeti.Geometry.Symplectic.JHolomorphic.GeneralizedTangent.Operator
public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Generalized.Operator

/-!
# The tangent-normal sequence of a pseudoholomorphic curve

Let `u : S → N` be a nonconstant smooth pseudoholomorphic curve from a connected Riemann surface
into a manifold with a smooth almost complex structure `J`. The complex bundles in
`0 → T_u → u*TN → N_u → 0`, with `T_u` the generalized tangent bundle and `N_u` the generalized
normal bundle, carry the tangential operator `D_u^T`, the linearized operator `D_u` and the normal
operator `D_u^N`. This file proves that they form a short exact sequence of real Cauchy–Riemann
operators
`0 → D_u^T → D_u → D_u^N → 0`
(`TauCeti.cauchyRiemannShortExact_generalizedTangent_generalizedNormal`). There is no immersion
hypothesis: critical points of `u` are allowed.

On a closed surface the results of
`TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.ShortExact` then apply to the
realizations `W^{k+1,p} → W^{k,p}`: for `1 ≤ p < ∞` they give the six-term sequence

`0 → ker D_u^T → ker D_u → ker D_u^N → coker D_u^T → coker D_u → coker D_u^N → 0`

with its connecting map (`TauCeti.CauchyRiemannShortExact.connectingMap`), exact at all six terms
(`TauCeti.CauchyRiemannShortExact.ker_map_injective`,
`TauCeti.CauchyRiemannShortExact.exact_ker`,
`TauCeti.CauchyRiemannShortExact.exact_ker_connectingMap`,
`TauCeti.CauchyRiemannShortExact.exact_connectingMap_coker`,
`TauCeti.CauchyRiemannShortExact.exact_coker`,
`TauCeti.CauchyRiemannShortExact.coker_map_surjective`). For `1 < p < ∞`, where the realizations are
Fredholm, they also give the isomorphism
`det D_u ≃ det D_u^T ⊗ det D_u^N` (`TauCeti.CauchyRiemannShortExact.detLineEquiv`), and

`ind D_u = ind D_u^T + ind D_u^N`
(`TauCeti.index_linearizedCauchyRiemannOperator_eq_add`).

The operators need not split along a complement of `T_u`: on a section `ξ` of the complement, the
one-form `D_u ξ` may have a component in `T_u`.

## Main results

* `TauCeti.exact_generalizedTangentInclusion_generalizedNormalProjection`: the sequence of fibres
  `T_u(x) → T_{u x} N → N_u(x)` is exact.
* `TauCeti.cauchyRiemannShortExact_generalizedTangent_generalizedNormal`: the short exact sequence
  of operators.
* `TauCeti.index_linearizedCauchyRiemannOperator_eq_add`: additivity of the index, for
  `1 < p < ∞`.

## References

* C. Wendl, *Automatic transversality and orbifolds of punctured holomorphic curves in dimension
  four*, Comment. Math. Helv. 85 (2010), arXiv:0802.3842, Section 3.3 (the bundles) and Section 3.4
  (the splitting of `D_u` into its tangential and normal parts).
* C. Wendl, *Transversality and super-rigidity for multiply covered holomorphic curves*, Ann. of
  Math. 198 (2023), arXiv:1609.09867v7, Section 2 (the normal operator).
* S. Ivashkovich and V. Shevchishin, *Structure of the moduli space in a neighborhood of a cusp
  curve and meromorphic hulls*, Invent. Math. 136 (1999), Section 1.
-/

public section

noncomputable section

open Bundle Filter MeasureTheory Module Set
open scoped Manifold ContDiff Topology ENNReal TauCeti.ComplexManifold

namespace TauCeti

open SmoothAlmostComplexStructure

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ∞ S]
  [PreconnectedSpace S]
  {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  {J : SmoothAlmostComplexStructure I N} {u : C^∞⟮𝓘(ℝ, ℂ), S; I, N⟯}
  (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u) (hne : ∃ x₁ x₂, u x₁ ≠ u x₂)

local notation "V" => ((u : S → N) *ᵖ (TangentSpace I))

/-- The complex structure of the generalized normal bundle. -/
local notation "K" => generalizedNormalComplexStructure hJu hne

/-- The complex structure `x ↦ J (u x)` of the restricted tangent bundle. -/
local notation "P" => SmoothAlmostComplexStructure.pullbackComplexStructure J u

/-! ### The short exact sequence of operators -/

/-- The sequence of complex vector spaces `T_u(x) → T_{u x} N → N_u(x)` is exact. -/
theorem exact_generalizedTangentInclusion_generalizedNormalProjection (x : S) :
    Function.Exact (generalizedTangentInclusion hJu hne x)
      (generalizedNormalProjection hJu hne x) := by
  let := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
  let := (generalizedNormalPrebundle hJu hne).toFiberBundle
  let := (generalizedNormalPrebundle hJu hne).toVectorBundle
  intro v
  rw [mem_range_generalizedTangentInclusion, ← ((K).fiberEquiv x).map_eq_zero_iff,
    fiberEquiv_generalizedNormalProjection]
  exact Submodule.Quotient.mk_eq_zero _

variable (G₁ : Type*) [NormedAddCommGroup G₁] [NormedSpace ℂ G₁] [FiniteDimensional ℂ G₁]
  [Fact (finrank ℝ (Fin 2 → ℝ) = 2 * finrank ℂ G₁)]
  (G₂ : Type*) [NormedAddCommGroup G₂] [NormedSpace ℂ G₂] [FiniteDimensional ℂ G₂]
  [Fact (finrank ℝ E = 2 * finrank ℂ G₂)]
  (G₃ : Type*) [NormedAddCommGroup G₃] [NormedSpace ℂ G₃] [FiniteDimensional ℂ G₃]
  [Fact (finrank ℝ (Fin (finrank ℝ E - 2) → ℝ) = 2 * finrank ℂ G₃)]

/-- **The tangent-normal sequence of Cauchy–Riemann operators.** For a nonconstant smooth
pseudoholomorphic curve `u` on a connected Riemann surface, possibly with critical points, the
inclusion `(T_u, J) → u^*(TN, J)` and the projection `u^*(TN, J) → (N_u, J_N)` form a short exact
sequence `0 → D_u^T → D_u → D_u^N → 0` of real Cauchy–Riemann operators, for any complex model
fibres. -/
theorem cauchyRiemannShortExact_generalizedTangent_generalizedNormal :
    letI := subbundleTopology E (F' := Fin 2 → ℝ) (generalizedTangentSubbundle I u)
    letI := (hasLocalContMDiffSubbundleFrames_generalizedTangentSpace u hJu hne).fiberBundle
    letI := (hasLocalContMDiffSubbundleFrames_generalizedTangentSpace u hJu hne).vectorBundle
    letI := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
    letI := (generalizedNormalPrebundle hJu hne).toFiberBundle
    letI := (generalizedNormalPrebundle hJu hne).toVectorBundle
    CauchyRiemannShortExact G₁ G₂ G₃ (generalizedTangentInclusion hJu hne)
      (generalizedNormalProjection hJu hne) (generalizedTangentCauchyRiemannOperator hJu hne)
      (linearizedCauchyRiemannOperator u J) (generalizedNormalCauchyRiemannOperator hJu hne) := by
  let := subbundleTopology E (F' := Fin 2 → ℝ) (generalizedTangentSubbundle I u)
  let := (hasLocalContMDiffSubbundleFrames_generalizedTangentSpace u hJu hne).fiberBundle
  let := (hasLocalContMDiffSubbundleFrames_generalizedTangentSpace u hJu hne).vectorBundle
  let := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
  let := (generalizedNormalPrebundle hJu hne).toFiberBundle
  let := (generalizedNormalPrebundle hJu hne).toVectorBundle
  let := VectorBundle.restrictScalars ℝ ℂ G₁ (generalizedTangentComplexStructure hJu hne).Fiber
  let := VectorBundle.restrictScalars ℝ ℂ G₂ (J.pullbackComplexStructure u).Fiber
  let := VectorBundle.restrictScalars ℝ ℂ G₃ (generalizedNormalComplexStructure hJu hne).Fiber
  refine ⟨⟨⟨contMDiff_generalizedTangentInclusion hJu hne G₁ G₂,
    contMDiff_generalizedNormalProjection hJu hne G₂ G₃,
    generalizedTangentInclusion_injective hJu hne,
    exact_generalizedTangentInclusion_generalizedNormalProjection hJu hne,
    generalizedNormalProjection_surjective hJu hne⟩⟩, fun ξ x ↦ ?_, fun ξ x ↦ ?_⟩
  · exact (generalizedTangentInclusion_comp_generalizedTangentCauchyRiemannOperator hJu hne
      (G := G₁) (.of_forall fun y ↦ ξ.contMDiff y)).symm
  · -- The section `ξ` itself is a `C¹` lift of its class.
    refine ContinuousLinearMap.ext fun v ↦ ((K).fiberEquiv x).injective ?_
    refine (fiberEquiv_generalizedNormalCauchyRiemannOperator_apply hJu hne
      (ξ := fun y ↦ (P).fiberEquiv y (ξ y)) (.of_forall ((P).contMDiff_section_fiberEquiv G₂
        (fun x ↦ J.contMDiffAt_pullbackComplexStructure ((u.contMDiff x).of_le (by simp)))
          ξ.contMDiff))
      (.of_forall fun y ↦ (fiberEquiv_generalizedNormalProjection hJu hne y (ξ y)).symm) v).trans ?_
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
      fiberEquiv_generalizedNormalProjection, fiberEquiv_linearizedCauchyRiemannOperator_apply]

variable [T2Space S]

/-- **The index of the linearization is the sum of the tangential and the normal index.** For a
nonconstant smooth pseudoholomorphic curve `u` on a closed connected Riemann surface, possibly with
critical points, `ind D_u = ind D_u^T + ind D_u^N` for the realizations `W^{k+1,p} → W^{k,p}`,
`1 < p < ∞`, on any finite bundle atlases of the three bundles. -/
theorem index_linearizedCauchyRiemannOperator_eq_add {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p)
    (hp_top : p ≠ ⊤) (k : ℕ)
    (A₁ : letI := subbundleTopology E (F' := Fin 2 → ℝ) (generalizedTangentSubbundle I u)
      letI := (hasLocalContMDiffSubbundleFrames_generalizedTangentSpace u hJu hne).fiberBundle
      letI := (hasLocalContMDiffSubbundleFrames_generalizedTangentSpace u hJu hne).vectorBundle
      FiniteBundleAtlas ℂ S G₁ (generalizedTangentComplexStructure hJu hne).Fiber)
    (A₂ : FiniteBundleAtlas ℂ S G₂ (J.pullbackComplexStructure u).Fiber)
    (A₃ : letI := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
      letI := (generalizedNormalPrebundle hJu hne).toFiberBundle
      letI := (generalizedNormalPrebundle hJu hne).toVectorBundle
      FiniteBundleAtlas ℂ S G₃ (generalizedNormalComplexStructure hJu hne).Fiber) :
    haveI := A₂.compactSpace
    letI := subbundleTopology E (F' := Fin 2 → ℝ) (generalizedTangentSubbundle I u)
    letI := (hasLocalContMDiffSubbundleFrames_generalizedTangentSpace u hJu hne).fiberBundle
    letI := (hasLocalContMDiffSubbundleFrames_generalizedTangentSpace u hJu hne).vectorBundle
    letI := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
    letI := (generalizedNormalPrebundle hJu hne).toFiberBundle
    letI := (generalizedNormalPrebundle hJu hne).toVectorBundle
    letI := VectorBundle.restrictScalars ℝ ℂ G₁ (generalizedTangentComplexStructure hJu hne).Fiber
    letI := VectorBundle.restrictScalars ℝ ℂ G₂ (J.pullbackComplexStructure u).Fiber
    letI := VectorBundle.restrictScalars ℝ ℂ G₃ (generalizedNormalComplexStructure hJu hne).Fiber
    haveI := contMDiffVectorBundle_generalizedTangentComplexStructure hJu hne G₁
    haveI := contMDiffVectorBundle_generalizedNormalComplexStructure hJu hne G₃
    -- `Submodule.addCommGroup`, given directly: under the local bundle instances above, instance
    -- search for it, needed by `ContinuousLinearMap.index`, exceeds the default budget.
    letI : AddCommGroup (zeroOneSobolevSections A₁ volume p k) := Submodule.addCommGroup _
    letI : AddCommGroup (zeroOneSobolevSections A₂ volume p k) := Submodule.addCommGroup _
    letI : AddCommGroup (zeroOneSobolevSections A₃ volume p k) := Submodule.addCommGroup _
    ((isRealCauchyRiemannOperator_linearizedCauchyRiemannOperator u J G₂ hJu).sobolevSuccL A₂
        (contMDiffCovariantDerivativeOn_linearizedCauchyRiemannOperator u J G₂ hJu)
        volume p k).index =
      ((isRealCauchyRiemannOperator_generalizedTangentCauchyRiemannOperator hJu hne
          G₁).sobolevSuccL A₁
        (contMDiffCovariantDerivativeOn_generalizedTangentCauchyRiemannOperator hJu hne G₁)
        volume p k).index +
      ((isRealCauchyRiemannOperator_generalizedNormalCauchyRiemannOperator hJu hne
          G₃).sobolevSuccL A₃
        (contMDiffCovariantDerivativeOn_generalizedNormalCauchyRiemannOperator hJu hne G₃)
        volume p k).index := by
  have := A₂.compactSpace
  let := subbundleTopology E (F' := Fin 2 → ℝ) (generalizedTangentSubbundle I u)
  let := (hasLocalContMDiffSubbundleFrames_generalizedTangentSpace u hJu hne).fiberBundle
  let := (hasLocalContMDiffSubbundleFrames_generalizedTangentSpace u hJu hne).vectorBundle
  let := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
  let := (generalizedNormalPrebundle hJu hne).toFiberBundle
  let := (generalizedNormalPrebundle hJu hne).toVectorBundle
  let := VectorBundle.restrictScalars ℝ ℂ G₁ (generalizedTangentComplexStructure hJu hne).Fiber
  let := VectorBundle.restrictScalars ℝ ℂ G₂ (J.pullbackComplexStructure u).Fiber
  let := VectorBundle.restrictScalars ℝ ℂ G₃ (generalizedNormalComplexStructure hJu hne).Fiber
  have := contMDiffVectorBundle_generalizedTangentComplexStructure hJu hne G₁
  have := contMDiffVectorBundle_generalizedNormalComplexStructure hJu hne G₃
  exact (cauchyRiemannShortExact_generalizedTangent_generalizedNormal hJu hne G₁ G₂
    G₃).index_eq_add _ _ _ _ _ _ _ _ A₁ A₂ A₃ hp hp_top

end TauCeti
