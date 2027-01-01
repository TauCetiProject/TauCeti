/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.ShortExact
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.HigherOrder.Fredholm
public import TauCeti.Geometry.Symplectic.JHolomorphic.GeneralizedTangent.Operator
public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Generalized.Operator
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.ShortExact
import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Generalized.Exact

/-!
# The short exact sequence `0 → D_u^T → D_u → D_u^N → 0`

Let `u : S → N` be a nonconstant smooth pseudoholomorphic curve from a connected Riemann surface
into a manifold with a smooth almost complex structure `J`, critical points allowed. Its linearized
Cauchy–Riemann operator `D_u` (`TauCeti.linearizedCauchyRiemannOperator`) acts on the sections of
`u^*(TN, J)`, the tangential operator `D_u^T`
(`TauCeti.generalizedTangentCauchyRiemannOperator`) on those of the generalized tangent bundle
`(T_u, J)`, and the normal operator `D_u^N` (`TauCeti.generalizedNormalCauchyRiemannOperator`) on
those of the generalized normal bundle `(N_u, J_N)`. The inclusion and the projection of the exact
sequence of complex vector bundles

`0 → T_u → u^*(TN, J) → N_u → 0`

intertwine the three operators on `C¹` sections, so `0 → D_u^T → D_u → D_u^N → 0` is a short exact
sequence of real Cauchy–Riemann operators
(`TauCeti.cauchyRiemannShortExact_generalizedTangentInclusion_generalizedNormalProjection`).

On a closed surface the general theory of such sequences
(`TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.ShortExact`) applies to it, on the
realizations `W^{k+1,p} → W^{k,p}` for every order `k` and every finite `p ≥ 1`: it gives the
six-term exact sequence

`0 → ker D_u^T → ker D_u → ker D_u^N → coker D_u^T → coker D_u → coker D_u^N → 0`

(`TauCeti.CauchyRiemannShortExact.exact_ker` and the lemmas next to it), and, for `1 < p < ∞`,
the additivity `ind D_u = ind D_u^T + ind D_u^N`
(`TauCeti.index_sobolevSuccL_linearizedCauchyRiemannOperator_eq_generalizedTangent_add`) and the
isomorphism of determinant lines `det D_u ≃ det D_u^T ⊗ det D_u^N`
(`TauCeti.CauchyRiemannShortExact.detLineEquiv`), which depends on no splitting of the bundles.

The intertwining on the right is
`TauCeti.generalizedNormalProjection_comp_linearizedCauchyRiemannOperator`, and on the left
`TauCeti.generalizedTangentInclusion_comp_generalizedTangentCauchyRiemannOperator`.

## Main results

* `TauCeti.cauchyRiemannShortExact_generalizedTangentInclusion_generalizedNormalProjection`: the
  short exact sequence `0 → D_u^T → D_u → D_u^N → 0`.
* `TauCeti.index_sobolevSuccL_linearizedCauchyRiemannOperator_eq_generalizedTangent_add`:
  `ind D_u = ind D_u^T + ind D_u^N`.

## References

* C. Wendl, *Automatic transversality and orbifolds of punctured holomorphic curves in dimension
  four*, Comment. Math. Helv. 85 (2010), Section 3.3.
* C. Wendl, *Transversality and super-rigidity for multiply covered holomorphic curves*, Ann. of
  Math. 198 (2023), Section 2.
-/

public section

noncomputable section

open Bundle Filter Module MeasureTheory Set
open scoped Manifold ContDiff ENNReal Topology TauCeti.ComplexManifold

namespace TauCeti

open SmoothAlmostComplexStructure

section ShortExact

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ∞ S]
  [PreconnectedSpace S]
  {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  {J : SmoothAlmostComplexStructure I N} {u : C^∞⟮𝓘(ℝ, ℂ), S; I, N⟯}
  (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u) (hne : ∃ x₁ x₂, u x₁ ≠ u x₂)

/-- The complex structure of the generalized tangent bundle. -/
local notation "T" => generalizedTangentComplexStructure hJu hne

/-- The complex structure `J_N` of the generalized normal bundle. -/
local notation "K" => generalizedNormalComplexStructure hJu hne

/-- The complex structure `x ↦ J (u x)` of the restricted tangent bundle. -/
local notation "P" => SmoothAlmostComplexStructure.pullbackComplexStructure J u

variable (G₁ : Type*) [NormedAddCommGroup G₁] [NormedSpace ℂ G₁] [FiniteDimensional ℂ G₁]
  [Fact (finrank ℝ (Fin 2 → ℝ) = 2 * finrank ℂ G₁)]
  (G₂ : Type*) [NormedAddCommGroup G₂] [NormedSpace ℂ G₂] [FiniteDimensional ℂ G₂]
  [Fact (finrank ℝ E = 2 * finrank ℂ G₂)]
  (G₃ : Type*) [NormedAddCommGroup G₃] [NormedSpace ℂ G₃] [FiniteDimensional ℂ G₃]
  [Fact (finrank ℝ (Fin (finrank ℝ E - 2) → ℝ) = 2 * finrank ℂ G₃)]

/-- **The short exact sequence `0 → D_u^T → D_u → D_u^N → 0`.** For a nonconstant smooth
pseudoholomorphic curve `u` on a connected Riemann surface, critical points allowed, the inclusion
`(T_u, J) → u^*(TN, J)` and the projection `u^*(TN, J) → (N_u, J_N)` form a smooth short exact
sequence of complex vector bundles that intertwines the tangential operator `D_u^T`, the
linearized operator `D_u` and the normal operator `D_u^N` on `C¹` sections. The model fibres
`G₁`, `G₂` and `G₃` are any complex spaces of the ranks `1`, `m` and `m - 1` of the three
bundles. -/
theorem cauchyRiemannShortExact_generalizedTangentInclusion_generalizedNormalProjection :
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
  let := VectorBundle.restrictScalars ℝ ℂ G₁ (T).Fiber
  let := VectorBundle.restrictScalars ℝ ℂ G₂ (P).Fiber
  let := VectorBundle.restrictScalars ℝ ℂ G₃ (K).Fiber
  exact
    { contMDiff_left := contMDiff_generalizedTangentInclusion hJu hne G₁ G₂
      contMDiff_right := contMDiff_generalizedNormalProjection hJu hne G₂ G₃
      injective := generalizedTangentInclusion_injective hJu hne
      exact := exact_generalizedTangentInclusion_generalizedNormalProjection hJu hne
      surjective := generalizedNormalProjection_surjective hJu hne
      map_left := fun s x ↦
        (generalizedTangentInclusion_comp_generalizedTangentCauchyRiemannOperator hJu hne
          (.of_forall fun y ↦ s.contMDiff y)).symm
      map_right := fun s x ↦
        (generalizedNormalProjection_comp_linearizedCauchyRiemannOperator hJu hne
          (.of_forall fun y ↦ s.contMDiff y)).symm }

/-- **The closed index splits along `0 → D_u^T → D_u → D_u^N → 0`.** For a nonconstant smooth
pseudoholomorphic curve `u` on a closed connected Riemann surface, critical points allowed, and
`1 < p < ∞`, the realizations `W^{k+1,p} → W^{k,p}` satisfy `ind D_u = ind D_u^T + ind D_u^N`, on
any finite bundle atlases of `(T_u, J)`, `u^*(TN, J)` and `(N_u, J_N)`. -/
theorem index_sobolevSuccL_linearizedCauchyRiemannOperator_eq_generalizedTangent_add
    [T2Space S]
    (A₁ : letI := subbundleTopology E (F' := Fin 2 → ℝ) (generalizedTangentSubbundle I u)
      letI := (hasLocalContMDiffSubbundleFrames_generalizedTangentSpace u hJu hne).fiberBundle
      letI := (hasLocalContMDiffSubbundleFrames_generalizedTangentSpace u hJu hne).vectorBundle
      FiniteBundleAtlas ℂ S G₁ (generalizedTangentComplexStructure hJu hne).Fiber)
    (A₂ : FiniteBundleAtlas ℂ S G₂ (J.pullbackComplexStructure u).Fiber)
    (A₃ : letI := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
      letI := (generalizedNormalPrebundle hJu hne).toFiberBundle
      letI := (generalizedNormalPrebundle hJu hne).toVectorBundle
      FiniteBundleAtlas ℂ S G₃ (generalizedNormalComplexStructure hJu hne).Fiber)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤) (k : ℕ) :
    letI := subbundleTopology E (F' := Fin 2 → ℝ) (generalizedTangentSubbundle I u)
    letI := (hasLocalContMDiffSubbundleFrames_generalizedTangentSpace u hJu hne).fiberBundle
    letI := (hasLocalContMDiffSubbundleFrames_generalizedTangentSpace u hJu hne).vectorBundle
    letI := VectorBundle.restrictScalars ℝ ℂ G₁ (generalizedTangentComplexStructure hJu hne).Fiber
    haveI := contMDiffVectorBundle_generalizedTangentComplexStructure hJu hne G₁
    letI := VectorBundle.restrictScalars ℝ ℂ G₂ (J.pullbackComplexStructure u).Fiber
    letI := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
    letI := (generalizedNormalPrebundle hJu hne).toFiberBundle
    letI := (generalizedNormalPrebundle hJu hne).toVectorBundle
    letI := VectorBundle.restrictScalars ℝ ℂ G₃ (generalizedNormalComplexStructure hJu hne).Fiber
    haveI := contMDiffVectorBundle_generalizedNormalComplexStructure hJu hne G₃
    -- `Submodule.addCommGroup`, given directly: under the local bundle instances above, instance
    -- search for it, needed by `ContinuousLinearMap.index`, exceeds the default budget.
    letI : AddCommGroup (zeroOneSobolevSections A₁ volume p k) := Submodule.addCommGroup _
    letI : AddCommGroup (zeroOneSobolevSections A₂ volume p k) := Submodule.addCommGroup _
    letI : AddCommGroup (zeroOneSobolevSections A₃ volume p k) := Submodule.addCommGroup _
    ((isRealCauchyRiemannOperator_linearizedCauchyRiemannOperator u J G₂ hJu).sobolevSuccL A₂
        (contMDiffCovariantDerivativeOn_linearizedCauchyRiemannOperator u J G₂ hJu)
        volume p k).index =
      ((isRealCauchyRiemannOperator_generalizedTangentCauchyRiemannOperator hJu hne G₁).sobolevSuccL
          A₁ (contMDiffCovariantDerivativeOn_generalizedTangentCauchyRiemannOperator hJu hne G₁)
          volume p k).index +
        ((isRealCauchyRiemannOperator_generalizedNormalCauchyRiemannOperator hJu hne
          G₃).sobolevSuccL A₃
          (contMDiffCovariantDerivativeOn_generalizedNormalCauchyRiemannOperator hJu hne G₃)
          volume p k).index := by
  let := subbundleTopology E (F' := Fin 2 → ℝ) (generalizedTangentSubbundle I u)
  let := (hasLocalContMDiffSubbundleFrames_generalizedTangentSpace u hJu hne).fiberBundle
  let := (hasLocalContMDiffSubbundleFrames_generalizedTangentSpace u hJu hne).vectorBundle
  let := VectorBundle.restrictScalars ℝ ℂ G₁ (generalizedTangentComplexStructure hJu hne).Fiber
  have := contMDiffVectorBundle_generalizedTangentComplexStructure hJu hne G₁
  let := VectorBundle.restrictScalars ℝ ℂ G₂ (J.pullbackComplexStructure u).Fiber
  let := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
  let := (generalizedNormalPrebundle hJu hne).toFiberBundle
  let := (generalizedNormalPrebundle hJu hne).toVectorBundle
  let := VectorBundle.restrictScalars ℝ ℂ G₃ (generalizedNormalComplexStructure hJu hne).Fiber
  have := contMDiffVectorBundle_generalizedNormalComplexStructure hJu hne G₃
  exact (cauchyRiemannShortExact_generalizedTangentInclusion_generalizedNormalProjection hJu hne
    G₁ G₂ G₃).index_eq_add (p := p) (k := k)
    (isRealCauchyRiemannOperator_generalizedTangentCauchyRiemannOperator hJu hne G₁)
    (contMDiffCovariantDerivativeOn_generalizedTangentCauchyRiemannOperator hJu hne G₁)
    (isRealCauchyRiemannOperator_linearizedCauchyRiemannOperator u J G₂ hJu)
    (contMDiffCovariantDerivativeOn_linearizedCauchyRiemannOperator u J G₂ hJu)
    (isRealCauchyRiemannOperator_generalizedNormalCauchyRiemannOperator hJu hne G₃)
    (contMDiffCovariantDerivativeOn_generalizedNormalCauchyRiemannOperator hJu hne G₃)
    A₁ A₂ A₃ hp hp_top

end ShortExact

end TauCeti
