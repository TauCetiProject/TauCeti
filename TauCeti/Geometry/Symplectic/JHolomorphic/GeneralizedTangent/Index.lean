/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.HigherOrder.Fredholm
public import TauCeti.Geometry.Symplectic.JHolomorphic.GeneralizedTangent.Operator
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.RiemannRoch

/-!
# The index of the tangential Cauchy–Riemann operator

Let `u : S → N` be a nonconstant smooth pseudoholomorphic curve from a closed connected Riemann
surface into a manifold with a smooth almost complex structure `J`, critical points allowed. The
tangential operator `D_u^T` (`TauCeti.generalizedTangentCauchyRiemannOperator`) is a real
Cauchy–Riemann operator on the complex line bundle `(T_u, J)`, the generalized tangent bundle. By
the Riemann–Roch formula and `c₁(T_u)[S] = χ(S) + Z(du)`
(`TauCeti.evalFundamentalClass_firstChernClass_generalizedTangentComplexStructure`), its
realizations `W^{k+1,p} → W^{k,p}`, `1 < p < ∞`, have index

`ind D_u^T = χ(S) + 2 c₁(T_u)[S] = 3 χ(S) + 2 Z(du)`

(`TauCeti.index_sobolevSuccL_generalizedTangentCauchyRiemannOperator`), where `Z(du)` is the total
order of the critical points of `u`. This is the difference `ind D_u - ind D_u^N` computed in
`TauCeti.index_sobolevL_linearizedCauchyRiemannOperator_eq_generalizedNormal_add`.

## Main results

* `TauCeti.index_sobolevL_generalizedTangentCauchyRiemannOperator`,
  `TauCeti.index_sobolevSuccL_generalizedTangentCauchyRiemannOperator`:
  `ind D_u^T = 3 χ(S) + 2 Z(du)`, on `W^{1,p}` and on `W^{k+1,p}`.

## References

* C. Wendl, *Automatic transversality and orbifolds of punctured holomorphic curves in dimension
  four*, Comment. Math. Helv. 85 (2010), Section 3.3.
* C. Wendl, *Transversality and super-rigidity for multiply covered holomorphic curves*, Ann. of
  Math. 198 (2023), Section 2.
-/

public section

noncomputable section

open Bundle Module MeasureTheory
open scoped Manifold ContDiff ENNReal TauCeti.ComplexManifold

namespace TauCeti

open SmoothAlmostComplexStructure

variable {S E : Type} {H N : Type*}
  [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ∞ S]
  [T2Space S] [CompactSpace S] [PreconnectedSpace S]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  {J : SmoothAlmostComplexStructure I N} {u : C^∞⟮𝓘(ℝ, ℂ), S; I, N⟯}
  (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u) (hne : ∃ x₁ x₂, u x₁ ≠ u x₂)
  (G₁ : Type) [NormedAddCommGroup G₁] [NormedSpace ℂ G₁] [FiniteDimensional ℂ G₁]
  [Fact (finrank ℝ (Fin 2 → ℝ) = 2 * finrank ℂ G₁)]

/-- **The index of the tangential operator.** For a nonconstant smooth pseudoholomorphic curve `u`
on a closed connected Riemann surface `S`, critical points allowed, the realization
`W^{1,p} → Lᵖ`, `1 < p < ∞`, of the tangential operator `D_u^T` on the complex line bundle
`(T_u, J)` has index `χ(S) + 2 c₁(T_u)[S] = 3 χ(S) + 2 Z(du)`, where `Z(du)` is the total order of
the critical points of `u`. -/
theorem index_sobolevL_generalizedTangentCauchyRiemannOperator
    (A : letI := subbundleTopology E (F' := Fin 2 → ℝ) (generalizedTangentSubbundle I u)
      letI := (hasLocalContMDiffSubbundleFrames_generalizedTangentSpace u hJu hne).fiberBundle
      letI := (hasLocalContMDiffSubbundleFrames_generalizedTangentSpace u hJu hne).vectorBundle
      FiniteBundleAtlas ℂ S G₁ (generalizedTangentComplexStructure hJu hne).Fiber)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤) :
    letI := subbundleTopology E (F' := Fin 2 → ℝ) (generalizedTangentSubbundle I u)
    letI := (hasLocalContMDiffSubbundleFrames_generalizedTangentSpace u hJu hne).fiberBundle
    letI := (hasLocalContMDiffSubbundleFrames_generalizedTangentSpace u hJu hne).vectorBundle
    letI := VectorBundle.restrictScalars ℝ ℂ G₁ (generalizedTangentComplexStructure hJu hne).Fiber
    haveI := contMDiffVectorBundle_generalizedTangentComplexStructure hJu hne G₁
    -- `Submodule.addCommGroup`, given directly: under the local bundle instances above, instance
    -- search for it, needed by `ContinuousLinearMap.index`, exceeds the default budget.
    letI : AddCommGroup (zeroOneSobolevSections A volume p 0) := Submodule.addCommGroup _
    ((isRealCauchyRiemannOperator_generalizedTangentCauchyRiemannOperator hJu hne G₁).sobolevL A
        (contMDiffCovariantDerivativeOn_generalizedTangentCauchyRiemannOperator hJu hne G₁)
        volume p).index =
      3 * eulerChar S + 2 * totalCriticalPointOrder I u := by
  let := subbundleTopology E (F' := Fin 2 → ℝ) (generalizedTangentSubbundle I u)
  let := (hasLocalContMDiffSubbundleFrames_generalizedTangentSpace u hJu hne).fiberBundle
  let := (hasLocalContMDiffSubbundleFrames_generalizedTangentSpace u hJu hne).vectorBundle
  let := VectorBundle.restrictScalars ℝ ℂ G₁ (generalizedTangentComplexStructure hJu hne).Fiber
  have := contMDiffVectorBundle_generalizedTangentComplexStructure hJu hne G₁
  have : ConnectedSpace S := { toNonempty := hne.elim fun x _ ↦ ⟨x⟩ }
  have hG : finrank ℂ G₁ = 1 := by
    have h : finrank ℝ (Fin 2 → ℝ) = 2 * finrank ℂ G₁ := Fact.out
    simp only [finrank_fin_fun] at h
    omega
  rw [IsRealCauchyRiemannOperator.index_sobolevL_eq_finrank_mul_eulerChar_add_two_mul A _ _ hp
      hp_top, evalFundamentalClass_firstChernClass_generalizedTangentComplexStructure hJu hne G₁,
    hG]
  push_cast
  ring

/-- **The index of the tangential operator at every order.** For `1 < p < ∞` and every `k`, the
realization `W^{k+1,p} → W^{k,p}` of the tangential operator `D_u^T` has index
`3 χ(S) + 2 Z(du)`. -/
theorem index_sobolevSuccL_generalizedTangentCauchyRiemannOperator
    (A : letI := subbundleTopology E (F' := Fin 2 → ℝ) (generalizedTangentSubbundle I u)
      letI := (hasLocalContMDiffSubbundleFrames_generalizedTangentSpace u hJu hne).fiberBundle
      letI := (hasLocalContMDiffSubbundleFrames_generalizedTangentSpace u hJu hne).vectorBundle
      FiniteBundleAtlas ℂ S G₁ (generalizedTangentComplexStructure hJu hne).Fiber)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤) (k : ℕ) :
    letI := subbundleTopology E (F' := Fin 2 → ℝ) (generalizedTangentSubbundle I u)
    letI := (hasLocalContMDiffSubbundleFrames_generalizedTangentSpace u hJu hne).fiberBundle
    letI := (hasLocalContMDiffSubbundleFrames_generalizedTangentSpace u hJu hne).vectorBundle
    letI := VectorBundle.restrictScalars ℝ ℂ G₁ (generalizedTangentComplexStructure hJu hne).Fiber
    haveI := contMDiffVectorBundle_generalizedTangentComplexStructure hJu hne G₁
    -- `Submodule.addCommGroup`, given directly: under the local bundle instances above, instance
    -- search for it, needed by `ContinuousLinearMap.index`, exceeds the default budget.
    letI : AddCommGroup (zeroOneSobolevSections A volume p k) := Submodule.addCommGroup _
    ((isRealCauchyRiemannOperator_generalizedTangentCauchyRiemannOperator hJu hne G₁).sobolevSuccL A
        (contMDiffCovariantDerivativeOn_generalizedTangentCauchyRiemannOperator hJu hne G₁)
        volume p k).index =
      3 * eulerChar S + 2 * totalCriticalPointOrder I u := by
  let := subbundleTopology E (F' := Fin 2 → ℝ) (generalizedTangentSubbundle I u)
  let := (hasLocalContMDiffSubbundleFrames_generalizedTangentSpace u hJu hne).fiberBundle
  let := (hasLocalContMDiffSubbundleFrames_generalizedTangentSpace u hJu hne).vectorBundle
  let := VectorBundle.restrictScalars ℝ ℂ G₁ (generalizedTangentComplexStructure hJu hne).Fiber
  have := contMDiffVectorBundle_generalizedTangentComplexStructure hJu hne G₁
  exact (IsRealCauchyRiemannOperator.index_sobolevSuccL A _ _ hp hp_top k).trans
    (index_sobolevL_generalizedTangentCauchyRiemannOperator hJu hne G₁ A hp hp_top)

end TauCeti
