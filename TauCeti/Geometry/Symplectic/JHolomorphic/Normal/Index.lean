/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.FiniteCWType
public import TauCeti.Geometry.Manifold.Complex.FiniteCWType
public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Incidence
public import TauCeti.Topology.VectorBundle.Orientation.Complex.FirstChernClass
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.RiemannRoch
import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.EulerClass

/-!
# The index of the normal operator of an embedded pseudoholomorphic curve

Let `f : S → X` be a smooth pseudoholomorphic embedding of a closed connected Riemann surface
into a manifold of real dimension four with a smooth almost complex structure `J`. Its complex
normal bundle `N` is a complex line bundle of degree `d = c₁(N)[S]`, and the normal
Cauchy–Riemann operator `D_N` of `f` (`TauCeti.SmoothEmbedding.normalCauchyRiemannOperator`) is
a smooth real Cauchy–Riemann operator on it, realized as `W^{1,p}(S, N) → Lᵖ(S, Λ^{0,1} ⊗ N)`,
`1 < p < ∞`. By the Riemann–Roch formula, whenever `χ(S) ≠ 0`, that is for every genus except
`1`, this realization has index `χ(S) + 2 d`
(`TauCeti.SmoothEmbedding.index_sobolevL_normalCauchyRiemannOperator_eq_of_eulerChar_ne_zero`).
By the adjunction identity `⟨c₁(TX, J), f_*[S]⟩ = χ(S) + d`
(`TauCeti.SmoothEmbedding.evalFundamentalClass_firstChernClass_eq_eulerChar_add_normal`), this is
`C · C - κ · C` for the embedded curve `C`.

The degree `d` is written, as in `TauCeti.EmbeddedPseudoholomorphicCurve.normalChernNumber`, as
the first Chern class of `(N, J_N)` evaluated on the fundamental class of `S` for its complex
orientation; `TauCeti.SmoothEmbedding.evalFundamentalClass_complexEulerClass_normal` converts it to
the complex Euler class form taken by the line-bundle results.

## References

* D. McDuff, D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition, AMS
  Colloquium Publications 52 (2012), Theorem C.1.10.
-/

public section

noncomputable section

open Bundle Set Module MeasureTheory TauCeti.SmoothAlmostComplexStructure
open scoped Manifold ContDiff ENNReal TauCeti.ComplexManifold

namespace TauCeti.SmoothEmbedding

variable {V P H' S X : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ V H'} [I'.Boundaryless]
  [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ∞ S] [T2Space S] [CompactSpace S]
  [ConnectedSpace S]
  [TopologicalSpace X] [ChartedSpace H' X] [IsManifold I' ∞ X]
  [Fact (finrank ℝ P = 2 * finrank ℂ ℂ)]
  (f : SmoothEmbedding 𝓘(ℝ, ℂ) I' ∞ S X) (J : SmoothAlmostComplexStructure I' X)
  (hn : (∞ : ℕ∞ω) ≠ 0) (hdim : finrank ℝ P = finrank ℝ V - finrank ℝ ℂ)
  (hJ : ∀ x, MapsTo (J (f x)) (f.isImmersion.tangentRange x hn) (f.isImmersion.tangentRange x hn))

/-- The complex structure `J_N` on the normal bundle of `f`. -/
local notation "JN" => (f.normalComplexStructure hn J hdim hJ)

/-- The smooth structure of the complex normal bundle, as a real vector bundle. -/
local notation "hNs" => (f.contMDiffVectorBundle_normalComplexStructure hn J ℂ
  (m := ∞) (by simp) hdim hJ)

omit [I'.Boundaryless] [ConnectedSpace S] in
/-- The degree `c₁(N)[S]` of the complex normal bundle, written through its first Chern class, is
the degree through its complex Euler class, the form taken by the line-bundle results. -/
theorem evalFundamentalClass_complexEulerClass_normal :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    ((complexHomologicalOrientation S).evalFundamentalClass Complex.finrank_real_complex
      (ModuleCat.of ℤ (ULift.{0} ℤ)) (ContinuousMap.id S)
      (complexEulerClass ℂ (JN).Fiber (r := 0) (finrank_self ℂ))).down =
    ((complexHomologicalOrientation S).evalFundamentalClass Complex.finrank_real_complex
      (ModuleCat.of ℤ (ULift.{0} ℤ)) (ContinuousMap.id S)
      (firstChernClass ℂ (JN).Fiber)).down := by
  rw [firstChernClass_eq_lineFirstChernClass (finrank_self ℂ), lineFirstChernClass_def]

variable [RiemannianBundle (fun y : X ↦ TangentSpace I' y)]
  [IsContMDiffRiemannianBundle I' ∞ V (fun y : X ↦ TangentSpace I' y)]

/-- **The index of the normal operator of an embedded curve.** For a pseudoholomorphic embedding
`f` of a closed connected Riemann surface `S` with `χ(S) ≠ 0` and complex normal bundle `N`, the
realization `W^{1,p}(S, N) → Lᵖ(S, Λ^{0,1} ⊗ N)`, `1 < p < ∞`, of the normal Cauchy–Riemann
operator of `f` has index `χ(S) + 2 c₁(N)[S]`, by the Riemann–Roch formula. On the sphere,
`χ(S) = 2`, this is `2 (c₁(N)[S] + 1)`. -/
theorem index_sobolevL_normalCauchyRiemannOperator_eq_of_eulerChar_ne_zero
    (hf : IsPseudoholomorphic (ofComplexManifold ℂ S) J f) (hχ : eulerChar S ≠ 0)
    (A : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      FiniteBundleAtlas ℂ S ℂ (JN).Fiber)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤) :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    letI := VectorBundle.restrictScalars ℝ ℂ ℂ (JN).Fiber
    haveI := hNs
    -- `Submodule.addCommGroup`, given directly: under the local bundle instances above, instance
    -- search for it, needed by `ContinuousLinearMap.index`, exceeds the default budget.
    letI : AddCommGroup (zeroOneSobolevSections A volume p 0) := Submodule.addCommGroup _
    ((isRealCauchyRiemannOperator_normalCauchyRiemannOperator (f := f) (hn := hn) P ℂ
        (by simp) hdim hf :
          IsRealCauchyRiemannOperator ℂ (ofComplexManifold ℂ S)
            (f.normalCauchyRiemannOperator P hn (ofComplexManifold ℂ S) J hdim hJ)).sobolevL A
        (f.contMDiffCovariantDerivativeOn_normalCauchyRiemannOperator J hn hdim hJ hf)
        volume p).index =
      eulerChar S + 2 * ((complexHomologicalOrientation S).evalFundamentalClass
        Complex.finrank_real_complex (ModuleCat.of ℤ (ULift.{0} ℤ)) (ContinuousMap.id S)
        (firstChernClass ℂ (JN).Fiber)).down := by
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  let := VectorBundle.restrictScalars ℝ ℂ ℂ (JN).Fiber
  have := hNs
  exact IsRealCauchyRiemannOperator.index_sobolevL_eq_eulerChar_add_two_mul_of_eulerChar_ne_zero A
    _ _ hχ hp hp_top (evalFundamentalClass_complexEulerClass_normal f J hn hdim hJ)

end TauCeti.SmoothEmbedding
