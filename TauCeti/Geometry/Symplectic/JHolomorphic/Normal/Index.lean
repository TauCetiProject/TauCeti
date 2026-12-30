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
import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Vanishing

/-!
# The index of the normal operator of an embedded pseudoholomorphic curve

Let `f : S → X` be a smooth pseudoholomorphic embedding of a closed connected Riemann surface
into a manifold of real dimension four with a smooth almost complex structure `J`. Its complex
normal bundle `N` is a complex line bundle of degree `d = c₁(N)[S]`, and the normal
Cauchy–Riemann operator `D_N` of `f` (`TauCeti.SmoothEmbedding.normalCauchyRiemannOperator`) is
a smooth real Cauchy–Riemann operator on it, realized as `W^{1,p}(S, N) → Lᵖ(S, Λ^{0,1} ⊗ N)`,
`1 < p < ∞`. By the Riemann–Roch formula this realization has index `χ(S) + 2 d`
(`TauCeti.SmoothEmbedding.index_sobolevL_normalCauchyRiemannOperator_eq`).
On a torus the index is `2 d`. If the sign of the normal incidence problem at finitely many points
of the curve is nonzero, the index is twice the number of the points
(`TauCeti.SmoothEmbedding.eulerChar_add_two_mul_eq_two_mul_card_of_normalIncidenceSign_ne_zero`).

For an embedded curve in the class `A` of a closed four-manifold `X` oriented by `J`, the index
is `A · A - κ · A` for the canonical class `κ`
(`TauCeti.EmbeddedPseudoholomorphicCurve.index_sobolevL_normalCauchyRiemannOperator_eq_sub`, in
`TauCeti.Geometry.Symplectic.Manifold.EmbeddedCurve.Normal.Index`).

The degree `d` is written, as in `TauCeti.EmbeddedPseudoholomorphicCurve.normalChernNumber`, as
the first Chern class of `(N, J_N)` evaluated on the fundamental class of `S` for its complex
orientation; `TauCeti.SmoothEmbedding.evalFundamentalClass_complexEulerClass_normal`, from
`TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Vanishing`, converts it to the complex Euler class
form taken by the line-bundle results.

## References

* D. McDuff, D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition, AMS
  Colloquium Publications 52 (2012), Theorem C.1.10.
-/

public section

noncomputable section

open Bundle Set Module MeasureTheory TauCeti.SmoothAlmostComplexStructure
open scoped Manifold ContDiff ENNReal TauCeti.ComplexManifold

namespace TauCeti.SmoothEmbedding

variable {V H' S X : Type} {P : Type*}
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

variable [RiemannianBundle (fun y : X ↦ TangentSpace I' y)]
  [IsContMDiffRiemannianBundle I' ∞ V (fun y : X ↦ TangentSpace I' y)]

/-- **The index of the normal operator of an embedded curve.** For a pseudoholomorphic embedding
`f` of a closed connected Riemann surface `S` with complex normal bundle `N`, the
realization `W^{1,p}(S, N) → Lᵖ(S, Λ^{0,1} ⊗ N)`, `1 < p < ∞`, of the normal Cauchy–Riemann
operator of `f` has index `χ(S) + 2 c₁(N)[S]`, by the Riemann–Roch formula. On the sphere,
`χ(S) = 2`, this is `2 (c₁(N)[S] + 1)`, and on a torus it is `2 c₁(N)[S]`. -/
theorem index_sobolevL_normalCauchyRiemannOperator_eq
    (hf : IsPseudoholomorphic (ofComplexManifold ℂ S) J f)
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
  exact IsRealCauchyRiemannOperator.index_sobolevL_eq_eulerChar_add_two_mul A _ _ hp hp_top
    (evalFundamentalClass_complexEulerClass_normal f J hn hdim hJ)

/-- **The number of points of a curve with nonzero incidence sign.** If the incidence sign of a
pseudoholomorphic embedding `f` of a closed connected Riemann surface `S`, with complex normal
bundle `N`, through finitely many points `x i` is nonzero, the number of points is half the index
`χ(S) + 2 c₁(N)[S]` of the normal operator: each point constraint removes two real dimensions. -/
theorem eulerChar_add_two_mul_eq_two_mul_card_of_normalIncidenceSign_ne_zero
    (hf : IsPseudoholomorphic (ofComplexManifold ℂ S) J f) {ι : Type*} [Finite ι] {x : ι → S}
    (h : f.normalIncidenceSign P ℂ J hn hdim hJ hf x ≠ 0) :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    eulerChar S + 2 * ((complexHomologicalOrientation S).evalFundamentalClass
        Complex.finrank_real_complex (ModuleCat.of ℤ (ULift.{0} ℤ)) (ContinuousMap.id S)
        (firstChernClass ℂ (JN).Fiber)).down = 2 * Nat.card ι := by
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  let := VectorBundle.restrictScalars ℝ ℂ ℂ (JN).Fiber
  have := hNs
  have : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
  have A : FiniteBundleAtlas ℂ S ℂ (JN).Fiber := Classical.choice FiniteBundleAtlas.nonempty
  have hc : SobolevSection.HasContinuousRepresentatives A volume 4 1 :=
    .of_two_lt_mul (by norm_num)
  rw [f.normalIncidenceSign_eq J hn hdim hJ hf x A (p := 4) (by norm_num) (by norm_num) hc] at h
  have hind := IsRealCauchyRiemannOperator.index_sobolevL_eq_of_incidenceSign_ne_zero _ _ _ _ _ _ h
  rw [finrank_self, Nat.cast_one, mul_one] at hind
  exact (f.index_sobolevL_normalCauchyRiemannOperator_eq J hn hdim hJ hf A (p := 4)
    (by norm_num) (by norm_num)).symm.trans hind

end TauCeti.SmoothEmbedding
