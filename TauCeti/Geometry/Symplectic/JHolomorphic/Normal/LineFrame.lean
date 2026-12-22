/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.LineFrame
public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Quotient

/-!
# The normal operator of an embedded curve in a frame of its normal line

Let `f : S → X` be a smooth pseudoholomorphic embedding of a Riemann surface into a manifold with a
smooth almost complex structure `J`, with complex normal line `N`, for instance an embedded
pseudoholomorphic curve in an almost complex four-manifold. A nowhere vanishing section `e` of `N`
trivializes it, and reads the normal Cauchy–Riemann operator `D_N`
(`TauCeti.SmoothEmbedding.normalCauchyRiemannOperator`) as the operator `D_e σ = e⁻¹ D_N (σ e)` on
complex functions on `S` (`TauCeti.lineFrameOperator`). This file records that `D_e` is a real
Cauchy–Riemann operator on the trivial line when `e` is differentiable, and a smooth one when `e`
is smooth, so that the theory of real Cauchy–Riemann operators on the trivial line applies to the
normal operator of every embedded curve with a trivialized normal line. Over a torus this is the
form `∂bar + ν + μ conj` in which Taubes's twisted determinant signs are read
(`TauCeti.SmoothEmbedding.torusTwistSign_lineFrameOperator_normalCauchyRiemannOperator_eq`).

## Main results

All in the namespace `TauCeti.SmoothEmbedding`:

* `isRealCauchyRiemannOperator_lineFrameOperator_normalCauchyRiemannOperator`: the normal operator
  in a differentiable frame is a real Cauchy–Riemann operator.
* `contMDiffCovariantDerivativeOn_lineFrameOperator_normalCauchyRiemannOperator`: the normal
  operator in a smooth frame is smooth.

## References

* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*,
  J. Differential Geom. 44 (1996), 818–893 (the normal operator of an embedded curve).
-/

public section

noncomputable section

open Bundle Set Module
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace TauCeti.SmoothEmbedding

variable {V P H' S X : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ V H'} [I'.Boundaryless]
  [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ∞ S]
  [TopologicalSpace X] [ChartedSpace H' X] [IsManifold I' ∞ X]
  [RiemannianBundle (fun y : X ↦ TangentSpace I' y)]
  [Fact (finrank ℝ P = 2 * finrank ℂ ℂ)]
  (f : SmoothEmbedding 𝓘(ℝ, ℂ) I' ∞ S X) (J : SmoothAlmostComplexStructure I' X)

/-- The standard complex structure of a Riemann surface. -/
local notation "j" => (SmoothAlmostComplexStructure.ofComplexManifold ℂ S)

variable (hn : (∞ : ℕ∞ω) ≠ 0) (hdim : finrank ℝ P = finrank ℝ V - finrank ℝ ℂ)
  (hJ : ∀ x, MapsTo (J (f x)) (f.isImmersion.tangentRange x hn) (f.isImmersion.tangentRange x hn))

/-- The complex structure `J_N` on the normal bundle of `f`. -/
local notation "JN" => (f.normalComplexStructure hn J hdim hJ)

/-- **The normal operator in a frame is a real Cauchy–Riemann operator.** For a smooth
pseudoholomorphic embedding `f` of a Riemann surface and a differentiable nowhere vanishing section
`e` of its complex normal line, the normal Cauchy–Riemann operator read in the frame `e` is a real
Cauchy–Riemann operator on the trivial line. -/
theorem isRealCauchyRiemannOperator_lineFrameOperator_normalCauchyRiemannOperator
    [IsContMDiffRiemannianBundle I' 1 V (fun y : X ↦ TangentSpace I' y)]
    (hf : IsPseudoholomorphic j J f) :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    ∀ {e : Π x, (JN).Fiber x} (he : ∀ x, e x ≠ 0),
      MDifferentiable 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (fun y ↦ TotalSpace.mk' ℂ y (e y)) →
      IsRealCauchyRiemannOperator ℂ j (V := Trivial S ℂ)
        (lineFrameOperator e he (f.normalCauchyRiemannOperator P hn j J hdim hJ)) :=
  fun he hes ↦ (isRealCauchyRiemannOperator_normalCauchyRiemannOperator P ℂ
    (by simp : (2 : ℕ∞ω) ≤ ∞) hdim hf).lineFrameOperator he hes

/-- **The normal operator in a smooth frame is smooth.** For a smooth pseudoholomorphic embedding
`f` of a Riemann surface and a smooth nowhere vanishing section `e` of its complex normal line, the
normal Cauchy–Riemann operator read in the frame `e` sends smooth functions to smooth one-forms. -/
theorem contMDiffCovariantDerivativeOn_lineFrameOperator_normalCauchyRiemannOperator [T2Space S]
    [IsContMDiffRiemannianBundle I' ∞ V (fun y : X ↦ TangentSpace I' y)]
    (hf : IsPseudoholomorphic j J f) :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    ∀ {e : Π x, (JN).Fiber x} (he : ∀ x, e x ≠ 0),
      ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞ (fun y ↦ TotalSpace.mk' ℂ y (e y)) →
      ContMDiffCovariantDerivativeOn ℂ ∞ (V := Trivial S ℂ)
        (lineFrameOperator e he (f.normalCauchyRiemannOperator P hn j J hdim hJ)) univ := by
  intro _ he hes
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  let := VectorBundle.restrictScalars ℝ ℂ ℂ (JN).Fiber
  have := f.contMDiffVectorBundle_normalComplexStructure hn J ℂ (m := ∞) (by simp) hdim hJ
  exact (contMDiffCovariantDerivativeOn_normalCauchyRiemannOperator f J hn hdim hJ
    hf).lineFrameOperator he hes

end TauCeti.SmoothEmbedding
