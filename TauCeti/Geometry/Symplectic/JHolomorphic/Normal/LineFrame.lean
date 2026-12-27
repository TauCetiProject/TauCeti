/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.LineFrame
public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Quotient
public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Reparametrization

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
* `lineFrameOperator_normalCauchyRiemannOperator_comp_right`: the normal operator of a
  reparametrized curve, in the pulled back frame, is the pullback of the normal operator.

## References

* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*,
  J. Differential Geom. 44 (1996), 818–893 (the normal operator of an embedded curve).
-/

public section

noncomputable section

open Bundle Filter Set Module Topology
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

omit f J in
/-- **The normal operator in a frame under reparametrization.** Let `f` and `g = f ∘ φ` be smooth
embeddings of Riemann surfaces, for a map `φ` of their sources, and let `e` and `e'` be nowhere
vanishing sections of their complex normal lines. Suppose that near `x`, `φ` is holomorphic and `e'`
corresponds to `e` under the normal maps from `g` to `f`, that `f` is pseudoholomorphic near `φ x`,
and that `e` and `e'` are differentiable at `φ x` and at `x`. Then at `x` the normal operator of `g`
in the frame `e'` is the pullback of the normal operator of `f` in the frame `e`:
`D_(e') (σ ∘ φ) x w = D_e σ (φ x) (dφ_x w)`. -/
theorem lineFrameOperator_normalCauchyRiemannOperator_comp_right {S' : Type*}
    [TopologicalSpace S'] [ChartedSpace ℂ S'] [IsManifold 𝓘(ℂ) ∞ S']
    [IsContMDiffRiemannianBundle I' 1 V (fun y : X ↦ TangentSpace I' y)]
    {f : SmoothEmbedding 𝓘(ℝ, ℂ) I' ∞ S X} {g : SmoothEmbedding 𝓘(ℝ, ℂ) I' ∞ S' X}
    {J : SmoothAlmostComplexStructure I' X} (hn : (∞ : ℕ∞ω) ≠ 0)
    {φ : S' → S} (h : f ∘ φ = g) (hdim : finrank ℝ P = finrank ℝ V - finrank ℝ ℂ) {x : S'}
    (hf : ∀ᶠ y in 𝓝 (φ x),
      IsPseudoholomorphicAt (SmoothAlmostComplexStructure.ofComplexManifold ℂ S) J f y)
    (hφ : ∀ᶠ y in 𝓝 x, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) φ y)
    (hJf : ∀ x, MapsTo (J (f x)) (f.isImmersion.tangentRange x hn)
      (f.isImmersion.tangentRange x hn))
    (hJg : ∀ x, MapsTo (J (g x)) (g.isImmersion.tangentRange x hn)
      (g.isImmersion.tangentRange x hn))
    {e : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      Π x, (f.normalComplexStructure hn J hdim hJf).Fiber x}
    {e' : letI := g.normalSpaceFiberBundle hn hdim
      letI := g.normalSpaceVectorBundle hn hdim
      Π x, (g.normalComplexStructure hn J hdim hJg).Fiber x}
    (he : ∀ x, e x ≠ 0) (he' : ∀ x, e' x ≠ 0)
    (hes : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      MDifferentiableAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (fun y ↦ TotalSpace.mk' ℂ y (e y)) (φ x))
    (he's : letI := g.normalSpaceFiberBundle hn hdim
      letI := g.normalSpaceVectorBundle hn hdim
      MDifferentiableAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (fun y ↦ TotalSpace.mk' ℂ y (e' y)) x)
    (hrel : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      letI := g.normalSpaceFiberBundle hn hdim
      letI := g.normalSpaceVectorBundle hn hdim
      ∀ᶠ y in 𝓝 x, g.normalMap f (u := φ) (v := _root_.id) hn hn (.of_eq h.symm)
          ((g.normalComplexStructure hn J hdim hJg).fiberEquiv y (e' y)) =
        (f.normalComplexStructure hn J hdim hJf).fiberEquiv (φ y) (e (φ y)))
    {σ : S → ℂ} (hσ : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) σ (φ x))
    (w : TangentSpace 𝓘(ℝ, ℂ) x) :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    letI := g.normalSpaceFiberBundle hn hdim
    letI := g.normalSpaceVectorBundle hn hdim
    lineFrameOperator e' he' (g.normalCauchyRiemannOperator P hn
        (SmoothAlmostComplexStructure.ofComplexManifold ℂ S') J hdim hJg) (σ ∘ φ) x w =
      lineFrameOperator e he (f.normalCauchyRiemannOperator P hn
        (SmoothAlmostComplexStructure.ofComplexManifold ℂ S) J hdim hJf) σ (φ x)
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ x w) := by
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  let := g.normalSpaceFiberBundle hn hdim
  let := g.normalSpaceVectorBundle hn hdim
  have hφJ : ∀ᶠ y in 𝓝 x, IsPseudoholomorphicAt
      (SmoothAlmostComplexStructure.ofComplexManifold ℂ S')
      (SmoothAlmostComplexStructure.ofComplexManifold ℂ S) φ y :=
    hφ.mono fun _ ↦ isPseudoholomorphicAt_ofComplexManifold_iff.2
  -- Near `x`, the normal map at `y` from `g` to `f` is complex linear and carries `e' y` to
  -- `e (φ y)`.
  have hsmul : ∀ᶠ y in 𝓝 x, ∀ c : ℂ,
      g.normalMap f (u := φ) (v := _root_.id) hn hn (.of_eq h.symm)
          ((g.normalComplexStructure hn J hdim hJg).fiberEquiv y (c • e' y)) =
        (f.normalComplexStructure hn J hdim hJf).fiberEquiv (φ y) (c • e (φ y)) := by
    filter_upwards [hrel] with y hy c
    rw [Bundle.ContinuousComplexStructure.fiberEquiv_smul,
      Bundle.ContinuousComplexStructure.fiberEquiv_smul,
      map_add, map_smul, map_smul, ← hy, normalComplexStructure_apply,
      normalComplexStructure_apply]
    congr 2
    exact normalMap_normalComplexStructureAt (u := φ) (v := _root_.id) hn hn (.of_eq h.symm)
      (isPseudoholomorphicAt_id J _) (hJg y) (hJf (φ y)) _
  have hσφ : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (σ ∘ φ) x :=
    hσ.comp x hφJ.self_of_nhds.mdifferentiableAt
  have hD := normalMap_fiberEquiv_normalCauchyRiemannOperator_of_comp_right (P := P) (G := ℂ)
    (J := J) (x := x) (ν := fun y ↦ σ y • e y) (ν' := fun y ↦ σ (φ y) • e' y) hn hn h
    (by simp) (by simp) hdim hf hφJ hJf hJg (hσ.smul_totalSpace hes)
    (hσφ.smul_totalSpace he's) (hsmul.mono fun y hy ↦ hy (σ (φ y))) w
  have hl := apply_smul_eq_lineFrameOperator_smul e' he' (g.normalCauchyRiemannOperator P hn
        (SmoothAlmostComplexStructure.ofComplexManifold ℂ S') J hdim hJg) (σ ∘ φ) x w
  simp only [Function.comp_apply] at hl
  rw [hl, hsmul.self_of_nhds, apply_smul_eq_lineFrameOperator_smul e he] at hD
  exact smul_left_injective ℂ (he (φ x))
    (((f.normalComplexStructure hn J hdim hJf).fiberEquiv (φ x)).injective hD)
end TauCeti.SmoothEmbedding
