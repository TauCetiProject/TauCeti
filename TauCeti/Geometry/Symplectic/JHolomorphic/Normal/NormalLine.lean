/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.TotalSpace
public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Vanishing

/-!
# Holomorphic graphs in the normal line of an embedded curve

Let `f : S → X` be a smooth pseudoholomorphic embedding of a closed Riemann surface into a manifold
of real dimension four with a smooth almost complex structure `J`. Its complex normal bundle `N`
(`TauCeti.SmoothEmbedding.normalComplexStructure`) is a complex line bundle with model fibre `ℂ`,
and its normal Cauchy–Riemann operator `D_N`
(`TauCeti.SmoothEmbedding.normalCauchyRiemannOperator`) is a smooth real Cauchy–Riemann operator on
it. So the construction of `TauCeti.Geometry.Symplectic.JHolomorphic.Normal.TotalSpace` applies to
`N` and `D_N`: on every finite bundle atlas `A` of `N`, the bundle charts with the coefficients
`ν i`, `μ i` of `D_N` form a normal model atlas of the total space of `N`, and they give the
**normal model structure** `J_N` on it, the almost complex structure of the limiting cycles of
Taubes's analysis of Seiberg–Witten solutions concentrating along `f`. Its holomorphic graphs are
the solutions of the normal operator: the graph of a differentiable section `s` of `N` is a
`J_N`-holomorphic curve exactly when `D_N s = 0`
(`TauCeti.SmoothEmbedding.exists_isNormalModelAtlas_totalSpaceChart_normalCauchyRiemannOperator`,
`TauCeti.SmoothEmbedding.isPseudoholomorphic_section_iff_normalCauchyRiemannOperator_eq_zero`).

This is the identification asked for by the graph branch of Taubes's analysis of ordinary
components of multiplicity one: a limiting component that is the graph of a section `s` of `N`
gives a solution of `D_N s = 0`, and the marked points that the limit passes through give zeros of
`s`. The two vanishing theorems for `D_N` then exclude nonzero graphs:

* if the incidence sign of `f` through the points `x i` is nonzero, as for a curve counted in the
  Gromov invariant, a `J_N`-holomorphic graph through the zero section at the points is the zero
  section (`TauCeti.SmoothEmbedding.`
  `eq_zero_of_isPseudoholomorphic_section_of_normalIncidenceSign_ne_zero`), because the normal
  operator augmented by the evaluation at the points is injective
  (`TauCeti.SmoothEmbedding.`
  `eq_zero_of_normalCauchyRiemannOperator_eq_zero_of_normalIncidenceSign_ne_zero`);
* on a connected surface, a `J_N`-holomorphic graph meeting the zero section on a finite set of
  more than `c₁(N)[S]` points is the zero section
  (`TauCeti.SmoothEmbedding.`
  `eq_zero_of_isPseudoholomorphic_section_of_evalFundamentalClass_lt_ncard`), by the zero count
  for real Cauchy–Riemann operators on line bundles. When `c₁(N)[S] < 0`, as for an exceptional
  sphere, every `J_N`-holomorphic graph is the zero section
  (`TauCeti.SmoothEmbedding.eq_zero_of_isPseudoholomorphic_section_of_evalFundamentalClass_neg`).

Let `u : C → N` be a `J_N`-holomorphic curve from a compact connected Riemann surface whose
projection to `S` has degree one (the form Taubes's analysis expects for a limiting component of
multiplicity one; that a limiting component has this form is not proved here). Such a curve is a
graph: the projection is a biholomorphism `φ : C ≃ S`, and `u x = (φ x, s (φ x))` for a section `s`
with `D_N s = 0`
(`TauCeti.SmoothEmbedding.`
`exists_diffeomorph_and_normalCauchyRiemannOperator_eq_zero_of_degree_eq_one`). With the two
vanishing theorems, such a curve lies on the zero section if it meets the zero section over points
of nonzero incidence sign
(`TauCeti.SmoothEmbedding.snd_eq_zero_of_degree_eq_one_of_normalIncidenceSign_ne_zero`), and
always when `c₁(N)[S] < 0`
(`TauCeti.SmoothEmbedding.snd_eq_zero_of_degree_eq_one_of_evalFundamentalClass_neg`).

The vanishing theorems are about graphs of `C¹` sections, and every statement here holds for every
finite bundle atlas of `N` and every choice of coefficients of `D_N` in it.

## Main results

* `TauCeti.SmoothEmbedding.exists_isNormalModelAtlas_totalSpaceChart_normalCauchyRiemannOperator`:
  the normal model atlas of the normal line with the coefficients of `D_N`, with its graph
  criterion.
* `TauCeti.SmoothEmbedding.isPseudoholomorphic_section_iff_normalCauchyRiemannOperator_eq_zero`:
  `J_N`-holomorphic graphs are the solutions of `D_N`.
* `TauCeti.SmoothEmbedding.eq_zero_of_isPseudoholomorphic_section_of_normalIncidenceSign_ne_zero`:
  at points of nonzero incidence sign, a `J_N`-holomorphic graph vanishing there is zero.
* `TauCeti.SmoothEmbedding.eq_zero_of_isPseudoholomorphic_section_of_evalFundamentalClass_lt_ncard`,
  `TauCeti.SmoothEmbedding.eq_zero_of_isPseudoholomorphic_section_of_evalFundamentalClass_neg`:
  the zero count for `J_N`-holomorphic graphs.
* `TauCeti.SmoothEmbedding.`
  `exists_diffeomorph_and_normalCauchyRiemannOperator_eq_zero_of_degree_eq_one`: a `J_N`-curve
  whose projection has degree one is the graph of a solution of `D_N`.
* `TauCeti.SmoothEmbedding.snd_eq_zero_of_degree_eq_one_of_normalIncidenceSign_ne_zero`,
  `TauCeti.SmoothEmbedding.snd_eq_zero_of_degree_eq_one_of_evalFundamentalClass_neg`: such a curve
  lies on the zero section, through the marked points of a counted curve or when `c₁(N)[S] < 0`.

## References

* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918.
* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*, J. Differential Geom.
  44 (1996), 818–893.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition, AMS
  Colloquium Publications 52, 2012, Section 3.1 and Appendix C.1.
-/

public section

noncomputable section

open Bundle Set Module Complex ComplexConjugate TauCeti.SmoothAlmostComplexStructure
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace TauCeti.SmoothEmbedding

variable {V P H' S X : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ V H'} [I'.Boundaryless]
  [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ∞ S]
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

/-- The normal Cauchy–Riemann operator of `f`. -/
local notation "DN" => (f.normalCauchyRiemannOperator P hn (ofComplexManifold ℂ S) J hdim hJ)

variable [RiemannianBundle (fun y : X ↦ TangentSpace I' y)]
  [IsContMDiffRiemannianBundle I' ∞ V (fun y : X ↦ TangentSpace I' y)]

/-- **The normal model structure on the normal line of an embedded curve.** For a
pseudoholomorphic embedding `f` of a closed Riemann surface `S` and a finite bundle atlas `A` of its
complex normal line `N`, there are smooth coefficients `ν i`, `μ i` reading the zeroth-order term
of the normal operator `D_N` in the charts of `A`; with them the bundle charts of `A` are a normal
model atlas of the total space of `N`, and for its normal model structure `J_N` the graph of a
differentiable section `s` of `N` is a pseudoholomorphic curve exactly when `D_N s = 0`. -/
theorem exists_isNormalModelAtlas_totalSpaceChart_normalCauchyRiemannOperator
    (hf : IsPseudoholomorphic (ofComplexManifold ℂ S) J f)
    (A : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      FiniteBundleAtlas ℂ S ℂ (JN).Fiber) :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    letI := VectorBundle.restrictScalars ℝ ℂ ℂ (JN).Fiber
    haveI := hNs
    letI := chartedSpaceTotalSpaceProd ℂ ℂ (JN).Fiber
    haveI := isManifold_chartedSpaceOfModelProd (𝕜 := ℝ) (E := ℂ) (E' := ℂ) (n := ∞)
      (M := TotalSpace ℂ (JN).Fiber)
    ∃ (ν μ : Fin A.n → ℂ → ℂ)
      (h : IsNormalModelAtlas A.totalSpaceChart (fun i ↦ (A.image i : Set ℂ) ×ˢ univ) ν μ),
      (∀ i, ∀ z ∈ A.image i, ∀ v, A.chartZeroOrder DN i z v 1 = ν i z * v + μ i z * conj v) ∧
      ∀ s : Π x, (JN).Fiber x,
        MDifferentiable 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (fun x ↦ TotalSpace.mk' ℂ x (s x)) →
        (IsPseudoholomorphic (ofComplexManifold ℂ S) h.smoothNormalModelStructure
          (fun y ↦ TotalSpace.mk' ℂ y (s y)) ↔ DN s = 0) := by
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  let := VectorBundle.restrictScalars ℝ ℂ ℂ (JN).Fiber
  have := hNs
  exact A.exists_isNormalModelAtlas_totalSpaceChart
    (isRealCauchyRiemannOperator_normalCauchyRiemannOperator (f := f) (hn := hn) P ℂ
      (by simp) hdim hf)
    (f.contMDiffCovariantDerivativeOn_normalCauchyRiemannOperator J hn hdim hJ hf)

/-- **Holomorphic graphs in the normal line are the solutions of the normal operator.** Let `f` be
a pseudoholomorphic embedding of a closed Riemann surface, `A` a finite bundle atlas of its complex
normal line `N`, and `ν i`, `μ i` coefficients of the normal operator `D_N` in the charts of `A`
making the bundle charts a normal model atlas. The graph of a differentiable section `s` of `N` is
pseudoholomorphic for the normal model structure exactly when `D_N s = 0`. -/
theorem isPseudoholomorphic_section_iff_normalCauchyRiemannOperator_eq_zero
    (hf : IsPseudoholomorphic (ofComplexManifold ℂ S) J f)
    (A : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      FiniteBundleAtlas ℂ S ℂ (JN).Fiber) {ν μ : Fin A.n → ℂ → ℂ}
    (h : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      letI := chartedSpaceTotalSpaceProd ℂ ℂ (JN).Fiber
      IsNormalModelAtlas A.totalSpaceChart (fun i ↦ (A.image i : Set ℂ) ×ˢ univ) ν μ)
    (hZ : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      letI := VectorBundle.restrictScalars ℝ ℂ ℂ (JN).Fiber
      ∀ i, ∀ z ∈ A.image i, ∀ v, A.chartZeroOrder DN i z v 1 = ν i z * v + μ i z * conj v)
    {s : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      Π x, (JN).Fiber x}
    (hs : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      MDifferentiable 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) fun x ↦ TotalSpace.mk' ℂ x (s x)) :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    letI := VectorBundle.restrictScalars ℝ ℂ ℂ (JN).Fiber
    haveI := hNs
    letI := chartedSpaceTotalSpaceProd ℂ ℂ (JN).Fiber
    haveI := isManifold_chartedSpaceOfModelProd (𝕜 := ℝ) (E := ℂ) (E' := ℂ) (n := ∞)
      (M := TotalSpace ℂ (JN).Fiber)
    IsPseudoholomorphic (ofComplexManifold ℂ S) h.smoothNormalModelStructure
        (fun y ↦ TotalSpace.mk' ℂ y (s y)) ↔ DN s = 0 := by
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  let := VectorBundle.restrictScalars ℝ ℂ ℂ (JN).Fiber
  have := hNs
  let := chartedSpaceTotalSpaceProd ℂ ℂ (JN).Fiber
  exact A.isPseudoholomorphic_section_iff
    (isRealCauchyRiemannOperator_normalCauchyRiemannOperator (f := f) (hn := hn) P ℂ
      (by simp) hdim hf) h.contDiff_coeff hZ hs

/-- **A curve of degree one over the curve is the graph of a solution of the normal operator.** Let
`f` be a pseudoholomorphic embedding of a connected Riemann surface `S`, `A` a finite bundle atlas
of its complex normal line `N`, and `ν i`, `μ i` coefficients of the normal operator `D_N` in the
charts of `A` making the bundle charts a normal model atlas. Let `u : C → N` be a `Cⁿ` map from a
compact connected Riemann surface, pseudoholomorphic for the normal model structure, whose
projection `C → S` has degree one. Then the projection is a biholomorphism `φ : C ≃ S`, and `u` is
the graph of a `Cⁿ` section `s` of `N` with `D_N s = 0`, read through `φ`:
`u x = (φ x, s (φ x))`. -/
theorem exists_diffeomorph_and_normalCauchyRiemannOperator_eq_zero_of_degree_eq_one
    [T2Space S] [PreconnectedSpace S] (hf : IsPseudoholomorphic (ofComplexManifold ℂ S) J f)
    (A : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      FiniteBundleAtlas ℂ S ℂ (JN).Fiber) {ν μ : Fin A.n → ℂ → ℂ}
    (h : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      letI := chartedSpaceTotalSpaceProd ℂ ℂ (JN).Fiber
      IsNormalModelAtlas A.totalSpaceChart (fun i ↦ (A.image i : Set ℂ) ×ˢ univ) ν μ)
    (hZ : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      letI := VectorBundle.restrictScalars ℝ ℂ ℂ (JN).Fiber
      ∀ i, ∀ z ∈ A.image i, ∀ v, A.chartZeroOrder DN i z v 1 = ν i z * v + μ i z * conj v)
    {C : Type*} [TopologicalSpace C] [ChartedSpace ℂ C] [IsManifold 𝓘(ℂ, ℂ) ∞ C] [CompactSpace C]
    [T2Space C] [PreconnectedSpace C] {n : WithTop ℕ∞}
    {u : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      C → TotalSpace ℂ (JN).Fiber}
    (hu : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) n u)
    (hhol : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      letI := VectorBundle.restrictScalars ℝ ℂ ℂ (JN).Fiber
      haveI := hNs
      letI := chartedSpaceTotalSpaceProd ℂ ℂ (JN).Fiber
      haveI := isManifold_chartedSpaceOfModelProd (𝕜 := ℝ) (E := ℂ) (E' := ℂ) (n := ∞)
        (M := TotalSpace ℂ (JN).Fiber)
      IsPseudoholomorphic (ofComplexManifold ℂ C) h.smoothNormalModelStructure u)
    (hdeg : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      RiemannSurface.degree (TotalSpace.proj ∘ u) = 1) :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    ∃ (φ : C ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S) (s : Π x, (JN).Fiber x),
      (∀ x, φ x = (u x).proj) ∧
      ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) n (fun y ↦ TotalSpace.mk' ℂ y (s y)) ∧
      DN s = 0 ∧ ∀ x, u x = TotalSpace.mk' ℂ (φ x) (s (φ x)) := by
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  let := VectorBundle.restrictScalars ℝ ℂ ℂ (JN).Fiber
  have := hNs
  obtain ⟨φ, s, hφ, hs, hshol, hus⟩ :=
    A.exists_diffeomorph_and_eq_mk_of_degree_eq_one h hu hhol hdeg
  -- The graph of `s` is differentiable, being pseudoholomorphic; the two charted structures of the
  -- total space give the same differentiable maps.
  have hsd : MDifferentiable 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ))
      fun y ↦ TotalSpace.mk' ℂ y (s y) := by
    let _ := chartedSpaceTotalSpaceProd ℂ ℂ (JN).Fiber
    have _ := isManifold_chartedSpaceOfModelProd (𝕜 := ℝ) (E := ℂ) (E' := ℂ) (n := ∞)
      (M := TotalSpace ℂ (JN).Fiber)
    have hd : MDifferentiable 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℂ) fun y ↦ TotalSpace.mk' ℂ y (s y) :=
      fun y ↦ (isPseudoholomorphic_iff.1 hshol y).mdifferentiableAt
    rwa [modelWithCornersSelf_prod] at hd
  exact ⟨φ, s, hφ, hs, (isPseudoholomorphic_section_iff_normalCauchyRiemannOperator_eq_zero f J hn
    hdim hJ hf A h hZ hsd).1 hshol, hus⟩

variable [T2Space S] [CompactSpace S]

/-- **A holomorphic graph through the marked points of a counted curve is the zero section.** Under
the hypotheses of
`TauCeti.SmoothEmbedding.isPseudoholomorphic_section_iff_normalCauchyRiemannOperator_eq_zero`, if
the incidence sign of `f` through the points `x i` is nonzero, a `C¹` section `s` of the normal
line whose graph is pseudoholomorphic for the normal model structure and which vanishes at all the
points is zero. -/
theorem eq_zero_of_isPseudoholomorphic_section_of_normalIncidenceSign_ne_zero
    (hf : IsPseudoholomorphic (ofComplexManifold ℂ S) J f)
    (A : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      FiniteBundleAtlas ℂ S ℂ (JN).Fiber) {ν μ : Fin A.n → ℂ → ℂ}
    (h : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      letI := chartedSpaceTotalSpaceProd ℂ ℂ (JN).Fiber
      IsNormalModelAtlas A.totalSpaceChart (fun i ↦ (A.image i : Set ℂ) ×ˢ univ) ν μ)
    (hZ : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      letI := VectorBundle.restrictScalars ℝ ℂ ℂ (JN).Fiber
      ∀ i, ∀ z ∈ A.image i, ∀ v, A.chartZeroOrder DN i z v 1 = ν i z * v + μ i z * conj v)
    {ι : Type*} [Finite ι] {x : ι → S} (hsign : f.normalIncidenceSign P ℂ J hn hdim hJ hf x ≠ 0)
    {s : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      Π x, (JN).Fiber x}
    (hs : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      letI := VectorBundle.restrictScalars ℝ ℂ ℂ (JN).Fiber
      ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 1 fun x ↦ TotalSpace.mk' ℂ x (s x))
    (hhol : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      letI := VectorBundle.restrictScalars ℝ ℂ ℂ (JN).Fiber
      haveI := hNs
      letI := chartedSpaceTotalSpaceProd ℂ ℂ (JN).Fiber
      haveI := isManifold_chartedSpaceOfModelProd (𝕜 := ℝ) (E := ℂ) (E' := ℂ) (n := ∞)
        (M := TotalSpace ℂ (JN).Fiber)
      IsPseudoholomorphic (ofComplexManifold ℂ S) h.smoothNormalModelStructure
        (fun y ↦ TotalSpace.mk' ℂ y (s y)))
    (hx : ∀ i, s (x i) = 0) : s = 0 :=
  eq_zero_of_normalCauchyRiemannOperator_eq_zero_of_normalIncidenceSign_ne_zero f J hn hdim hJ hf
    hsign hs ((isPseudoholomorphic_section_iff_normalCauchyRiemannOperator_eq_zero f J hn hdim hJ hf
      A h hZ (hs.mdifferentiable one_ne_zero)).1 hhol) hx

variable [ConnectedSpace S]

/-- **The zero count for holomorphic graphs in the normal line.** Under the hypotheses of
`TauCeti.SmoothEmbedding.isPseudoholomorphic_section_iff_normalCauchyRiemannOperator_eq_zero`, on
a connected surface, a `C¹` section `s` of the normal line `N` whose graph is pseudoholomorphic
for the normal model structure and which vanishes on a finite set with more than `c₁(N)[S]`
points is zero. The condition is `c₁(N)[S] < T.ncard`, and `Set.ncard` is `0` for an infinite set,
so an infinite zero set is covered only when `c₁(N)[S] < 0`. -/
theorem eq_zero_of_isPseudoholomorphic_section_of_evalFundamentalClass_lt_ncard
    (hf : IsPseudoholomorphic (ofComplexManifold ℂ S) J f)
    (A : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      FiniteBundleAtlas ℂ S ℂ (JN).Fiber) {ν μ : Fin A.n → ℂ → ℂ}
    (h : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      letI := chartedSpaceTotalSpaceProd ℂ ℂ (JN).Fiber
      IsNormalModelAtlas A.totalSpaceChart (fun i ↦ (A.image i : Set ℂ) ×ˢ univ) ν μ)
    (hZ : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      letI := VectorBundle.restrictScalars ℝ ℂ ℂ (JN).Fiber
      ∀ i, ∀ z ∈ A.image i, ∀ v, A.chartZeroOrder DN i z v 1 = ν i z * v + μ i z * conj v)
    {s : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      Π x, (JN).Fiber x}
    (hs : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      letI := VectorBundle.restrictScalars ℝ ℂ ℂ (JN).Fiber
      ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 1 fun x ↦ TotalSpace.mk' ℂ x (s x))
    (hhol : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      letI := VectorBundle.restrictScalars ℝ ℂ ℂ (JN).Fiber
      haveI := hNs
      letI := chartedSpaceTotalSpaceProd ℂ ℂ (JN).Fiber
      haveI := isManifold_chartedSpaceOfModelProd (𝕜 := ℝ) (E := ℂ) (E' := ℂ) (n := ∞)
        (M := TotalSpace ℂ (JN).Fiber)
      IsPseudoholomorphic (ofComplexManifold ℂ S) h.smoothNormalModelStructure
        (fun y ↦ TotalSpace.mk' ℂ y (s y)))
    {T : Set S} (hT : ∀ x ∈ T, s x = 0)
    (hlt : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      ((complexHomologicalOrientation S).evalFundamentalClass Complex.finrank_real_complex
        (ModuleCat.of ℤ (ULift.{0} ℤ)) (ContinuousMap.id S) (firstChernClass ℂ (JN).Fiber)).down <
        T.ncard) :
    s = 0 :=
  eq_zero_of_normalCauchyRiemannOperator_eq_zero_of_evalFundamentalClass_lt_ncard f J hn hdim hJ hf
    hs ((isPseudoholomorphic_section_iff_normalCauchyRiemannOperator_eq_zero f J hn hdim hJ hf
      A h hZ (hs.mdifferentiable one_ne_zero)).1 hhol) hT hlt

/-- **Holomorphic graphs in a normal line of negative degree.** Under the hypotheses of
`TauCeti.SmoothEmbedding.isPseudoholomorphic_section_iff_normalCauchyRiemannOperator_eq_zero`, on
a connected surface whose normal line `N` has `c₁(N)[S] < 0`, as for an exceptional sphere, the
only `C¹` section of `N` whose graph is pseudoholomorphic for the normal model structure is the
zero section. -/
theorem eq_zero_of_isPseudoholomorphic_section_of_evalFundamentalClass_neg
    (hf : IsPseudoholomorphic (ofComplexManifold ℂ S) J f)
    (A : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      FiniteBundleAtlas ℂ S ℂ (JN).Fiber) {ν μ : Fin A.n → ℂ → ℂ}
    (h : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      letI := chartedSpaceTotalSpaceProd ℂ ℂ (JN).Fiber
      IsNormalModelAtlas A.totalSpaceChart (fun i ↦ (A.image i : Set ℂ) ×ˢ univ) ν μ)
    (hZ : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      letI := VectorBundle.restrictScalars ℝ ℂ ℂ (JN).Fiber
      ∀ i, ∀ z ∈ A.image i, ∀ v, A.chartZeroOrder DN i z v 1 = ν i z * v + μ i z * conj v)
    (hneg : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      ((complexHomologicalOrientation S).evalFundamentalClass Complex.finrank_real_complex
        (ModuleCat.of ℤ (ULift.{0} ℤ)) (ContinuousMap.id S) (firstChernClass ℂ (JN).Fiber)).down <
        0)
    {s : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      Π x, (JN).Fiber x}
    (hs : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      letI := VectorBundle.restrictScalars ℝ ℂ ℂ (JN).Fiber
      ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 1 fun x ↦ TotalSpace.mk' ℂ x (s x))
    (hhol : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      letI := VectorBundle.restrictScalars ℝ ℂ ℂ (JN).Fiber
      haveI := hNs
      letI := chartedSpaceTotalSpaceProd ℂ ℂ (JN).Fiber
      haveI := isManifold_chartedSpaceOfModelProd (𝕜 := ℝ) (E := ℂ) (E' := ℂ) (n := ∞)
        (M := TotalSpace ℂ (JN).Fiber)
      IsPseudoholomorphic (ofComplexManifold ℂ S) h.smoothNormalModelStructure
        (fun y ↦ TotalSpace.mk' ℂ y (s y))) :
    s = 0 :=
  eq_zero_of_normalCauchyRiemannOperator_eq_zero_of_evalFundamentalClass_neg f J hn hdim hJ hf
    hneg hs ((isPseudoholomorphic_section_iff_normalCauchyRiemannOperator_eq_zero f J hn hdim hJ hf
      A h hZ (hs.mdifferentiable one_ne_zero)).1 hhol)

/-- **A curve of degree one through the zero section at the marked points of a counted curve lies
on the zero section.** Under the hypotheses of
`TauCeti.SmoothEmbedding.`
`exists_diffeomorph_and_normalCauchyRiemannOperator_eq_zero_of_degree_eq_one`
for a `C¹` curve `u`, suppose that the incidence sign of `f` through the points `x i` is nonzero,
and that `u` meets the zero section over every `x i`. Then `u` lies on the zero section: its
normal component vanishes everywhere. -/
theorem snd_eq_zero_of_degree_eq_one_of_normalIncidenceSign_ne_zero
    (hf : IsPseudoholomorphic (ofComplexManifold ℂ S) J f)
    (A : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      FiniteBundleAtlas ℂ S ℂ (JN).Fiber) {ν μ : Fin A.n → ℂ → ℂ}
    (h : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      letI := chartedSpaceTotalSpaceProd ℂ ℂ (JN).Fiber
      IsNormalModelAtlas A.totalSpaceChart (fun i ↦ (A.image i : Set ℂ) ×ˢ univ) ν μ)
    (hZ : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      letI := VectorBundle.restrictScalars ℝ ℂ ℂ (JN).Fiber
      ∀ i, ∀ z ∈ A.image i, ∀ v, A.chartZeroOrder DN i z v 1 = ν i z * v + μ i z * conj v)
    {ι : Type*} [Finite ι] {x : ι → S} (hsign : f.normalIncidenceSign P ℂ J hn hdim hJ hf x ≠ 0)
    {C : Type*} [TopologicalSpace C] [ChartedSpace ℂ C] [IsManifold 𝓘(ℂ, ℂ) ∞ C] [CompactSpace C]
    [T2Space C] [PreconnectedSpace C]
    {u : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      C → TotalSpace ℂ (JN).Fiber}
    (hu : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 1 u)
    (hhol : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      letI := VectorBundle.restrictScalars ℝ ℂ ℂ (JN).Fiber
      haveI := hNs
      letI := chartedSpaceTotalSpaceProd ℂ ℂ (JN).Fiber
      haveI := isManifold_chartedSpaceOfModelProd (𝕜 := ℝ) (E := ℂ) (E' := ℂ) (n := ∞)
        (M := TotalSpace ℂ (JN).Fiber)
      IsPseudoholomorphic (ofComplexManifold ℂ C) h.smoothNormalModelStructure u)
    (hdeg : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      RiemannSurface.degree (TotalSpace.proj ∘ u) = 1)
    (hx : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      ∀ i, ∃ c, u c = TotalSpace.mk' ℂ (x i) 0)
    (c : C) :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    (u c).snd = 0 := by
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  let := VectorBundle.restrictScalars ℝ ℂ ℂ (JN).Fiber
  obtain ⟨φ, s, -, hs, hDs, hus⟩ :=
    exists_diffeomorph_and_normalCauchyRiemannOperator_eq_zero_of_degree_eq_one f J hn hdim hJ hf A
      h hZ hu hhol hdeg
  -- The section vanishes at the points where `u` meets the zero section, hence everywhere.
  have hs0 : s = 0 := by
    refine eq_zero_of_normalCauchyRiemannOperator_eq_zero_of_normalIncidenceSign_ne_zero f J hn hdim
      hJ hf hsign hs hDs fun i ↦ ?_
    obtain ⟨c', hc'⟩ := hx i
    have e := (hus c').symm.trans hc'
    have hb : φ c' = x i := congrArg TotalSpace.proj e
    rw [hb] at e
    exact TotalSpace.mk_inj.1 e
  rw [hus c, hs0, Pi.zero_apply]

/-- **A curve of degree one over a curve with normal line of negative degree lies on the zero
section.** Under the hypotheses of
`TauCeti.SmoothEmbedding.`
`exists_diffeomorph_and_normalCauchyRiemannOperator_eq_zero_of_degree_eq_one`
for a `C¹` curve `u`, if the normal line `N` has `c₁(N)[S] < 0`, as for an exceptional sphere,
then `u` lies on the zero section: its normal component vanishes everywhere. -/
theorem snd_eq_zero_of_degree_eq_one_of_evalFundamentalClass_neg
    (hf : IsPseudoholomorphic (ofComplexManifold ℂ S) J f)
    (A : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      FiniteBundleAtlas ℂ S ℂ (JN).Fiber) {ν μ : Fin A.n → ℂ → ℂ}
    (h : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      letI := chartedSpaceTotalSpaceProd ℂ ℂ (JN).Fiber
      IsNormalModelAtlas A.totalSpaceChart (fun i ↦ (A.image i : Set ℂ) ×ˢ univ) ν μ)
    (hZ : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      letI := VectorBundle.restrictScalars ℝ ℂ ℂ (JN).Fiber
      ∀ i, ∀ z ∈ A.image i, ∀ v, A.chartZeroOrder DN i z v 1 = ν i z * v + μ i z * conj v)
    (hneg : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      ((complexHomologicalOrientation S).evalFundamentalClass Complex.finrank_real_complex
        (ModuleCat.of ℤ (ULift.{0} ℤ)) (ContinuousMap.id S) (firstChernClass ℂ (JN).Fiber)).down <
        0)
    {C : Type*} [TopologicalSpace C] [ChartedSpace ℂ C] [IsManifold 𝓘(ℂ, ℂ) ∞ C] [CompactSpace C]
    [T2Space C] [PreconnectedSpace C]
    {u : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      C → TotalSpace ℂ (JN).Fiber}
    (hu : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 1 u)
    (hhol : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      letI := VectorBundle.restrictScalars ℝ ℂ ℂ (JN).Fiber
      haveI := hNs
      letI := chartedSpaceTotalSpaceProd ℂ ℂ (JN).Fiber
      haveI := isManifold_chartedSpaceOfModelProd (𝕜 := ℝ) (E := ℂ) (E' := ℂ) (n := ∞)
        (M := TotalSpace ℂ (JN).Fiber)
      IsPseudoholomorphic (ofComplexManifold ℂ C) h.smoothNormalModelStructure u)
    (hdeg : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      RiemannSurface.degree (TotalSpace.proj ∘ u) = 1)
    (c : C) :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    (u c).snd = 0 := by
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  let := VectorBundle.restrictScalars ℝ ℂ ℂ (JN).Fiber
  obtain ⟨φ, s, -, hs, hDs, hus⟩ :=
    exists_diffeomorph_and_normalCauchyRiemannOperator_eq_zero_of_degree_eq_one f J hn hdim hJ hf A
      h hZ hu hhol hdeg
  rw [hus c, eq_zero_of_normalCauchyRiemannOperator_eq_zero_of_evalFundamentalClass_neg f J hn hdim
    hJ hf hneg hs hDs, Pi.zero_apply]

end TauCeti.SmoothEmbedding
