/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Incidence
public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Multisection.Unbranched
public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Vanishing

/-!
# Closed curves in the normal line of an embedded curve

Let `f : S → X` be a pseudoholomorphic embedding of a closed connected Riemann surface into a
manifold of real dimension four with a smooth almost complex structure, with complex normal line `N`
and normal Cauchy–Riemann operator `D_N`
(`TauCeti.SmoothEmbedding.normalCauchyRiemannOperator`), and give the total space of `N` the normal
model structure `J_N`
(`TauCeti.SmoothEmbedding.exists_isNormalModelAtlas_totalSpaceChart_normalCauchyRiemannOperator`).
This file applies the results of
`TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Multisection.Compact` on closed curves in the total
space of a line bundle to `N` and `D_N`. In two cases every nonconstant closed `J_N`-curve
`u : C → N`, of any projection degree to `S`, lies on the zero section:

* the normal line has negative degree, `c₁(N)[S] < 0`, as for an exceptional sphere
  (`TauCeti.SmoothEmbedding.snd_eq_zero_of_evalFundamentalClass_neg`);
* `S` has Euler characteristic zero, `C` has genus at most one, and the normal operator is
  nondegenerate on the unbranched covers of `S` by `C`
  (`TauCeti.SmoothEmbedding.snd_eq_zero_of_genus_le_one`).

These are the exceptional spheres and the covered tori of Taubes's analysis of Seiberg–Witten
solutions concentrating along `f`, where the curves `u` are the components of the limiting
`J_N`-cycle. The case of projection degree one through marked points of a counted curve is
`TauCeti.SmoothEmbedding.snd_eq_zero_of_degree_eq_one_of_normalIncidenceSign_ne_zero`.

If `c₁(N)[S] ≤ 0` and the normal operator is nondegenerate on the finite unbranched coverings of
`S`, then the only normal multisection of `N` is a multiple of the zero section
(`TauCeti.SmoothEmbedding.eq_replicate_zero_of_evalFundamentalClass_nonpos`), by
`TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Multisection.Unbranched`. Here the genus of the
components of the multisection is not restricted.

A normal multisection of degree one is a `C¹` solution of the normal equation `D_N s = 0`. If it
vanishes at points `x i` through which `f` has nonzero incidence sign, it is the zero section
(`TauCeti.SmoothEmbedding.eq_singleton_zero_of_normalIncidenceSign_ne_zero`), whatever the genus of
`S` and the degree of `N`.

## Main results

* `TauCeti.SmoothEmbedding.snd_eq_zero_of_evalFundamentalClass_neg`: closed curves in a normal line
  of negative degree lie on the zero section.
* `TauCeti.SmoothEmbedding.snd_eq_zero_of_genus_le_one`: closed curves of genus at most one in the
  normal line of a torus nondegenerate on its covers lie on the zero section.
* `TauCeti.SmoothEmbedding.eq_replicate_zero_of_evalFundamentalClass_nonpos`: confinement of normal
  multisections of a normal line of nonpositive degree.
* `TauCeti.SmoothEmbedding.eq_singleton_zero_of_normalIncidenceSign_ne_zero`: confinement of normal
  multisections of degree one through points of nonzero incidence sign.

## References

* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918.
* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*, J. Differential Geom.
  44 (1996), 818–893.
-/

public section

noncomputable section

open Bundle Set Module Complex ComplexConjugate TauCeti.SmoothAlmostComplexStructure
open TauCeti.RiemannSurface (genus)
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

variable [T2Space S] [CompactSpace S] [ConnectedSpace S]
  [RiemannianBundle (fun y : X ↦ TangentSpace I' y)]
  [IsContMDiffRiemannianBundle I' ∞ V (fun y : X ↦ TangentSpace I' y)]

/-- **Closed curves in a normal line of negative degree lie on the zero section.** Let `f` be a
pseudoholomorphic embedding of a closed connected Riemann surface `S`, `A` a finite bundle atlas of
its complex normal line `N`, and `ν i`, `μ i` coefficients of the normal operator `D_N` in the
charts of `A` making the bundle charts a normal model atlas. If `c₁(N)[S] < 0`, as for an
exceptional sphere, every nonconstant `C¹` curve `u : C → N` from a closed connected Riemann
surface, pseudoholomorphic for the normal model structure, lies on the zero section: its normal
component vanishes everywhere. The projection of `u` to `S` may have any degree. -/
theorem snd_eq_zero_of_evalFundamentalClass_neg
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
    {C : Type} [TopologicalSpace C] [ChartedSpace ℂ C] [IsManifold 𝓘(ℂ, ℂ) ∞ C] [CompactSpace C]
    [T2Space C] [ConnectedSpace C]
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
    (hne : ∃ c c', u c ≠ u c')
    (c : C) :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    (u c).snd = 0 := by
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  let := VectorBundle.restrictScalars ℝ ℂ ℂ (JN).Fiber
  have := hNs
  rw [← f.evalFundamentalClass_complexEulerClass_normal J hn hdim hJ] at hneg
  exact A.snd_eq_zero_of_evalFundamentalClass_neg
    (isRealCauchyRiemannOperator_normalCauchyRiemannOperator (f := f) (hn := hn) P ℂ
      (by simp) hdim hf)
    (f.contMDiffCovariantDerivativeOn_normalCauchyRiemannOperator J hn hdim hJ hf)
    h hZ hu hhol hne hneg c

/-- **Closed curves covering a nondegenerate torus lie on the zero section of its normal line.** Let
`f`, `A`, `ν i` and `μ i` be as in
`TauCeti.SmoothEmbedding.snd_eq_zero_of_evalFundamentalClass_neg`, with `S` of Euler characteristic
zero, and let `u : C → N` be a nonconstant `C¹` curve from a closed connected Riemann surface of
genus at most one, pseudoholomorphic for the normal model structure. Suppose that the normal
operator `D_N` is nondegenerate on the unbranched covers of `S` by `C`: for every holomorphic
covering map `φ : C → S`, a `C¹` section `σ` of `φ*N` with `(φ*D_N) σ = 0` vanishes. Then `u` lies
on the zero section. -/
theorem snd_eq_zero_of_genus_le_one (hS : eulerChar S = 0)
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
    {C : Type} [TopologicalSpace C] [ChartedSpace ℂ C] [IsManifold 𝓘(ℂ, ℂ) ∞ C] [CompactSpace C]
    [T2Space C] [ConnectedSpace C] (hC : genus C ≤ 1)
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
    (hne : ∃ c c', u c ≠ u c')
    (hgap : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      letI := VectorBundle.restrictScalars ℝ ℂ ℂ (JN).Fiber
      haveI := hNs
      ∀ φ : C^∞⟮𝓘(ℝ, ℂ), C; 𝓘(ℝ, ℂ), S⟯,
        IsPseudoholomorphic (ofComplexManifold ℂ C) (ofComplexManifold ℂ S) φ →
        IsCoveringMap φ → ∀ σ : Π x, ((φ : C → S) *ᵖ (JN).Fiber) x,
          ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 1
            (fun x ↦ TotalSpace.mk' ℂ (E := (φ : C → S) *ᵖ (JN).Fiber) x (σ x)) →
          cauchyRiemannOperatorPullback ℂ (ofComplexManifold ℂ C) φ DN σ = 0 → σ = 0)
    (c : C) :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    (u c).snd = 0 := by
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  let := VectorBundle.restrictScalars ℝ ℂ ℂ (JN).Fiber
  have := hNs
  exact A.snd_eq_zero_of_genus_le_one
    (isRealCauchyRiemannOperator_normalCauchyRiemannOperator (f := f) (hn := hn) P ℂ
      (by simp) hdim hf) h hZ hu hhol hne hS hC hgap c

omit [ConnectedSpace S] in
/-- **Confinement of normal multisections in a normal line of nonpositive degree.** Let `f` be a
pseudoholomorphic embedding of a closed connected Riemann surface `S`, with `A`, `ν i` and `μ i` as
in `TauCeti.SmoothEmbedding.snd_eq_zero_of_evalFundamentalClass_neg`, and suppose that
`c₁(N)[S] ≤ 0`, as for a square-zero torus. Suppose that the normal operator `D_N` is nondegenerate
on the finite unbranched coverings of `S` of degree at most `m`: for every holomorphic covering map
`φ : C → S` of degree at most `m` from a closed connected Riemann surface, a `C¹` section `σ` of
`φ*N` with `(φ*D_N) σ = 0` vanishes. Then the only normal multisection of `N` of degree `m` for the
coefficients of `D_N` is `m` times the zero section. No bound on the genus of the components of the
multisection and no adjunction formula is assumed. -/
theorem eq_replicate_zero_of_evalFundamentalClass_nonpos [PreconnectedSpace S]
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
    (hdeg : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      ((complexHomologicalOrientation S).evalFundamentalClass Complex.finrank_real_complex
        (ModuleCat.of ℤ (ULift.{0} ℤ)) (ContinuousMap.id S) (firstChernClass ℂ (JN).Fiber)).down ≤
        0)
    {m : ℕ} {R : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      ∀ x, Multiset ((JN).Fiber x)}
    (hR : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      A.IsNormalMultisection ν μ m R)
    (hgap : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      letI := VectorBundle.restrictScalars ℝ ℂ ℂ (JN).Fiber
      haveI := hNs
      ∀ (C : Type) [TopologicalSpace C] [ChartedSpace ℂ C] [IsManifold 𝓘(ℂ, ℂ) ∞ C] [T2Space C]
        [CompactSpace C] [ConnectedSpace C] (φ : C^∞⟮𝓘(ℝ, ℂ), C; 𝓘(ℝ, ℂ), S⟯),
        IsPseudoholomorphic (ofComplexManifold ℂ C) (ofComplexManifold ℂ S) φ →
        IsCoveringMap φ → RiemannSurface.degree φ ≤ m →
        ∀ σ : Π x, ((φ : C → S) *ᵖ (JN).Fiber) x,
          ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 1
            (fun x ↦ TotalSpace.mk' ℂ (E := (φ : C → S) *ᵖ (JN).Fiber) x (σ x)) →
          cauchyRiemannOperatorPullback ℂ (ofComplexManifold ℂ C) φ DN σ = 0 → σ = 0)
    (x : S) :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    R x = Multiset.replicate m 0 := by
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  let := VectorBundle.restrictScalars ℝ ℂ ℂ (JN).Fiber
  have := hNs
  rw [← f.evalFundamentalClass_complexEulerClass_normal J hn hdim hJ] at hdeg
  exact FiniteBundleAtlas.IsNormalMultisection.eq_replicate_zero_of_evalFundamentalClass_nonpos
    (isRealCauchyRiemannOperator_normalCauchyRiemannOperator (f := f) (hn := hn) P ℂ
      (by simp) hdim hf)
    (f.contMDiffCovariantDerivativeOn_normalCauchyRiemannOperator J hn hdim hJ hf)
    h hZ hR hdeg hgap x

omit [ConnectedSpace S] in
/-- **Confinement of normal multisections of degree one.** Let `f` be a pseudoholomorphic embedding
of a closed Riemann surface `S`, let `A` be a finite bundle atlas of its complex normal line `N`,
and let `ν i`, `μ i` be the coefficients of the normal operator `D_N` in the charts of `A`. If the
incidence sign of `f` through the points `x i` is nonzero, a normal multisection of `N` of degree
one which contains `0` over every `x i` is the zero section. -/
theorem eq_singleton_zero_of_normalIncidenceSign_ne_zero
    (hf : IsPseudoholomorphic (ofComplexManifold ℂ S) J f)
    {ι : Type*} [Finite ι] {x : ι → S}
    (hsign : f.normalIncidenceSign P ℂ J hn hdim hJ hf x ≠ 0)
    (A : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      FiniteBundleAtlas ℂ S ℂ (JN).Fiber) {ν μ : Fin A.n → ℂ → ℂ}
    (hZ : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      letI := VectorBundle.restrictScalars ℝ ℂ ℂ (JN).Fiber
      ∀ i, ∀ z ∈ A.image i, ∀ v, A.chartZeroOrder DN i z v 1 = ν i z * v + μ i z * conj v)
    {R : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      ∀ x, Multiset ((JN).Fiber x)}
    (hR : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      A.IsNormalMultisection ν μ 1 R)
    (hx : ∀ i, 0 ∈ R (x i)) (z : S) : R z = {0} := by
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  let := VectorBundle.restrictScalars ℝ ℂ ℂ (JN).Fiber
  have := hNs
  have : IsContMDiffRiemannianBundle I' 1 V (fun y : X ↦ TangentSpace I' y) :=
    .of_le (n := ∞) (by simp)
  obtain ⟨s, hs, hs0, rfl⟩ := (A.isNormalMultisection_one_iff
    (isRealCauchyRiemannOperator_normalCauchyRiemannOperator (f := f) (hn := hn) P ℂ
      (by simp) hdim hf) hZ).1 hR
  rw [eq_zero_of_normalCauchyRiemannOperator_eq_zero_of_normalIncidenceSign_ne_zero f J hn hdim hJ
    hf hsign hs hs0 fun i ↦ (Multiset.mem_singleton.1 (hx i)).symm]
  simp only [Pi.zero_apply]

end TauCeti.SmoothEmbedding
