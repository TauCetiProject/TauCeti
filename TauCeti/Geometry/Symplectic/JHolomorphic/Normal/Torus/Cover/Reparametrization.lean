/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Multisection.NormalLine
public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Torus.Cover.Nondegenerate
import TauCeti.Geometry.Manifold.VectorBundle.Pullback.Hom
import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Reparametrization.Covering
import TauCeti.Geometry.Symplectic.Manifold.JHolomorphic.Reparametrization

/-!
# Coverings of a torus which is not given as a quotient of the plane

Taubes's condition on an embedded square-zero torus `C` in a four-manifold is that its normal
operator is nondegenerate on every finite unbranched cover of `C`. It is stated for a framed torus,
an embedding `T` of `ℂ ⧸ Λ` together with a frame of the normal line
(`TauCeti.NormallyFramedTorus.IsNondegenerateOnCovers`), because the determinant signs of the count
are read there. The analysis of curves in the normal line of `C` starts from an arbitrary
parametrization `f : S → X` of `C` by a Riemann surface, and from coverings `ψ : R → S` which are
not given as projections `ℂ ⧸ Λ' → ℂ ⧸ Λ`.

This file transfers the condition: if `T` is nondegenerate on all finite covers and `f` has the same
image as `T`, then for every holomorphic covering `ψ : R → S` with a finite fibre and `R` connected,
the pullback along `ψ` of the normal operator of `f` has no nonzero `C¹` section in its kernel
(`TauCeti.NormallyFramedTorus.IsNondegenerateOnCovers.eq_zero_of_range_eq`). Indeed `f = T ∘ φ` for
a pseudoholomorphic diffeomorphism `φ : S → ℂ ⧸ Λ`, and a section in the kernel over `ψ` gives one
in the kernel over the covering `φ ∘ ψ` of `ℂ ⧸ Λ`
(`TauCeti.SmoothEmbedding.cauchyRiemannOperatorPullback_normalCompEquiv`), where
`TauCeti.IsRealCauchyRiemannOperator.eq_zero_of_isCoveringMap` applies.

If `S` is closed and connected, it follows that the only normal multisection of degree `m` of the
normal line of `f` is `m` times the zero section
(`TauCeti.NormallyFramedTorus.IsNondegenerateOnCovers.eq_replicate_zero_of_range_eq`). The normal
line has degree zero, since the frame of `T` gives a section without zeros, so
`TauCeti.SmoothEmbedding.eq_replicate_zero_of_evalFundamentalClass_nonpos` applies.

## Main results

* `TauCeti.NormallyFramedTorus.IsNondegenerateOnCovers.eq_zero_of_range_eq`: the normal operator of
  any parametrization of a torus nondegenerate on its covers has no kernel on finite coverings.
* `TauCeti.NormallyFramedTorus.IsNondegenerateOnCovers.eq_replicate_zero_of_range_eq`: normal
  multisections at a torus nondegenerate on its covers are multiples of the zero section, in a
  four-manifold which need not be closed.

## References

* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*, J. Differential Geom.
  **44** (1996), 818–893.
* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. **9** (1996), 845–918.
-/

public section

noncomputable section

open Bundle Set Module TauCeti.SmoothAlmostComplexStructure
open scoped Manifold ContDiff ComplexConjugate TauCeti.ComplexManifold

namespace TauCeti.NormallyFramedTorus

/-- The complex line `ℂ` is the model fibre of the normal line of a curve. -/
local instance instFactFinrankComplexCoverReparametrization :
    Fact (finrank ℝ ℂ = 2 * finrank ℂ ℂ) := ⟨by simp⟩

section Covering

variable {W H' S R X : Type*}
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ W H'} [I'.Boundaryless]
  [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ∞ S]
  [TopologicalSpace R] [ChartedSpace ℂ R] [IsManifold 𝓘(ℂ) ∞ R] [PreconnectedSpace R]
  [TopologicalSpace X] [ChartedSpace H' X] [IsManifold I' ∞ X]
  [RiemannianBundle (fun y : X ↦ TangentSpace I' y)]
  [IsContMDiffRiemannianBundle I' ∞ W (fun y : X ↦ TangentSpace I' y)]
  {J : SmoothAlmostComplexStructure I' X} {hW : finrank ℝ W = 4}

omit [IsManifold 𝓘(ℂ) ∞ S] [IsManifold 𝓘(ℂ) ∞ R] [PreconnectedSpace R] in
/-- A covering with a finite fibre over `y`, followed by a diffeomorphism `φ`, is a covering with a
finite fibre over `φ y`. -/
private theorem isCoveringMap_comp_and_finite_preimage {S' : Type*} [TopologicalSpace S']
    [ChartedSpace ℂ S'] (φ : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S') {ψ : C^∞⟮𝓘(ℝ, ℂ), R; 𝓘(ℝ, ℂ), S⟯}
    (hcov : IsCoveringMap ψ) {y : S} (hfin : (ψ ⁻¹' {y}).Finite) :
    IsCoveringMap (φ.toContMDiffMap.comp ψ) ∧ (φ.toContMDiffMap.comp ψ ⁻¹' {φ y}).Finite := by
  have hcomp (x : R) : φ.toContMDiffMap.comp ψ x = φ (ψ x) := ContMDiffMap.comp_apply _ _ x
  constructor
  · rw [show ⇑(φ.toContMDiffMap.comp ψ) = φ.toHomeomorph ∘ ψ from
      funext fun x ↦ by rw [hcomp, Function.comp_apply, Diffeomorph.coe_toHomeomorph]]
    exact hcov.homeomorph_comp φ.toHomeomorph
  · refine hfin.subset fun x hx ↦ ?_
    rw [mem_preimage, mem_singleton_iff, hcomp] at hx
    exact mem_preimage.2 (mem_singleton_iff.2 (φ.injective hx))

/-- **No kernel on finite coverings of any parametrization.** Let `T` be a framed torus which is
nondegenerate on all finite covers, and let `f : S → X` be a pseudoholomorphic embedding of a
Riemann surface with the same image as `T`. If `ψ : R → S` is a holomorphic covering by a connected
Riemann surface, one of whose fibres is finite, then the only `C¹` section `σ` of `ψ*N_f` with
`ψ*D_f σ = 0` is zero, where `D_f` is the normal Cauchy–Riemann operator of `f`. -/
theorem IsNondegenerateOnCovers.eq_zero_of_range_eq {T : NormallyFramedTorus J hW}
    (hT : T.IsNondegenerateOnCovers) {f : SmoothEmbedding 𝓘(ℝ, ℂ) I' ∞ S X}
    (hf : IsPseudoholomorphic (ofComplexManifold ℂ S) J f)
    (hr : range f = range T.toSmoothEmbedding) (hn : (∞ : ℕ∞ω) ≠ 0)
    (hdim : finrank ℝ ℂ = finrank ℝ W - finrank ℝ ℂ)
    (hJ : ∀ x, MapsTo (J (f x)) (f.isImmersion.tangentRange x hn)
      (f.isImmersion.tangentRange x hn))
    {ψ : C^∞⟮𝓘(ℝ, ℂ), R; 𝓘(ℝ, ℂ), S⟯}
    (hψ : IsPseudoholomorphic (ofComplexManifold ℂ R) (ofComplexManifold ℂ S) ψ)
    (hcov : IsCoveringMap ψ) {y : S} (hfin : (ψ ⁻¹' {y}).Finite)
    {σ : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      Π x, ((ψ : R → S) *ᵖ (f.normalComplexStructure hn J hdim hJ).Fiber) x}
    (hσ : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 1 (fun x ↦ TotalSpace.mk' ℂ
        (E := (ψ : R → S) *ᵖ (f.normalComplexStructure hn J hdim hJ).Fiber) x (σ x)))
    (hσ0 : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      letI := VectorBundle.restrictScalars ℝ ℂ ℂ (f.normalComplexStructure hn J hdim hJ).Fiber
      haveI := f.contMDiffVectorBundle_normalComplexStructure hn J ℂ (m := ∞) (by simp) hdim hJ
      cauchyRiemannOperatorPullback ℂ (ofComplexManifold ℂ R) ψ
        (f.normalCauchyRiemannOperator ℂ hn (ofComplexManifold ℂ S) J hdim hJ) σ = 0) :
    σ = 0 := by
  obtain ⟨φ, hcomp, hφ⟩ := SmoothEmbedding.exists_diffeomorph_isPseudoholomorphic_of_range_eq
    hn T.isPseudoholomorphic hf hr.symm
  have hJT := T.mapsTo_tangentRange
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  let := T.toSmoothEmbedding.normalSpaceFiberBundle hn hdim
  let := T.toSmoothEmbedding.normalSpaceVectorBundle hn hdim
  let JN := f.normalComplexStructure hn J hdim hJ
  let JNT := T.toSmoothEmbedding.normalComplexStructure hn J hdim hJT
  let := VectorBundle.restrictScalars ℝ ℂ ℂ JN.Fiber
  let := VectorBundle.restrictScalars ℝ ℂ ℂ JNT.Fiber
  have := f.contMDiffVectorBundle_normalComplexStructure hn J ℂ (m := ∞) (by simp) hdim hJ
  have := T.toSmoothEmbedding.contMDiffVectorBundle_normalComplexStructure hn J ℂ (m := ∞)
    (by simp) hdim hJT
  have : IsContMDiffRiemannianBundle I' 1 W (fun y : X ↦ TangentSpace I' y) :=
    .of_le (n := ∞) (by simp)
  let Φ := SmoothEmbedding.normalCompEquiv hn hn hdim hJT hJ hcomp
  -- The corresponding section over the covering `φ ∘ ψ` of `ℂ ⧸ Λ` lies in the kernel, so it
  -- vanishes.
  have hD := SmoothEmbedding.isRealCauchyRiemannOperator_normalCauchyRiemannOperator
    (f := T.toSmoothEmbedding) (hn := hn) ℂ ℂ (by simp) hdim T.isPseudoholomorphic
  obtain ⟨hcov', hfin'⟩ := isCoveringMap_comp_and_finite_preimage φ hcov hfin
  have hσ' : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 1 (fun x ↦ TotalSpace.mk' ℂ
      (E := (φ.toContMDiffMap.comp ψ : R → ℂ ⧸ T.lattice) *ᵖ JNT.Fiber) x (Φ (ψ x) (σ x))) :=
    (Bundle.Pullback.contMDiff_comp_clm_bundle_apply (θ := φ.toContMDiffMap) (by simp)
      (SmoothEmbedding.contMDiff_normalCompEquiv ℂ hn hn hdim hJT hJ hcomp (m := 1) (by simp)
        (by simp)) hσ).congr fun x ↦
      congrArg (TotalSpace.mk x)
        (congrFun (ContinuousLinearEquiv.coe_restrictScalars' ℝ (Φ (ψ x))).symm (σ x))
  have h0 : (fun z ↦ Φ (ψ z) (σ z)) = 0 := by
    refine hD.eq_zero_of_isCoveringMap T.contMDiff_frame
      (isNondegenerateOnCovers_iff_isNondegenerateOnFiniteCovers.1 hT)
      (φ := φ.toContMDiffMap.comp ψ) (hφ.comp hψ) hcov' hfin'
      hσ' (funext fun x ↦ ContinuousLinearMap.ext fun v ↦ ?_)
      T.frame_ne_zero
    refine (SmoothEmbedding.cauchyRiemannOperatorPullback_normalCompEquiv hn hdim hJT hJ hcomp
      T.isPseudoholomorphic hφ hψ (hσ.mdifferentiable one_ne_zero x) v).trans
      ((congrArg (Φ (ψ x)) ?_).trans ((Φ (ψ x)).map_zero.trans ?_))
    -- The fibre of `ψ*N_f` at `x` is by definition that of `N_f` at `ψ x`, and likewise for `φ ∘ ψ`
    -- and the normal line of `T`, so after evaluation `rfl` identifies the zeros of the two fibres.
    · rw [hσ0, Pi.zero_apply, zero_apply]
      rfl
    · rw [Pi.zero_apply, zero_apply]
      rfl
  exact funext fun x ↦ (Φ (ψ x)).map_eq_zero_iff.1 (congrFun h0 x)

end Covering

section Confinement

variable {E H' S X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ∞ S]
  [T2Space S] [CompactSpace S] [ConnectedSpace S]
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E H'} [I'.Boundaryless]
  [TopologicalSpace X] [ChartedSpace H' X] [IsManifold I' ∞ X]
  [RiemannianBundle (fun y : X ↦ TangentSpace I' y)]
  [IsContMDiffRiemannianBundle I' ∞ E (fun y : X ↦ TangentSpace I' y)]
  {hE : finrank ℝ E = 4} {hn : (∞ : ℕ∞ω) ≠ 0} {hdim : finrank ℝ ℂ = finrank ℝ E - finrank ℝ ℂ}
  {J : SmoothAlmostComplexStructure I' X} {f : SmoothEmbedding 𝓘(ℝ, ℂ) I' ∞ S X}
  {hJ : ∀ x, MapsTo (J (f x)) (f.isImmersion.tangentRange x hn) (f.isImmersion.tangentRange x hn)}

/-- The complex structure `J_N` on the normal bundle of `f`. -/
local notation "JN" => (f.normalComplexStructure hn J hdim hJ)

/-- The normal Cauchy–Riemann operator of `f`. -/
local notation "DN" => (f.normalCauchyRiemannOperator ℂ hn (ofComplexManifold ℂ S) J hdim hJ)

/-- **Normal multisections at a nondegenerate square-zero torus are zero.** Let `T` be a framed
pseudoholomorphic torus in a four-manifold `X`, not necessarily closed, which is nondegenerate on
all finite covers, and let `f : S → X` be a pseudoholomorphic embedding of a closed connected
Riemann surface with the same image as `T`. Let `A` be a finite bundle atlas of the complex normal
line `N` of `f`, and `ν i`, `μ i` coefficients of the normal operator `D_N` in the charts of `A`
making the bundle charts a normal model atlas. Then the only normal multisection of `N` of degree
`m` is `m` times the zero section. -/
theorem IsNondegenerateOnCovers.eq_replicate_zero_of_range_eq
    {T : NormallyFramedTorus J hE} (hT : T.IsNondegenerateOnCovers)
    (hf : IsPseudoholomorphic (ofComplexManifold ℂ S) J f)
    (hr : range f = range T.toSmoothEmbedding)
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
    {m : ℕ} {R : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      ∀ x, Multiset ((JN).Fiber x)}
    (hR : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      A.IsNormalMultisection ν μ m R) (x : S) :
    R x = Multiset.replicate m 0 := by
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  -- The normal line has degree zero, since the frame of `T` gives a section without zeros.
  have hdeg : firstChernClass ℂ (JN).Fiber = 0 := by
    obtain ⟨φ, hcomp, -⟩ := SmoothEmbedding.exists_diffeomorph_isPseudoholomorphic_of_range_eq
      hn T.isPseudoholomorphic hf hr.symm
    obtain ⟨e, he, hrel⟩ := SmoothEmbedding.exists_contMDiff_normalMap_fiberEquiv_eq (P := ℂ)
      hn φ hcomp hdim T.mapsTo_tangentRange hJ T.contMDiff_frame
    exact firstChernClass_eq_zero_of_forall_ne_zero (finrank_self ℂ) he.continuous
      fun y h₀ ↦ T.frame_ne_zero (φ y) <| (ContinuousLinearEquiv.map_eq_zero_iff _).1 <|
        (hrel y).symm.trans (by rw [h₀, map_zero, map_zero])
  refine f.eq_replicate_zero_of_evalFundamentalClass_nonpos J hn hdim hJ hf A h hZ
    (by simp [hdeg]) hR (fun C _ _ _ _ _ _ φ hφ hcov _ σ hσ hσ0 ↦ ?_) x
  -- The fibres of a covering of `S` by a compact surface are compact and discrete.
  have hfin : (φ ⁻¹' {x}).Finite :=
    (isClosed_singleton.preimage φ.contMDiff.continuous).isCompact.finite
      (isDiscrete_iff_discreteTopology.2 (hcov x).discreteTopology_fiber)
  exact hT.eq_zero_of_range_eq hf hr hn hdim hJ hφ hcov hfin hσ hσ0

end Confinement

end TauCeti.NormallyFramedTorus
