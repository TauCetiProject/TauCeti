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
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.Surjective
import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.EulerClass
import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.NormalBundle.Adjunction

/-!
# Automatic regularity of embedded pseudoholomorphic curves in four-manifolds

Let `f : S → X` be a smooth pseudoholomorphic embedding of a closed connected Riemann surface
into a manifold of real dimension four with a smooth almost complex structure `J`. Its complex
normal bundle `N` is then a complex line bundle, and the normal Cauchy–Riemann operator `D_N` of
`f` (`TauCeti.SmoothEmbedding.normalCauchyRiemannOperator`) is a smooth real Cauchy–Riemann
operator on it, realized as `W^{1,p}(S, N) → Lᵖ(S, Λ^{0,1} ⊗ N)`, `1 < p < ∞`. The vanishing
theorem for line bundles decides from the normal Chern number `c₁(N)[S]` alone, whatever `J`,
whether `D_N` is onto or injective:

* if `c₁(N)[S] + χ(S) > 0`, the realization is onto, so `f` is regular
  (`TauCeti.SmoothEmbedding.`
  `sobolevL_normalCauchyRiemannOperator_surjective_of_evalFundamentalClass_add_eulerChar_pos`).
  By the adjunction identity `⟨c₁(TX, J), f_*[S]⟩ = χ(S) + c₁(N)[S]`
  (`TauCeti.SmoothEmbedding.evalFundamentalClass_firstChernClass_eq_eulerChar_add_normal`), this
  is the condition `⟨c₁(TX, J), f_*[S]⟩ > 0` of automatic regularity
  (`TauCeti.SmoothEmbedding.`
  `sobolevL_normalCauchyRiemannOperator_surjective_of_evalFundamentalClass_pos`), met for instance
  by a line of the complex projective plane, where it is `3`;
* if `c₁(N)[S] < 0`, every `C¹` section `ν` of `N` with `D_N ν = 0` vanishes
  (`TauCeti.SmoothEmbedding.`
  `eq_zero_of_normalCauchyRiemannOperator_eq_zero_of_evalFundamentalClass_neg`);
* an embedded sphere with `c₁(N)[S] = -1`, such as an exceptional sphere, satisfies both, so its
  normal operator is an isomorphism and the curve is rigid: its incidence sign without point
  constraints is nonzero
  (`TauCeti.SmoothEmbedding.normalIncidenceSign_ne_zero_of_evalFundamentalClass_eq_neg_one`). When
  the Nijenhuis tensor of `J` vanishes along the curve, that sign is therefore `1`
  (`TauCeti.SmoothEmbedding.normalIncidenceSign_eq_one_of_ne_zero`).

The normal Chern number is written, as in
`TauCeti.EmbeddedPseudoholomorphicCurve.normalChernNumber`, as the first Chern class of
`(N, J_N)` evaluated on the fundamental class of `S` for its complex orientation.

## References

* H. Hofer, V. Lizan, J.-C. Sikorav, *On genericity for holomorphic curves in four-dimensional
  almost-complex manifolds*, J. Geom. Anal. 7 (1997), 149–159.
* D. McDuff, D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition, AMS
  Colloquium Publications 52 (2012), Theorem C.1.10 (iii) and Lemma 3.3.3.
* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*, J. Differential Geom.
  44 (1996), 818–893.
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

variable [RiemannianBundle (fun y : X ↦ TangentSpace I' y)]
  [IsContMDiffRiemannianBundle I' ∞ V (fun y : X ↦ TangentSpace I' y)]

/-- **Automatic regularity of embedded curves.** For a pseudoholomorphic embedding `f` of a closed
connected Riemann surface `S` with complex normal line bundle `N`, if `c₁(N)[S] + χ(S) > 0`, the
realization `W^{1,p}(S, N) → Lᵖ(S, Λ^{0,1} ⊗ N)`, `1 < p < ∞`, of the normal Cauchy–Riemann
operator of `f`, on any finite bundle atlas of `N`, is onto. -/
theorem sobolevL_normalCauchyRiemannOperator_surjective_of_evalFundamentalClass_add_eulerChar_pos
    (hf : IsPseudoholomorphic (ofComplexManifold ℂ S) J f)
    (A : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      FiniteBundleAtlas ℂ S ℂ (JN).Fiber)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤)
    (hpos : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      0 < ((complexHomologicalOrientation S).evalFundamentalClass Complex.finrank_real_complex
        (ModuleCat.of ℤ (ULift.{0} ℤ)) (ContinuousMap.id S) (firstChernClass ℂ (JN).Fiber)).down +
        eulerChar S) :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    letI := VectorBundle.restrictScalars ℝ ℂ ℂ (JN).Fiber
    haveI := hNs
    Function.Surjective
      ((isRealCauchyRiemannOperator_normalCauchyRiemannOperator (f := f) (hn := hn) P ℂ
        (by simp) hdim hf :
          IsRealCauchyRiemannOperator ℂ (ofComplexManifold ℂ S)
            (f.normalCauchyRiemannOperator P hn (ofComplexManifold ℂ S) J hdim hJ)).sobolevL A
        (f.contMDiffCovariantDerivativeOn_normalCauchyRiemannOperator J hn hdim hJ hf)
        volume p) := by
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  let := VectorBundle.restrictScalars ℝ ℂ ℂ (JN).Fiber
  have := hNs
  rw [firstChernClass_eq_lineFirstChernClass (finrank_self ℂ), lineFirstChernClass_def] at hpos
  exact IsRealCauchyRiemannOperator.sobolevL_surjective_of_evalFundamentalClass_add_eulerChar_pos
    A _ _ hp hp_top hpos

/-- **Automatic regularity of embedded curves, in terms of the class.** For a pseudoholomorphic
embedding `f` of a closed connected Riemann surface `S` into a Hausdorff σ-compact almost complex
four-manifold `X`, if `⟨c₁(TX, J), f_*[S]⟩ > 0`, the realization
`W^{1,p}(S, N) → Lᵖ(S, Λ^{0,1} ⊗ N)`, `1 < p < ∞`, of the normal Cauchy–Riemann operator of `f`, on
any finite bundle atlas of its normal bundle `N`, is onto. By the adjunction identity
`⟨c₁(TX, J), f_*[S]⟩ = χ(S) + c₁(N)[S]` this is the condition `c₁(N)[S] + χ(S) > 0` of
`TauCeti.SmoothEmbedding.`
`sobolevL_normalCauchyRiemannOperator_surjective_of_evalFundamentalClass_add_eulerChar_pos`. -/
theorem sobolevL_normalCauchyRiemannOperator_surjective_of_evalFundamentalClass_pos [T2Space X]
    [SigmaCompactSpace X] (G' : Type) [NormedAddCommGroup G'] [NormedSpace ℂ G']
    [FiniteDimensional ℂ G'] [Fact (finrank ℝ V = 2 * finrank ℂ G')]
    (hf : IsPseudoholomorphic (ofComplexManifold ℂ S) J f)
    (A : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      FiniteBundleAtlas ℂ S ℂ (JN).Fiber)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤)
    (hpos : 0 < ((complexHomologicalOrientation S).evalFundamentalClass Complex.finrank_real_complex
        (ModuleCat.of ℤ (ULift.{0} ℤ)) ⟨f, f.contMDiff.continuous⟩
        (firstChernClass G' (J.toContMDiff ⊤).toContinuousComplexStructure.Fiber)).down) :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    letI := VectorBundle.restrictScalars ℝ ℂ ℂ (JN).Fiber
    haveI := hNs
    Function.Surjective
      ((isRealCauchyRiemannOperator_normalCauchyRiemannOperator (f := f) (hn := hn) P ℂ
        (by simp) hdim hf :
          IsRealCauchyRiemannOperator ℂ (ofComplexManifold ℂ S)
            (f.normalCauchyRiemannOperator P hn (ofComplexManifold ℂ S) J hdim hJ)).sobolevL A
        (f.contMDiffCovariantDerivativeOn_normalCauchyRiemannOperator J hn hdim hJ hf)
        volume p) := by
  have h := f.evalFundamentalClass_firstChernClass_eq_eulerChar_add_normal hn hdim hf
    Complex.finrank_real_complex ℂ G' (k' := ⊤)
  rw [toHomologicalOrientation_orientation_ofComplexManifold] at h
  exact sobolevL_normalCauchyRiemannOperator_surjective_of_evalFundamentalClass_add_eulerChar_pos
    f J hn hdim hJ hf A hp hp_top (by rw [add_comm]; exact h ▸ hpos)

/-- **The normal operator has no kernel in negative degree.** For a pseudoholomorphic embedding `f`
of a closed connected Riemann surface `S` with complex normal line bundle `N`, if `c₁(N)[S] < 0`,
every `C¹` section `ν` of `N` with `D_N ν = 0` vanishes: a nonzero one would have finitely many
zeros, of positive orders adding up to `c₁(N)[S]`. -/
theorem eq_zero_of_normalCauchyRiemannOperator_eq_zero_of_evalFundamentalClass_neg
    (hf : IsPseudoholomorphic (ofComplexManifold ℂ S) J f)
    (hneg : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      ((complexHomologicalOrientation S).evalFundamentalClass Complex.finrank_real_complex
        (ModuleCat.of ℤ (ULift.{0} ℤ)) (ContinuousMap.id S) (firstChernClass ℂ (JN).Fiber)).down <
        0)
    {ν : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      Π x, (JN).Fiber x}
    (hν : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      letI := VectorBundle.restrictScalars ℝ ℂ ℂ (JN).Fiber
      ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 1 fun x ↦ TotalSpace.mk' ℂ x (ν x))
    (hν0 : f.normalCauchyRiemannOperator P hn (ofComplexManifold ℂ S) J hdim hJ ν = 0) :
    ν = 0 := by
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  let := VectorBundle.restrictScalars ℝ ℂ ℂ (JN).Fiber
  have := hNs
  rw [firstChernClass_eq_lineFirstChernClass (finrank_self ℂ), lineFirstChernClass_def] at hneg
  exact IsRealCauchyRiemannOperator.eq_zero_of_evalFundamentalClass_complexEulerClass_neg
    (isRealCauchyRiemannOperator_normalCauchyRiemannOperator (f := f) (hn := hn) P ℂ
      (by simp) hdim hf)
    (f.contMDiffCovariantDerivativeOn_normalCauchyRiemannOperator J hn hdim hJ hf) hneg hν hν0

/-- **Embedded spheres of normal Chern number `-1` are rigid.** For a pseudoholomorphic embedding
`f` of a closed connected Riemann surface `S` with `χ(S) = 2`, a sphere, whose complex normal line
bundle `N` has `c₁(N)[S] = -1`, such as an exceptional sphere, the normal operator is an
isomorphism: it is onto since `c₁(N)[S] + χ(S) = 1 > 0`, and injective since `c₁(N)[S] < 0`. So
the incidence sign of `f` without point constraints is nonzero. -/
theorem normalIncidenceSign_ne_zero_of_evalFundamentalClass_eq_neg_one
    (hf : IsPseudoholomorphic (ofComplexManifold ℂ S) J f)
    (hc : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      ((complexHomologicalOrientation S).evalFundamentalClass Complex.finrank_real_complex
        (ModuleCat.of ℤ (ULift.{0} ℤ)) (ContinuousMap.id S) (firstChernClass ℂ (JN).Fiber)).down =
        -1)
    (hχ : eulerChar S = 2) {ι : Type*} [IsEmpty ι] (x : ι → S) :
    f.normalIncidenceSign P ℂ J hn hdim hJ hf x ≠ 0 := by
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  let := VectorBundle.restrictScalars ℝ ℂ ℂ (JN).Fiber
  have := hNs
  have : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
  have hD := isRealCauchyRiemannOperator_normalCauchyRiemannOperator (f := f) (hn := hn) P ℂ
    (by simp) hdim hf
  have hDs := f.contMDiffCovariantDerivativeOn_normalCauchyRiemannOperator (G := ℂ) J hn hdim hJ hf
  let A : FiniteBundleAtlas ℂ S ℂ (JN).Fiber := Classical.choice FiniteBundleAtlas.nonempty
  have hc4 : SobolevSection.HasContinuousRepresentatives A volume 4 1 :=
    SobolevSection.HasContinuousRepresentatives.of_two_lt_mul (by norm_num)
  have hsurj :=
    sobolevL_normalCauchyRiemannOperator_surjective_of_evalFundamentalClass_add_eulerChar_pos
      f J hn hdim hJ hf A (p := 4) (by norm_num) (by norm_num) (by rw [hc, hχ]; norm_num)
  rw [firstChernClass_eq_lineFirstChernClass (finrank_self ℂ), lineFirstChernClass_def] at hc
  rw [normalIncidenceSign_eq f J hn hdim hJ hf x A (by norm_num) (by norm_num) hc4, Ne,
    IsRealCauchyRiemannOperator.incidenceSign_eq_zero_iff, not_not]
  -- Without points, the incidence operator is the realization of `D_N` itself.
  exact ⟨IsRealCauchyRiemannOperator.sobolevLIncidence_injective A hD hDs hc (by norm_num) hc4
      isEmptyElim (by simp),
    (IsRealCauchyRiemannOperator.sobolevLIncidence_surjective_iff A hD hDs (by norm_num) hc4 x).2
      ⟨hsurj, fun _ ↦ ⟨0, Subsingleton.elim _ _⟩⟩⟩

end TauCeti.SmoothEmbedding
