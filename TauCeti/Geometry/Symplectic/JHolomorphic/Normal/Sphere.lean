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
import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.NormalBundle.Adjunction

/-!
# Regularity of embedded pseudoholomorphic spheres through points

Let `f : S → X` be a smooth pseudoholomorphic embedding of a closed connected Riemann surface with
`χ(S) = 2`, a sphere, into a manifold of real dimension four with a smooth almost complex
structure `J`. Its complex normal bundle `N` is a complex line bundle of degree
`d = c₁(N)[S]`, the self-intersection number of the embedded sphere, and the normal
Cauchy–Riemann operator `D_N` of `f` (`TauCeti.SmoothEmbedding.normalCauchyRiemannOperator`) is
a smooth real Cauchy–Riemann operator on it, realized as `W^{1,p}(S, N) → Lᵖ(S, Λ^{0,1} ⊗ N)`,
`1 < p < ∞`. For `d ≥ -1` this operator is onto whatever `J`
(`TauCeti.SmoothEmbedding.`
`sobolevL_normalCauchyRiemannOperator_surjective_of_evalFundamentalClass_add_eulerChar_pos`). This
file shows that it stays onto when the curve is constrained to pass through up to `d + 1` of its
points, and that at exactly `d + 1` points the constrained problem is an isomorphism. Everything
rests on the Riemann–Roch formula, by which `D_N` has index `χ(S) + 2 d` whenever `χ(S) ≠ 0`
(`TauCeti.SmoothEmbedding.`
`index_sobolevL_normalCauchyRiemannOperator_eq_of_eulerChar_ne_zero`), that is `2 (d + 1)` on the
sphere, and on the zero count, by which a nonzero section in the kernel of `D_N` vanishes at at
most `d` points.

* **The kernel.** For `d ≥ -1` the kernel of `D_N`, the space of infinitesimal deformations of
  `f` as a pseudoholomorphic curve, has real dimension `2 (d + 1)`
  (`TauCeti.SmoothEmbedding.`
  `finrank_ker_sobolevL_normalCauchyRiemannOperator_eq_of_eulerChar_eq_two`), and every normal
  vector at a point is the value there of a smooth section in it as soon as `d ≥ 0`
  (`TauCeti.SmoothEmbedding.exists_contMDiff_normalCauchyRiemannOperator_eq_zero_apply_eq`): a
  solution of `D_N ν = η` can then be corrected by a kernel section to vanish at a given point.
* **Point constraints.** At at most `d + 1` distinct points `x i`, the incidence operator
  `ν ↦ (D_N ν, (ν (x i))ᵢ)`, the linearization of asking a pseudoholomorphic curve near `f` to
  pass through the points `f (x i)`, is onto
  (`TauCeti.SmoothEmbedding.`
  `sobolevLIncidence_normalCauchyRiemannOperator_surjective_of_eulerChar_eq_two`); at exactly
  `d + 1` distinct points it is bijective
  (`TauCeti.SmoothEmbedding.`
  `sobolevLIncidence_normalCauchyRiemannOperator_bijective_of_eulerChar_eq_two`), since the index
  `2 (d + 1)` is the real dimension of the `d + 1` fibres. For `d = 0`, a sphere of square zero,
  evaluation at one point identifies the two-dimensional kernel with the normal fibre there.
* **The incidence sign.** So the incidence sign of `f` through `d + 1` distinct points
  (`TauCeti.SmoothEmbedding.normalIncidenceSign`) is nonzero
  (`TauCeti.SmoothEmbedding.normalIncidenceSign_ne_zero_of_eulerChar_eq_two`), and it is `1`
  when the Nijenhuis tensor of `J` vanishes along the curve
  (`TauCeti.SmoothEmbedding.normalIncidenceSign_eq_one_of_ne_zero`). With `d = -1` and no points
  this says that an exceptional sphere is rigid. By the adjunction identity
  `⟨c₁(TX, J), f_*[S]⟩ = χ(S) + d = d + 2`
  (`TauCeti.SmoothEmbedding.evalFundamentalClass_firstChernClass_eq_eulerChar_add_normal`), the
  number of points is `⟨c₁(TX, J), f_*[S]⟩ - 1`
  (`TauCeti.SmoothEmbedding.normalIncidenceSign_ne_zero_of_evalFundamentalClass_firstChernClass`):
  one point for a sphere with `c₁ = 2`, such as a fibre `S² × {pt}` of `S² × S²`, and two points
  for a line of the complex projective plane, with `c₁ = 3`.

## References

* H. Hofer, V. Lizan, J.-C. Sikorav, *On genericity for holomorphic curves in four-dimensional
  almost-complex manifolds*, J. Geom. Anal. 7 (1997), 149–159.
* D. McDuff, D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition, AMS
  Colloquium Publications 52 (2012), Theorem C.1.10 and Lemma 3.3.3.
-/

public section

noncomputable section

open Bundle Function Set Module MeasureTheory TauCeti.SmoothAlmostComplexStructure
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
private theorem evalFundamentalClass_complexEulerClass_normal :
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

/-- **The deformations of an embedded sphere.** For a pseudoholomorphic embedding `f` of a closed
connected Riemann surface `S` with `χ(S) = 2` whose complex normal bundle `N` has degree
`c₁(N)[S] ≥ -1`, the kernel of the realization `W^{1,p}(S, N) → Lᵖ(S, Λ^{0,1} ⊗ N)`,
`1 < p < ∞`, of the normal Cauchy–Riemann operator of `f` has real dimension `2 (c₁(N)[S] + 1)`.
-/
theorem finrank_ker_sobolevL_normalCauchyRiemannOperator_eq_of_eulerChar_eq_two
    (hf : IsPseudoholomorphic (ofComplexManifold ℂ S) J f) (hχ : eulerChar S = 2)
    (A : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      FiniteBundleAtlas ℂ S ℂ (JN).Fiber)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤)
    (hd : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      (-1 : ℤ) ≤
        ((complexHomologicalOrientation S).evalFundamentalClass Complex.finrank_real_complex
          (ModuleCat.of ℤ (ULift.{0} ℤ)) (ContinuousMap.id S)
          (firstChernClass ℂ (JN).Fiber)).down) :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    letI := VectorBundle.restrictScalars ℝ ℂ ℂ (JN).Fiber
    haveI := hNs
    (finrank ℝ ((isRealCauchyRiemannOperator_normalCauchyRiemannOperator (f := f) (hn := hn) P ℂ
        (by simp) hdim hf :
          IsRealCauchyRiemannOperator ℂ (ofComplexManifold ℂ S)
            (f.normalCauchyRiemannOperator P hn (ofComplexManifold ℂ S) J hdim hJ)).sobolevL A
        (f.contMDiffCovariantDerivativeOn_normalCauchyRiemannOperator J hn hdim hJ hf)
        volume p).ker : ℤ) =
      2 * (((complexHomologicalOrientation S).evalFundamentalClass Complex.finrank_real_complex
        (ModuleCat.of ℤ (ULift.{0} ℤ)) (ContinuousMap.id S)
        (firstChernClass ℂ (JN).Fiber)).down + 1) := by
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  let := VectorBundle.restrictScalars ℝ ℂ ℂ (JN).Fiber
  have := hNs
  exact IsRealCauchyRiemannOperator.finrank_ker_sobolevL_eq_of_le_index A _ _
    (evalFundamentalClass_complexEulerClass_normal f J hn hdim hJ) hp hd
    ((index_sobolevL_normalCauchyRiemannOperator_eq_of_eulerChar_ne_zero f J hn hdim hJ hf
      (by rw [hχ]; norm_num) A hp hp_top).trans (by rw [hχ]; ring)).ge

/-- **Point constraints on an embedded sphere are transverse.** For a pseudoholomorphic embedding
`f` of a closed connected Riemann surface `S` with `χ(S) = 2` and complex normal bundle `N`, at at
most `c₁(N)[S] + 1` distinct points `x i` the incidence operator `ν ↦ (D_N ν, (ν (x i))ᵢ)` of the
realization `W^{1,p}(S, N) → Lᵖ(S, Λ^{0,1} ⊗ N)`, `1 < p < ∞`, of the normal Cauchy–Riemann
operator, at an exponent where Sobolev sections have continuous representatives, is onto. -/
theorem sobolevLIncidence_normalCauchyRiemannOperator_surjective_of_eulerChar_eq_two
    (hf : IsPseudoholomorphic (ofComplexManifold ℂ S) J f) (hχ : eulerChar S = 2)
    (A : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      FiniteBundleAtlas ℂ S ℂ (JN).Fiber)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤)
    (hc : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      letI := VectorBundle.restrictScalars ℝ ℂ ℂ (JN).Fiber
      SobolevSection.HasContinuousRepresentatives A volume p 1)
    {ι : Type*} [Finite ι] {x : ι → S} (hx : Injective x)
    (hcard : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      (Nat.card ι : ℤ) ≤
        ((complexHomologicalOrientation S).evalFundamentalClass Complex.finrank_real_complex
          (ModuleCat.of ℤ (ULift.{0} ℤ)) (ContinuousMap.id S)
          (firstChernClass ℂ (JN).Fiber)).down + 1) :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    letI := VectorBundle.restrictScalars ℝ ℂ ℂ (JN).Fiber
    haveI := hNs
    Surjective (IsRealCauchyRiemannOperator.sobolevLIncidence A
      (isRealCauchyRiemannOperator_normalCauchyRiemannOperator (f := f) (hn := hn) P ℂ
        (by simp) hdim hf :
          IsRealCauchyRiemannOperator ℂ (ofComplexManifold ℂ S)
            (f.normalCauchyRiemannOperator P hn (ofComplexManifold ℂ S) J hdim hJ))
      (f.contMDiffCovariantDerivativeOn_normalCauchyRiemannOperator J hn hdim hJ hf) hc x) := by
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  let := VectorBundle.restrictScalars ℝ ℂ ℂ (JN).Fiber
  have := hNs
  exact IsRealCauchyRiemannOperator.sobolevLIncidence_surjective_of_le_index A _ _
    (evalFundamentalClass_complexEulerClass_normal f J hn hdim hJ) hp hp_top hc hx hcard
    ((index_sobolevL_normalCauchyRiemannOperator_eq_of_eulerChar_ne_zero f J hn hdim hJ hf
      (by rw [hχ]; norm_num) A hp hp_top).trans (by rw [hχ]; ring)).ge

/-- **The incidence operator of an embedded sphere at `c₁(N)[S] + 1` points is an isomorphism.**
For a pseudoholomorphic embedding `f` of a closed connected Riemann surface `S` with `χ(S) = 2` and
complex normal bundle `N`, at exactly `c₁(N)[S] + 1` distinct points `x i` the incidence operator
`ν ↦ (D_N ν, (ν (x i))ᵢ)` of the realization `W^{1,p}(S, N) → Lᵖ(S, Λ^{0,1} ⊗ N)`, `1 < p < ∞`,
of the normal Cauchy–Riemann operator, at an exponent where Sobolev sections have continuous
representatives, is bijective. -/
theorem sobolevLIncidence_normalCauchyRiemannOperator_bijective_of_eulerChar_eq_two
    (hf : IsPseudoholomorphic (ofComplexManifold ℂ S) J f) (hχ : eulerChar S = 2)
    (A : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      FiniteBundleAtlas ℂ S ℂ (JN).Fiber)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤)
    (hc : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      letI := VectorBundle.restrictScalars ℝ ℂ ℂ (JN).Fiber
      SobolevSection.HasContinuousRepresentatives A volume p 1)
    {ι : Type*} [Finite ι] {x : ι → S} (hx : Injective x)
    (hcard : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      (Nat.card ι : ℤ) =
        ((complexHomologicalOrientation S).evalFundamentalClass Complex.finrank_real_complex
          (ModuleCat.of ℤ (ULift.{0} ℤ)) (ContinuousMap.id S)
          (firstChernClass ℂ (JN).Fiber)).down + 1) :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    letI := VectorBundle.restrictScalars ℝ ℂ ℂ (JN).Fiber
    haveI := hNs
    Bijective (IsRealCauchyRiemannOperator.sobolevLIncidence A
      (isRealCauchyRiemannOperator_normalCauchyRiemannOperator (f := f) (hn := hn) P ℂ
        (by simp) hdim hf :
          IsRealCauchyRiemannOperator ℂ (ofComplexManifold ℂ S)
            (f.normalCauchyRiemannOperator P hn (ofComplexManifold ℂ S) J hdim hJ))
      (f.contMDiffCovariantDerivativeOn_normalCauchyRiemannOperator J hn hdim hJ hf) hc x) := by
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  let := VectorBundle.restrictScalars ℝ ℂ ℂ (JN).Fiber
  have := hNs
  exact IsRealCauchyRiemannOperator.sobolevLIncidence_bijective_of_le_index A _ _
    (evalFundamentalClass_complexEulerClass_normal f J hn hdim hJ) hp hp_top hc hx hcard
    ((index_sobolevL_normalCauchyRiemannOperator_eq_of_eulerChar_ne_zero f J hn hdim hJ hf
      (by rw [hχ]; norm_num) A hp hp_top).trans (by rw [hχ]; ring)).ge

/-- **Embedded spheres through `c₁(N)[S] + 1` points are regular.** For a pseudoholomorphic
embedding `f` of a closed connected Riemann surface `S` with `χ(S) = 2` and complex normal bundle
`N`, the incidence sign of `f` through `c₁(N)[S] + 1` distinct points is nonzero. With
`c₁(N)[S] = -1` and no points, as for an exceptional sphere, this says that the normal operator is
an isomorphism. -/
theorem normalIncidenceSign_ne_zero_of_eulerChar_eq_two
    (hf : IsPseudoholomorphic (ofComplexManifold ℂ S) J f) (hχ : eulerChar S = 2)
    {ι : Type*} [Finite ι] {x : ι → S} (hx : Injective x)
    (hcard : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      (Nat.card ι : ℤ) =
        ((complexHomologicalOrientation S).evalFundamentalClass Complex.finrank_real_complex
          (ModuleCat.of ℤ (ULift.{0} ℤ)) (ContinuousMap.id S)
          (firstChernClass ℂ (JN).Fiber)).down + 1) :
    f.normalIncidenceSign P ℂ J hn hdim hJ hf x ≠ 0 := by
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  let := VectorBundle.restrictScalars ℝ ℂ ℂ (JN).Fiber
  have := hNs
  have : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
  let A : FiniteBundleAtlas ℂ S ℂ (JN).Fiber := Classical.choice FiniteBundleAtlas.nonempty
  have hc4 : SobolevSection.HasContinuousRepresentatives A volume 4 1 :=
    SobolevSection.HasContinuousRepresentatives.of_two_lt_mul (by norm_num)
  rw [normalIncidenceSign_eq f J hn hdim hJ hf x A (by norm_num) (by norm_num) hc4, Ne,
    IsRealCauchyRiemannOperator.incidenceSign_eq_zero_iff, not_not]
  exact sobolevLIncidence_normalCauchyRiemannOperator_bijective_of_eulerChar_eq_two f J hn hdim hJ
    hf hχ A (by norm_num) (by norm_num) hc4 hx hcard

/-- **Embedded spheres through `⟨c₁(TX, J), f_*[S]⟩ - 1` points are regular.** For a
pseudoholomorphic embedding `f` of a closed connected Riemann surface `S` with `χ(S) = 2` into a
Hausdorff σ-compact almost complex four-manifold `X`, the incidence sign of `f` through
`⟨c₁(TX, J), f_*[S]⟩ - 1` distinct points is nonzero: one point for a sphere with `c₁ = 2`, two for
a line of the complex projective plane. By the adjunction identity
`⟨c₁(TX, J), f_*[S]⟩ = χ(S) + c₁(N)[S]` this is the number of points of
`TauCeti.SmoothEmbedding.normalIncidenceSign_ne_zero_of_eulerChar_eq_two`. -/
theorem normalIncidenceSign_ne_zero_of_evalFundamentalClass_firstChernClass [T2Space X]
    [SigmaCompactSpace X] (G' : Type) [NormedAddCommGroup G'] [NormedSpace ℂ G']
    [FiniteDimensional ℂ G'] [Fact (finrank ℝ V = 2 * finrank ℂ G')]
    (hf : IsPseudoholomorphic (ofComplexManifold ℂ S) J f) (hχ : eulerChar S = 2)
    {ι : Type*} [Finite ι] {x : ι → S} (hx : Injective x)
    (hcard : (Nat.card ι : ℤ) + 1 =
      ((complexHomologicalOrientation S).evalFundamentalClass Complex.finrank_real_complex
        (ModuleCat.of ℤ (ULift.{0} ℤ)) ⟨f, f.contMDiff.continuous⟩
        (firstChernClass G' (J.toContMDiff ⊤).toContinuousComplexStructure.Fiber)).down) :
    f.normalIncidenceSign P ℂ J hn hdim hJ hf x ≠ 0 := by
  have h := f.evalFundamentalClass_firstChernClass_eq_eulerChar_add_normal hn hdim hf
    Complex.finrank_real_complex ℂ G' (k' := ⊤)
  rw [toHomologicalOrientation_orientation_ofComplexManifold, hχ] at h
  exact normalIncidenceSign_ne_zero_of_eulerChar_eq_two f J hn hdim hJ hf hχ hx (by omega)

/-- **Prescribing a normal vector at a point.** For a pseudoholomorphic embedding `f` of a closed
connected Riemann surface `S` with `χ(S) = 2` whose complex normal bundle `N` has degree
`c₁(N)[S] ≥ 0`, every normal vector `v` at a point `y` is the value at `y` of a smooth section `ν`
of `N` with `D_N ν = 0`. So a solution of `D_N ν = η` can be corrected by such a section to vanish
at `y`. -/
theorem exists_contMDiff_normalCauchyRiemannOperator_eq_zero_apply_eq
    (hf : IsPseudoholomorphic (ofComplexManifold ℂ S) J f) (hχ : eulerChar S = 2)
    (hd : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      0 ≤ ((complexHomologicalOrientation S).evalFundamentalClass Complex.finrank_real_complex
        (ModuleCat.of ℤ (ULift.{0} ℤ)) (ContinuousMap.id S) (firstChernClass ℂ (JN).Fiber)).down)
    (y : S)
    (v : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      (JN).Fiber y) :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    letI := VectorBundle.restrictScalars ℝ ℂ ℂ (JN).Fiber
    ∃ ν : Π x, (JN).Fiber x,
      ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞ (fun x ↦ TotalSpace.mk' ℂ x (ν x)) ∧
      f.normalCauchyRiemannOperator P hn (ofComplexManifold ℂ S) J hdim hJ ν = 0 ∧ ν y = v := by
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  let := VectorBundle.restrictScalars ℝ ℂ ℂ (JN).Fiber
  have := hNs
  have : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
  let A : FiniteBundleAtlas ℂ S ℂ (JN).Fiber := Classical.choice FiniteBundleAtlas.nonempty
  obtain ⟨ν, hν, hDν, hνy⟩ := IsRealCauchyRiemannOperator.exists_contMDiff_apply_eq_of_le_index
    (p := 4) A
    (isRealCauchyRiemannOperator_normalCauchyRiemannOperator (f := f) (hn := hn) P ℂ (by simp) hdim
      hf) (f.contMDiffCovariantDerivativeOn_normalCauchyRiemannOperator J hn hdim hJ hf)
    (evalFundamentalClass_complexEulerClass_normal f J hn hdim hJ) (by norm_num) hd
    ((index_sobolevL_normalCauchyRiemannOperator_eq_of_eulerChar_ne_zero f J hn hdim hJ hf
      (by rw [hχ]; norm_num) A (p := 4) (by norm_num) (by norm_num)).trans
        (by rw [hχ]; ring)).ge y v
  exact ⟨ν, hν, funext hDν, hνy⟩

end TauCeti.SmoothEmbedding
