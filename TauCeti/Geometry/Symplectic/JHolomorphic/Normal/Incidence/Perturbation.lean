/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Index
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Topology
import TauCeti.Geometry.Manifold.VectorBundle.ComplexStructure
import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.ZeroCount
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.Incidence.Perturbation
import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.StructureChange
import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.ZerothOrder.ZeroOneForm

/-!
# Perturbing `J` to make a normal incidence operator regular

Let `f : S → X` be a pseudoholomorphic embedding of a closed connected Riemann surface for an almost
complex structure `J` compatible with a two-form `σ`, whose normal bundle `N` is a complex line
bundle, and let `x i` be finitely many distinct points of `S`. The incidence operator of `f`,
`T = (D_N, ev)`, consists of the normal Cauchy–Riemann operator and the evaluation at the points. It
need not have maximal rank. This file shows that a small change of `J` near the curve, which keeps
the curve pseudoholomorphic, gives it maximal rank.

* In every `C^∞` neighbourhood of `J` there is a compatible structure `J'`, equal to `J` on the
  curve and off a given neighbourhood of it, for which the incidence operator of `f` is injective or
  onto (`TauCeti.SmoothEmbedding.`
  `exists_compatible_mem_nhds_sobolevLIncidence_injective_or_surjective`).
* If moreover `χ(S) + 2 c₁(N)[S]` is twice the number of the points, which is necessary, then the
  incidence sign of `f` for `J'` through the points is nonzero
  (`TauCeti.SmoothEmbedding.exists_compatible_mem_nhds_normalIncidenceSign_ne_zero`).

There is no condition on the sign of `χ(S) + c₁(N)[S]`; when it is positive, `D_N` itself is onto
for every `J`
(`TauCeti.SmoothEmbedding.`
`sobolevL_normalCauchyRiemannOperator_surjective_of_evalFundamentalClass_add_eulerChar_pos`).

**Proof.** Suppose that `T` is neither injective nor onto, and let `s ≠ 0` be a smooth solution of
`D_N s = 0` vanishing at the points. It has finitely many zeros, so there is a `(0,1)`-form `α` with
`(|s|² α, 0)` outside the range of `T`
(`TauCeti.IsRealCauchyRiemannOperator.exists_smul_notMem_range_sobolevLIncidence`). There is a
family `J' t` of compatible structures with normal operators `D_N + t ⟪s, ·⟫ α`
(`TauCeti.SmoothEmbedding.`
`exists_continuousOn_compatible_normalCauchyRiemannOperator_eq_add`), and the nullity of `T` drops
for small `t ≠ 0`. After finitely many steps `T` is injective or onto.

The operators for `J` and `J' t` act on the same bundle, because the complex structure of `N`
depends only on `J` along the curve (`TauCeti.SmoothEmbedding.normalComplexStructure_congr`).

## References

* D. McDuff, D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition, AMS
  Colloquium Publications 52 (2012), Section 3.2.
* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*, J. Differential Geom.
  44 (1996), 818–893.
-/

public section

noncomputable section

open Bundle Set Module MeasureTheory Filter Function TopologicalSpace
  TauCeti.SmoothAlmostComplexStructure
open scoped Manifold ContDiff ENNReal Topology TauCeti.ComplexManifold

namespace TauCeti.SmoothEmbedding

open IsRealCauchyRiemannOperator

section Transfer

variable {P S : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ∞ S] [T2Space S]
  {W : S → Type*} [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)] [∀ x, TopologicalSpace (W x)]
  [∀ x, IsTopologicalAddGroup (W x)] [∀ x, ContinuousSMul ℝ (W x)]
  [TopologicalSpace (TotalSpace P W)] [FiberBundle P W] [VectorBundle ℝ P W]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  [Fact (finrank ℝ P = 2 * finrank ℂ G)]

/-- Equal complex structures on a real vector bundle have the same Cauchy–Riemann operators, and the
nullities of their incidence operators do not depend on the realization. -/
private theorem exists_operator_of_complexStructure_eq
    {C C' : TauCeti.Bundle.ContinuousComplexStructure P W} (h : C' = C) :
    letI := VectorBundle.restrictScalars ℝ ℂ G C.Fiber
    letI := VectorBundle.restrictScalars ℝ ℂ G C'.Fiber
    ∀ [ContMDiffVectorBundle ∞ G C.Fiber 𝓘(ℝ, ℂ)] [ContMDiffVectorBundle ∞ G C'.Fiber 𝓘(ℝ, ℂ)]
      {D' : (Π x : S, C'.Fiber x) → Π x : S, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] C'.Fiber x}
      (hD' : IsRealCauchyRiemannOperator G (ofComplexManifold ℂ S) D')
      (hD's : ContMDiffCovariantDerivativeOn G ∞ D' univ),
      ∃ (D : (Π x : S, C.Fiber x) → Π x : S, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] C.Fiber x)
        (hD : IsRealCauchyRiemannOperator G (ofComplexManifold ℂ S) D)
        (hDs : ContMDiffCovariantDerivativeOn G ∞ D univ),
        (∀ (n : Π x, W x) (x : S) (v : TangentSpace 𝓘(ℝ, ℂ) x),
          C.fiberEquiv x (D (fun y ↦ (C.fiberEquiv y).symm (n y)) x v) =
            C'.fiberEquiv x (D' (fun y ↦ (C'.fiberEquiv y).symm (n y)) x v)) ∧
        ∀ (A : FiniteBundleAtlas ℂ S G C.Fiber) {p : ℝ≥0∞} [Fact (1 ≤ p)] (_ : 1 < p)
          (hc : SobolevSection.HasContinuousRepresentatives A volume p 1)
          (A' : FiniteBundleAtlas ℂ S G C'.Fiber) {p' : ℝ≥0∞} [Fact (1 ≤ p')] (_ : 1 < p')
          (hc' : SobolevSection.HasContinuousRepresentatives A' volume p' 1) {ι : Type*}
          (x : ι → S),
          finrank ℝ (sobolevLIncidence A' hD' hD's hc' x).ker =
            finrank ℝ (sobolevLIncidence A hD hDs hc x).ker := by
  subst h
  intro _ _ D' hD' hD's
  exact ⟨D', hD', hD's, fun _ _ _ ↦ rfl, fun A _ _ hp hc A' _ _ hp' hc' _ x ↦
    finrank_ker_sobolevLIncidence_eq A' hD' hD's hp' hc' A hp hc x⟩

end Transfer

section Step

variable {V P H' S X : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ V H'} [I'.Boundaryless]
  [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ∞ S] [T2Space S] [CompactSpace S]
  [TopologicalSpace X] [ChartedSpace H' X] [IsManifold I' ∞ X] [T2Space X] [SigmaCompactSpace X]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  [Fact (finrank ℝ P = 2 * finrank ℂ G)]
  (f : SmoothEmbedding 𝓘(ℝ, ℂ) I' ∞ S X) (J : SmoothAlmostComplexStructure I' X)
  (hn : (∞ : ℕ∞ω) ≠ 0) (hdim : finrank ℝ P = finrank ℝ V - finrank ℝ ℂ)
  (hJ : ∀ x, MapsTo (J (f x)) (f.isImmersion.tangentRange x hn) (f.isImmersion.tangentRange x hn))

/-- The complex structure `J_N` on the normal bundle of `f`. -/
local notation "JN" => (f.normalComplexStructure hn J hdim hJ)

variable [RiemannianBundle (fun y : X ↦ TangentSpace I' y)]
  [IsContMDiffRiemannianBundle I' ∞ V (fun y : X ↦ TangentSpace I' y)]
  {σ : SmoothTwoForm I' X}

omit [CompactSpace S] [T2Space X] [SigmaCompactSpace X] in
/-- The normal operator of `f` for a structure `J'` equal to `J` along `f`, as an operator on the
complex normal bundle of `J`. -/
private theorem exists_operator_eq_add {J' : SmoothAlmostComplexStructure I' X}
    (hval : ∀ x, J'.toEndomorphism (f x) = J.toEndomorphism (f x))
    (hf' : IsPseudoholomorphic (ofComplexManifold ℂ S) J' f)
    (hJ' : ∀ x, MapsTo (J' (f x)) (f.isImmersion.tangentRange x hn)
      (f.isImmersion.tangentRange x hn))
    {ρ : (Π x, f.isImmersion.NormalSpace x hn) → S → ℝ} :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    letI := VectorBundle.restrictScalars ℝ ℂ G (JN).Fiber
    letI := VectorBundle.restrictScalars ℝ ℂ G (f.normalComplexStructure hn J' hdim hJ').Fiber
    haveI := f.contMDiffVectorBundle_normalComplexStructure hn J G (m := ∞) (by simp) hdim hJ
    haveI := f.contMDiffVectorBundle_normalComplexStructure hn J' G (m := ∞) (by simp) hdim hJ'
    ∀ (α : smoothZeroOneSections G (JN).Fiber),
      (∀ (n : Π x, f.isImmersion.NormalSpace x hn) (x : S) (v : TangentSpace 𝓘(ℝ, ℂ) x),
        (f.normalComplexStructure hn J' hdim hJ').fiberEquiv x
            (f.normalCauchyRiemannOperator P hn (ofComplexManifold ℂ S) J' hdim hJ'
              (fun y ↦ ((f.normalComplexStructure hn J' hdim hJ').fiberEquiv y).symm (n y)) x v) =
          (JN).fiberEquiv x (f.normalCauchyRiemannOperator P hn (ofComplexManifold ℂ S) J hdim hJ
              (fun y ↦ ((JN).fiberEquiv y).symm (n y)) x v) +
            ρ n x • (JN).fiberEquiv x (α.val x v)) →
      ∃ (D : (Π x : S, (JN).Fiber x) → Π x : S, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] (JN).Fiber x)
        (hD : IsRealCauchyRiemannOperator G (ofComplexManifold ℂ S) D)
        (hDs : ContMDiffCovariantDerivativeOn G ∞ D univ),
        (∀ (s : Π x, (JN).Fiber x) (x : S),
          D s x = f.normalCauchyRiemannOperator P hn (ofComplexManifold ℂ S) J hdim hJ s x +
            ρ (fun y ↦ (JN).fiberEquiv y (s y)) x • α.val x) ∧
        ∀ (A : FiniteBundleAtlas ℂ S G (JN).Fiber) {p : ℝ≥0∞} [Fact (1 ≤ p)] (_ : 1 < p)
          (hc : SobolevSection.HasContinuousRepresentatives A volume p 1)
          (A' : FiniteBundleAtlas ℂ S G (f.normalComplexStructure hn J' hdim hJ').Fiber)
          {p' : ℝ≥0∞} [Fact (1 ≤ p')] (_ : 1 < p')
          (hc' : SobolevSection.HasContinuousRepresentatives A' volume p' 1) {ι : Type*}
          (x : ι → S),
          finrank ℝ (sobolevLIncidence A'
              (isRealCauchyRiemannOperator_normalCauchyRiemannOperator (f := f) (hn := hn) P G
                (by simp) hdim hf')
              (f.contMDiffCovariantDerivativeOn_normalCauchyRiemannOperator J' hn hdim hJ' hf')
              hc' x).ker =
            finrank ℝ (sobolevLIncidence A hD hDs hc x).ker := by
  intro α hα
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  let := VectorBundle.restrictScalars ℝ ℂ G (JN).Fiber
  let := VectorBundle.restrictScalars ℝ ℂ G (f.normalComplexStructure hn J' hdim hJ').Fiber
  have := f.contMDiffVectorBundle_normalComplexStructure hn J G (m := ∞) (by simp) hdim hJ
  have := f.contMDiffVectorBundle_normalComplexStructure hn J' G (m := ∞) (by simp) hdim hJ'
  obtain ⟨D, hD, hDs, hDD, hker⟩ := exists_operator_of_complexStructure_eq (G := G)
    (normalComplexStructure_congr hdim hval hJ' hJ)
    (isRealCauchyRiemannOperator_normalCauchyRiemannOperator (f := f) (hn := hn) P G
      (by simp) hdim hf')
    (f.contMDiffCovariantDerivativeOn_normalCauchyRiemannOperator J' hn hdim hJ' hf')
  refine ⟨D, hD, hDs, fun s x ↦ ContinuousLinearMap.ext fun v ↦ ?_, hker⟩
  apply ((JN).fiberEquiv x).injective
  have h := (hDD (fun y ↦ (JN).fiberEquiv y (s y)) x v).trans (hα _ x v)
  simp only [ContinuousLinearEquiv.symm_apply_apply] at h
  rw [h, add_apply, map_add, smul_apply]
  exact congrArg _ (map_smul ((JN).fiberEquiv x) _ _).symm

variable {κ : Type*}
  (E : κ → Trivialization (V →L[ℝ] V)
    (π (V →L[ℝ] V) (fun y : X ↦ TangentSpace I' y →L[ℝ] TangentSpace I' y)))
  [∀ i, MemTrivializationAtlas (E i)]
  (U : κ → Opens X) (hU : ∀ i, (U i : Set X) ⊆ (E i).baseSet) (hcover : ∀ y, ∃ i, y ∈ U i)

include hcover

/-- **Lowering the nullity by moving `J`.** Suppose that the incidence operator of `f` at distinct
points `x i` is not onto, and that a smooth solution `s` of `D_N s = 0` with countably many zeros
vanishes at the points. In every `C^∞` neighbourhood of `J` there is a compatible structure, equal
to `J` along `f` and off `O`, for which the nullity of the incidence operator is smaller. -/
private theorem exists_compatible_mem_nhds_finrank_ker_lt
    (h₀ : σ.Compatible J) (hf : IsPseudoholomorphic (ofComplexManifold ℂ S) J f)
    {O : Set X} (hO : IsOpen O) (hfO : range f ⊆ O) {ι : Type*} [Finite ι] {x : ι → S}
    (hx : Injective x) :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    letI := VectorBundle.restrictScalars ℝ ℂ G (JN).Fiber
    haveI := f.contMDiffVectorBundle_normalComplexStructure hn J G (m := ∞) (by simp) hdim hJ
    letI := frameTopology E U hU
    ∀ (A : FiniteBundleAtlas ℂ S G (JN).Fiber) {p : ℝ≥0∞} [Fact (1 ≤ p)] (_ : 1 < p) (_ : p ≠ ⊤)
      (hc : SobolevSection.HasContinuousRepresentatives A volume p 1),
      ¬Surjective (sobolevLIncidence A
        (isRealCauchyRiemannOperator_normalCauchyRiemannOperator (f := f) (hn := hn) P G
          (by simp) hdim hf)
        (f.contMDiffCovariantDerivativeOn_normalCauchyRiemannOperator J hn hdim hJ hf) hc x) →
      ∀ (s : Cₛ^∞⟮𝓘(ℝ, ℂ); G, (JN).Fiber⟯),
        f.normalCauchyRiemannOperator P hn (ofComplexManifold ℂ S) J hdim hJ s = 0 →
        (∀ i, s (x i) = 0) → {y | s y = 0}.Countable →
      ∀ 𝒰 ∈ 𝓝 J, ∃ J' ∈ 𝒰, σ.Compatible J' ∧
        (∀ y ∉ O, J'.toEndomorphism y = J.toEndomorphism y) ∧
        (∀ y, J'.toEndomorphism (f y) = J.toEndomorphism (f y)) ∧
        ∃ (hJ' : ∀ x, MapsTo (J' (f x)) (f.isImmersion.tangentRange x hn)
            (f.isImmersion.tangentRange x hn))
          (hf' : IsPseudoholomorphic (ofComplexManifold ℂ S) J' f),
          letI := VectorBundle.restrictScalars ℝ ℂ G (f.normalComplexStructure hn J' hdim hJ').Fiber
          haveI := f.contMDiffVectorBundle_normalComplexStructure hn J' G (m := ∞) (by simp) hdim
            hJ'
          ∀ (A' : FiniteBundleAtlas ℂ S G (f.normalComplexStructure hn J' hdim hJ').Fiber)
            {p' : ℝ≥0∞} [Fact (1 ≤ p')] (_ : 1 < p')
            (hc' : SobolevSection.HasContinuousRepresentatives A' volume p' 1),
            finrank ℝ (sobolevLIncidence A'
                (isRealCauchyRiemannOperator_normalCauchyRiemannOperator (f := f) (hn := hn) P G
                  (by simp) hdim hf')
                (f.contMDiffCovariantDerivativeOn_normalCauchyRiemannOperator J' hn hdim hJ' hf')
                hc' x).ker <
              finrank ℝ (sobolevLIncidence A
                (isRealCauchyRiemannOperator_normalCauchyRiemannOperator (f := f) (hn := hn) P G
                  (by simp) hdim hf)
                (f.contMDiffCovariantDerivativeOn_normalCauchyRiemannOperator J hn hdim hJ hf)
                hc x).ker := by
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  let := VectorBundle.restrictScalars ℝ ℂ G (JN).Fiber
  have := f.contMDiffVectorBundle_normalComplexStructure hn J G (m := ∞) (by simp) hdim hJ
  let := frameTopology E U hU
  intro A p _ hp hp_top hc hsurj s hs hsx hZ 𝒰 h𝒰
  let r (y : S) : TangentSpace I' (f y) := f.normalRepresentative y hn ((JN).fiberEquiv y (s y))
  have hν : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, P)) ∞
      fun y ↦ TotalSpace.mk' P y ((JN).fiberEquiv y (s y)) :=
    (JN).contMDiff_section_fiberEquiv G
      (f.contMDiff_normalComplexStructure hn J (by simp) hdim hJ) s.contMDiff
  have hr : ContMDiff 𝓘(ℝ, ℂ) I'.tangent ∞ fun y ↦ TotalSpace.mk' V (f y) (r y) :=
    (f.contMDiff_normalRepresentative hn (by simp) hdim).comp hν
  -- The function `|r|²` has the zeros of `s`.
  have hrr : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞ fun y ↦ (inner ℝ (r y) (r y) : ℝ) :=
    ContMDiff.inner_bundle (E := fun y : X ↦ TangentSpace I' y) (b := f) hr hr
  have hrZ : {y | (inner ℝ (r y) (r y) : ℝ) = 0}.Countable := hZ.mono fun y hy ↦ by
    have h0 := congrArg (f.isImmersion.normalClass y hn) (inner_self_eq_zero.1 hy)
    simpa [r] using h0
  obtain ⟨α, β, hβ, hmem⟩ := exists_smul_notMem_range_sobolevLIncidence A _ _ hp hp_top hc hx hsurj
    hrr hrZ
  obtain ⟨J', hJ'c, hJ'0, hJ'⟩ :=
    f.exists_continuousOn_compatible_normalCauchyRiemannOperator_eq_add J hn hdim hJ E U hU hcover
      h₀ hf hO hfO α hν
  have hJt {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) (y : S) :=
    mapsTo_tangentRange_of_isPseudoholomorphicAt hn ((hJ' t ht).2.2.2.1.isPseudoholomorphicAt y)
  have hop {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) := f.exists_operator_eq_add J hn hdim hJ
    (ρ := fun n y ↦ t * inner ℝ (r y) (f.normalRepresentative y hn (n y)))
    (hJ' t ht).2.2.1 (hJ' t ht).2.2.2.1 (hJt ht) α ((hJ' t ht).2.2.2.2 (hJt ht))
  obtain ⟨D₁, hD₁, hD₁s, hD₁D, -⟩ := hop (t := 1) (by simp)
  -- The operator at time `1` sends `s` to `|r|² α = β`.
  have hβ' : hD₁.smoothL hD₁s s = β := Subtype.ext <| ContMDiffSection.ext fun y ↦ by
    rw [smoothL_apply, hD₁D, hβ, hs]
    simp [r]
  have hI : Icc (-1 : ℝ) 1 ∈ 𝓝 0 := Icc_mem_nhds (by simp) (by simp)
  obtain ⟨t, hlt, ht𝒰, ht⟩ := ((eventually_finrank_ker_sobolevLIncidence_lt A _ _ hp hp_top hc
    hD₁ hD₁s hs hsx (hβ' ▸ hmem)).and (nhdsWithin_le_nhds (inter_mem
      ((hJ'c.continuousAt hI).preimage_mem_nhds (by rwa [hJ'0])) hI))).exists
  obtain ⟨D, hD, hDs, hDD, hker⟩ := hop ht
  refine ⟨J' t, ht𝒰, (hJ' t ht).1, (hJ' t ht).2.1, (hJ' t ht).2.2.1, hJt ht, (hJ' t ht).2.2.2.1,
    fun A' p' _ hp' hc' ↦ (hker A hp hc A' hp' hc' x).trans_lt (hlt hD hDs fun n ↦ ?_)⟩
  funext y
  rw [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, hDD, hD₁D, add_sub_cancel_left, one_mul, mul_smul]

end Step

section LineBundle

variable {V H' S X : Type} {P : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ V H'} [I'.Boundaryless]
  [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ∞ S] [T2Space S] [CompactSpace S]
  [ConnectedSpace S]
  [TopologicalSpace X] [ChartedSpace H' X] [IsManifold I' ∞ X] [T2Space X] [SigmaCompactSpace X]
  [Fact (finrank ℝ P = 2 * finrank ℂ ℂ)]
  (f : SmoothEmbedding 𝓘(ℝ, ℂ) I' ∞ S X) (J : SmoothAlmostComplexStructure I' X)
  (hn : (∞ : ℕ∞ω) ≠ 0) (hdim : finrank ℝ P = finrank ℝ V - finrank ℝ ℂ)
  (hJ : ∀ x, MapsTo (J (f x)) (f.isImmersion.tangentRange x hn) (f.isImmersion.tangentRange x hn))
  [RiemannianBundle (fun y : X ↦ TangentSpace I' y)]
  [IsContMDiffRiemannianBundle I' ∞ V (fun y : X ↦ TangentSpace I' y)]
  {σ : SmoothTwoForm I' X} {κ : Type*}
  (E : κ → Trivialization (V →L[ℝ] V)
    (π (V →L[ℝ] V) (fun y : X ↦ TangentSpace I' y →L[ℝ] TangentSpace I' y)))
  [∀ i, MemTrivializationAtlas (E i)]
  (U : κ → Opens X) (hU : ∀ i, (U i : Set X) ⊆ (E i).baseSet) (hcover : ∀ y, ∃ i, y ∈ U i)

include hcover

/-- The induction behind
`TauCeti.SmoothEmbedding.exists_compatible_mem_nhds_sobolevLIncidence_injective_or_surjective`. -/
private theorem exists_compatible_mem_isOpen_sobolevLIncidence_injective_or_surjective
    {O : Set X} (hO : IsOpen O) (hfO : range f ⊆ O) {ι : Type*} [Finite ι] {x : ι → S}
    (hx : Injective x) {𝒰 : Set (SmoothAlmostComplexStructure I' X)}
    (h𝒰 : letI := frameTopology E U hU; IsOpen 𝒰) (m : ℕ) :
    ∀ J ∈ 𝒰, σ.Compatible J →
    ∀ (hJ : ∀ x, MapsTo (J (f x)) (f.isImmersion.tangentRange x hn)
        (f.isImmersion.tangentRange x hn))
      (hf : IsPseudoholomorphic (ofComplexManifold ℂ S) J f),
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    letI := VectorBundle.restrictScalars ℝ ℂ ℂ (f.normalComplexStructure hn J hdim hJ).Fiber
    haveI := f.contMDiffVectorBundle_normalComplexStructure hn J ℂ (m := ∞) (by simp) hdim hJ
    (∀ (A : FiniteBundleAtlas ℂ S ℂ (f.normalComplexStructure hn J hdim hJ).Fiber) {p : ℝ≥0∞}
      [Fact (1 ≤ p)] (_ : 1 < p) (hc : SobolevSection.HasContinuousRepresentatives A volume p 1),
      finrank ℝ (sobolevLIncidence A
        (isRealCauchyRiemannOperator_normalCauchyRiemannOperator (f := f) (hn := hn) P ℂ
          (by simp) hdim hf)
        (f.contMDiffCovariantDerivativeOn_normalCauchyRiemannOperator J hn hdim hJ hf)
        hc x).ker < m) →
    ∃ J' ∈ 𝒰, σ.Compatible J' ∧
      (∀ y ∉ O, J'.toEndomorphism y = J.toEndomorphism y) ∧
      (∀ y, J'.toEndomorphism (f y) = J.toEndomorphism (f y)) ∧
      ∃ (hJ' : ∀ x, MapsTo (J' (f x)) (f.isImmersion.tangentRange x hn)
          (f.isImmersion.tangentRange x hn))
        (hf' : IsPseudoholomorphic (ofComplexManifold ℂ S) J' f),
        letI := VectorBundle.restrictScalars ℝ ℂ ℂ (f.normalComplexStructure hn J' hdim hJ').Fiber
        haveI := f.contMDiffVectorBundle_normalComplexStructure hn J' ℂ (m := ∞) (by simp) hdim hJ'
        ∀ (A : FiniteBundleAtlas ℂ S ℂ (f.normalComplexStructure hn J' hdim hJ').Fiber) {p : ℝ≥0∞}
        [Fact (1 ≤ p)] (_ : 1 < p) (_ : p ≠ ⊤)
        (hc : SobolevSection.HasContinuousRepresentatives A volume p 1),
        Injective (sobolevLIncidence A
          (isRealCauchyRiemannOperator_normalCauchyRiemannOperator (f := f) (hn := hn) P ℂ
            (by simp) hdim hf')
          (f.contMDiffCovariantDerivativeOn_normalCauchyRiemannOperator J' hn hdim hJ' hf') hc x) ∨
        Surjective (sobolevLIncidence A
          (isRealCauchyRiemannOperator_normalCauchyRiemannOperator (f := f) (hn := hn) P ℂ
            (by simp) hdim hf')
          (f.contMDiffCovariantDerivativeOn_normalCauchyRiemannOperator J' hn hdim hJ' hf')
          hc x) := by
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  let := frameTopology E U hU
  induction m with
  | zero =>
    intro J _ _ hJ hf hlt
    let := VectorBundle.restrictScalars ℝ ℂ ℂ (f.normalComplexStructure hn J hdim hJ).Fiber
    have := f.contMDiffVectorBundle_normalComplexStructure hn J ℂ (m := ∞) (by simp) hdim hJ
    have : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
    exact absurd (hlt (Classical.choice FiniteBundleAtlas.nonempty) (p := 4) (by norm_num)
      (.of_two_lt_mul (by norm_num))) (Nat.not_lt_zero _)
  | succ m ih =>
    intro J hJ𝒰 h₀ hJ hf hlt
    let := VectorBundle.restrictScalars ℝ ℂ ℂ (f.normalComplexStructure hn J hdim hJ).Fiber
    have := f.contMDiffVectorBundle_normalComplexStructure hn J ℂ (m := ∞) (by simp) hdim hJ
    by_cases hreg : ∀ (A : FiniteBundleAtlas ℂ S ℂ (f.normalComplexStructure hn J hdim hJ).Fiber)
        {p : ℝ≥0∞} [Fact (1 ≤ p)] (_ : 1 < p) (_ : p ≠ ⊤)
        (hc : SobolevSection.HasContinuousRepresentatives A volume p 1),
        Injective (sobolevLIncidence A
          (isRealCauchyRiemannOperator_normalCauchyRiemannOperator (f := f) (hn := hn) P ℂ
            (by simp) hdim hf)
          (f.contMDiffCovariantDerivativeOn_normalCauchyRiemannOperator J hn hdim hJ hf) hc x) ∨
        Surjective (sobolevLIncidence A
          (isRealCauchyRiemannOperator_normalCauchyRiemannOperator (f := f) (hn := hn) P ℂ
            (by simp) hdim hf)
          (f.contMDiffCovariantDerivativeOn_normalCauchyRiemannOperator J hn hdim hJ hf) hc x)
    · exact ⟨J, hJ𝒰, h₀, fun _ _ ↦ rfl, fun _ ↦ rfl, hJ, hf, hreg⟩
    push Not at hreg
    obtain ⟨A, p, _, hp, hp_top, hc, hinj, hsurj⟩ := hreg
    -- A nonzero smooth solution vanishing at the points has finitely many zeros.
    obtain ⟨s, hs, hsx, hs0⟩ :=
      exists_contMDiffSection_of_not_injective_sobolevLIncidence A _ _ hp hc hinj
    have hZ := (isRealCauchyRiemannOperator_normalCauchyRiemannOperator (f := f) (hn := hn) P ℂ
      (by simp) hdim hf).finite_setOf_eq_zero
        (f.contMDiffCovariantDerivativeOn_normalCauchyRiemannOperator J hn hdim hJ hf)
        (s.contMDiff.of_le (by simp)) hs hs0
    obtain ⟨J₁, hJ₁𝒰, hσ₁, hJ₁O, hJ₁f, hJ₁, hf₁, hker⟩ :=
      f.exists_compatible_mem_nhds_finrank_ker_lt J hn hdim hJ E U hU hcover h₀ hf hO hfO hx
        A hp hp_top hc hsurj s hs hsx hZ.countable 𝒰 (h𝒰.mem_nhds hJ𝒰)
    obtain ⟨J₂, hJ₂𝒰, hσ₂, hJ₂O, hJ₂f, h⟩ := ih J₁ hJ₁𝒰 hσ₁ hJ₁ hf₁ fun A' p' _ hp' hc' ↦
      (hker A' hp' hc').trans_le (Nat.lt_succ_iff.1 (hlt A hp hc))
    exact ⟨J₂, hJ₂𝒰, hσ₂, fun y hy ↦ (hJ₂O y hy).trans (hJ₁O y hy),
      fun y ↦ (hJ₂f y).trans (hJ₁f y), h⟩

/-- **Incidence operators of maximal rank after perturbing `J`.** Let `f` be a pseudoholomorphic
embedding of a closed connected Riemann surface `S` for a structure `J` compatible with `σ`, with
complex normal line bundle, let `O` be an open set containing its image, and let `x i` be finitely
many distinct points of `S`. In every `C^∞` neighbourhood `𝒰` of `J` there is a structure `J'`
compatible with `σ`, equal to `J` along `f` and outside `O`, for which `f` is pseudoholomorphic and
the incidence operator of its normal Cauchy–Riemann operator at the points is injective or onto, on
every finite bundle atlas and at every exponent `1 < p < ∞` at which Sobolev sections are
continuous. The `C^∞` topology `TauCeti.SmoothAlmostComplexStructure.frameTopology` is formed with
any family of trivializations `E i` over open sets `U i` covering `X`. -/
theorem exists_compatible_mem_nhds_sobolevLIncidence_injective_or_surjective
    (h₀ : σ.Compatible J) (hf : IsPseudoholomorphic (ofComplexManifold ℂ S) J f)
    {O : Set X} (hO : IsOpen O) (hfO : range f ⊆ O) {ι : Type*} [Finite ι] {x : ι → S}
    (hx : Injective x) :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    letI := frameTopology E U hU
    ∀ 𝒰 ∈ 𝓝 J, ∃ J' ∈ 𝒰, σ.Compatible J' ∧
      (∀ y ∉ O, J'.toEndomorphism y = J.toEndomorphism y) ∧
      (∀ y, J'.toEndomorphism (f y) = J.toEndomorphism (f y)) ∧
      ∃ (hJ' : ∀ x, MapsTo (J' (f x)) (f.isImmersion.tangentRange x hn)
          (f.isImmersion.tangentRange x hn))
        (hf' : IsPseudoholomorphic (ofComplexManifold ℂ S) J' f),
        letI := VectorBundle.restrictScalars ℝ ℂ ℂ (f.normalComplexStructure hn J' hdim hJ').Fiber
        haveI := f.contMDiffVectorBundle_normalComplexStructure hn J' ℂ (m := ∞) (by simp) hdim hJ'
        ∀ (A : FiniteBundleAtlas ℂ S ℂ (f.normalComplexStructure hn J' hdim hJ').Fiber) {p : ℝ≥0∞}
        [Fact (1 ≤ p)] (_ : 1 < p) (_ : p ≠ ⊤)
        (hc : SobolevSection.HasContinuousRepresentatives A volume p 1),
        Injective (sobolevLIncidence A
          (isRealCauchyRiemannOperator_normalCauchyRiemannOperator (f := f) (hn := hn) P ℂ
            (by simp) hdim hf')
          (f.contMDiffCovariantDerivativeOn_normalCauchyRiemannOperator J' hn hdim hJ' hf') hc x) ∨
        Surjective (sobolevLIncidence A
          (isRealCauchyRiemannOperator_normalCauchyRiemannOperator (f := f) (hn := hn) P ℂ
            (by simp) hdim hf')
          (f.contMDiffCovariantDerivativeOn_normalCauchyRiemannOperator J' hn hdim hJ' hf')
          hc x) := by
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  have hJ (x : S) := mapsTo_tangentRange_of_isPseudoholomorphicAt hn (hf.isPseudoholomorphicAt x)
  let := VectorBundle.restrictScalars ℝ ℂ ℂ (f.normalComplexStructure hn J hdim hJ).Fiber
  have := f.contMDiffVectorBundle_normalComplexStructure hn J ℂ (m := ∞) (by simp) hdim hJ
  let := frameTopology E U hU
  have : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
  intro 𝒰 h𝒰
  obtain ⟨𝒰', h𝒰', ho, hJ𝒰'⟩ := mem_nhds_iff.1 h𝒰
  let A : FiniteBundleAtlas ℂ S ℂ (f.normalComplexStructure hn J hdim hJ).Fiber :=
    Classical.choice FiniteBundleAtlas.nonempty
  have hc : SobolevSection.HasContinuousRepresentatives A volume 4 1 :=
    .of_two_lt_mul (by norm_num)
  obtain ⟨J', hJ', h⟩ :=
    f.exists_compatible_mem_isOpen_sobolevLIncidence_injective_or_surjective hn hdim E U hU hcover
      hO hfO hx ho _ J hJ𝒰' h₀ hJ hf fun A' p _ hp hc' ↦
        (finrank_ker_sobolevLIncidence_eq A' _ _ hp hc' A (p' := 4) (by norm_num) hc x).trans_lt
          (Nat.lt_succ_self _)
  exact ⟨J', h𝒰' hJ', h⟩

/-- **Nonzero incidence signs after perturbing `J`.** Let `f` be a pseudoholomorphic embedding of a
closed connected Riemann surface `S` for a structure `J` compatible with `σ`, with complex normal
line bundle `N`, let `O` be an open set containing its image, and let `x i` be distinct points of
`S` whose number is half the index `χ(S) + 2 c₁(N)[S]` of the normal operator. In every `C^∞`
neighbourhood `𝒰` of `J` there is a structure `J'` compatible with `σ`, equal to `J` along `f` and
outside `O`, for which the incidence sign of `f` through the points is nonzero. The condition on the
number of points is necessary
(`TauCeti.SmoothEmbedding.eulerChar_add_two_mul_eq_two_mul_card_of_normalIncidenceSign_ne_zero`).
-/
theorem exists_compatible_mem_nhds_normalIncidenceSign_ne_zero
    (h₀ : σ.Compatible J) (hf : IsPseudoholomorphic (ofComplexManifold ℂ S) J f)
    {O : Set X} (hO : IsOpen O) (hfO : range f ⊆ O) {ι : Type*} [Finite ι] {x : ι → S}
    (hx : Injective x)
    (hcard : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      eulerChar S + 2 * ((complexHomologicalOrientation S).evalFundamentalClass
        Complex.finrank_real_complex (ModuleCat.of ℤ (ULift.{0} ℤ)) (ContinuousMap.id S)
        (firstChernClass ℂ (f.normalComplexStructure hn J hdim hJ).Fiber)).down =
          2 * Nat.card ι) :
    letI := frameTopology E U hU
    ∀ 𝒰 ∈ 𝓝 J, ∃ J' ∈ 𝒰, σ.Compatible J' ∧
      (∀ y ∉ O, J'.toEndomorphism y = J.toEndomorphism y) ∧
      (∀ y, J'.toEndomorphism (f y) = J.toEndomorphism (f y)) ∧
      ∃ (hJ' : ∀ x, MapsTo (J' (f x)) (f.isImmersion.tangentRange x hn)
          (f.isImmersion.tangentRange x hn))
        (hf' : IsPseudoholomorphic (ofComplexManifold ℂ S) J' f),
        f.normalIncidenceSign P ℂ J' hn hdim hJ' hf' x ≠ 0 := by
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  intro 𝒰 h𝒰
  obtain ⟨J', hJ'𝒰, hσ, hJ'O, hval, hJ', hf', hreg⟩ :=
    f.exists_compatible_mem_nhds_sobolevLIncidence_injective_or_surjective J hn hdim E U hU hcover
      h₀ hf hO hfO hx 𝒰 h𝒰
  refine ⟨J', hJ'𝒰, hσ, hJ'O, hval, hJ', hf', ?_⟩
  let := VectorBundle.restrictScalars ℝ ℂ ℂ (f.normalComplexStructure hn J' hdim hJ').Fiber
  have := f.contMDiffVectorBundle_normalComplexStructure hn J' ℂ (m := ∞) (by simp) hdim hJ'
  have : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
  let A : FiniteBundleAtlas ℂ S ℂ (f.normalComplexStructure hn J' hdim hJ').Fiber :=
    Classical.choice FiniteBundleAtlas.nonempty
  have hc : SobolevSection.HasContinuousRepresentatives A volume 4 1 :=
    .of_two_lt_mul (by norm_num)
  have h1 : (1 : ℝ≥0∞) < 4 := by norm_num
  have h4 : (4 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have hc₁ := congrArg (fun C ↦ firstChernClass ℂ
    (TauCeti.Bundle.ContinuousComplexStructure.Fiber C))
      (normalComplexStructure_congr hdim hval hJ' hJ)
  beta_reduce at hc₁
  -- The index of the normal operator is `χ(S) + 2 c₁(N)[S] = 2 #ι`.
  have hind := f.index_sobolevL_normalCauchyRiemannOperator_eq J' hn hdim hJ' hf' A h1 h4
  rw [hc₁, hcard] at hind
  rw [f.normalIncidenceSign_eq J' hn hdim hJ' hf' x A h1 h4 hc, Ne,
    IsRealCauchyRiemannOperator.incidenceSign_eq_zero_iff, not_not]
  exact sobolevLIncidence_bijective_of_index_eq A _ _ h1 h4 hc
    (hind.trans (by rw [finrank_self, Nat.cast_one, mul_one])) (hreg A h1 h4 hc)

end LineBundle

end TauCeti.SmoothEmbedding
