/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.SmoothEmbedding.NormalSpace.Diagonal
public import TauCeti.Geometry.Manifold.SmoothEmbedding.NormalSpace.Representative
public import TauCeti.Geometry.Manifold.SmoothEmbedding.NormalSpace.VectorBundle.TangentSubbundle
public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Hermitian
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.OrthogonalComplement
public import TauCeti.Topology.VectorBundle.Projectivization.Chern.Subbundle
import TauCeti.Analysis.InnerProductSpace.Projection.RestrictScalars
import TauCeti.Analysis.InnerProductSpace.GramSchmidt.Ortho
import TauCeti.Geometry.Manifold.VectorBundle.GramSchmidt
import TauCeti.Geometry.Manifold.ContMDiff.RestrictScalars
import TauCeti.Geometry.Manifold.VectorBundle.Prod
import TauCeti.Geometry.Manifold.VectorBundle.RestrictScalars
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.RankOne
import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongMap.Regularity
import TauCeti.LinearAlgebra.Complex.Realification

/-!
# Hermitian splitting of the complex tangent--normal sequence

For a complex smooth embedding, the intrinsic normal fibre is the quotient of the pulled-back
ambient tangent fibre by the range of the actual complex manifold differential.  A Hermitian
inner product selects the unique orthogonal representative of each quotient class.  This file
packages that representative as a complex-linear map and gives the resulting complex-linear
splitting

`T_x M × (N_f)_x ≃ T_(f x) N`, `(a, u) ↦ df_x a + r_x u`.

The construction is metric-dependent, but its Chern-class consequence is not: it is obtained by
transporting the Whitney formula across the induced continuous complex bundle equivalence.

For the diagonal, the existing quotient coordinate is `u = w - v`.  With the product Hermitian
metric its orthogonal representative is `(-u / 2, u / 2)`, and the splitting is therefore
`(a, u) ↦ (a - u / 2, a + u / 2)`.

## References

* J.-P. Demailly, *Complex Analytic and Differential Geometry* (2012), Chapter VII, (12.1).
* J. Milnor and J. Stasheff, *Characteristic Classes* (1974), pp. 130, 164, 169.
-/

public noncomputable section

open Bundle CategoryTheory Filter Function Manifold Module MonoidalCategory
open scoped ContDiff InnerProductSpace Manifold

namespace TauCeti.SmoothEmbedding

private theorem contMDiffAt_starProjection_bundle_of_eventually_span_eq
    {X HB B Y HY C F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [TopologicalSpace HB] {IB : ModelWithCorners ℝ X HB}
    [TopologicalSpace B] [ChartedSpace HB B]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [TopologicalSpace HY] {IY : ModelWithCorners ℝ Y HY}
    [TopologicalSpace C] [ChartedSpace HY C]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {W : C → Type*} [TopologicalSpace (TotalSpace F W)]
    [∀ x, NormedAddCommGroup (W x)] [∀ x, InnerProductSpace ℝ (W x)]
    [FiberBundle F W] [VectorBundle ℝ F W]
    {m : ℕ∞ω} [IsContMDiffRiemannianBundle IY m F W]
    {ι : Type*} [LinearOrder ι] [LocallyFiniteOrderBot ι] [Finite ι]
    {b : B → C} {K : (y : B) → Submodule ℝ (W (b y))}
    [∀ y, (K y).HasOrthogonalProjection]
    {v : ι → (y : B) → W (b y)} {x : B}
    (hb : ContMDiffAt IB IY m b x)
    (hv : ∀ i, ContMDiffAt IB (IY.prod 𝓘(ℝ, F)) m
      (fun y ↦ TotalSpace.mk' F (b y) (v i y)) x)
    (hli : LinearIndependent ℝ (fun i ↦ v i x))
    (hspan : ∀ᶠ y in nhds x,
      Submodule.span ℝ (Set.range (fun i ↦ v i y)) = K y) :
    ContMDiffAt IB (IY.prod 𝓘(ℝ, F →L[ℝ] F)) m
      (fun y ↦ TotalSpace.mk' (F →L[ℝ] F)
        (E := fun z ↦ W z →L[ℝ] W z) (b y) (K y).starProjection) x := by
  have := Fintype.ofFinite ι
  let g (i : ι) (y : B) := InnerProductSpace.gramSchmidtNormed ℝ (fun i ↦ v i y) i
  have hmetric : IsContMDiffRiemannianBundle IY m F W := inferInstance
  have hg (i) : ContMDiffAt IB (IY.prod 𝓘(ℝ, F)) m
      (fun y ↦ TotalSpace.mk' F (b y) (g i y)) x :=
    ContMDiffAt.gramSchmidtNormed_bundle (hmetric := hmetric) (b := b) (v := v) i
      (fun j _ ↦ hv j) (hli.linearIndepOn _)
  have hs := ContMDiffAt.sum_sectionAlong Finset.univ _ hb
    (fun i _ ↦ (hg i).rankOne_bundle (hmetric := hmetric) (W := W)
      (targetNorm := inferInstanceAs (∀ y : C, NormedAddCommGroup (W y))) (hg i))
  refine hs.congr_of_eventuallyEq ?_
  filter_upwards [hspan] with y hy
  apply congrArg (TotalSpace.mk' (F →L[ℝ] F)
    (E := fun z ↦ W z →L[ℝ] W z) (b y))
  rw [InnerProductSpace.starProjection_eq_sum_rankOne_gramSchmidtNormed
    (fun i ↦ v i y) hy]

variable {E V H G M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup V] [NormedSpace ℂ V]
  [FiniteDimensional ℂ V]
  [TopologicalSpace H] [TopologicalSpace G]
  {I : ModelWithCorners ℂ E H} {J : ModelWithCorners ℂ V G}
  [J.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M]
  [TopologicalSpace N] [ChartedSpace G N]
  [IsManifold J 1 N]
  {n : ℕ∞ω}

local instance : VectorBundle ℝ V (TangentSpace J : N → Type _) :=
  VectorBundle.restrictScalars ℝ ℂ V (TangentSpace J : N → Type _)

/-- A smoothly varying Hermitian metric on the native complex tangent bundle, expressed as an
`i`-invariant real metric after restriction of scalars. -/
class HermitianTangentBundle where
  metric : ContMDiffRiemannianMetric (J.restrictScalars ℝ) ∞ V
    (TangentSpace J : N → Type _)
  inner_smul_I : ∀ y (v w : TangentSpace J y),
    metric.inner y (Complex.I • v) (Complex.I • w) = metric.inner y v w

variable [HermitianTangentBundle (J := J) (N := N)]

local instance : RiemannianBundle (TangentSpace J : N → Type _) :=
  ⟨(HermitianTangentBundle.metric (J := J) (N := N)).toRiemannianMetric⟩

local instance : IsContMDiffRiemannianBundle (J.restrictScalars ℝ) ∞ V
    (TangentSpace J : N → Type _) := inferInstance

local instance : IsContinuousRiemannianBundle V (TangentSpace J : N → Type _) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := J.restrictScalars ℝ) (n := ∞)

local instance : ContinuousFiberNorm V (TangentSpace J : N → Type _) :=
  inferInstance

-- Install the metric norm while fixing the inherited additive structure to the native tangent
-- one. This specializes the no-diamond construction used by `RiemannianBundle`.
local instance (y : N) : NormedAddCommGroup (TangentSpace J y) :=
  let h := (HermitianTangentBundle.metric (J := J) (N := N)).toRiemannianMetric
  (h.toCore y).toNormedAddCommGroupOfTopology (h.continuousAt y) (h.isVonNBounded y)

local instance (y : N) : InnerProductSpace ℂ (TangentSpace J y) :=
  (HermitianTangentBundle.metric (J := J) (N := N)).complexInnerProductSpace
    (HermitianTangentBundle.inner_smul_I (J := J) (N := N)) y

local instance (y : N) : CompleteSpace (TangentSpace J y) :=
  FiniteDimensional.completeSpace ℂ (TangentSpace J y)

private theorem starProjection_restrictScalars_apply_hermitian (y : N)
    (K : Submodule ℂ (TangentSpace J y)) [hK : K.HasOrthogonalProjection]
    (hKr : (K.restrictScalars ℝ).HasOrthogonalProjection) (v : TangentSpace J y) :
    let _ := hKr
    (K.restrictScalars ℝ).starProjection v = K.starProjection v := by
  let _ := hKr
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (K.starProjection_apply_mem v) fun w hw ↦ ?_
  have hc := K.starProjection_inner_eq_zero v w (by exact hw)
  have hre := congrArg Complex.re hc
  simpa [HermitianTangentBundle.metric,
    HermitianTangentBundle.inner_smul_I,
    ContMDiffRiemannianMetric.complexInnerProductSpace_inner] using hre

private theorem isTopCompl_tangentRange_hermitian
    (f : SmoothEmbedding I J n M N) (x : M) (hn : n ≠ 0) :
    Submodule.IsTopCompl (f.isImmersion.tangentRange x hn)
      (Submodule.orthogonal (f.isImmersion.tangentRange x hn)) := by
  have hclosed : IsClosed
      (f.isImmersion.tangentRange x hn : Set (TangentSpace J (f x))) :=
    f.isImmersion.isClosed_tangentRange x hn
  let : CompleteSpace (f.isImmersion.tangentRange x hn) := hclosed.completeSpace_coe
  exact (f.isImmersion.tangentRange x hn).isTopCompl_orthogonal

/-- The intrinsic complex normal space, identified with the Hermitian orthogonal complement of
the range of the native complex manifold differential. -/
def complexNormalSpaceOrthogonalComplementEquiv
    (f : SmoothEmbedding I J n M N) (x : M) (hn : n ≠ 0) :
    f.isImmersion.NormalSpace x hn ≃L[ℂ]
      Submodule.orthogonal (f.isImmersion.tangentRange x hn) :=
  f.normalSpaceComplementEquiv x hn (isTopCompl_tangentRange_hermitian f x hn)

/-- The unique Hermitian-orthogonal representative of an intrinsic complex normal class. -/
def complexNormalRepresentative (f : SmoothEmbedding I J n M N) (x : M) (hn : n ≠ 0) :
    f.isImmersion.NormalSpace x hn →L[ℂ] TangentSpace J (f x) :=
  f.complementRepresentative x hn (isTopCompl_tangentRange_hermitian f x hn)

/-- The Hermitian representative is the vector supplied by the orthogonal-complement
equivalence. -/
theorem complexNormalRepresentative_apply (f : SmoothEmbedding I J n M N) (x : M)
    (hn : n ≠ 0) (u : f.isImmersion.NormalSpace x hn) :
    f.complexNormalRepresentative x hn u =
      f.complexNormalSpaceOrthogonalComplementEquiv x hn u :=
  f.complementRepresentative_apply x hn (isTopCompl_tangentRange_hermitian f x hn) u

/-- Under the complement equivalence, the class of an ambient vector is its Hermitian orthogonal
projection. -/
@[simp]
theorem complexNormalSpaceOrthogonalComplementEquiv_normalClass
    (f : SmoothEmbedding I J n M N) (x : M) (hn : n ≠ 0)
    (v : TangentSpace J (f x)) :
    f.complexNormalSpaceOrthogonalComplementEquiv x hn (f.isImmersion.normalClass x hn v) =
      (Submodule.orthogonal (f.isImmersion.tangentRange x hn)).orthogonalProjectionOnto v := by
  apply (f.complexNormalSpaceOrthogonalComplementEquiv x hn).symm.injective
  rw [ContinuousLinearEquiv.symm_apply_apply]
  rw [complexNormalSpaceOrthogonalComplementEquiv,
    f.normalSpaceComplementEquiv_symm_apply x hn
      (isTopCompl_tangentRange_hermitian f x hn)]
  apply (f.isImmersion.normalClass_eq_iff x hn _ _).mpr
  rw [Submodule.coe_orthogonalProjectionOnto_apply, Submodule.starProjection_orthogonal_val,
    sub_sub_cancel]
  exact (f.isImmersion.tangentRange x hn).starProjection_apply_mem v

/-- The Hermitian representative of the class of an ambient vector is its orthogonal projection
onto the complement of the native complex tangent range. -/
@[simp]
theorem complexNormalRepresentative_normalClass (f : SmoothEmbedding I J n M N) (x : M)
    (hn : n ≠ 0) (v : TangentSpace J (f x)) :
    f.complexNormalRepresentative x hn (f.isImmersion.normalClass x hn v) =
      (Submodule.orthogonal (f.isImmersion.tangentRange x hn)).starProjection v := by
  rw [complexNormalRepresentative_apply,
    complexNormalSpaceOrthogonalComplementEquiv_normalClass,
    Submodule.coe_orthogonalProjectionOnto_apply]

/-- Taking the original intrinsic normal class of the Hermitian representative is the identity.
Thus the representative is a complex-linear right inverse of the native quotient map. -/
@[simp]
theorem normalClass_complexNormalRepresentative (f : SmoothEmbedding I J n M N) (x : M)
    (hn : n ≠ 0) (u : f.isImmersion.NormalSpace x hn) :
    f.isImmersion.normalClass x hn (f.complexNormalRepresentative x hn u) = u :=
  f.normalClass_complementRepresentative x hn (isTopCompl_tangentRange_hermitian f x hn) u

/-- Hermitian representatives are perpendicular to the image of the native complex
differential. -/
theorem complexNormalRepresentative_mem_orthogonal (f : SmoothEmbedding I J n M N) (x : M)
    (hn : n ≠ 0) (u : f.isImmersion.NormalSpace x hn) :
    f.complexNormalRepresentative x hn u ∈
      Submodule.orthogonal (f.isImmersion.tangentRange x hn) :=
  f.complementRepresentative_mem x hn (isTopCompl_tangentRange_hermitian f x hn) u

/-- Characterization, and hence uniqueness, of the Hermitian representative. -/
theorem complexNormalRepresentative_eq_iff (f : SmoothEmbedding I J n M N) (x : M)
    (hn : n ≠ 0) (u : f.isImmersion.NormalSpace x hn) (w : TangentSpace J (f x)) :
    f.complexNormalRepresentative x hn u = w ↔
      w ∈ Submodule.orthogonal (f.isImmersion.tangentRange x hn) ∧
        f.isImmersion.normalClass x hn w = u :=
  f.complementRepresentative_eq_iff x hn (isTopCompl_tangentRange_hermitian f x hn) u w

/-- The Hermitian splitting of the native complex tangent--normal sequence. -/
def complexTangentProdNormalEquiv (f : SmoothEmbedding I J n M N) (hn : n ≠ 0) (x : M) :
    (TangentSpace I x × f.isImmersion.NormalSpace x hn) ≃L[ℂ] TangentSpace J (f x) :=
  ((f.isImmersion.tangentSpaceEquivTangentRange x hn).prodCongr
    (f.complexNormalSpaceOrthogonalComplementEquiv x hn)).trans
    (Submodule.prodEquivOfIsTopCompl _ _ (isTopCompl_tangentRange_hermitian f x hn))

/-- The forward Hermitian splitting is `(a, u) ↦ df_x a + r_x u`. -/
@[simp]
theorem complexTangentProdNormalEquiv_apply (f : SmoothEmbedding I J n M N) (hn : n ≠ 0)
    (x : M) (p : TangentSpace I x × f.isImmersion.NormalSpace x hn) :
    f.complexTangentProdNormalEquiv hn x p =
      mfderiv I J f x p.1 + f.complexNormalRepresentative x hn p.2 := by
  simp [complexTangentProdNormalEquiv, Submodule.prodEquivOfIsTopCompl_apply,
    complexNormalRepresentative_apply]

/-- The normal component of the inverse Hermitian splitting is the original normal quotient
class, independently of the metric. -/
@[simp]
theorem snd_complexTangentProdNormalEquiv_symm_apply (f : SmoothEmbedding I J n M N)
    (hn : n ≠ 0) (x : M) (w : TangentSpace J (f x)) :
    ((f.complexTangentProdNormalEquiv hn x).symm w).2 =
      f.isImmersion.normalClass x hn w := by
  obtain ⟨p, rfl⟩ := (f.complexTangentProdNormalEquiv hn x).surjective w
  rw [ContinuousLinearEquiv.symm_apply_apply]
  simp

section Continuity

variable {m : ℕ∞ω} [FiniteDimensional ℂ E] [IsManifold I (m + 1) M]

omit [FiniteDimensional ℂ V] in
/-- Near a point of the pullback ambient tangent bundle, a complex tangent-range frame and its
`i`-multiples form a smooth real frame of the scalar-restricted tangent range. -/
private theorem exists_local_real_tangentRangeFrame [I.Boundaryless]
    (f : SmoothEmbedding I J n M N) (hn : n ≠ 0) (hm : m + 1 ≤ n)
    (p : TotalSpace V ((f : M → N) *ᵖ (TangentSpace J))) :
    ∃ v : Fin (2 * Module.finrank ℂ E) → (y : M) → TangentSpace J (f y),
      (∀ j, ContMDiffAt (I.restrictScalars ℝ)
        ((J.restrictScalars ℝ).prod 𝓘(ℝ, V)) m
          (fun y ↦ TotalSpace.mk' V (f y) (v j y)) p.proj) ∧
      LinearIndependent ℝ (fun j ↦ v j p.proj) ∧
      ∀ᶠ y in nhds p.proj, Submodule.span ℝ (Set.range (fun j ↦ v j y)) =
        (f.isImmersion.tangentRange y hn).restrictScalars ℝ := by
  obtain ⟨U, hU, hpU, X, hX, hXn⟩ := hasLocalContMDiffSubbundleFrames_iff.mp
    (f.hasLocalContMDiffSubbundleFrames_tangentRange hn hm) p.proj
  let r := Module.finrank ℂ E
  let v (j : Fin (2 * r)) (y : M) := complexToRealFamily (fun i : Fin r ↦ X i y) j
  have hv (j : Fin (2 * r)) : ContMDiffAt (I.restrictScalars ℝ)
      ((J.restrictScalars ℝ).prod 𝓘(ℝ, V)) m
      (fun y ↦ TotalSpace.mk' V (f y) (v j y)) p.proj := by
    obtain ⟨⟨i, k⟩, rfl⟩ := (complexRealIndexEquiv r).surjective j
    rw [show v (complexRealIndexEquiv r (i, k)) =
      fun y ↦ Complex.basisOneI k • X i y by
        funext y
        exact complexToRealFamily_complexRealIndexEquiv (fun i : Fin r ↦ X i y) i k]
    have hXi : ContMDiffAt I (J.prod 𝓘(ℂ, V)) m
        (fun y ↦ TotalSpace.mk' V (f y) (X i y)) p.proj :=
      ((Pullback.contMDiffAt_iff f (f.contMDiff.of_le
        ((le_add_right le_rfl).trans hm)).contMDiffAt).1
        ((hXn i).contMDiffAt (hU.mem_nhds hpU))).2
    exact (contMDiffAt_const (c := Complex.basisOneI k)).smul_totalSpace <| by
      simpa only [ModelWithCorners.restrictScalars_prod,
        modelWithCornersSelf_restrictScalars] using hXi.restrictScalars ℝ
  refine ⟨v, hv, ?_, ?_⟩
  · have h := linearIndependent_smul Complex.basisOneI.linearIndependent
      (hX.linearIndependent hpU)
    refine (linearIndependent_equiv'
      ((Equiv.prodComm (Fin 2) (Fin r)).trans (complexRealIndexEquiv r)) ?_).mp h
    funext ⟨k, i⟩
    exact complexToRealFamily_complexRealIndexEquiv (fun i : Fin r ↦ X i p.proj) i k
  · filter_upwards [hU.mem_nhds hpU] with y hy
    change Submodule.span ℝ
      (Set.range (complexToRealFamily (fun i : Fin (Module.finrank ℂ E) ↦ X i y))) = _
    rw [span_range_complexToRealFamily]
    exact congrArg (Submodule.restrictScalars ℝ) (hX.span_eq hy)

/-- After restricting scalars to `ℝ`, the orthogonal projection onto the native complex tangent
range is `C^m`.  Locally a complex tangent frame is replaced by the real frame
`e₀, i e₀, e₁, i e₁, …`; real Gram–Schmidt then computes the same projection. -/
theorem contMDiff_tangentRangeStarProjection_restrictScalars
    [I.Boundaryless] (f : SmoothEmbedding I J n M N) (hn : n ≠ 0)
    (hm : m + 1 ≤ n) (hm_top : m ≤ (∞ : ℕ∞ω)) :
    ContMDiff ((I.restrictScalars ℝ).prod 𝓘(ℝ, V))
      ((J.restrictScalars ℝ).prod 𝓘(ℝ, V)) m
      (fun p : TotalSpace V ((f : M → N) *ᵖ (TangentSpace J)) ↦
        (⟨f p.proj, (f.isImmersion.tangentRange p.proj hn).starProjection p.snd⟩ :
          TangentBundle J N)) := by
  have hf : ContMDiff (I.restrictScalars ℝ) (J.restrictScalars ℝ) m f :=
    (f.contMDiff.of_le ((le_add_right le_rfl).trans hm)).restrictScalars ℝ
  intro p
  obtain ⟨v, hv, hli, hspan⟩ := f.exists_local_real_tangentRangeFrame hn hm p
  let _ (y : M) : (f.isImmersion.tangentRange y hn).HasOrthogonalProjection := by
    let _ : CompleteSpace (f.isImmersion.tangentRange y hn) :=
      (f.isImmersion.isClosed_tangentRange y hn).completeSpace_coe
    exact Submodule.HasOrthogonalProjection.ofCompleteSpace _
  let _ (y : M) : ((f.isImmersion.tangentRange y hn).restrictScalars ℝ).HasOrthogonalProjection :=
    by
      let _ : CompleteSpace ((f.isImmersion.tangentRange y hn).restrictScalars ℝ) :=
        (f.isImmersion.isClosed_tangentRange y hn).completeSpace_coe
      exact Submodule.HasOrthogonalProjection.ofCompleteSpace _
  let _ : IsContMDiffRiemannianBundle (J.restrictScalars ℝ) m V
      (TangentSpace J : N → Type _) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) hm_top
  have hfield := contMDiffAt_starProjection_bundle_of_eventually_span_eq
    (m := m) (b := f) (K := fun y ↦ (f.isImmersion.tangentRange y hn).restrictScalars ℝ)
    (v := v) (hf p.proj) hv hli hspan
  have hbase := contMDiffAt_proj ((f : M → N) *ᵖ (TangentSpace J)) (n := m)
    (IB := (I.restrictScalars ℝ)) (p := p)
  have hfield' := hfield.comp p hbase
  have hlift : ContMDiffAt ((I.restrictScalars ℝ).prod 𝓘(ℝ, V))
      ((J.restrictScalars ℝ).prod 𝓘(ℝ, V)) m
      (fun q : TotalSpace V ((f : M → N) *ᵖ (TangentSpace J)) ↦
        (⟨f q.proj, q.snd⟩ : TangentBundle J N)) p :=
    (Pullback.contMDiff_lift (E := TangentSpace J) f hf).contMDiffAt
  exact (hfield'.clm_bundle_apply hlift).congr_of_eventuallyEq
    (.of_forall fun q ↦ congrArg (TotalSpace.mk (f q.proj))
      (starProjection_restrictScalars_apply_hermitian
        (f q.proj) (f.isImmersion.tangentRange q.proj hn) (inferInstance) q.snd).symm)

/-- After restricting scalars to `ℝ`, projection to the Hermitian orthogonal complement of the
complex tangent range is `C^m`. -/
theorem contMDiff_orthogonalTangentRangeStarProjection_restrictScalars
    [I.Boundaryless] (f : SmoothEmbedding I J n M N) (hn : n ≠ 0)
    (hm : m + 1 ≤ n) (hm_top : m ≤ (∞ : ℕ∞ω)) :
    ContMDiff ((I.restrictScalars ℝ).prod 𝓘(ℝ, V))
      ((J.restrictScalars ℝ).prod 𝓘(ℝ, V)) m
      (fun p : TotalSpace V ((f : M → N) *ᵖ (TangentSpace J)) ↦
        (⟨f p.proj,
          (Submodule.orthogonal (f.isImmersion.tangentRange p.proj hn)).starProjection p.snd⟩ :
          TangentBundle J N)) := by
  have hf : ContMDiff (I.restrictScalars ℝ) (J.restrictScalars ℝ) m f :=
    (f.contMDiff.of_le ((le_add_right le_rfl).trans hm)).restrictScalars ℝ
  have hlift : ContMDiff ((I.restrictScalars ℝ).prod 𝓘(ℝ, V))
      ((J.restrictScalars ℝ).prod 𝓘(ℝ, V)) m
      (fun p : TotalSpace V ((f : M → N) *ᵖ (TangentSpace J)) ↦
        (⟨f p.proj, p.snd⟩ : TangentBundle J N)) :=
    Pullback.contMDiff_lift (E := TangentSpace J) f hf
  have htangent := f.contMDiff_tangentRangeStarProjection_restrictScalars hn hm hm_top
  exact (hlift.sub_sectionAlong htangent).congr fun p ↦ by
    apply congrArg (TotalSpace.mk (f p.proj))
    rw [Submodule.starProjection_orthogonal']
    rfl

omit [HermitianTangentBundle (J := J) (N := N)] in
/-- **Real-smooth descent through the native complex normal quotient.**  A map on the intrinsic
complex normal bundle is `C^m` after scalar restriction whenever its value on every ambient
normal class is `C^m`.  The proof restricts the existing complex-smooth local quotient lifts to
`ℝ`; it does not replace the native complex quotient by a separate real quotient. -/
theorem contMDiff_normalBundle_restrictScalars_of_contMDiff_normalClass
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P] [FiniteDimensional ℂ P]
    [I.Boundaryless] [IsManifold J (m + 1) N]
    (f : SmoothEmbedding I J n M N) (hn : n ≠ 0) (hm : m + 1 ≤ n)
    (hdim : Module.finrank ℂ P = Module.finrank ℂ V - Module.finrank ℂ E)
    (r : (x : M) → f.isImmersion.NormalSpace x hn → TangentSpace J (f x))
    (hr : ContMDiff ((I.restrictScalars ℝ).prod 𝓘(ℝ, V))
      ((J.restrictScalars ℝ).prod 𝓘(ℝ, V)) m
      (fun p : TotalSpace V ((f : M → N) *ᵖ (TangentSpace J)) ↦
        (⟨f p.proj, r p.proj (f.isImmersion.normalClass p.proj hn p.snd)⟩ :
          TangentBundle J N))) :
    haveI : IsManifold I 1 M := .of_le (n := m + 1) le_add_self
    haveI : IsManifold J 1 N := .of_le (n := m + 1) le_add_self
    letI := f.normalSpaceFiberBundle hn hdim
    ContMDiff ((I.restrictScalars ℝ).prod 𝓘(ℝ, P))
      ((J.restrictScalars ℝ).prod 𝓘(ℝ, V)) m
      (fun p : TotalSpace P (fun x ↦ f.isImmersion.NormalSpace x hn) ↦
        (⟨f p.proj, r p.proj p.snd⟩ : TangentBundle J N)) := by
  have : IsManifold I 1 M := .of_le (n := m + 1) le_add_self
  have : IsManifold J 1 N := .of_le (n := m + 1) le_add_self
  let _ := f.normalSpaceFiberBundle hn hdim
  let q := fun p : TotalSpace P (fun x ↦ f.isImmersion.NormalSpace x hn) ↦
    (⟨f p.proj, r p.proj p.snd⟩ : TangentBundle J N)
  have hr' : ContMDiff ((I.restrictScalars ℝ).prod 𝓘(ℝ, V))
      ((J.restrictScalars ℝ).prod 𝓘(ℝ, V)) m
      (q ∘ f.normalQuotientMap hn) := by
    convert hr using 1
    funext p
    rw [Function.comp_apply, normalQuotientMap_apply]
  intro p
  obtain ⟨U, hU, hp, s, hs, hright⟩ :=
    f.exists_contMDiffOn_normalQuotientMap_rightInverse hn hm hdim p
  have hsR : ContMDiffOn ((I.restrictScalars ℝ).prod 𝓘(ℝ, P))
      ((I.restrictScalars ℝ).prod 𝓘(ℝ, V)) m s U := by
    simpa only [ModelWithCorners.restrictScalars_prod,
      modelWithCornersSelf_restrictScalars] using hs.restrictScalars ℝ
  have hs' := hsR.contMDiffAt (hU.mem_nhds hp)
  exact ((hr' (s p)).comp p hs').congr_of_eventuallyEq
    ((hright.eventuallyEq_of_mem (hU.mem_nhds hp)).fun_comp q).symm

/-- The unique Hermitian representative of the native complex normal class is `C^m` after
restricting the complex bundle charts to `ℝ`. -/
theorem contMDiff_complexNormalRepresentative_restrictScalars
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P] [FiniteDimensional ℂ P]
    [I.Boundaryless] [IsManifold J (m + 1) N]
    (f : SmoothEmbedding I J n M N) (hn : n ≠ 0) (hm : m + 1 ≤ n)
    (hm_top : m ≤ (∞ : ℕ∞ω))
    (hdim : Module.finrank ℂ P = Module.finrank ℂ V - Module.finrank ℂ E) :
    haveI : IsManifold I 1 M := .of_le (n := m + 1) le_add_self
    haveI : IsManifold J 1 N := .of_le (n := m + 1) le_add_self
    letI := f.normalSpaceFiberBundle hn hdim
    ContMDiff ((I.restrictScalars ℝ).prod 𝓘(ℝ, P))
      ((J.restrictScalars ℝ).prod 𝓘(ℝ, V)) m
      (fun p : TotalSpace P (fun x ↦ f.isImmersion.NormalSpace x hn) ↦
        (⟨f p.proj, f.complexNormalRepresentative p.proj hn p.snd⟩ :
          TangentBundle J N)) := by
  apply f.contMDiff_normalBundle_restrictScalars_of_contMDiff_normalClass hn hm hdim
    (r := fun x ↦ f.complexNormalRepresentative x hn)
  exact (f.contMDiff_orthogonalTangentRangeStarProjection_restrictScalars hn hm hm_top).congr
    fun p ↦ by
      apply congrArg (TotalSpace.mk (f p.proj))
      exact f.complexNormalRepresentative_normalClass p.proj hn p.snd

/-- The total Hermitian tangent--normal splitting is `C^m` over the underlying real manifold.
The codomain is the actual pullback of the ambient complex tangent bundle. -/
theorem contMDiff_complexTangentProdNormalEquiv_restrictScalars
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P] [FiniteDimensional ℂ P]
    [I.Boundaryless] [IsManifold J (m + 1) N]
    (f : SmoothEmbedding I J n M N) (hn : n ≠ 0) (hm : m + 1 ≤ n)
    (hm_top : m ≤ (∞ : ℕ∞ω))
    (hdim : Module.finrank ℂ P = Module.finrank ℂ V - Module.finrank ℂ E) :
    haveI : IsManifold I 1 M := .of_le (n := m + 1) le_add_self
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    ContMDiff ((I.restrictScalars ℝ).prod 𝓘(ℝ, E × P))
      ((I.restrictScalars ℝ).prod 𝓘(ℝ, V)) m
      (fun p : TotalSpace (E × P)
          ((TangentSpace I : M → Type _) ×ᵇ fun x ↦ f.isImmersion.NormalSpace x hn) ↦
        (⟨p.proj, f.complexTangentProdNormalEquiv hn p.proj p.snd⟩ :
          TotalSpace V ((f : M → N) *ᵖ (TangentSpace J)))) := by
  have : IsManifold I 1 M := .of_le (n := m + 1) le_add_self
  let _ := f.normalSpaceFiberBundle hn hdim
  let _ := f.normalSpaceVectorBundle hn hdim
  let _ := f.normalSpaceContMDiffVectorBundle hn hm hdim
  let _ := TangentBundle.contMDiffVectorBundle (I := I) (M := M) (n := m)
  let _ := VectorBundle.restrictScalars ℝ ℂ E (TangentSpace I : M → Type _)
  let _ := ContMDiffVectorBundle.restrictScalars ℝ
    (inferInstance : ContMDiffVectorBundle m E (TangentSpace I : M → Type _) I)
  let _ := VectorBundle.restrictScalars ℝ ℂ P
    (fun x ↦ f.isImmersion.NormalSpace x hn)
  let _ := ContMDiffVectorBundle.restrictScalars ℝ
    (inferInstance : ContMDiffVectorBundle m P
      (fun x ↦ f.isImmersion.NormalSpace x hn) I)
  have hTf := (f.contMDiff.contMDiff_tangentMap (by simpa using hm)).restrictScalars ℝ
  simp only [ModelWithCorners.restrictScalars_prod,
    modelWithCornersSelf_restrictScalars] at hTf
  have hfst := Bundle.Prod.contMDiff_fst (n := m) (I := I.restrictScalars ℝ)
    (F₁ := E) (F₂ := P) (E₁ := TangentSpace I)
    (E₂ := fun x ↦ f.isImmersion.NormalSpace x hn)
  have hsnd := Bundle.Prod.contMDiff_snd (n := m) (I := I.restrictScalars ℝ)
    (F₁ := E) (F₂ := P) (E₁ := TangentSpace I)
    (E₂ := fun x ↦ f.isImmersion.NormalSpace x hn)
  have htan := hTf.comp hfst
  have hnormal :=
    (f.contMDiff_complexNormalRepresentative_restrictScalars hn hm hm_top hdim).comp
      hsnd
  have hsum := htan.add_sectionAlong hnormal
  have hf : ContMDiff (I.restrictScalars ℝ) (J.restrictScalars ℝ) m f :=
    (f.contMDiff.of_le ((le_add_right le_rfl).trans hm)).restrictScalars ℝ
  apply (Pullback.contMDiff_iff f hf).2
  refine ⟨contMDiff_proj _, ?_⟩
  exact hsum.congr fun p ↦ by
    apply congrArg (TotalSpace.mk (f p.proj))
    rw [f.complexTangentProdNormalEquiv_apply]

/-- The inverse total tangent--normal splitting is `C^m` after scalar restriction. -/
theorem contMDiff_complexTangentProdNormalEquiv_symm_restrictScalars
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P] [FiniteDimensional ℂ P]
    [I.Boundaryless] [IsManifold J (m + 1) N]
    (f : SmoothEmbedding I J n M N) (hn : n ≠ 0) (hm : m + 1 ≤ n)
    (hm_top : m ≤ (∞ : ℕ∞ω))
    (hdim : Module.finrank ℂ P = Module.finrank ℂ V - Module.finrank ℂ E) :
    haveI : IsManifold I 1 M := .of_le (n := m + 1) le_add_self
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    ContMDiff ((I.restrictScalars ℝ).prod 𝓘(ℝ, V))
      ((I.restrictScalars ℝ).prod 𝓘(ℝ, E × P)) m
      (fun p : TotalSpace V ((f : M → N) *ᵖ (TangentSpace J)) ↦
        (⟨p.proj, (f.complexTangentProdNormalEquiv hn p.proj).symm p.snd⟩ :
          TotalSpace (E × P)
            ((TangentSpace I : M → Type _) ×ᵇ fun x ↦ f.isImmersion.NormalSpace x hn))) := by
  have : IsManifold I 1 M := .of_le (n := m + 1) le_add_self
  let _ := f.normalSpaceFiberBundle hn hdim
  let _ := f.normalSpaceVectorBundle hn hdim
  let _ := f.normalSpaceContMDiffVectorBundle hn hm hdim
  let _ := TangentBundle.contMDiffVectorBundle (I := I) (M := M) (n := m)
  let _ := VectorBundle.restrictScalars ℝ ℂ E (TangentSpace I : M → Type _)
  let _ := ContMDiffVectorBundle.restrictScalars ℝ
    (inferInstance : ContMDiffVectorBundle m E (TangentSpace I : M → Type _) I)
  let _ := VectorBundle.restrictScalars ℝ ℂ P
    (fun x ↦ f.isImmersion.NormalSpace x hn)
  let _ := ContMDiffVectorBundle.restrictScalars ℝ
    (inferInstance : ContMDiffVectorBundle m P
      (fun x ↦ f.isImmersion.NormalSpace x hn) I)
  let e (x : M) :
      (TangentSpace I x × f.isImmersion.NormalSpace x hn) ≃L[ℝ]
        TangentSpace J (f x) :=
    { toLinearEquiv :=
        (f.complexTangentProdNormalEquiv hn x).toLinearEquiv.restrictScalars ℝ
      continuous_toFun := (f.complexTangentProdNormalEquiv hn x).continuous
      continuous_invFun := (f.complexTangentProdNormalEquiv hn x).symm.continuous }
  have he := f.contMDiff_complexTangentProdNormalEquiv_restrictScalars hn hm hm_top hdim
  have he' : ContMDiff ((I.restrictScalars ℝ).prod 𝓘(ℝ, E × P))
      ((I.restrictScalars ℝ).prod 𝓘(ℝ, V)) m
      (fun p : TotalSpace (E × P)
          ((TangentSpace I : M → Type _) ×ᵇ fun x ↦ f.isImmersion.NormalSpace x hn) ↦
        TotalSpace.mk' V (E := (f : M → N) *ᵖ (TangentSpace J)) p.proj
          (e p.proj p.snd)) := by
    exact he.congr fun p ↦ by
      apply TotalSpace.ext rfl
      rfl
  exact contMDiff_bundle_symm (IB := I.restrictScalars ℝ) (n := m)
    (F₁ := E × P) (F₂ := V)
    (E₁ := (TangentSpace I : M → Type _) ×ᵇ fun x ↦ f.isImmersion.NormalSpace x hn)
    (E₂ := (f : M → N) *ᵖ (TangentSpace J))
    e he'

omit [FiniteDimensional ℂ E] in
/-- On total spaces, the Hermitian representative is a right inverse of the existing intrinsic
normal quotient map. -/
@[simp]
theorem normalQuotientMap_complexNormalRepresentative
    (f : SmoothEmbedding I J n M N) (hn : n ≠ 0) {K : Type*}
    (p : TotalSpace K (fun x ↦ f.isImmersion.NormalSpace x hn)) :
    f.normalQuotientMap (K := K) hn
        (⟨p.proj, f.complexNormalRepresentative p.proj hn p.snd⟩ :
          TotalSpace V ((f : M → N) *ᵖ (TangentSpace J))) = p := by
  rw [normalQuotientMap_apply]
  exact TotalSpace.ext rfl <|
    heq_of_eq (f.normalClass_complexNormalRepresentative p.proj hn p.snd)

/-- The Hermitian representative is continuous on the intrinsic normal total space.  The proof
uses the quotient topology and the local complex tangent-range frames: on an ambient lift it is
the orthogonal projection to the complementary subbundle. -/
theorem continuous_complexNormalRepresentative
    (f : SmoothEmbedding I J n M N) (hn : n ≠ 0) (hm : m + 1 ≤ n)
    {K : Type*} :
    letI := f.instTopologicalSpaceNormalBundle (K := K) hn
    Continuous
      (fun p : TotalSpace K (fun x ↦ f.isImmersion.NormalSpace x hn) ↦
        (⟨p.proj, f.complexNormalRepresentative p.proj hn p.snd⟩ :
          TotalSpace V ((f : M → N) *ᵖ (TangentSpace J)))) := by
  let _ := f.instTopologicalSpaceNormalBundle (K := K) hn
  rw [f.continuous_normalBundle_iff hn]
  have hProjection : ∀ x : M,
      (f.isImmersion.tangentRange x hn).HasOrthogonalProjection :=
    fun x ↦ by
      let _ : CompleteSpace (f.isImmersion.tangentRange x hn) :=
        (f.isImmersion.isClosed_tangentRange x hn).completeSpace_coe
      exact Submodule.HasOrthogonalProjection.ofCompleteSpace _
  have hW :=
    (f.hasLocalContMDiffSubbundleFrames_tangentRange hn hm).hasLocalSubbundleFrames
  have htangent : Continuous fun p :
      TotalSpace V ((f : M → N) *ᵖ (TangentSpace J)) ↦
        (⟨p.proj, (f.isImmersion.tangentRange p.proj hn).starProjection p.snd⟩ :
          TotalSpace V ((f : M → N) *ᵖ (TangentSpace J))) := by
    exact @TauCeti.HasLocalSubbundleFrames.continuous_starProjection
      ℂ M V _ _ _ _ ((f : M → N) *ᵖ (TangentSpace J)) _ _ _ _ _ _
      (Module.finrank ℂ E) (fun x ↦ f.isImmersion.tangentRange x hn) hW hProjection
  have hproj := (continuous_id : Continuous fun p :
      TotalSpace V ((f : M → N) *ᵖ (TangentSpace J)) ↦ p).sub_totalSpace ℂ htangent
  exact hproj.congr fun p ↦ by
    simp only [Function.comp_apply]
    rw [f.normalQuotientMap_apply (K := K) hn p]
    apply congrArg (TotalSpace.mk p.proj)
    rw [f.complexNormalRepresentative_normalClass p.proj hn p.snd,
      Submodule.starProjection_orthogonal']
    rfl

end Continuity

section Diagonal

variable {X K P : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [TopologicalSpace K] {L : ModelWithCorners ℂ X K} [L.Boundaryless]
  [TopologicalSpace P] [ChartedSpace K P] [IsManifold L ∞ P]

/-- For the diagonal quotient coordinate `u = w - v`, the product-Hermitian orthogonal
representative is `(-u / 2, u / 2)`. -/
def diagonalHermitianRepresentative (x : P) :
    (diagonal (I := L) (M := P)).isImmersion.NormalSpace x (by simp) →L[ℂ]
      TangentSpace (L.prod L) (x, x) :=
  (TauCeti.Manifold.tangentSpaceProdEquiv (I := L) (J := L) (x, x)).symm.toContinuousLinearMap.comp
    (((-(2 : ℂ)⁻¹) • (diagonalNormalEquiv (I := L) x).toContinuousLinearMap).prod
      ((2 : ℂ)⁻¹ • (diagonalNormalEquiv (I := L) x).toContinuousLinearMap))

/-- Native product tangent coordinates of the product-Hermitian diagonal representative. -/
@[simp]
theorem tangentSpaceProdEquiv_diagonalHermitianRepresentative (x : P)
    (u : (diagonal (I := L) (M := P)).isImmersion.NormalSpace x (by simp)) :
    TauCeti.Manifold.tangentSpaceProdEquiv (I := L) (J := L) (x, x)
        (diagonalHermitianRepresentative (L := L) x u) =
      (-(2 : ℂ)⁻¹ • diagonalNormalEquiv (I := L) x u,
        (2 : ℂ)⁻¹ • diagonalNormalEquiv (I := L) x u) := by
  simp [diagonalHermitianRepresentative]

/-- The product-Hermitian representative is a right inverse to the existing diagonal normal
quotient.  The proof uses its native coordinate `w - v`. -/
@[simp]
theorem diagonal_normalClass_diagonalHermitianRepresentative (x : P)
    (u : (diagonal (I := L) (M := P)).isImmersion.NormalSpace x (by simp)) :
    (diagonal (I := L)).isImmersion.normalClass x (by simp)
      (diagonalHermitianRepresentative (L := L) x u) = u := by
  apply (diagonalNormalEquiv (I := L) x).injective
  erw [diagonalNormalEquiv_normalClass]
  rw [tangentSpaceProdEquiv_diagonalHermitianRepresentative]
  simp only [neg_smul, sub_neg_eq_add]
  rw [← add_smul]
  norm_num

/-- The two native product components of the diagonal Hermitian representative sum to zero.  For
the product of the same Hermitian metric on both factors, this is precisely orthogonality to every
diagonal tangent vector `(a, a)`. -/
theorem diagonalHermitianRepresentative_components_add_eq_zero (x : P)
    (u : (diagonal (I := L) (M := P)).isImmersion.NormalSpace x (by simp)) :
    let p := TauCeti.Manifold.tangentSpaceProdEquiv (I := L) (J := L) (x, x)
      (diagonalHermitianRepresentative (L := L) x u)
    p.1 + p.2 = 0 := by
  rw [tangentSpaceProdEquiv_diagonalHermitianRepresentative]
  simp

/-- The diagonal splitting associated to the product Hermitian metric. -/
def diagonalHermitianTangentNormalEquiv (x : P) :
    (TangentSpace L x ×
      (diagonal (I := L) (M := P)).isImmersion.NormalSpace x (by simp)) ≃L[ℂ]
      TangentSpace (L.prod L) (x, x) := by
  let center : (TangentSpace L x × TangentSpace L x) ≃L[ℂ]
      TangentSpace L x × TangentSpace L x :=
    (ContinuousLinearEquiv.prodComm ℂ (TangentSpace L x) (TangentSpace L x)).trans
      (((ContinuousLinearEquiv.refl ℂ (TangentSpace L x)).skewProd
        (ContinuousLinearEquiv.refl ℂ (TangentSpace L x))
        ((-(2 : ℂ)⁻¹) • ContinuousLinearMap.id ℂ (TangentSpace L x))).trans
        (ContinuousLinearEquiv.prodComm ℂ (TangentSpace L x) (TangentSpace L x)))
  exact ((ContinuousLinearEquiv.refl ℂ (TangentSpace L x)).prodCongr
    (diagonalNormalEquiv (I := L) x)).trans
      (center.trans
        (((ContinuousLinearEquiv.refl ℂ (TangentSpace L x)).skewProd
          (ContinuousLinearEquiv.refl ℂ (TangentSpace L x))
          (ContinuousLinearMap.id ℂ (TangentSpace L x))).trans
          (TauCeti.Manifold.tangentSpaceProdEquiv (I := L) (J := L) (x, x)).symm))

/-- In native product coordinates, the product-Hermitian diagonal splitting sends `(a, u)` to
`(a - u/2, a + u/2)`. -/
@[simp]
theorem diagonalHermitianTangentNormalEquiv_apply (x : P) (a : TangentSpace L x)
    (u : (diagonal (I := L) (M := P)).isImmersion.NormalSpace x (by simp)) :
    TauCeti.Manifold.tangentSpaceProdEquiv (I := L) (J := L) (x, x)
        (diagonalHermitianTangentNormalEquiv (L := L) x (a, u)) =
      (a - (2 : ℂ)⁻¹ • diagonalNormalEquiv (I := L) x u,
        a + (2 : ℂ)⁻¹ • diagonalNormalEquiv (I := L) x u) := by
  simp [diagonalHermitianTangentNormalEquiv, sub_eq_add_neg]
  module

/-! ### The analytic diagonal of the complex projective line -/

/-- For the actual analytic diagonal of `CP¹`, the Hermitian representative of the intrinsic
normal coordinate `u = w - v` has native product coordinates `(-u / 2, u / 2)`. -/
theorem complexProjectiveLine_diagonalHermitianRepresentative_apply
    (x : ComplexProjectiveSpace 1)
    (u : (diagonal (I := 𝓘(ℂ, Fin 1 → ℂ)) (M := ComplexProjectiveSpace 1)).isImmersion.NormalSpace
      x (by simp)) :
    TauCeti.Manifold.tangentSpaceProdEquiv
        (I := 𝓘(ℂ, Fin 1 → ℂ)) (J := 𝓘(ℂ, Fin 1 → ℂ)) (x, x)
        (diagonalHermitianRepresentative (L := 𝓘(ℂ, Fin 1 → ℂ)) x u) =
      (-(2 : ℂ)⁻¹ • diagonalNormalEquiv (I := 𝓘(ℂ, Fin 1 → ℂ)) x u,
        (2 : ℂ)⁻¹ • diagonalNormalEquiv (I := 𝓘(ℂ, Fin 1 → ℂ)) x u) :=
  tangentSpaceProdEquiv_diagonalHermitianRepresentative x u

/-- For the actual analytic diagonal of `CP¹`, the tangent--normal splitting sends `(a, u)` to
`(a - u/2, a + u/2)` in the native product tangent coordinates. -/
theorem complexProjectiveLine_diagonalHermitianTangentNormalEquiv_apply
    (x : ComplexProjectiveSpace 1) (a : TangentSpace 𝓘(ℂ, Fin 1 → ℂ) x)
    (u : (diagonal (I := 𝓘(ℂ, Fin 1 → ℂ)) (M := ComplexProjectiveSpace 1)).isImmersion.NormalSpace
      x (by simp)) :
    TauCeti.Manifold.tangentSpaceProdEquiv
        (I := 𝓘(ℂ, Fin 1 → ℂ)) (J := 𝓘(ℂ, Fin 1 → ℂ)) (x, x)
        (diagonalHermitianTangentNormalEquiv (L := 𝓘(ℂ, Fin 1 → ℂ)) x (a, u)) =
      (a - (2 : ℂ)⁻¹ • diagonalNormalEquiv (I := 𝓘(ℂ, Fin 1 → ℂ)) x u,
        a + (2 : ℂ)⁻¹ • diagonalNormalEquiv (I := 𝓘(ℂ, Fin 1 → ℂ)) x u) :=
  diagonalHermitianTangentNormalEquiv_apply x a u

end Diagonal

end TauCeti.SmoothEmbedding

namespace TauCeti

attribute [local instance 1100] ModuleCat.instLinear

/-- The even integral cohomology ring, graded so that index `i` is cohomological degree `2i`. -/
local macro "evenH(" X:term ")" : term => `(fun i : ℕ ↦
  (TopCat.singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) $X (2 * i) : Type))

section ChernClasses

variable {B : Type} [TopologicalSpace B] [CompactSpace B]
  {F₁ : Type} [NormedAddCommGroup F₁] [NormedSpace ℂ F₁] [FiniteDimensional ℂ F₁]
  {E₁ : B → Type} [∀ x, NormedAddCommGroup (E₁ x)] [∀ x, InnerProductSpace ℂ (E₁ x)]
  [TopologicalSpace (TotalSpace F₁ E₁)] [FiberBundle F₁ E₁] [VectorBundle ℂ F₁ E₁]
  [ContinuousFiberNorm F₁ E₁]
  {F₂ : Type} [NormedAddCommGroup F₂] [NormedSpace ℂ F₂] [FiniteDimensional ℂ F₂]
  {E₂ : B → Type} [∀ x, NormedAddCommGroup (E₂ x)] [∀ x, InnerProductSpace ℂ (E₂ x)]
  [TopologicalSpace (TotalSpace F₂ E₂)] [FiberBundle F₂ E₂] [VectorBundle ℂ F₂ E₂]
  [ContinuousFiberNorm F₂ E₂]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  {E : B → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℂ (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℂ F E]
  [ContinuousFiberNorm F E]
  {V₁ : Type} [NormedAddCommGroup V₁] [InnerProductSpace ℂ V₁] [CompleteSpace V₁]
  [FiniteDimensional ℂ V₁] [Fact (finrank ℂ V₁ = finrank ℂ F₁)]
  {V₂ : Type} [NormedAddCommGroup V₂] [InnerProductSpace ℂ V₂] [CompleteSpace V₂]
  [FiniteDimensional ℂ V₂] [Fact (finrank ℂ V₂ = finrank ℂ F₂)]
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [FiniteDimensional ℂ V] [Fact (finrank ℂ V = finrank ℂ F)]

/-- **Whitney multiplicativity transported across an actual complex bundle equivalence.**
The Hermitian metric is only used to produce such an equivalence; the equality itself follows
from invariance of integral Chern classes under continuous complex bundle equivalence. -/
theorem totalChernClass_eq_mul_of_continuousLinearEquiv_hermitianSum
    {V₁₂ : Type} [NormedAddCommGroup V₁₂] [InnerProductSpace ℂ V₁₂] [CompleteSpace V₁₂]
    [FiniteDimensional ℂ V₁₂] [Fact (finrank ℂ V₁₂ = finrank ℂ (F₁ × F₂))]
    (Φ : ∀ x, (HermitianSum ℂ E₁ E₂) x ≃L[ℂ] E x)
    (hΦ : Continuous fun p : TotalSpace (F₁ × F₂) (HermitianSum ℂ E₁ E₂) ↦
      TotalSpace.mk' F p.proj (Φ p.proj p.snd)) :
    totalChernClass F E V =
      totalChernClass F₁ E₁ V₁ * totalChernClass F₂ E₂ V₂ := by
  rw [← totalChernClass_hermitianSum (V := V₁₂)]
  exact (totalChernClass_eq_of_continuousLinearEquiv (V := V) (V' := V₁₂) hΦ).symm

/-- **Naturality and Whitney multiplicativity for a split pullback.**  If the pullback of a
complex bundle along `g` is continuously complex-linearly equivalent to a Hermitian sum, then
the pullback of its total Chern class is the product of the two summands' total Chern classes.
The chosen Hermitian structures enter only through the displayed bundle equivalence. -/
theorem evenSingularCohomologyAlgHom_totalChernClass_eq_mul_of_hermitianSum
    {A : Type} [TopologicalSpace A] [CompactSpace A]
    {F₀ : Type} [NormedAddCommGroup F₀] [NormedSpace ℂ F₀] [FiniteDimensional ℂ F₀]
    {D : A → Type} [∀ x, NormedAddCommGroup (D x)] [∀ x, InnerProductSpace ℂ (D x)]
    [TopologicalSpace (TotalSpace F₀ D)] [FiberBundle F₀ D] [VectorBundle ℂ F₀ D]
    [ContinuousFiberNorm F₀ D]
    {V₀ : Type} [NormedAddCommGroup V₀] [InnerProductSpace ℂ V₀] [CompleteSpace V₀]
    [FiniteDimensional ℂ V₀] [Fact (finrank ℂ V₀ = finrank ℂ F₀)]
    {V₁₂ : Type} [NormedAddCommGroup V₁₂] [InnerProductSpace ℂ V₁₂] [CompleteSpace V₁₂]
    [FiniteDimensional ℂ V₁₂] [Fact (finrank ℂ V₁₂ = finrank ℂ (F₁ × F₂))]
    (g : C(B, A)) (Φ : ∀ x, (HermitianSum ℂ E₁ E₂) x ≃L[ℂ] D (g x))
    (hΦ : Continuous fun p : TotalSpace (F₁ × F₂) (HermitianSum ℂ E₁ E₂) ↦
      TotalSpace.mk' F₀ (g p.proj) (Φ p.proj p.snd)) :
    TopCat.evenSingularCohomologyAlgHom (TopCat.ofHom g) (totalChernClass F₀ D V₀) =
      totalChernClass F₁ E₁ V₁ * totalChernClass F₂ E₂ V₂ := by
  rw [evenSingularCohomologyAlgHom_totalChernClass (V' := V₁₂) hΦ]
  exact totalChernClass_hermitianSum

/-- Degree-one form of naturality and Whitney multiplicativity for a split pullback. -/
theorem singularCohomologyMap_chernClass_one_eq_add_of_hermitianSum
    {A : Type} [TopologicalSpace A] [CompactSpace A]
    {F₀ : Type} [NormedAddCommGroup F₀] [NormedSpace ℂ F₀] [FiniteDimensional ℂ F₀]
    {D : A → Type} [∀ x, NormedAddCommGroup (D x)] [∀ x, InnerProductSpace ℂ (D x)]
    [TopologicalSpace (TotalSpace F₀ D)] [FiberBundle F₀ D] [VectorBundle ℂ F₀ D]
    [ContinuousFiberNorm F₀ D]
    {V₀ : Type} [NormedAddCommGroup V₀] [InnerProductSpace ℂ V₀] [CompleteSpace V₀]
    [FiniteDimensional ℂ V₀] [Fact (finrank ℂ V₀ = finrank ℂ F₀)]
    {V₁₂ : Type} [NormedAddCommGroup V₁₂] [InnerProductSpace ℂ V₁₂] [CompleteSpace V₁₂]
    [FiniteDimensional ℂ V₁₂] [Fact (finrank ℂ V₁₂ = finrank ℂ (F₁ × F₂))]
    (g : C(B, A)) (Φ : ∀ x, (HermitianSum ℂ E₁ E₂) x ≃L[ℂ] D (g x))
    (hΦ : Continuous fun p : TotalSpace (F₁ × F₂) (HermitianSum ℂ E₁ E₂) ↦
      TotalSpace.mk' F₀ (g p.proj) (Φ p.proj p.snd)) :
    TopCat.singularCohomologyMap (TopCat.ofHom g) 2 (chernClass F₀ D V₀ 1) =
      chernClass F₁ E₁ V₁ 1 + chernClass F₂ E₂ V₂ 1 := by
  have h := singularCohomologyMap_chernClass (V := V₀) (V' := V₁₂) hΦ 1
  rw [chernClass_one_hermitianSum (V₁ := V₁) (V₂ := V₂) (V := V₁₂)] at h
  exact h

/-- Degree-one consequence of the transported complex Whitney splitting. -/
theorem chernClass_one_eq_add_of_continuousLinearEquiv_hermitianSum
    {V₁₂ : Type} [NormedAddCommGroup V₁₂] [InnerProductSpace ℂ V₁₂] [CompleteSpace V₁₂]
    [FiniteDimensional ℂ V₁₂] [Fact (finrank ℂ V₁₂ = finrank ℂ (F₁ × F₂))]
    (Φ : ∀ x, (HermitianSum ℂ E₁ E₂) x ≃L[ℂ] E x)
    (hΦ : Continuous fun p : TotalSpace (F₁ × F₂) (HermitianSum ℂ E₁ E₂) ↦
      TotalSpace.mk' F p.proj (Φ p.proj p.snd)) :
    chernClass F E V 1 = chernClass F₁ E₁ V₁ 1 + chernClass F₂ E₂ V₂ 1 := by
  rw [← chernClass_one_hermitianSum (V := V₁₂)]
  exact (chernClass_eq_of_continuousLinearEquiv (V := V) (V' := V₁₂) hΦ 1).symm

/-- Degree-two consequence in the integral graded cup ring.  Writing the assertion after the
canonical inclusion into total even cohomology keeps all cup products in their native degrees. -/
theorem of_chernClass_two_eq_of_continuousLinearEquiv_hermitianSum
    {V₁₂ : Type} [NormedAddCommGroup V₁₂] [InnerProductSpace ℂ V₁₂] [CompleteSpace V₁₂]
    [FiniteDimensional ℂ V₁₂] [Fact (finrank ℂ V₁₂ = finrank ℂ (F₁ × F₂))]
    (Φ : ∀ x, (HermitianSum ℂ E₁ E₂) x ≃L[ℂ] E x)
    (hΦ : Continuous fun p : TotalSpace (F₁ × F₂) (HermitianSum ℂ E₁ E₂) ↦
      TotalSpace.mk' F p.proj (Φ p.proj p.snd)) :
    DirectSum.of evenH(TopCat.of B) 2 (chernClass F E V 2) =
      ∑ i ∈ Finset.range 3,
        DirectSum.of evenH(TopCat.of B) i (chernClass F₁ E₁ V₁ i) *
          DirectSum.of evenH(TopCat.of B) (2 - i) (chernClass F₂ E₂ V₂ (2 - i)) := by
  rw [← of_chernClass_hermitianSum (V := V₁₂) 2]
  exact congrArg (DirectSum.of evenH(TopCat.of B) 2)
    ((chernClass_eq_of_continuousLinearEquiv (V := V) (V' := V₁₂) hΦ 2).symm)

/-- For the diagonal pullback of a product tangent bundle, both summands are the actual tangent
bundle.  In particular this gives `c₁(Δ^*T(CP¹ × CP¹)) = 2 c₁(TCP¹)` when specialized to the
native analytic diagonal of the complex projective line. -/
theorem chernClass_one_hermitianSum_self
    {VΔ : Type} [NormedAddCommGroup VΔ] [InnerProductSpace ℂ VΔ] [CompleteSpace VΔ]
    [FiniteDimensional ℂ VΔ] [Fact (finrank ℂ VΔ = finrank ℂ (F₁ × F₁))] :
    chernClass (F₁ × F₁) (HermitianSum ℂ E₁ E₁) VΔ 1 =
      2 • chernClass F₁ E₁ V₁ 1 := by
  rw [chernClass_one_hermitianSum (V₁ := V₁) (V₂ := V₁) (V := VΔ)]
  exact (two_nsmul (chernClass F₁ E₁ V₁ 1)).symm

end ChernClasses

end TauCeti
