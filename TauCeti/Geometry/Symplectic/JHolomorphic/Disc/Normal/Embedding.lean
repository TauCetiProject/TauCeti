/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.SmoothEmbedding.NormalSpace.VectorBundle.Riemannian
public import TauCeti.Geometry.Manifold.VectorBundle.ComplexStructure.Hermitian
public import TauCeti.Geometry.Symplectic.JHolomorphic.Disc.Normal.Tube
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.NormalBundle
import TauCeti.Geometry.Symplectic.Finrank
import TauCeti.Geometry.Symplectic.Manifold.CauchyRiemann.Operator
import TauCeti.Topology.IsLocalHomeomorph.Basic
import TauCeti.Topology.VectorBundle.Riemannian.Pullback
import TauCeti.Geometry.Manifold.VectorBundle.Trivialization
import TauCeti.Topology.VectorBundle.Pullback

/-!
# The tube of pseudoholomorphic normal discs in the normal bundle of a submanifold

Let `f : S → X` be an embedding of a compact manifold into an almost complex manifold `(X, J)`,
with `J`-invariant tangent spaces and real codimension two: for instance an embedded
pseudoholomorphic curve in an almost complex four-manifold. Its normal bundle `N` is then a complex
line bundle for the structure `J_N` induced by `J`
(`TauCeti.SmoothEmbedding.normalComplexStructure`). For a Riemannian metric on `X` for which `J` is
orthogonal along `f`, this file constructs a map `Ψ : N → X` whose restriction to a disc bundle in
`N` is a tube around `f(S)` foliated by pseudoholomorphic discs normal to `f(S)`.

The tube is described by `TauCeti.SmoothEmbedding.IsNormalDiscTube f J hn hdim hJ Ψ R`: `Ψ` extends
`f`, it is an injective `C¹` local diffeomorphism on the open disc bundle of radius `R`
(`TauCeti.SmoothEmbedding.normalDiscBundle`), its differential at a zero vector is the orthogonal
splitting `(u, ν) ↦ df u + r(ν)` of `TX` along `f`, and `a ↦ Ψ(a s)` is pseudoholomorphic on the
disc of radius `R` for every unit vector `s` of `N`. The length of a normal class is that of its
representative `r(ν)` orthogonal to `f`.

`TauCeti.exists_pos_isLocalDiffeomorphOn_normalTubeMap_riemannianExp` constructs such maps from
complex vector bundles with charts and metrics of their own. Here the bundles are the real bundles
`f^* TX` and `N` with the fibrewise structures `J` and `J_N`, whose complex vector bundles are
`TauCeti.Bundle.ContinuousComplexStructure.Fiber`. The passage between the two is
`TauCeti.exists_pos_isLocalDiffeomorphOn_of_intertwines`, which takes isometries of real bundles
that intertwine the complex structures; for the normal bundle the isometry is `ν ↦ r(ν)`.

## Main definitions

* `TauCeti.SmoothEmbedding.normalDiscBundle`: the open disc bundles in the complex normal bundle.
* `TauCeti.SmoothEmbedding.IsNormalDiscTube`: a tube of pseudoholomorphic normal discs.

## Main results

* `TauCeti.exists_pos_isLocalDiffeomorphOn_of_intertwines`: tubes of pseudoholomorphic discs from
  real vector bundles with complex structures.
* `TauCeti.SmoothEmbedding.exists_isNormalDiscTube`: the existence of a tube of normal discs.
* `TauCeti.SmoothEmbedding.IsNormalDiscTube.mfderiv_zero_apply_commute`: along a pseudoholomorphic
  `f` the differential of `Ψ` carries `j ⊕ J_N` to `J`.
* `TauCeti.SmoothEmbedding.IsNormalDiscTube.isOpen_image`,
  `TauCeti.SmoothEmbedding.IsNormalDiscTube.range_subset_image`: the tube is an open neighbourhood
  of the submanifold.
* `TauCeti.SmoothEmbedding.IsNormalDiscTube.injOn_smul`,
  `TauCeti.SmoothEmbedding.IsNormalDiscTube.injective_mfderiv_smul`,
  `TauCeti.SmoothEmbedding.IsNormalDiscTube.mfderiv_smul_zero`: the discs are injective and
  immersed, and orthogonal to the submanifold at their centres.
* `TauCeti.SmoothEmbedding.IsNormalDiscTube.existsUnique_mem_image_disc`: every point of the tube
  lies on the disc through exactly one point of the submanifold.

## References

* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  AMS Colloquium Publications 52, 2012, Appendix E.
-/

public noncomputable section

open Bundle Complex Metric Module Set
open scoped Manifold ContDiff

namespace TauCeti

/-! ### Tubes from real bundles with complex structures -/

section Real

variable {E V P H G S X : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [TopologicalSpace H] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ V G}
  [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  [TopologicalSpace X] [ChartedSpace G X] [IsManifold I' ∞ X]
  [Fact (finrank ℝ P = 2 * finrank ℂ ℂ)]
  [RiemannianBundle (fun y : X ↦ TangentSpace I' y)]
  [IsContMDiffRiemannianBundle I' ∞ V (fun y : X ↦ TangentSpace I' y)]
  {N : S → Type*} [∀ x, NormedAddCommGroup (N x)] [∀ x, InnerProductSpace ℝ (N x)]
  [TopologicalSpace (TotalSpace P N)] [FiberBundle P N] [VectorBundle ℝ P N]
  [ContMDiffVectorBundle ∞ P N I] [IsContMDiffRiemannianBundle I ∞ P N]
  {W : S → Type*} [∀ x, NormedAddCommGroup (W x)] [∀ x, InnerProductSpace ℝ (W x)]
  [TopologicalSpace (TotalSpace V W)] [FiberBundle V W] [VectorBundle ℝ V W]
  [ContMDiffVectorBundle ∞ V W I] [IsContinuousRiemannianBundle V W]

/-- **The tube of pseudoholomorphic discs, for real bundles with complex structures.** Let
`f : S → X` be an injective immersion of a compact manifold without boundary into a Hausdorff almost
complex manifold `(X, J)` without boundary, with a smooth Riemannian metric, with
`dim X = dim S + 2`. Let

* `W` be a real vector bundle on `S` with a complex structure `T` and isomorphisms
  `e x : W_x → T_{f x} X` intertwining `T` and `J`, for instance `f^* TX`;
* `N` be a real plane bundle on `S` with a complex structure `K` and isometries `r x : N_x → W_x`
  intertwining `K` and `T`, whose images `e x (r x N_x)` are transverse to `f`.

Then for some `R > 0` there is a map `Ψ : N → X` which extends `f`, is an injective `C¹` local
diffeomorphism on the disc bundle of radius `R` of the complex line bundle `K.Fiber`, has
differential `(u, v) ↦ df_x u + e x (r x v)` at `0_x`, and restricts to a pseudoholomorphic disc of
radius `R` on the complex line of every unit vector. -/
theorem exists_pos_isLocalDiffeomorphOn_of_intertwines
    [I.Boundaryless] [I'.Boundaryless] [CompactSpace S] [T2Space X]
    (J : SmoothAlmostComplexStructure I' X) {f : S → X}
    {T : Bundle.ContinuousComplexStructure V W}
    (hT : ContMDiff I (I.prod 𝓘(ℝ, V →L[ℝ] V)) ∞
      (fun x ↦ TotalSpace.mk' (V →L[ℝ] V) (E := fun x ↦ W x →L[ℝ] W x) x (T x)))
    (e : ∀ x, W x ≃L[ℝ] TangentSpace I' (f x))
    (he : ContMDiff (I.prod 𝓘(ℝ, V)) I'.tangent ∞
      (fun v : TotalSpace V W ↦ (⟨f v.proj, e v.proj v.snd⟩ : TangentBundle I' X)))
    (heJ : ∀ x v, e x (T x v) = J (f x) (e x v))
    {K : Bundle.ContinuousComplexStructure P N}
    (hK : ContMDiff I (I.prod 𝓘(ℝ, P →L[ℝ] P)) ∞
      (fun x ↦ TotalSpace.mk' (P →L[ℝ] P) (E := fun x ↦ N x →L[ℝ] N x) x (K x)))
    (r : ∀ x, N x →ₗᵢ[ℝ] W x)
    (hr : ContMDiff (I.prod 𝓘(ℝ, P)) (I.prod 𝓘(ℝ, V)) ∞
      (fun v : TotalSpace P N ↦ (⟨v.proj, r v.proj v.snd⟩ : TotalSpace V W)))
    (hrK : ∀ x v, r x (K x v) = T x (r x v))
    (hinj : Function.Injective f) (himm : ∀ x, Function.Injective (mfderiv I I' f x))
    (htrans : ∀ x (u : TangentSpace I x) (v : N x), mfderiv I I' f x u = e x (r x v) → v = 0)
    (hdim : finrank ℝ V = finrank ℝ E + 2) :
    letI := VectorBundle.restrictScalars ℝ ℂ ℂ K.Fiber
    ∃ R > 0, ∃ Ψ : TotalSpace ℂ K.Fiber → X,
      (∀ x, Ψ ⟨x, 0⟩ = f x) ∧
      (∀ x (u : TangentSpace I x) (v : K.Fiber x),
        (mfderiv (I.prod 𝓘(ℝ, ℂ)) I' Ψ (zeroSection ℂ K.Fiber x)
          ((Bundle.zeroSectionTangentEquiv (I := I) x).symm (u, v)) : V) =
        mfderiv I I' f x u + e x (r x (K.fiberEquiv x v))) ∧
      InjOn Ψ {v | ‖v.snd‖ < R} ∧
      IsLocalDiffeomorphOn (I.prod 𝓘(ℝ, ℂ)) I' 1 Ψ {v | ‖v.snd‖ < R} ∧
      ∀ x, ∀ s : K.Fiber x, ‖s‖ = 1 → ∀ z ∈ ball (0 : ℂ) R,
        IsPseudoholomorphicAt (SmoothAlmostComplexStructure.ofComplexManifold ℂ ℂ) J
          (fun a : ℂ ↦ Ψ ⟨x, a • s⟩) z := by
  let := VectorBundle.restrictScalars ℝ ℂ ℂ K.Fiber
  obtain hS | ⟨⟨x₀⟩⟩ := isEmpty_or_nonempty S
  · exact ⟨1, one_pos, fun v ↦ isEmptyElim v.proj, fun x ↦ isEmptyElim x, fun x ↦ isEmptyElim x,
      fun v ↦ isEmptyElim v.proj, fun v ↦ isEmptyElim v.val.proj, fun x ↦ isEmptyElim x⟩
  let k := (J.almostComplexStructureAt (f x₀)).complexFinrank
  have : Fact (finrank ℝ V = 2 * finrank ℂ (Fin k → ℂ)) := ⟨by
    rw [finrank_fin_fun]
    exact (J.almostComplexStructureAt (f x₀)).finrank_real_eq_two_mul_complexFinrank⟩
  let := VectorBundle.restrictScalars ℝ ℂ (Fin k → ℂ) T.Fiber
  have := T.contMDiffVectorBundle_fiber (Fin k → ℂ) hT
  have := K.contMDiffVectorBundle_fiber ℂ hK
  have : ContMDiffVectorBundle 4 (Fin k → ℂ) T.Fiber I := .of_le (n := ∞) (by simp)
  have : ContMDiffVectorBundle 1 ℂ K.Fiber I := .of_le (n := ∞) (by simp)
  have : IsManifold I 4 S := .of_le (n := ∞) (by simp)
  have (x : S) : FiniteDimensional ℂ (T.Fiber x) :=
    ((trivializationAt (Fin k → ℂ) T.Fiber x).continuousLinearEquivAt ℂ x
      (mem_baseSet_trivializationAt _ _ x)).symm.toLinearEquiv.finiteDimensional
  have := T.isContinuousRiemannianBundle_fiber (Fin k → ℂ)
  have : ContinuousFiberNorm (Fin k → ℂ) T.Fiber := inferInstance
  have : IsContMDiffRiemannianBundle I 1 ℂ K.Fiber :=
    have := K.isContMDiffRiemannianBundle_fiber ℂ hK
    .of_le (n := ∞) (by simp)
  obtain ⟨-, -, -, -, R, hR, Ψ, -, h0, hD, hinjΨ, hloc, hhol⟩ :=
    exists_pos_isLocalDiffeomorphOn_normalTubeMap_riemannianExp (I := I) (IX := I')
      (E := T.Fiber) (L := K.Fiber) (f := f) (F := Fin k → ℂ)
      (A := fun x ↦ (T.fiberEquiv x).trans (e x)) J
      ((he.comp (T.contMDiff_totalSpace_fiberEquiv (Fin k → ℂ) hT)).of_le (by simp))
      (fun x v ↦ (congrArg (e x) (T.fiberEquiv_I_smul x v)).trans (heJ x _))
      (K.fiberIsometryOfIntertwines (f := id) T r hrK)
      ((K.contMDiff_totalSpace_fiberIsometryOfIntertwines ℂ hK (Fin k → ℂ) hT (f := id) r hrK
        hr).of_le (m := 1) (n := ∞) (by simp))
      ((contMDiff_id.inner_bundle (E := K.Fiber) contMDiff_id).congr fun v ↦
        (real_inner_self_eq_norm_sq v.snd).symm)
      hinj himm (fun x u v h ↦ (K.fiberEquiv x).map_eq_zero_iff.1 (htrans x u _ (h.trans
        (congrArg (e x) (K.fiberEquiv_fiberIsometryOfIntertwines (f := id) T r hrK x v))))) hdim
  refine ⟨R, hR, Ψ, h0, fun x u v ↦ ?_, hinjΨ, hloc, hhol⟩
  have hd : MDifferentiableAt (I.prod 𝓘(ℝ, ℂ)) I' Ψ (zeroSection ℂ K.Fiber x) :=
    (hloc ⟨zeroSection ℂ K.Fiber x, (norm_zero (E := K.Fiber x)).trans_lt hR⟩).mdifferentiableAt
      one_ne_zero
  have key := MDifferentiableAt.mfderiv_zeroSectionTangentEquiv_symm (I := I) (IX := I')
    (F := ℂ) (E := K.Fiber) (g := Ψ) (b := x)
  -- The tangent spaces of `X` at `Ψ ⟨x, 0⟩` and at `f x` are both the model space `V`.
  exact (key hd u v).trans (congrArg₂ (fun a b : V ↦ a + b)
    (DFunLike.congr_fun (mfderiv_congr (E := E) (E' := V) (funext h0)) u) ((hD x v).trans
      (congrArg (e x) (K.fiberEquiv_fiberIsometryOfIntertwines (f := id) T r hrK x v))))

end Real

/-! ### Tubes of normal discs around a submanifold -/

namespace SmoothEmbedding

variable {E V P H G S X : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [TopologicalSpace H] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ V G}
  [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  [TopologicalSpace X] [ChartedSpace G X] [IsManifold I' ∞ X]
  [Fact (finrank ℝ P = 2 * finrank ℂ ℂ)]
  [RiemannianBundle (fun y : X ↦ TangentSpace I' y)]
  (f : SmoothEmbedding I I' ∞ S X) (J : SmoothAlmostComplexStructure I' X)
  (hn : (∞ : ℕ∞ω) ≠ 0) (hdim : finrank ℝ P = finrank ℝ V - finrank ℝ E)
  (hJ : ∀ x, MapsTo (J (f x)) (f.isImmersion.tangentRange x hn) (f.isImmersion.tangentRange x hn))

/-- The complex structure `J_N` induced by `J` on the normal bundle of `f`. -/
local notation "JN" => (f.normalComplexStructure hn J hdim hJ)

/-- The **open disc bundle of radius `R` in the complex normal bundle** of an embedding `f` into a
Riemannian almost complex manifold: the normal classes whose representative orthogonal to `f` has
length less than `R`. -/
def normalDiscBundle (R : ℝ) :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    Set (TotalSpace ℂ (JN).Fiber) :=
  letI := f.normalSpaceFiberBundle hn hdim
  letI := f.normalSpaceVectorBundle hn hdim
  {v | ‖f.normalRepresentative v.proj hn ((JN).fiberEquiv v.proj v.snd)‖ < R}

/-- **A tube of pseudoholomorphic normal discs around a submanifold.** Let `f : S → X` be an
embedding with `J`-invariant tangent spaces and with real normal bundle of rank two, into a
Riemannian almost complex manifold `(X, J)`, and let `N` be its normal bundle, a complex line bundle
for the structure `J_N` induced by `J`. A map `Ψ : N → X` is a tube of normal discs of radius `R` if

* it extends `f`, that is, `Ψ(0_x) = f x`;
* it is an injective `C¹` local diffeomorphism on the open disc bundle of radius `R` in `N`;
* its differential at `0_x` is `(u, ν) ↦ df_x u + r(ν)` on `T_x S × N_x`, where `r(ν)` is the
  representative of the normal class `ν` orthogonal to `f`;
* for each unit normal class `s` at `x` the map `a ↦ Ψ(a s)` is pseudoholomorphic on the disc of
  radius `R` in `ℂ`. -/
structure IsNormalDiscTube
    (Ψ : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      TotalSpace ℂ (JN).Fiber → X) (R : ℝ) : Prop where
  /-- The radius is positive. -/
  pos : 0 < R
  /-- The tube extends the embedding: it is `f` on the zero section. -/
  apply_zero : letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    ∀ x, Ψ ⟨x, 0⟩ = f x
  /-- The tube is injective on the disc bundle. -/
  injOn : letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    InjOn Ψ (f.normalDiscBundle J hn hdim hJ R)
  /-- The tube is a `C¹` local diffeomorphism on the disc bundle. -/
  isLocalDiffeomorphOn : letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    IsLocalDiffeomorphOn (I.prod 𝓘(ℝ, ℂ)) I' 1 Ψ (f.normalDiscBundle J hn hdim hJ R)
  /-- The differential along the zero section is the orthogonal splitting of `TX` along `f`. -/
  mfderiv_zero : letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    letI := VectorBundle.restrictScalars ℝ ℂ ℂ (JN).Fiber
    ∀ x (u : TangentSpace I x) (v : (JN).Fiber x),
      (mfderiv (I.prod 𝓘(ℝ, ℂ)) I' Ψ (zeroSection ℂ (JN).Fiber x)
        ((TauCeti.Bundle.zeroSectionTangentEquiv (I := I) x).symm (u, v)) : V) =
      mfderiv I I' f x u + f.normalRepresentative x hn ((JN).fiberEquiv x v)
  /-- The tube is pseudoholomorphic on the discs in the fibres. -/
  isPseudoholomorphicAt_smul : letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    ∀ x (s : (JN).Fiber x), ‖f.normalRepresentative x hn ((JN).fiberEquiv x s)‖ = 1 →
      ∀ z ∈ ball (0 : ℂ) R,
        IsPseudoholomorphicAt (SmoothAlmostComplexStructure.ofComplexManifold ℂ ℂ) J
          (fun a : ℂ ↦ Ψ ⟨x, a • s⟩) z

variable {f J hn hdim hJ}

omit [Fact (finrank ℝ P = 2 * finrank ℂ ℂ)] in
/-- A normal class lies in the disc bundle of radius `R` exactly when its orthogonal representative
has length less than `R`. -/
@[simp]
theorem mem_normalDiscBundle {R : ℝ} :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    ∀ {v : TotalSpace ℂ (JN).Fiber}, v ∈ f.normalDiscBundle J hn hdim hJ R ↔
      ‖f.normalRepresentative v.proj hn ((JN).fiberEquiv v.proj v.snd)‖ < R :=
  Iff.rfl

omit [Fact (finrank ℝ P = 2 * finrank ℂ ℂ)] in
/-- The zero section lies in every disc bundle of positive radius. -/
theorem mk_zero_mem_normalDiscBundle {R : ℝ} (hR : 0 < R) (x : S) :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    (⟨x, 0⟩ : TotalSpace ℂ (JN).Fiber) ∈ f.normalDiscBundle J hn hdim hJ R := by
  simpa using hR

section Existence

variable [IsContMDiffRiemannianBundle I' ∞ V (fun y : X ↦ TangentSpace I' y)]

omit [IsContMDiffRiemannianBundle I' ∞ V (fun y : X ↦ TangentSpace I' y)]
  [Fact (finrank ℝ P = 2 * finrank ℂ ℂ)] [FiniteDimensional ℝ P] [FiniteDimensional ℝ E]
  [IsManifold I ∞ S] [IsManifold I' ∞ X] in
variable (hn) in
/-- The norm of `normalRiemannianMetric` is the length of the orthogonal representative. -/
private theorem norm_normal (x : S) (v : f.isImmersion.NormalSpace x hn) :
    let N : S → Type _ := fun x ↦ f.isImmersion.NormalSpace x hn
    letI : RiemannianBundle N := ⟨f.normalRiemannianMetric hn⟩
    letI : ∀ x, NormedAddCommGroup (N x) := fun _ ↦ inferInstance
    ‖(show N x from v)‖ = ‖f.normalRepresentative x hn v‖ := by
  let N : S → Type _ := fun x ↦ f.isImmersion.NormalSpace x hn
  let : RiemannianBundle N := ⟨f.normalRiemannianMetric hn⟩
  let : ∀ x, NormedAddCommGroup (N x) := fun _ ↦ inferInstance
  let : ∀ x, InnerProductSpace ℝ (N x) := fun _ ↦ inferInstance
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  exact f.normalRiemannianMetric_inner hn x v v

omit [IsContMDiffRiemannianBundle I' ∞ V (fun y : X ↦ TangentSpace I' y)]
  [Fact (finrank ℝ P = 2 * finrank ℂ ℂ)] [FiniteDimensional ℝ P] [FiniteDimensional ℝ E]
  [IsManifold I ∞ S] [IsManifold I' ∞ X] in
/-- A normal class vanishes if its orthogonal representative is tangent to the submanifold. -/
theorem eq_zero_of_mfderiv_eq_normalRepresentative {x : S} {u : TangentSpace I x}
    {v : f.isImmersion.NormalSpace x hn}
    (h : mfderiv I I' f x u = f.normalRepresentative x hn v) : v = 0 :=
  (Prod.ext_iff.1 ((f.tangentProdNormalEquiv hn x).injective (a₁ := (u, 0)) (a₂ := (0, v))
    (by simpa using h))).2.symm

omit [IsContMDiffRiemannianBundle I' ∞ V (fun y : X ↦ TangentSpace I' y)]
  [Fact (finrank ℝ P = 2 * finrank ℂ ℂ)] in
/-- For `J` orthogonal at `f x`, the representative of `J_N ν` is `J` of that of `ν`. -/
private theorem normalRepresentative_normalComplexStructure {x : S}
    (hJg : ∀ u v : TangentSpace I' (f x), inner ℝ (J (f x) u) (J (f x) v) = inner ℝ u v)
    (v : f.isImmersion.NormalSpace x hn) :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    f.normalRepresentative x hn (JN x v) = J (f x) (f.normalRepresentative x hn v) := by
  rw [normalComplexStructure_apply, normalRepresentative_normalComplexStructureAt (hJ x) hJg]

omit [IsContMDiffRiemannianBundle I' ∞ V (fun y : X ↦ TangentSpace I' y)]
  [Fact (finrank ℝ P = 2 * finrank ℂ ℂ)] in
/-- For `J` orthogonal at `f x`, the norm of the complex normal bundle is the length of the
orthogonal representative. -/
private theorem norm_fiber {x : S}
    (hJg : ∀ u v : TangentSpace I' (f x), inner ℝ (J (f x) u) (J (f x) v) = inner ℝ u v) :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    let N : S → Type _ := fun x ↦ f.isImmersion.NormalSpace x hn
    letI : RiemannianBundle N := ⟨f.normalRiemannianMetric hn⟩
    letI : ∀ x, NormedAddCommGroup (N x) := fun _ ↦ inferInstance
    letI : ∀ x, InnerProductSpace ℝ (N x) := fun _ ↦ inferInstance
    ∀ v : (JN).Fiber x, ‖v‖ = ‖f.normalRepresentative x hn ((JN).fiberEquiv x v)‖ := by
  let N : S → Type _ := fun x ↦ f.isImmersion.NormalSpace x hn
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  let : RiemannianBundle N := ⟨f.normalRiemannianMetric hn⟩
  let : ∀ x, NormedAddCommGroup (N x) := fun _ ↦ inferInstance
  let : ∀ x, InnerProductSpace ℝ (N x) := fun _ ↦ inferInstance
  intro _ v
  have hi (u v : N x) : inner ℝ u v =
      inner ℝ (f.normalRepresentative x hn u) (f.normalRepresentative x hn v) :=
    f.normalRiemannianMetric_inner hn x u v
  rw [← (JN).norm_fiberEquiv (b := x) (fun u v ↦ ?_) v]
  · exact norm_normal hn x _
  · rw [hi, hi, normalRepresentative_normalComplexStructure hJg,
      normalRepresentative_normalComplexStructure hJg, hJg]

/-- The tube of normal discs, with lengths measured by the norm of the complex normal bundle. -/
private theorem exists_normalTube [I.Boundaryless] [I'.Boundaryless] [CompactSpace S] [T2Space X]
    (hJg : ∀ x (u v : TangentSpace I' (f x)), inner ℝ (J (f x) u) (J (f x) v) = inner ℝ u v) :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    let N : S → Type _ := fun x ↦ f.isImmersion.NormalSpace x hn
    letI : RiemannianBundle N := ⟨f.normalRiemannianMetric hn⟩
    letI : ∀ x, NormedAddCommGroup (N x) := fun _ ↦ inferInstance
    letI : ∀ x, InnerProductSpace ℝ (N x) := fun _ ↦ inferInstance
    letI := VectorBundle.restrictScalars ℝ ℂ ℂ (JN).Fiber
    ∃ R > 0, ∃ Ψ : TotalSpace ℂ (JN).Fiber → X,
      (∀ x, Ψ ⟨x, 0⟩ = f x) ∧
      (∀ x (u : TangentSpace I x) (v : (JN).Fiber x),
        (mfderiv (I.prod 𝓘(ℝ, ℂ)) I' Ψ (zeroSection ℂ (JN).Fiber x)
          ((TauCeti.Bundle.zeroSectionTangentEquiv (I := I) x).symm (u, v)) : V) =
        mfderiv I I' f x u + f.normalRepresentative x hn ((JN).fiberEquiv x v)) ∧
      InjOn Ψ {v | ‖v.snd‖ < R} ∧
      IsLocalDiffeomorphOn (I.prod 𝓘(ℝ, ℂ)) I' 1 Ψ {v | ‖v.snd‖ < R} ∧
      ∀ x, ∀ s : (JN).Fiber x, ‖s‖ = 1 → ∀ z ∈ ball (0 : ℂ) R,
        IsPseudoholomorphicAt (SmoothAlmostComplexStructure.ofComplexManifold ℂ ℂ) J
          (fun a : ℂ ↦ Ψ ⟨x, a • s⟩) z := by
  let N : S → Type _ := fun x ↦ f.isImmersion.NormalSpace x hn
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  let : RiemannianBundle N := ⟨f.normalRiemannianMetric hn⟩
  let : ∀ x, NormedAddCommGroup (N x) := fun _ ↦ inferInstance
  let : ∀ x, InnerProductSpace ℝ (N x) := fun _ ↦ inferInstance
  have : ContMDiffVectorBundle ∞ P N I := f.normalSpaceContMDiffVectorBundle hn (by simp) hdim
  have : IsContMDiffRiemannianBundle I ∞ P N :=
    f.isContMDiffRiemannianBundle_normalRiemannianMetric hn (by simp) hdim
  have : IsContinuousRiemannianBundle V (fun y : X ↦ TangentSpace I' y) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I') (n := ∞) (F := V)
      (V := fun y : X ↦ TangentSpace I' y)
  have : ContMDiffVectorBundle ∞ V ((f : S → X) *ᵖ (TangentSpace I')) I :=
    Bundle.Pullback.contMDiffVectorBundle f.contMDiff
  have : IsContinuousRiemannianBundle V ((f : S → X) *ᵖ (TangentSpace I')) :=
    Bundle.Pullback.instIsContinuousRiemannianBundle f
  have hP : finrank ℝ P = 2 := by simpa using Fact.out (p := finrank ℝ P = 2 * finrank ℂ ℂ)
  obtain ⟨r, hr⟩ : ∃ r : ∀ x, N x →ₗᵢ[ℝ] ((f : S → X) *ᵖ (TangentSpace I')) x,
      ∀ x v, r x v = f.normalRepresentative x hn v :=
    ⟨fun x ↦ ⟨(f.normalRepresentative x hn).toLinearMap, fun v ↦ (norm_normal hn x v).symm⟩,
      fun _ _ ↦ rfl⟩
  have hrs : ContMDiff (I.prod 𝓘(ℝ, P)) (I.prod 𝓘(ℝ, V)) ∞ (fun v : TotalSpace P N ↦
      (⟨v.proj, r v.proj v.snd⟩ : TotalSpace V ((f : S → X) *ᵖ (TangentSpace I')))) :=
    (Bundle.Pullback.contMDiff_iff f f.contMDiff).2 ⟨contMDiff_proj _,
      (f.contMDiff_normalRepresentative (P := P) hn (m := ∞) (by simp) hdim).congr fun v ↦
        congrArg (TotalSpace.mk' V (f v.proj)) (hr v.proj v.snd)⟩
  have hrJ (x : S) (v : N x) : r x (JN x v) = J.pullbackComplexStructure f x (r x v) :=
    (hr x _).trans ((normalRepresentative_normalComplexStructure (hJg x) v).trans
      ((J.pullbackComplexStructure_apply_apply f x _).symm.trans
        (congrArg (J.pullbackComplexStructure f x) (hr x v).symm)))
  have ht (x : S) (u : TangentSpace I x) (v : N x) (h : mfderiv I I' f x u = r x v) : v = 0 :=
    eq_zero_of_mfderiv_eq_normalRepresentative (h.trans (hr x v))
  obtain ⟨R, hR, Ψ, h0, hD, hinj, hloc, hhol⟩ :=
    exists_pos_isLocalDiffeomorphOn_of_intertwines (I := I) (I' := I')
      (W := (f : S → X) *ᵖ (TangentSpace I')) (N := N) J (f := f) (K := JN)
      (fun x ↦ J.contMDiffAt_pullbackComplexStructure (n := ⊤) (f.contMDiff x))
      (fun x ↦ ContinuousLinearEquiv.refl ℝ (TangentSpace I' (f x)))
      (Bundle.Pullback.contMDiff_lift f f.contMDiff)
      (J.pullbackComplexStructure_apply_apply f)
      (f.contMDiff_normalComplexStructure hn J (by simp) hdim hJ) r hrs hrJ
      f.isEmbedding.injective (f.isImmersion.mfderiv_injective hn) ht (by omega)
  exact ⟨R, hR, Ψ, h0, fun x u v ↦ (hD x u v).trans
    (congrArg (fun w : TangentSpace I' (f x) ↦ mfderiv I I' f x u + w) (hr x _)),
    hinj, hloc, hhol⟩

/-- **Existence of the tube of pseudoholomorphic normal discs.** Let `f : S → X` be an embedding of
a compact manifold without boundary into a Hausdorff almost complex manifold without boundary, with
`J`-invariant tangent spaces and real codimension two. For every smooth Riemannian metric on `X` for
which `J` is orthogonal along `f`, there is a tube of normal discs around `f`, of some radius. -/
theorem exists_isNormalDiscTube [I.Boundaryless] [I'.Boundaryless] [CompactSpace S] [T2Space X]
    (hJg : ∀ x (u v : TangentSpace I' (f x)), inner ℝ (J (f x) u) (J (f x) v) = inner ℝ u v) :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    ∃ (Ψ : TotalSpace ℂ (JN).Fiber → X) (R : ℝ), IsNormalDiscTube f J hn hdim hJ Ψ R := by
  let N : S → Type _ := fun x ↦ f.isImmersion.NormalSpace x hn
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  let : RiemannianBundle N := ⟨f.normalRiemannianMetric hn⟩
  let : ∀ x, NormedAddCommGroup (N x) := fun _ ↦ inferInstance
  let : ∀ x, InnerProductSpace ℝ (N x) := fun _ ↦ inferInstance
  obtain ⟨R, hR, Ψ, h0, hD, hinj, hloc, hhol⟩ := exists_normalTube (hn := hn) (hdim := hdim)
    (hJ := hJ) hJg
  have hn (v : TotalSpace ℂ (JN).Fiber) :=
    norm_fiber (hdim := hdim) (hJ := hJ) (hJg v.proj) v.snd
  simp only [hn] at hinj hloc
  exact ⟨Ψ, R, hR, h0, hinj, hloc, hD, fun x s hs ↦ hhol x s ((hn ⟨x, s⟩).trans hs)⟩

end Existence

/-! ### The foliation of the tube by normal discs -/

section Foliation

section Norm

variable {x : S}
  (hJg : ∀ u v : TangentSpace I' (f x), inner ℝ (J (f x) u) (J (f x) v) = inner ℝ u v)

include hJg in
omit [Fact (finrank ℝ P = 2 * finrank ℂ ℂ)] in
/-- If `J` is orthogonal at `f x`, the length of the orthogonal representative is homogeneous for
the complex scalar multiplication of the normal bundle. -/
theorem norm_normalRepresentative_smul :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    ∀ (a : ℂ) (s : (JN).Fiber x), ‖f.normalRepresentative x hn ((JN).fiberEquiv x (a • s))‖ =
      ‖a‖ * ‖f.normalRepresentative x hn ((JN).fiberEquiv x s)‖ := by
  let N : S → Type _ := fun x ↦ f.isImmersion.NormalSpace x hn
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  let : RiemannianBundle N := ⟨f.normalRiemannianMetric hn⟩
  let : ∀ x, NormedAddCommGroup (N x) := fun _ ↦ inferInstance
  let : ∀ x, InnerProductSpace ℝ (N x) := fun _ ↦ inferInstance
  intro a s
  rw [← norm_fiber hJg s, ← norm_fiber hJg (a • s)]
  exact norm_smul a s

include hJg in
omit [Fact (finrank ℝ P = 2 * finrank ℂ ℂ)] in
/-- For a unit normal class `s`, the point `a s` lies in the disc bundle of radius `R` exactly when
`|a| < R`. -/
theorem mk_smul_mem_normalDiscBundle {R : ℝ} {a : ℂ} :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    ∀ {s : (JN).Fiber x}, ‖f.normalRepresentative x hn ((JN).fiberEquiv x s)‖ = 1 →
      ((⟨x, a • s⟩ : TotalSpace ℂ (JN).Fiber) ∈ f.normalDiscBundle J hn hdim hJ R ↔
        a ∈ ball (0 : ℂ) R) := by
  intro s hs
  rw [mem_normalDiscBundle, norm_normalRepresentative_smul hJg, hs, mul_one, mem_ball_zero_iff]

omit [Fact (finrank ℝ P = 2 * finrank ℂ ℂ)] in
/-- A unit normal class is nonzero. -/
theorem ne_zero_of_norm_normalRepresentative_eq_one :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    ∀ {s : (JN).Fiber x}, ‖f.normalRepresentative x hn ((JN).fiberEquiv x s)‖ = 1 → s ≠ 0 := by
  rintro _ hs rfl
  simp at hs

omit [RiemannianBundle (fun y : X ↦ TangentSpace I' y)] in
/-- The fibres of the complex normal bundle are complex lines. -/
private theorem finrank_fiber (x : S) :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    finrank ℂ ((JN).Fiber x) = 1 := by
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  exact (((trivializationAt ℂ (JN).Fiber x).continuousLinearEquivAt ℂ x
    (mem_baseSet_trivializationAt _ _ x)).toLinearEquiv.finrank_eq).trans (finrank_self ℂ)

include hJg in
/-- If `J` is orthogonal at `f x`, the fibre at `x` of the complex normal bundle contains a vector
of length one. -/
theorem exists_norm_normalRepresentative_eq_one :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    ∃ s : (JN).Fiber x, ‖f.normalRepresentative x hn ((JN).fiberEquiv x s)‖ = 1 := by
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  have : Nontrivial ((JN).Fiber x) := nontrivial_of_finrank_pos (R := ℂ) (by
    rw [finrank_fiber]
    exact one_pos)
  obtain ⟨w, hw⟩ := exists_ne (0 : (JN).Fiber x)
  have hr : ‖f.normalRepresentative x hn ((JN).fiberEquiv x w)‖ ≠ 0 := by
    rw [norm_ne_zero_iff]
    intro h
    exact hw ((JN).fiberEquiv x |>.map_eq_zero_iff.1
      (by simpa using congrArg (f.isImmersion.normalClass x hn) h))
  refine ⟨((‖f.normalRepresentative x hn ((JN).fiberEquiv x w)‖⁻¹ : ℝ) : ℂ) • w, ?_⟩
  rw [norm_normalRepresentative_smul hJg, Complex.norm_real, norm_inv, norm_norm,
    inv_mul_cancel₀ hr]

end Norm

/-- The disc bundle of radius `R` is open in the complex normal bundle. -/
theorem isOpen_normalDiscBundle [IsContMDiffRiemannianBundle I' ∞ V
    (fun y : X ↦ TangentSpace I' y)] (R : ℝ) :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    IsOpen (f.normalDiscBundle J hn hdim hJ R) := by
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  have : IsContinuousRiemannianBundle V (fun y : X ↦ TangentSpace I' y) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I') (n := ∞) (F := V)
      (V := fun y : X ↦ TangentSpace I' y)
  exact isOpen_lt ((continuous_norm_bundle V (fun y : X ↦ TangentSpace I' y)).comp
    ((f.contMDiff_normalRepresentative (P := P) hn (m := ∞) (by simp) hdim).continuous.comp
      ((JN).continuous_totalSpaceMk_fiberEquiv ℂ (g := TotalSpace.proj)
        (w := fun v : TotalSpace ℂ (JN).Fiber ↦ v.snd) continuous_id))) continuous_const

namespace IsNormalDiscTube

variable {R : ℝ}

/-- A tube of normal discs restricts to a tube of any smaller positive radius. -/
theorem mono
    {Ψ : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      TotalSpace ℂ (JN).Fiber → X}
    (h : IsNormalDiscTube f J hn hdim hJ Ψ R) {R' : ℝ} (hR' : 0 < R') (hR : R' ≤ R) :
    IsNormalDiscTube f J hn hdim hJ Ψ R' where
  pos := hR'
  apply_zero := h.apply_zero
  injOn := h.injOn.mono fun _ hv ↦ hv.trans_le hR
  isLocalDiffeomorphOn v := h.isLocalDiffeomorphOn ⟨v, v.property.trans_le hR⟩
  mfderiv_zero := h.mfderiv_zero
  isPseudoholomorphicAt_smul x s hs z hz :=
    h.isPseudoholomorphicAt_smul x s hs z (ball_subset_ball hR hz)

/-- **The tube is complex linear to first order along the submanifold.** If `f` is
pseudoholomorphic at `x` for a structure `j` on `S` and `J` is orthogonal at `f x`, the
differential of `Ψ` at `0_x` carries `j ⊕ J_N` on `T_x S × N_x` to `J`. -/
theorem mfderiv_zero_apply_commute
    {Ψ : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      TotalSpace ℂ (JN).Fiber → X}
    (h : IsNormalDiscTube f J hn hdim hJ Ψ R)
    {j : SmoothAlmostComplexStructure I S} {x : S} (hf : IsPseudoholomorphicAt j J f x)
    (hJg : ∀ u v : TangentSpace I' (f x), inner ℝ (J (f x) u) (J (f x) v) = inner ℝ u v)
    (u : TangentSpace I x) :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    letI := VectorBundle.restrictScalars ℝ ℂ ℂ (JN).Fiber
    ∀ v : (JN).Fiber x,
      (mfderiv (I.prod 𝓘(ℝ, ℂ)) I' Ψ (zeroSection ℂ (JN).Fiber x)
        ((TauCeti.Bundle.zeroSectionTangentEquiv (I := I) x).symm (j x u, Complex.I • v)) : V) =
      J (f x) (mfderiv (I.prod 𝓘(ℝ, ℂ)) I' Ψ (zeroSection ℂ (JN).Fiber x)
        ((TauCeti.Bundle.zeroSectionTangentEquiv (I := I) x).symm (u, v)) : V) := by
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  intro v
  refine (h.mfderiv_zero x _ _).trans (Eq.trans ?_
    (congrArg (J (f x)) (h.mfderiv_zero x u v)).symm)
  rw [hf.mfderiv_apply_commute, (JN).fiberEquiv_I_smul,
    normalRepresentative_normalComplexStructure hJg]
  exact (map_add (J.toEndomorphism (f x)) _ _).symm

/-- The submanifold lies in the tube. -/
theorem range_subset_image
    {Ψ : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      TotalSpace ℂ (JN).Fiber → X}
    (h : IsNormalDiscTube f J hn hdim hJ Ψ R) :
    range f ⊆ Ψ '' f.normalDiscBundle J hn hdim hJ R := by
  rintro _ ⟨x, rfl⟩
  exact ⟨_, mk_zero_mem_normalDiscBundle h.pos x, h.apply_zero x⟩

/-- The tube is an open subset of `X`. -/
theorem isOpen_image [IsContMDiffRiemannianBundle I' ∞ V (fun y : X ↦ TangentSpace I' y)]
    {Ψ : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      TotalSpace ℂ (JN).Fiber → X}
    (h : IsNormalDiscTube f J hn hdim hJ Ψ R) :
    IsOpen (Ψ '' f.normalDiscBundle J hn hdim hJ R) :=
  h.isLocalDiffeomorphOn.isLocalHomeomorphOn.isOpen_image (isOpen_normalDiscBundle R)

/-- **The normal discs are injective.** -/
theorem injOn_smul
    {Ψ : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      TotalSpace ℂ (JN).Fiber → X}
    (h : IsNormalDiscTube f J hn hdim hJ Ψ R) {x : S}
    (hJg : ∀ u v : TangentSpace I' (f x), inner ℝ (J (f x) u) (J (f x) v) = inner ℝ u v) :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    ∀ {s : (JN).Fiber x}, ‖f.normalRepresentative x hn ((JN).fiberEquiv x s)‖ = 1 →
      InjOn (fun a : ℂ ↦ Ψ ⟨x, a • s⟩) (ball 0 R) := by
  intro s hs a ha b hb hab
  have hs0 := ne_zero_of_norm_normalRepresentative_eq_one hs
  have hab' := h.injOn ((mk_smul_mem_normalDiscBundle hJg hs).2 ha)
    ((mk_smul_mem_normalDiscBundle hJg hs).2 hb) hab
  exact smul_left_injective ℂ hs0 (TotalSpace.mk_injective x hab')

/-- **The normal discs are immersed.** -/
theorem injective_mfderiv_smul
    {Ψ : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      TotalSpace ℂ (JN).Fiber → X}
    (h : IsNormalDiscTube f J hn hdim hJ Ψ R) {x : S}
    (hJg : ∀ u v : TangentSpace I' (f x), inner ℝ (J (f x) u) (J (f x) v) = inner ℝ u v) :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    ∀ {s : (JN).Fiber x}, ‖f.normalRepresentative x hn ((JN).fiberEquiv x s)‖ = 1 →
      ∀ {z : ℂ}, z ∈ ball (0 : ℂ) R →
        Function.Injective (mfderiv 𝓘(ℝ, ℂ) I' (fun a : ℂ ↦ Ψ ⟨x, a • s⟩) z) := by
  let N : S → Type _ := fun x ↦ f.isImmersion.NormalSpace x hn
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  let : RiemannianBundle N := ⟨f.normalRiemannianMetric hn⟩
  let : ∀ x, NormedAddCommGroup (N x) := fun _ ↦ inferInstance
  let : ∀ x, InnerProductSpace ℝ (N x) := fun _ ↦ inferInstance
  let := VectorBundle.restrictScalars ℝ ℂ ℂ (JN).Fiber
  intro s hs z hz
  have hs0 := ne_zero_of_norm_normalRepresentative_eq_one hs
  have hΨ := h.isLocalDiffeomorphOn ⟨_, (mk_smul_mem_normalDiscBundle hJg hs).2 hz⟩
  let L : ℂ →L[ℝ] (JN).Fiber x := (ContinuousLinearMap.toSpanSingleton ℂ s).restrictScalars ℝ
  have hι := (TauCeti.Manifold.contMDiff_totalSpaceMk (𝕜 := ℝ) (IB := I) (n := 1) (F := ℂ)
    (E := (JN).Fiber) x).mdifferentiable one_ne_zero (z • s)
  have hL : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, (JN).Fiber x) (fun a : ℂ ↦ a • s) z L :=
    L.hasFDerivAt.hasMFDerivAt
  have hLi : Function.Injective L := smul_left_injective ℂ hs0
  have hd := (hΨ.mdifferentiableAt one_ne_zero).hasMFDerivAt.comp z (hι.hasMFDerivAt.comp z hL)
  have hm : mfderiv 𝓘(ℝ, ℂ) I' (fun a : ℂ ↦ Ψ ⟨x, a • s⟩) z = _ := hd.mfderiv
  rw [hm]
  exact (hΨ.isInvertible_mfderiv one_ne_zero).injective.comp
    ((TauCeti.Manifold.injective_mfderiv_totalSpaceMk x (z • s)).comp hLi)

/-- **The normal discs meet the submanifold orthogonally.** The derivative at the centre of the disc
`a ↦ Ψ(a s)` sends `a` to the representative of the normal class `a s` orthogonal to `f`. -/
theorem mfderiv_smul_zero
    {Ψ : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      TotalSpace ℂ (JN).Fiber → X}
    (h : IsNormalDiscTube f J hn hdim hJ Ψ R) {x : S} :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    ∀ (s : (JN).Fiber x) (a : ℂ),
      (mfderiv 𝓘(ℝ, ℂ) I' (fun a : ℂ ↦ Ψ ⟨x, a • s⟩) 0 a : V) =
        f.normalRepresentative x hn ((JN).fiberEquiv x (a • s)) := by
  let N : S → Type _ := fun x ↦ f.isImmersion.NormalSpace x hn
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  let : RiemannianBundle N := ⟨f.normalRiemannianMetric hn⟩
  let : ∀ x, NormedAddCommGroup (N x) := fun _ ↦ inferInstance
  let : ∀ x, InnerProductSpace ℝ (N x) := fun _ ↦ inferInstance
  let := VectorBundle.restrictScalars ℝ ℂ ℂ (JN).Fiber
  intro s a
  let L : ℂ →L[ℝ] (JN).Fiber x := (ContinuousLinearMap.toSpanSingleton ℂ s).restrictScalars ℝ
  have hL : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, (JN).Fiber x) (fun a : ℂ ↦ a • s) 0 L :=
    L.hasFDerivAt.hasMFDerivAt
  have hι := (TauCeti.Manifold.contMDiff_totalSpaceMk (𝕜 := ℝ) (IB := I) (n := 1) (F := ℂ)
    (E := (JN).Fiber) x).mdifferentiable one_ne_zero 0
  have hΨ : MDifferentiableAt (I.prod 𝓘(ℝ, ℂ)) I' Ψ (zeroSection ℂ (JN).Fiber x) :=
    (h.isLocalDiffeomorphOn ⟨_, mk_zero_mem_normalDiscBundle h.pos x⟩).mdifferentiableAt one_ne_zero
  have h1 := mfderiv_comp_apply_of_eq (x := (0 : ℂ)) (y := (0 : (JN).Fiber x))
    (hΨ.comp (0 : (JN).Fiber x) hι) hL.mdifferentiableAt (zero_smul ℂ s) a
  have h2 := mfderiv_comp_apply (0 : (JN).Fiber x) hΨ hι (a • s)
  have hZ := TauCeti.Bundle.zeroSectionTangentEquiv_symm_inr_eq_mfderiv_totalSpaceMk (𝕜 := ℝ)
    (I := I) (F := ℂ) (N := (JN).Fiber) x (a • s)
  have hLa : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, (JN).Fiber x) (fun a : ℂ ↦ a • s) 0 a = a • s :=
    DFunLike.congr_fun hL.mfderiv a
  refine h1.trans ((congrArg _ hLa).trans (h2.trans ((congrArg _ hZ.symm).trans
    ((h.mfderiv_zero x 0 (a • s)).trans ?_))))
  rw [map_zero]
  exact zero_add _

/-- **The normal discs foliate the tube.** Choose a unit normal class `s x` at every point `x` of
the submanifold. Then every point of the tube lies on the disc `a ↦ Ψ(a (s x))`, `|a| < R`, for
exactly one `x`. -/
theorem existsUnique_mem_image_disc
    {Ψ : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      TotalSpace ℂ (JN).Fiber → X}
    (h : IsNormalDiscTube f J hn hdim hJ Ψ R)
    (hJg : ∀ x (u v : TangentSpace I' (f x)), inner ℝ (J (f x) u) (J (f x) v) = inner ℝ u v)
    {y : X} (hy : y ∈ Ψ '' f.normalDiscBundle J hn hdim hJ R) :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    ∀ {s : ∀ x, (JN).Fiber x},
      (∀ x, ‖f.normalRepresentative x hn ((JN).fiberEquiv x (s x))‖ = 1) →
        ∃! x : S, y ∈ (fun a : ℂ ↦ Ψ ⟨x, a • s x⟩) '' ball 0 R := by
  intro s hs
  obtain ⟨⟨x, v⟩, hv, rfl⟩ := hy
  refine ⟨x, ?_, ?_⟩
  · obtain ⟨a, rfl⟩ := exists_smul_eq_of_finrank_eq_one (finrank_fiber x)
      (ne_zero_of_norm_normalRepresentative_eq_one (hs x)) v
    exact ⟨a, (mk_smul_mem_normalDiscBundle (hJg x) (hs x)).1 hv, rfl⟩
  · rintro x' ⟨a, ha, hax⟩
    exact congrArg TotalSpace.proj
      (h.injOn ((mk_smul_mem_normalDiscBundle (hJg x') (hs x')).2 ha) hv hax)

end IsNormalDiscTube

end Foliation

end SmoothEmbedding

end TauCeti
