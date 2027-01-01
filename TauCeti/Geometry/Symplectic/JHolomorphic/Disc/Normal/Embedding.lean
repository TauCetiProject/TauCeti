/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.SmoothEmbedding.NormalSpace.VectorBundle.Riemannian
public import TauCeti.Geometry.Manifold.VectorBundle.ComplexStructure.Hermitian
public import TauCeti.Geometry.Symplectic.JHolomorphic.Disc.Normal.Tube
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.NormalBundle.Hermitian
import Mathlib.Topology.VectorBundle.FiniteDimensional
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Injective
import TauCeti.Geometry.Manifold.VectorBundle.Submersion
import TauCeti.Geometry.Symplectic.Finrank
import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.CompatibleMetric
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
representative `r(ν)` orthogonal to `f`. The definition asks only for `C¹` regularity, but for every
`m` there is such a tube which is a `C^m` local diffeomorphism
(`TauCeti.SmoothEmbedding.exists_isNormalDiscTube`).

`TauCeti.exists_pos_isLocalDiffeomorphOn_normalTubeMap_riemannianExp` constructs such maps from
complex vector bundles with charts and metrics of their own. Here the bundles are the real bundles
`f^* TX` and `N` with the fibrewise structures `J` and `J_N`, whose complex vector bundles are
`TauCeti.Bundle.ContinuousComplexStructure.Fiber`. The passage between the two is
`TauCeti.exists_pos_isLocalDiffeomorphOn_of_intertwines`, which takes isometries of real bundles
that intertwine the complex structures; for the normal bundle the isometry is `ν ↦ r(ν)`.

If `Ψ` is an injective `C^m` local diffeomorphism, the bundle projection `N → S` induces a `C^m`
submersion from the tube to `S` whose fibres are the normal discs. Choosing a metric on `X` for
which `J` is orthogonal gives a statement with no metric and no normal bundle in it: `f(S)` has an
open neighbourhood with a `C^m` submersion to `S`, for any prescribed `m`, whose fibres are embedded
pseudoholomorphic discs transverse to `f(S)`
(`TauCeti.SmoothEmbedding.exists_isOpen_foliation`).

## Main definitions

* `TauCeti.SmoothEmbedding.normalDiscBundle`: the open disc bundles in the complex normal bundle.
* `TauCeti.SmoothEmbedding.IsOrthogonalTube`: a tube whose first jet along the submanifold is the
  orthogonal splitting of the tangent bundle.
* `TauCeti.SmoothEmbedding.IsNormalDiscTube`: a tube of pseudoholomorphic normal discs.

## Main results

* `TauCeti.exists_pos_isLocalDiffeomorphOn_of_intertwines`: tubes of pseudoholomorphic discs from
  real vector bundles with complex structures.
* `TauCeti.SmoothEmbedding.exists_isNormalDiscTube`: the existence of a tube of normal discs of
  class `C^m`, for every `m`.
* `TauCeti.SmoothEmbedding.IsOrthogonalTube.mfderiv_zeroSection_apply_commute`: along a
  pseudoholomorphic `f` the differential of `Ψ` carries `j ⊕ J_N` to `J`.
* `TauCeti.SmoothEmbedding.IsOrthogonalTube.isOpen_image`,
  `TauCeti.SmoothEmbedding.IsOrthogonalTube.range_subset_image`: an orthogonal tube is an open
  neighbourhood of the submanifold.
* `TauCeti.SmoothEmbedding.IsOrthogonalTube.injOn_smul`,
  `TauCeti.SmoothEmbedding.IsOrthogonalTube.isEmbedding_domRestrict_smul`,
  `TauCeti.SmoothEmbedding.IsOrthogonalTube.injective_mfderiv_smul`,
  `TauCeti.SmoothEmbedding.IsOrthogonalTube.mfderiv_smul_zero`: the discs are embedded and
  immersed, and orthogonal to the submanifold at their centres. These, like the next two results,
  hold for every orthogonal tube, in particular for a tube of normal discs.
* `TauCeti.SmoothEmbedding.IsOrthogonalTube.existsUnique_mem_image_disc`: every point of the tube
  lies on the disc through exactly one point of the submanifold.
* `TauCeti.SmoothEmbedding.IsOrthogonalTube.exists_projection`: the submersion from the tube to
  the submanifold induced by the bundle projection, of the same class `C^m` as the tube.
* `TauCeti.SmoothEmbedding.exists_isOpen_foliation`: a neighbourhood of the submanifold is foliated
  by transverse embedded pseudoholomorphic discs, the fibres of a `C^m` submersion, for every `m`.

## References

* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  AMS Colloquium Publications 52, 2012, Appendix E.
-/

public noncomputable section

open Bundle Complex Metric Module Set Topology
open scoped Manifold ContDiff

namespace TauCeti

/-! ### Tubes from real bundles with complex structures -/

section Real

variable {E V P H G S X : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [TopologicalSpace H] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ V G} {n : ℕ}
  [TopologicalSpace S] [ChartedSpace H S] [IsManifold I (n + 3) S]
  [TopologicalSpace X] [ChartedSpace G X] [IsManifold I' ∞ X]
  [Fact (finrank ℝ P = 2 * finrank ℂ ℂ)]
  [RiemannianBundle (fun y : X ↦ TangentSpace I' y)]
  [IsContMDiffRiemannianBundle I' ∞ V (fun y : X ↦ TangentSpace I' y)]
  {N : S → Type*} [∀ x, NormedAddCommGroup (N x)] [∀ x, InnerProductSpace ℝ (N x)]
  [TopologicalSpace (TotalSpace P N)] [FiberBundle P N] [VectorBundle ℝ P N]
  [ContMDiffVectorBundle n P N I] [IsContMDiffRiemannianBundle I n P N]
  {W : S → Type*} [∀ x, NormedAddCommGroup (W x)] [∀ x, InnerProductSpace ℝ (W x)]
  [TopologicalSpace (TotalSpace V W)] [FiberBundle V W] [VectorBundle ℝ V W]
  [ContMDiffVectorBundle (n + 3) V W I] [IsContinuousRiemannianBundle V W]

/-- **The tube of pseudoholomorphic discs, for real bundles with complex structures.** Let
`f : S → X` be an injective immersion of a compact `C^(n+3)` manifold, `n ≠ 0`, without boundary
into a Hausdorff almost complex manifold `(X, J)` without boundary, with a smooth Riemannian metric,
with `dim X = dim S + 2`. Let

* `W` be a `C^(n+3)` real vector bundle on `S` with a continuous fibre metric, a `C^(n+3)` complex
  structure `T` and isomorphisms `e x : W_x → T_{f x} X`, `C^(n+3)` on total spaces, intertwining
  `T` and `J`, for instance `f^* TX`;
* `N` be a `C^n` real plane bundle on `S` with a `C^n` fibre metric, a `C^n` complex structure
  `K` and isometries `r x : N_x → W_x`, `C^n` on total spaces, intertwining `K` and `T`, whose
  images `e x (r x N_x)` are transverse to `f`.

Lengths in the complex line bundle `K.Fiber` are for the metric of `N` averaged over `K`,
`(⟪u, v⟫ + ⟪K u, K v⟫) / 2`, which is that of `N` when `K` is orthogonal.

Then for some `R > 0` there is a map `Ψ : N → X` which extends `f`, is an injective `C^n` local
diffeomorphism on the disc bundle of radius `R` of the complex line bundle `K.Fiber`, has
differential `(u, v) ↦ df_x u + e x (r x v)` at `0_x`, and restricts to a pseudoholomorphic disc of
radius `R` on the complex line of every unit vector. -/
theorem exists_pos_isLocalDiffeomorphOn_of_intertwines (hn : n ≠ 0)
    [I.Boundaryless] [I'.Boundaryless] [CompactSpace S] [T2Space X]
    (J : SmoothAlmostComplexStructure I' X) {f : S → X}
    {T : Bundle.ContinuousComplexStructure V W}
    (hT : ContMDiff I (I.prod 𝓘(ℝ, V →L[ℝ] V)) (n + 3)
      (fun x ↦ TotalSpace.mk' (V →L[ℝ] V) (E := fun x ↦ W x →L[ℝ] W x) x (T x)))
    (e : ∀ x, W x ≃L[ℝ] TangentSpace I' (f x))
    (he : ContMDiff (I.prod 𝓘(ℝ, V)) I'.tangent (n + 3)
      (fun v : TotalSpace V W ↦ (⟨f v.proj, e v.proj v.snd⟩ : TangentBundle I' X)))
    (heJ : ∀ x v, e x (T x v) = J (f x) (e x v))
    {K : Bundle.ContinuousComplexStructure P N}
    (hK : ContMDiff I (I.prod 𝓘(ℝ, P →L[ℝ] P)) n
      (fun x ↦ TotalSpace.mk' (P →L[ℝ] P) (E := fun x ↦ N x →L[ℝ] N x) x (K x)))
    (r : ∀ x, N x →ₗᵢ[ℝ] W x)
    (hr : ContMDiff (I.prod 𝓘(ℝ, P)) (I.prod 𝓘(ℝ, V)) n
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
      IsLocalDiffeomorphOn (I.prod 𝓘(ℝ, ℂ)) I' n Ψ {v | ‖v.snd‖ < R} ∧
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
  have (x : S) : FiniteDimensional ℂ (T.Fiber x) :=
    VectorBundle.finiteDimensional ℂ (Fin k → ℂ) T.Fiber x
  have := T.isContinuousRiemannianBundle_fiber (Fin k → ℂ)
  have : ContinuousFiberNorm (Fin k → ℂ) T.Fiber := inferInstance
  have := K.isContMDiffRiemannianBundle_fiber ℂ hK
  obtain ⟨-, -, -, -, R, hR, Ψ, -, h0, hD, hinjΨ, hloc, hhol⟩ :=
    exists_pos_isLocalDiffeomorphOn_normalTubeMap_riemannianExp hn (I := I) (IX := I')
      (E := T.Fiber) (L := K.Fiber) (f := f) (F := Fin k → ℂ)
      (A := fun x ↦ (T.fiberEquiv x).trans (e x)) J
      -- elaborated once `A` is known, to match the composite with `A`
      (by exact he.comp (T.contMDiff_totalSpace_fiberEquiv (Fin k → ℂ) hT))
      (fun x v ↦ (congrArg (e x) (T.fiberEquiv_I_smul x v)).trans (heJ x _))
      (K.fiberIsometryOfIntertwines (f := id) T r hrK)
      (K.contMDiff_totalSpace_fiberIsometryOfIntertwines ℂ hK (Fin k → ℂ) (hT.of_le le_self_add)
        (f := id) r hrK hr)
      ((contMDiff_id.inner_bundle (E := K.Fiber) contMDiff_id).congr fun v ↦
        (real_inner_self_eq_norm_sq v.snd).symm)
      hinj himm (fun x u v h ↦ (K.fiberEquiv x).map_eq_zero_iff.1 (htrans x u _ (h.trans
        (congrArg (e x) (K.fiberEquiv_fiberIsometryOfIntertwines (f := id) T r hrK x v))))) hdim
  refine ⟨R, hR, Ψ, h0, fun x u v ↦ ?_, hinjΨ, hloc, hhol⟩
  have hd : MDifferentiableAt (I.prod 𝓘(ℝ, ℂ)) I' Ψ (zeroSection ℂ K.Fiber x) :=
    (hloc ⟨zeroSection ℂ K.Fiber x, (norm_zero (E := K.Fiber x)).trans_lt hR⟩).mdifferentiableAt
      (by exact_mod_cast hn)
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

/-- **A tube with the orthogonal first jet around a submanifold.** Let `f : S → X` be an embedding
with `J`-invariant tangent spaces and with real normal bundle of rank two, into a Riemannian almost
complex manifold `(X, J)`, and let `N` be its normal bundle, a complex line bundle for the structure
`J_N` induced by `J`. A map `Ψ : N → X` is an orthogonal tube of radius `R` if

* it extends `f`, that is, `Ψ(0_x) = f x`;
* it is an injective `C¹` local diffeomorphism on the open disc bundle of radius `R` in `N`;
* its differential at `0_x` is `(u, ν) ↦ df_x u + r(ν)` on `T_x S × N_x`, where `r(ν)` is the
  representative of the normal class `ν` orthogonal to `f`.

So any two orthogonal tubes have the same first jet along `f`. The discs in the fibres need not be
pseudoholomorphic. -/
structure IsOrthogonalTube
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
  mfderiv_zeroSection : letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    letI := VectorBundle.restrictScalars ℝ ℂ ℂ (JN).Fiber
    ∀ x (u : TangentSpace I x) (v : (JN).Fiber x),
      (mfderiv (I.prod 𝓘(ℝ, ℂ)) I' Ψ (zeroSection ℂ (JN).Fiber x)
        ((TauCeti.Bundle.zeroSectionTangentEquiv (I := I) x).symm (u, v)) : V) =
      mfderiv I I' f x u + f.normalRepresentative x hn ((JN).fiberEquiv x v)

/-- **A tube of pseudoholomorphic normal discs around a submanifold.** Let `f : S → X` be an
embedding with `J`-invariant tangent spaces and with real normal bundle `N` of rank two, into a
Riemannian almost complex manifold `(X, J)`. A map `Ψ : N → X` is a tube of normal discs of radius
`R` if it is an orthogonal tube of radius `R` (`TauCeti.SmoothEmbedding.IsOrthogonalTube`) and for
each unit normal class `s` at `x` the map `a ↦ Ψ(a s)` is pseudoholomorphic on the disc of radius
`R` in `ℂ`. -/
structure IsNormalDiscTube
    (Ψ : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      TotalSpace ℂ (JN).Fiber → X) (R : ℝ) : Prop
    extends IsOrthogonalTube f J hn hdim hJ Ψ R where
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

omit [Fact (finrank ℝ P = 2 * finrank ℂ ℂ)] in
/-- The disc bundles grow with the radius. -/
theorem normalDiscBundle_mono {R R' : ℝ} (hR : R' ≤ R) :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    f.normalDiscBundle J hn hdim hJ R' ⊆ f.normalDiscBundle J hn hdim hJ R :=
  fun _ hv ↦ mem_normalDiscBundle.2 ((mem_normalDiscBundle.1 hv).trans_le hR)

section Existence

variable [IsContMDiffRiemannianBundle I' ∞ V (fun y : X ↦ TangentSpace I' y)]

omit [Fact (finrank ℝ P = 2 * finrank ℂ ℂ)] in
/-- The orthogonal representatives `r(ν)` of normal classes form a `C^∞` family of isometries from
the normal bundle into `f^* TX`. If `J` is orthogonal along `f`, it carries `J_N` to `J`, and its
images are transverse to `df`. -/
private theorem exists_linearIsometry_normalRepresentative
    (hJg : ∀ x (u v : TangentSpace I' (f x)), inner ℝ (J (f x) u) (J (f x) v) = inner ℝ u v) :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    let N : S → Type _ := fun x ↦ f.isImmersion.NormalSpace x hn
    letI : RiemannianBundle N := ⟨f.normalRiemannianMetric hn⟩
    letI : ∀ x, NormedAddCommGroup (N x) := fun _ ↦ inferInstance
    letI : ∀ x, InnerProductSpace ℝ (N x) := fun _ ↦ inferInstance
    ∃ r : ∀ x, N x →ₗᵢ[ℝ] ((f : S → X) *ᵖ (TangentSpace I')) x,
      (∀ x v, r x v = f.normalRepresentative x hn v) ∧
      ContMDiff (I.prod 𝓘(ℝ, P)) (I.prod 𝓘(ℝ, V)) ∞ (fun v : TotalSpace P N ↦
        (⟨v.proj, r v.proj v.snd⟩ : TotalSpace V ((f : S → X) *ᵖ (TangentSpace I')))) ∧
      (∀ x v, r x (JN x v) = J.pullbackComplexStructure f x (r x v)) ∧
      ∀ x u v, mfderiv I I' f x u = r x v → v = 0 := by
  let N : S → Type _ := fun x ↦ f.isImmersion.NormalSpace x hn
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  let : RiemannianBundle N := ⟨f.normalRiemannianMetric hn⟩
  let : ∀ x, NormedAddCommGroup (N x) := fun _ ↦ inferInstance
  let : ∀ x, InnerProductSpace ℝ (N x) := fun _ ↦ inferInstance
  -- The fibre of the pullback `f^* TX` at `x` is `T_{f x} X` by definition. The isometries `r` and
  -- the identities below are read through it.
  obtain ⟨r, hr⟩ : ∃ r : ∀ x, N x →ₗᵢ[ℝ] ((f : S → X) *ᵖ (TangentSpace I')) x,
      ∀ x v, r x v = f.normalRepresentative x hn v :=
    ⟨fun x ↦ ⟨(f.normalRepresentative x hn).toLinearMap,
      fun v ↦ (f.norm_eq_norm_normalRepresentative hn x v).symm⟩,
      fun _ _ ↦ rfl⟩
  refine ⟨r, hr, ?_, fun x v ↦ ?_, fun x u v h ↦ ?_⟩
  · exact (Bundle.Pullback.contMDiff_iff f f.contMDiff).2 ⟨contMDiff_proj _,
      (f.contMDiff_normalRepresentative (P := P) hn (m := ∞) (by simp) hdim).congr fun v ↦
        congrArg (TotalSpace.mk' V (f v.proj)) (hr v.proj v.snd)⟩
  · refine (hr x _).trans ?_
    rw [normalComplexStructure_apply, normalRepresentative_normalComplexStructureAt (hJ x) (hJg x)]
    exact (J.pullbackComplexStructure_apply_apply f x _).symm.trans
      (congrArg (J.pullbackComplexStructure f x) (hr x v).symm)
  · exact eq_zero_of_mfderiv_eq_normalRepresentative (h.trans (hr x v))

/-- The tube of normal discs, with lengths measured by the norm of the complex normal bundle. -/
private theorem exists_normalTube {m : ℕ} (hm : m ≠ 0) [I.Boundaryless] [I'.Boundaryless]
    [CompactSpace S] [T2Space X]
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
      IsLocalDiffeomorphOn (I.prod 𝓘(ℝ, ℂ)) I' m Ψ {v | ‖v.snd‖ < R} ∧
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
  -- The tube theorem needs only `C^(m+3)` data on `f^* TX` and `C^m` data on the normal bundle.
  have : IsManifold I (m + 3) S := .of_le (n := ∞) (by simp)
  have : ContMDiffVectorBundle (m + 3) V ((f : S → X) *ᵖ (TangentSpace I')) I :=
    .of_le (n := ∞) (by simp)
  have : ContMDiffVectorBundle m P N I := .of_le (n := ∞) (by simp)
  have : IsContMDiffRiemannianBundle I m P N := .of_le (n := ∞) (by simp)
  have hP : finrank ℝ P = 2 := by simpa using Fact.out (p := finrank ℝ P = 2 * finrank ℂ ℂ)
  -- The fibre of the pullback `f^* TX` at `x` is `T_{f x} X` by definition; the identity maps `e x`
  -- below are read through it.
  obtain ⟨r, hr, hrs, hrJ, ht⟩ := exists_linearIsometry_normalRepresentative (hn := hn)
    (hdim := hdim) (hJ := hJ) hJg
  obtain ⟨R, hR, Ψ, h0, hD, hinj, hloc, hhol⟩ :=
    exists_pos_isLocalDiffeomorphOn_of_intertwines hm (I := I) (I' := I')
      (W := (f : S → X) *ᵖ (TangentSpace I')) (N := N) J (f := f) (K := JN)
      (ContMDiff.of_le (fun x ↦ J.contMDiffAt_pullbackComplexStructure (n := ⊤) (f.contMDiff x))
        (by simp))
      (fun x ↦ ContinuousLinearEquiv.refl ℝ (TangentSpace I' (f x)))
      ((Bundle.Pullback.contMDiff_lift f f.contMDiff).of_le (by simp))
      (J.pullbackComplexStructure_apply_apply f)
      ((f.contMDiff_normalComplexStructure hn J (m := ∞) (by simp) hdim hJ).of_le (by simp)) r
      (hrs.of_le (by simp)) hrJ
      f.isEmbedding.injective (f.isImmersion.mfderiv_injective hn) ht (by omega)
  -- The differential of `Ψ` at `0_x` takes values in the tangent space at `Ψ 0_x`; its formula is
  -- an equality in the model space `V`.
  exact ⟨R, hR, Ψ, h0, fun x u v ↦ (hD x u v).trans
    (congrArg (fun w : TangentSpace I' (f x) ↦ mfderiv I I' f x u + w) (hr x _)),
    hinj, hloc, hhol⟩

/-- **Existence of the tube of pseudoholomorphic normal discs.** Let `f : S → X` be an embedding of
a compact manifold without boundary into a Hausdorff almost complex manifold without boundary, with
`J`-invariant tangent spaces and real codimension two. For every smooth Riemannian metric on `X` for
which `J` is orthogonal along `f` and every `m : ℕ`, there is a tube of normal discs around `f`, of
some radius, which is a `C^m` local diffeomorphism on its disc bundle. The tube and its radius
depend on `m`. -/
theorem exists_isNormalDiscTube (m : ℕ) [I.Boundaryless] [I'.Boundaryless] [CompactSpace S]
    [T2Space X]
    (hJg : ∀ x (u v : TangentSpace I' (f x)), inner ℝ (J (f x) u) (J (f x) v) = inner ℝ u v) :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    ∃ (Ψ : TotalSpace ℂ (JN).Fiber → X) (R : ℝ), IsNormalDiscTube f J hn hdim hJ Ψ R ∧
      IsLocalDiffeomorphOn (I.prod 𝓘(ℝ, ℂ)) I' m Ψ (f.normalDiscBundle J hn hdim hJ R) := by
  let N : S → Type _ := fun x ↦ f.isImmersion.NormalSpace x hn
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  let : RiemannianBundle N := ⟨f.normalRiemannianMetric hn⟩
  let : ∀ x, NormedAddCommGroup (N x) := fun _ ↦ inferInstance
  let : ∀ x, InnerProductSpace ℝ (N x) := fun _ ↦ inferInstance
  obtain ⟨R, hR, Ψ, h0, hD, hinj, hloc, hhol⟩ := exists_normalTube m.succ_ne_zero (hn := hn)
    (hdim := hdim) (hJ := hJ) hJg
  have hnorm (v : TotalSpace ℂ (JN).Fiber) :=
    norm_eq_norm_normalRepresentative_fiberEquiv (hdim := hdim) (hJ := hJ) (hJg v.proj) v.snd
  simp only [hnorm] at hinj hloc
  -- After rewriting the norm, `hinj` and `hloc` are stated on the set `{v | ‖r(v)‖ < R}`, which is
  -- `normalDiscBundle R` by definition.
  exact ⟨Ψ, R, ⟨⟨hR, h0, hinj, fun v ↦ (hloc v).of_le (by simp), hD⟩,
    fun x s hs ↦ hhol x s ((hnorm ⟨x, s⟩).trans hs)⟩, fun v ↦ (hloc v).of_le (by simp)⟩

end Existence

/-! ### The foliation of the tube by normal discs -/

section Foliation

section Norm

variable {x : S}
  (hJg : ∀ u v : TangentSpace I' (f x), inner ℝ (J (f x) u) (J (f x) v) = inner ℝ u v)

include hJg in
omit [Fact (finrank ℝ P = 2 * finrank ℂ ℂ)] in
/-- If `J` is orthogonal at `f x`, then for a unit normal class `s` at `x` the point `a s` lies in
the disc bundle of radius `R` exactly when `|a| < R`. -/
theorem mk_smul_mem_normalDiscBundle_iff {R : ℝ} {a : ℂ} :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    ∀ {s : (JN).Fiber x}, ‖f.normalRepresentative x hn ((JN).fiberEquiv x s)‖ = 1 →
      ((⟨x, a • s⟩ : TotalSpace ℂ (JN).Fiber) ∈ f.normalDiscBundle J hn hdim hJ R ↔
        a ∈ ball (0 : ℂ) R) := by
  intro s hs
  rw [mem_normalDiscBundle, norm_normalRepresentative_fiberEquiv_smul hJg, hs, mul_one,
    mem_ball_zero_iff]

include hJg in
/-- If `J` is orthogonal at `f x`, then for a unit normal class `s` at `x` the fibre at `x` of the
disc bundle of radius `R` consists of the points `a s` with `|a| < R`. -/
theorem normalDiscBundle_inter_preimage_proj_singleton {R : ℝ} :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    ∀ {s : (JN).Fiber x}, ‖f.normalRepresentative x hn ((JN).fiberEquiv x s)‖ = 1 →
      f.normalDiscBundle J hn hdim hJ R ∩ TotalSpace.proj ⁻¹' {x} =
        (fun a : ℂ ↦ (⟨x, a • s⟩ : TotalSpace ℂ (JN).Fiber)) '' ball 0 R := by
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  intro s hs
  refine Subset.antisymm ?_ ?_
  · rintro ⟨x', v⟩ ⟨hv, hx⟩
    obtain rfl : x' = x := hx
    obtain ⟨a, rfl⟩ := exists_smul_eq_of_finrank_eq_one
      ((VectorBundle.finrank_eq ℂ ℂ (JN).Fiber _).trans (finrank_self ℂ))
      (ne_zero_of_norm_normalRepresentative_fiberEquiv_eq_one hs) v
    exact ⟨a, (mk_smul_mem_normalDiscBundle_iff hJg hs).1 hv, rfl⟩
  · rintro _ ⟨a, ha, rfl⟩
    exact ⟨(mk_smul_mem_normalDiscBundle_iff hJg hs).2 ha, rfl⟩

end Norm

/-- For a continuous Riemannian metric, the disc bundle of radius `R` is open in the complex normal
bundle. -/
theorem isOpen_normalDiscBundle [IsContMDiffRiemannianBundle I' 0 V
    (fun y : X ↦ TangentSpace I' y)] (R : ℝ) :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    IsOpen (f.normalDiscBundle J hn hdim hJ R) := by
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  let := VectorBundle.restrictScalars ℝ ℂ ℂ (JN).Fiber
  have hν := isContinuousFiberNorm_normalLengthSeminorm (J := J) (hn := hn) (hdim := hdim)
    (hJ := hJ) ℂ
  have hopen := isOpen_lt hν.continuous_totalSpace (continuous_const (y := R))
  simp only [normalLengthSeminorm_apply] at hopen
  -- The disc bundle is by definition this sublevel set of the normal length.
  exact hopen

namespace IsOrthogonalTube

variable {R : ℝ}

/-- An orthogonal tube is a `C¹` local diffeomorphism at every zero vector. -/
theorem isLocalDiffeomorphAt_zeroSection
    {Ψ : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      TotalSpace ℂ (JN).Fiber → X}
    (h : IsOrthogonalTube f J hn hdim hJ Ψ R) (x : S) :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    IsLocalDiffeomorphAt (I.prod 𝓘(ℝ, ℂ)) I' 1 Ψ (zeroSection ℂ (JN).Fiber x) :=
  h.isLocalDiffeomorphOn ⟨_, mk_zero_mem_normalDiscBundle h.pos x⟩

/-- The submanifold lies in the tube. -/
theorem range_subset_image
    {Ψ : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      TotalSpace ℂ (JN).Fiber → X}
    (h : IsOrthogonalTube f J hn hdim hJ Ψ R) :
    range f ⊆ Ψ '' f.normalDiscBundle J hn hdim hJ R := by
  rintro _ ⟨x, rfl⟩
  exact ⟨_, mk_zero_mem_normalDiscBundle h.pos x, h.apply_zero x⟩

/-- For a continuous Riemannian metric, the tube is an open subset of `X`. -/
theorem isOpen_image [IsContMDiffRiemannianBundle I' 0 V (fun y : X ↦ TangentSpace I' y)]
    {Ψ : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      TotalSpace ℂ (JN).Fiber → X}
    (h : IsOrthogonalTube f J hn hdim hJ Ψ R) :
    IsOpen (Ψ '' f.normalDiscBundle J hn hdim hJ R) :=
  h.isLocalDiffeomorphOn.isLocalHomeomorphOn.isOpen_image (isOpen_normalDiscBundle R)

/-- An orthogonal tube restricts to an orthogonal tube of any smaller positive radius. -/
theorem mono
    {Ψ : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      TotalSpace ℂ (JN).Fiber → X}
    (h : IsOrthogonalTube f J hn hdim hJ Ψ R) {R' : ℝ} (hR' : 0 < R') (hR : R' ≤ R) :
    IsOrthogonalTube f J hn hdim hJ Ψ R' where
  pos := hR'
  apply_zero := h.apply_zero
  injOn := h.injOn.mono (normalDiscBundle_mono hR)
  isLocalDiffeomorphOn v := h.isLocalDiffeomorphOn ⟨v, normalDiscBundle_mono hR v.property⟩
  mfderiv_zeroSection := h.mfderiv_zeroSection

/-- **The tube is complex linear to first order along the submanifold.** If `f` is
pseudoholomorphic at `x` for a structure `j` on `S` and `J` is orthogonal at `f x`, the
differential of `Ψ` at `0_x` carries `j ⊕ J_N` on `T_x S × N_x` to `J`. -/
theorem mfderiv_zeroSection_apply_commute
    {Ψ : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      TotalSpace ℂ (JN).Fiber → X}
    (h : IsOrthogonalTube f J hn hdim hJ Ψ R)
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
  have hc := tangentProdNormalEquiv_apply_commute (hn := hn) hf hJg (u, (JN).fiberEquiv x v)
  rw [tangentProdNormalEquiv_apply, tangentProdNormalEquiv_apply] at hc
  -- The differentials take values in the tangent space at `Ψ 0_x`, which is `T_{f x} X` only up to
  -- `Ψ 0_x = f x`; the equalities are taken in the model space `V` of both.
  refine (h.mfderiv_zeroSection x _ _).trans (Eq.trans ?_
    (hc.trans (congrArg (J (f x)) (h.mfderiv_zeroSection x u v)).symm))
  rw [(JN).fiberEquiv_I_smul, normalComplexStructure_apply]

/-- **The fibre discs are injective.** If `J` is orthogonal at `f x`, then for a unit normal class
`s` at `x` the disc `a ↦ Ψ(a s)` is injective on `|a| < R`. -/
theorem injOn_smul
    {Ψ : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      TotalSpace ℂ (JN).Fiber → X}
    (h : IsOrthogonalTube f J hn hdim hJ Ψ R) {x : S}
    (hJg : ∀ u v : TangentSpace I' (f x), inner ℝ (J (f x) u) (J (f x) v) = inner ℝ u v) :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    ∀ {s : (JN).Fiber x}, ‖f.normalRepresentative x hn ((JN).fiberEquiv x s)‖ = 1 →
      InjOn (fun a : ℂ ↦ Ψ ⟨x, a • s⟩) (ball 0 R) := by
  intro s hs a ha b hb hab
  have hs0 := ne_zero_of_norm_normalRepresentative_fiberEquiv_eq_one hs
  have hab' := h.injOn ((mk_smul_mem_normalDiscBundle_iff hJg hs).2 ha)
    ((mk_smul_mem_normalDiscBundle_iff hJg hs).2 hb) hab
  exact smul_left_injective ℂ hs0 (TotalSpace.mk_injective x hab')

/-- **The fibre discs are embedded.** If `J` is orthogonal at `f x`, then for a unit normal class
`s` at `x` the disc `a ↦ Ψ(a s)`, `|a| < R`, is a homeomorphism onto its image. -/
theorem isEmbedding_domRestrict_smul
    [IsContMDiffRiemannianBundle I' 0 V (fun y : X ↦ TangentSpace I' y)]
    {Ψ : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      TotalSpace ℂ (JN).Fiber → X}
    (h : IsOrthogonalTube f J hn hdim hJ Ψ R) {x : S}
    (hJg : ∀ u v : TangentSpace I' (f x), inner ℝ (J (f x) u) (J (f x) v) = inner ℝ u v) :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    ∀ {s : (JN).Fiber x}, ‖f.normalRepresentative x hn ((JN).fiberEquiv x s)‖ = 1 →
      IsEmbedding ((ball (0 : ℂ) R).domRestrict fun a : ℂ ↦ Ψ ⟨x, a • s⟩) := by
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  intro s hs
  have hΨ : IsEmbedding ((f.normalDiscBundle J hn hdim hJ R).domRestrict Ψ) :=
    ((h.isLocalDiffeomorphOn.isLocalHomeomorphOn.isLocalHomeomorph_domRestrict
      (isOpen_normalDiscBundle R)).isOpenEmbedding_of_injective
        (injOn_iff_injective.1 h.injOn)).isEmbedding
  have := FiberBundle.t2Space ℂ (JN).Fiber x
  have hι : IsEmbedding fun a : ℂ ↦ (⟨x, a • s⟩ : TotalSpace ℂ (JN).Fiber) :=
    (FiberBundle.totalSpaceMk_isEmbedding ℂ (JN).Fiber x).comp
      (isClosedEmbedding_smul_left
        (ne_zero_of_norm_normalRepresentative_fiberEquiv_eq_one hs)).isEmbedding
  exact hΨ.comp ((hι.comp .subtypeVal).codRestrict _ fun a ↦
    (mk_smul_mem_normalDiscBundle_iff hJg hs).2 a.property)

/-- **The fibre discs are immersed.** If `J` is orthogonal at `f x`, then for a unit normal class
`s` at `x` the disc `a ↦ Ψ(a s)` has injective differential at every point of `|a| < R`. -/
theorem injective_mfderiv_smul
    {Ψ : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      TotalSpace ℂ (JN).Fiber → X}
    (h : IsOrthogonalTube f J hn hdim hJ Ψ R) {x : S}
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
  have hs0 := ne_zero_of_norm_normalRepresentative_fiberEquiv_eq_one hs
  have hΨ := h.isLocalDiffeomorphOn ⟨_, (mk_smul_mem_normalDiscBundle_iff hJg hs).2 hz⟩
  intro a b hab
  have hΨd := hΨ.mdifferentiableAt one_ne_zero
  have hd (a : ℂ) := (hΨd.comp_totalSpaceMk.mfderiv_smul_apply_eq_fiberDeriv rfl a).trans
    (DFunLike.congr_fun hΨd.fiberDeriv_eq_mfderiv_comp (a • s))
  exact smul_left_injective ℂ hs0 (TauCeti.Manifold.injective_mfderiv_totalSpaceMk x (z • s)
    ((hΨ.isInvertible_mfderiv one_ne_zero).injective ((hd a).symm.trans (hab.trans (hd b)))))

/-- **The fibre discs meet the submanifold orthogonally.** The derivative at the centre of the disc
`a ↦ Ψ(a s)` sends `a` to the representative of the normal class `a s` orthogonal to `f`. -/
theorem mfderiv_smul_zero
    {Ψ : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      TotalSpace ℂ (JN).Fiber → X}
    (h : IsOrthogonalTube f J hn hdim hJ Ψ R) {x : S} :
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
  have hΨ : MDifferentiableAt (I.prod 𝓘(ℝ, ℂ)) I' Ψ (zeroSection ℂ (JN).Fiber x) :=
    (h.isLocalDiffeomorphOn ⟨_, mk_zero_mem_normalDiscBundle h.pos x⟩).mdifferentiableAt one_ne_zero
  have hZ := TauCeti.Bundle.zeroSectionTangentEquiv_symm_inr_eq_mfderiv_totalSpaceMk (𝕜 := ℝ)
    (I := I) (F := ℂ) (N := (JN).Fiber) x (a • s)
  -- The tangent spaces of `X` at `Ψ(0 s)`, `Ψ 0_x` and `f x`, three expressions for one point, are
  -- all the model space `V`, in which these equalities are taken.
  refine (hΨ.comp_totalSpaceMk.mfderiv_smul_apply_eq_fiberDeriv (zero_smul ℂ s) a).trans
    ((DFunLike.congr_fun (hΨ.fiberDeriv_eq_mfderiv_comp (b := x) (x := 0)) (a • s)).trans
      ((congrArg _ hZ.symm).trans ((h.mfderiv_zeroSection x 0 (a • s)).trans ?_)))
  rw [map_zero]
  exact zero_add _

/-- **The fibre discs partition the tube.** Let `J` be orthogonal along `f`, and choose a unit
normal class `s x` at every point `x` of the submanifold; no continuity in `x` is needed. Then every
point of the tube lies on the disc `a ↦ Ψ(a (s x))`, `|a| < R`, for exactly one `x`. -/
theorem existsUnique_mem_image_disc
    {Ψ : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      TotalSpace ℂ (JN).Fiber → X}
    (h : IsOrthogonalTube f J hn hdim hJ Ψ R)
    (hJg : ∀ x (u v : TangentSpace I' (f x)), inner ℝ (J (f x) u) (J (f x) v) = inner ℝ u v)
    {y : X} (hy : y ∈ Ψ '' f.normalDiscBundle J hn hdim hJ R) :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    ∀ {s : ∀ x, (JN).Fiber x},
      (∀ x, ‖f.normalRepresentative x hn ((JN).fiberEquiv x (s x))‖ = 1) →
        ∃! x : S, y ∈ (fun a : ℂ ↦ Ψ ⟨x, a • s x⟩) '' ball 0 R := by
  intro s hs
  obtain ⟨v, hv, rfl⟩ := hy
  refine ⟨v.proj, ?_, fun x hx ↦ ?_⟩
  · obtain ⟨a, ha, hav⟩ :=
      (normalDiscBundle_inter_preimage_proj_singleton (hJg _) (hs _)).le ⟨hv, rfl⟩
    exact ⟨a, ha, congrArg Ψ hav⟩
  · obtain ⟨a, ha, hav⟩ := hx
    exact congrArg TotalSpace.proj
      (h.injOn ((mk_smul_mem_normalDiscBundle_iff (hJg x) (hs x)).2 ha) hv hav)

/-- **The projection of the tube to the submanifold.** For a continuous Riemannian metric, the
bundle projection `N → S`, read through `Ψ`, is a map from the tube to `S` with surjective
differentials, which is `C^m` if `Ψ` is a `C^m` local diffeomorphism on the disc bundle; for `m = 1`
this holds by definition (`TauCeti.SmoothEmbedding.IsOrthogonalTube.isLocalDiffeomorphOn`). Its
fibre over `x` in the tube is the image of the fibre at `x` of the disc bundle; where `J` is
orthogonal at `f x`, this is the fibre disc at `x`, by
`normalDiscBundle_inter_preimage_proj_singleton`. -/
theorem exists_projection [Nonempty S] {m : ℕ∞ω}
    [IsContMDiffRiemannianBundle I' 0 V (fun y : X ↦ TangentSpace I' y)]
    {Ψ : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      TotalSpace ℂ (JN).Fiber → X}
    (h : IsOrthogonalTube f J hn hdim hJ Ψ R)
    (hΨ : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      IsLocalDiffeomorphOn (I.prod 𝓘(ℝ, ℂ)) I' m Ψ (f.normalDiscBundle J hn hdim hJ R)) :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    ∃ p : X → S, (∀ v ∈ f.normalDiscBundle J hn hdim hJ R, p (Ψ v) = v.proj) ∧
      ContMDiffOn I' I m p (Ψ '' f.normalDiscBundle J hn hdim hJ R) ∧
      ∀ y ∈ Ψ '' f.normalDiscBundle J hn hdim hJ R, Function.Surjective (mfderiv I' I p y) := by
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  let D := f.normalDiscBundle J hn hdim hJ R
  have hD : IsOpen D := isOpen_normalDiscBundle R
  have : Nonempty (TotalSpace ℂ (JN).Fiber) := ⟨⟨Classical.arbitrary S, 0⟩⟩
  have hpΨ (v) (hv : v ∈ D) : (Function.invFunOn Ψ D (Ψ v)).proj = v.proj :=
    congrArg TotalSpace.proj (h.injOn.leftInvOn_invFunOn hv)
  have hp {k : ℕ∞ω} (hk : IsLocalDiffeomorphOn (I.prod 𝓘(ℝ, ℂ)) I' k Ψ D) :
      ContMDiffOn I' I k (fun y ↦ (Function.invFunOn Ψ D y).proj) (Ψ '' D) :=
    (contMDiff_proj (JN).Fiber).comp_contMDiffOn (hk.contMDiffOn_invFunOn hD h.injOn)
  refine ⟨_, hpΨ, hp hΨ, ?_⟩
  rintro _ ⟨v, hv, rfl⟩
  have hpd := ((hp h.isLocalDiffeomorphOn).contMDiffAt
    (h.isOpen_image.mem_nhds ⟨v, hv, rfl⟩)).mdifferentiableAt one_ne_zero
  have hΨd := (h.isLocalDiffeomorphOn ⟨v, hv⟩).mdifferentiableAt one_ne_zero
  intro w
  obtain ⟨u, hu⟩ := mfderiv_proj_surjective (IB := I) v w
  exact ⟨mfderiv (I.prod 𝓘(ℝ, ℂ)) I' Ψ v u, (mfderiv_apply_mfderiv_of_eventuallyEq_comp
    (Φ := fun y ↦ (Function.invFunOn Ψ D y).proj)
    (Filter.eventuallyEq_of_mem (hD.mem_nhds hv) hpΨ) hpd hΨd u).trans hu⟩

end IsOrthogonalTube

/-- A tube of normal discs restricts to a tube of any smaller positive radius. -/
theorem IsNormalDiscTube.mono {R : ℝ}
    {Ψ : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      TotalSpace ℂ (JN).Fiber → X}
    (h : IsNormalDiscTube f J hn hdim hJ Ψ R) {R' : ℝ} (hR' : 0 < R') (hR : R' ≤ R) :
    IsNormalDiscTube f J hn hdim hJ Ψ R' where
  toIsOrthogonalTube := h.toIsOrthogonalTube.mono hR' hR
  isPseudoholomorphicAt_smul x s hs z hz :=
    h.isPseudoholomorphicAt_smul x s hs z (ball_subset_ball hR hz)

omit [RiemannianBundle (fun y : X ↦ TangentSpace I' y)] in
/-- **A neighbourhood of an almost complex submanifold of codimension two is foliated by transverse
pseudoholomorphic discs.** Let `f : S → X` be an embedding of a nonempty compact manifold without
boundary into a σ-compact Hausdorff almost complex manifold without boundary, with `J`-invariant
tangent spaces and real codimension two, and let `m : ℕ`. There are an open neighbourhood `U` of
`f(S)`, a map `p : X → S` which on `U` is `C^m` with surjective differentials, a radius `R > 0` and
maps `D x : ℂ → X`, one for each point `x` of `S`, such that on the disc of radius `R`

* `D x` is a pseudoholomorphic immersion and a topological embedding, with `D x 0 = f x`,
  transverse to `f` at `x`;
* the image of `D x` is the fibre of `p` over `x` in `U`.

So the discs are the leaves of the foliation of `U` by the fibres of a submersion. The
parametrizations `D x` are not asserted to depend continuously on `x`: the normal bundle of `f` may
be nontrivial, and then they cannot. -/
theorem exists_isOpen_foliation [I.Boundaryless] [I'.Boundaryless] [CompactSpace S] [Nonempty S]
    [T2Space X] [SigmaCompactSpace X] (f : SmoothEmbedding I I' ∞ S X)
    (J : SmoothAlmostComplexStructure I' X) (hn : (∞ : ℕ∞ω) ≠ 0)
    (hJ : ∀ x, MapsTo (J (f x)) (f.isImmersion.tangentRange x hn)
      (f.isImmersion.tangentRange x hn)) (hcodim : finrank ℝ V = finrank ℝ E + 2)
    (m : ℕ) :
    ∃ U : Set X, IsOpen U ∧ range f ⊆ U ∧ ∃ p : X → S,
      ContMDiffOn I' I m p U ∧ (∀ y ∈ U, Function.Surjective (mfderiv I' I p y)) ∧
      ∃ R > 0, ∃ D : S → ℂ → X,
        (∀ x, D x 0 = f x) ∧
        (∀ x, IsEmbedding ((ball (0 : ℂ) R).domRestrict (D x))) ∧
        (∀ x, ∀ a ∈ ball (0 : ℂ) R, Function.Injective (mfderiv 𝓘(ℝ, ℂ) I' (D x) a)) ∧
        (∀ x, ∀ a ∈ ball (0 : ℂ) R, IsPseudoholomorphicAt
          (SmoothAlmostComplexStructure.ofComplexManifold ℂ ℂ) J (D x) a) ∧
        (∀ x (u : TangentSpace I x) (a : ℂ),
          (mfderiv I I' f x u : V) = mfderiv 𝓘(ℝ, ℂ) I' (D x) 0 a → a = 0) ∧
        ∀ x, D x '' ball 0 R = U ∩ p ⁻¹' {x} := by
  obtain ⟨g, hg⟩ := J.exists_contMDiffRiemannianMetric_compatible (n := ⊤)
  let : RiemannianBundle (fun y : X ↦ TangentSpace I' y) := ⟨g.toRiemannianMetric⟩
  have hJg (x : S) (u v : TangentSpace I' (f x)) :
      inner ℝ (J (f x) u) (J (f x) v) = inner ℝ u v :=
    -- the inner product of this `RiemannianBundle` is the metric `g` by definition
    hg _ u v
  have : Fact (finrank ℝ ℂ = 2 * finrank ℂ ℂ) := ⟨by simp⟩
  have hdim : finrank ℝ ℂ = finrank ℝ V - finrank ℝ E := by simp [hcodim]
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  obtain ⟨Ψ, R, h, hΨ⟩ := exists_isNormalDiscTube m (hn := hn) (hdim := hdim) (hJ := hJ) hJg
  choose s hs using fun x ↦ exists_norm_normalRepresentative_fiberEquiv_eq_one (f := f) (J := J)
    (hn := hn) (hdim := hdim) (hJ := hJ) (x := x)
  obtain ⟨p, hpΨ, hp, hps⟩ := h.exists_projection hΨ
  refine ⟨_, h.isOpen_image, h.range_subset_image, p, hp, hps, R, h.pos, fun x a ↦ Ψ ⟨x, a • s x⟩,
    fun x ↦ ?_, fun x ↦ h.isEmbedding_domRestrict_smul (hJg x) (hs x),
    fun x a ha ↦ h.injective_mfderiv_smul (hJg x) (hs x) ha,
    fun x ↦ h.isPseudoholomorphicAt_smul x (s x) (hs x), fun x u a hua ↦ ?_, fun x ↦ ?_⟩
  · simpa using h.apply_zero x
  · -- The derivative of the disc lies in the tangent space at `Ψ(0 s)`, that of `f` in the one at
    -- `f x`, the same point; the equality is taken in the model space `V` of both.
    have ha := (f.normalComplexStructure hn J hdim hJ).fiberEquiv x |>.map_eq_zero_iff.1
      (eq_zero_of_mfderiv_eq_normalRepresentative (hua.trans (h.mfderiv_smul_zero (s x) a)))
    exact (smul_eq_zero.1 ha).resolve_right
      (ne_zero_of_norm_normalRepresentative_fiberEquiv_eq_one (hs x))
  · rw [← image_image Ψ, ← normalDiscBundle_inter_preimage_proj_singleton (hJg x) (hs x)]
    rw [← (show EqOn (p ∘ Ψ) TotalSpace.proj (f.normalDiscBundle J hn hdim hJ R) from
      hpΨ).inter_preimage_eq, preimage_comp, image_inter_preimage]

end Foliation

end SmoothEmbedding

end TauCeti
