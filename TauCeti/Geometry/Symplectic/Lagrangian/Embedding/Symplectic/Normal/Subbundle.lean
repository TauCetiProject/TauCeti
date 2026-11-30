/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.SmoothEmbedding.NormalSpace.VectorBundle.Equiv
public import TauCeti.Geometry.Manifold.VectorBundle.Subbundle
public import TauCeti.Geometry.Symplectic.Lagrangian.Embedding.Symplectic.Normal.Bundle
import TauCeti.Geometry.Manifold.VectorBundle.LocalFrame
import TauCeti.Geometry.Manifold.VectorBundle.Pullback

/-!
# The symplectic normal bundle as a subbundle of the ambient tangent bundle

Let `σ` be a nondegenerate two-form on a finite-dimensional manifold `N`, and let `f : M → N` be a
smooth embedding with symplectic tangent images, so that `f` parametrizes a symplectic
submanifold. At `x : M` the **symplectic normal space**
(`TauCeti.SmoothEmbedding.symplecticNormalSpace`) is the symplectic complement

`(T_x M)^σ = {w ∈ T_(f x) N | σ(df_x u, w) = 0 for all u ∈ T_x M}`

of the tangent space. It is a symplectic subspace, complementary to `df_x(T_x M)`, of dimension
`dim N - dim M`. This file makes these spaces a smooth vector bundle `TM^σ` over `M`, a subbundle
of the pulled-back tangent bundle `f *ᵖ TN`, carrying the restriction of `σ` as its fibre form.

The projection of `T_(f x) N` onto `(T_x M)^σ` along the tangent space
(`TauCeti.SmoothEmbedding.symplecticNormalProjection`) sends `v` to the symplectic representative
of its normal class. For a `C^n` embedding with `m + 1 ≤ n` and `m + 1 ≤ ∞` (so `m` is finite or
`∞`, not analytic) it is a `C^m` self-map of `f *ᵖ TN`, since the symplectic representatives are
(`TauCeti.SmoothEmbedding.contMDiff_symplecticNormalRepresentative_normalClass`). The symplectic
normal spaces are its ranges, of constant rank, so they have `C^m` local frames by
`TauCeti.hasLocalContMDiffSubbundleFrames_of_contMDiff_totalSpace_range`, and with the subspace
topology of `f *ᵖ TN` they form a `C^m` vector bundle
(`TauCeti.SmoothEmbedding.symplecticNormalFiberBundle`,
`TauCeti.SmoothEmbedding.symplecticNormalVectorBundle`,
`TauCeti.SmoothEmbedding.symplecticNormalContMDiffVectorBundle`). As for the orthogonal normal
bundle of a Riemannian immersion (`TauCeti.orthogonalNormalFiberBundle`), the fibre bundle
structure is a definition installed with `letI`, since it depends on the regularity hypotheses.

The inclusions of `TM^σ` into `f *ᵖ TN` and into `TN` are `C^m`, a map with symplectic normal
values is `C^k` into `TM^σ` exactly when it is `C^k` into `f *ᵖ TN`, for `k ≤ m`
(`TauCeti.SmoothEmbedding.contMDiff_symplecticNormalSpace_mk_iff`), and the projection
`f *ᵖ TN → TM^σ` is `C^m` (`TauCeti.SmoothEmbedding.contMDiff_symplecticNormalProjection`). The
projections kill exactly the tangent spaces, so the map `w ↦ [w]` is a `C^m` diffeomorphism from
`TM^σ` onto the intrinsic normal bundle `f*TN / df(TM)` of the embedding, linear on fibres, whose
inverse takes symplectic representatives
(`TauCeti.SmoothEmbedding.symplecticNormalBundleDiffeomorph`).

The fibre form of `TM^σ` is `σ` restricted to the symplectic normal spaces
(`TauCeti.SmoothEmbedding.symplecticNormalSpaceFlat`). It is a `C^m` section of the bundle of
bilinear forms on `TM^σ` (`TauCeti.SmoothEmbedding.contMDiff_symplecticNormalSpaceFlat`),
nondegenerate on every fibre (`TauCeti.SmoothEmbedding.symplecticNormalSpaceFlat_injective`),
and the symplectic projection carries it to the normal symplectic form
`TauCeti.SmoothEmbedding.symplecticNormalFlat` of the intrinsic normal bundle
(`TauCeti.SmoothEmbedding.symplecticNormalFlat_normalClass_normalClass`). So the comparison
diffeomorphism is a fibrewise linear symplectic isomorphism from `(TM^σ, σ)` onto the intrinsic
normal bundle with its normal symplectic form. No compactness of `M`, closedness of `σ` or choice
of normal frame is used.

## Main definitions

* `TauCeti.SmoothEmbedding.symplecticNormalSpace`: the symplectic complement of the tangent space.
* `TauCeti.SmoothEmbedding.symplecticNormalProjection`: the projection onto it along the tangent
  space.
* `TauCeti.SmoothEmbedding.symplecticNormalFiberBundle`: the symplectic normal bundle `TM^σ`, a
  subbundle of `f *ᵖ TN`.
* `TauCeti.SmoothEmbedding.symplecticNormalBundleDiffeomorph`: its identification with the
  intrinsic normal bundle.
* `TauCeti.SmoothEmbedding.symplecticNormalSpaceFlat`: its fibre form.

## Main results

* `TauCeti.SmoothEmbedding.hasLocalContMDiffSubbundleFrames_symplecticNormalSpace`: the symplectic
  normal spaces have `C^m` local frames in `f *ᵖ TN`.
* `TauCeti.SmoothEmbedding.symplecticNormalContMDiffVectorBundle`: they form a `C^m` vector
  bundle of rank `dim N - dim M`.
* `TauCeti.SmoothEmbedding.contMDiff_symplecticNormalSpace_mk_iff`: maps into `TM^σ` are `C^k`
  exactly when they are `C^k` into `f *ᵖ TN`.
* `TauCeti.SmoothEmbedding.contMDiff_symplecticNormalProjection`: the symplectic projection is a
  `C^m` map `f *ᵖ TN → TM^σ`.
* `TauCeti.SmoothEmbedding.contMDiff_symplecticNormalSpaceFlat`,
  `TauCeti.SmoothEmbedding.symplecticNormalSpaceFlat_injective`: the fibre form is a smooth
  nondegenerate section.

## References

* D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, third edition, Oxford
  University Press, 2017, Section 3.4 (the symplectic normal bundle).
* A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764,
  Springer, 2001, Section 7.
-/

public noncomputable section

open Bundle Manifold Module Function
open scoped ContDiff Manifold

namespace TauCeti.SmoothEmbedding

open SmoothTwoForm

variable {E V H G M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace H] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ V G}
  [TopologicalSpace M] [ChartedSpace H M]
  [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]
  {n : ℕ∞ω} {σ : SmoothTwoForm J N} {hσ : σ.IsNondegenerate}

/-! ### The symplectic normal spaces -/

section Pointwise

/-- The **symplectic normal space** of an embedding `f` at `x` for a nondegenerate two-form `σ`:
the symplectic complement `df_x(T_x M)^σ` of the tangent space in `T_(f x) N`. -/
def symplecticNormalSpace (f : SmoothEmbedding I J n M N) (hσ : σ.IsNondegenerate) (x : M)
    (hn : n ≠ 0) : Submodule ℝ (TangentSpace J (f x)) :=
  (hσ.symplecticFormAt (f x)).orthogonal (f.isImmersion.tangentRange x hn)

omit [FiniteDimensional ℝ V] in
/-- The symplectic normal space is the symplectic complement of the tangent range. -/
theorem symplecticNormalSpace_def (f : SmoothEmbedding I J n M N) (hσ : σ.IsNondegenerate)
    (x : M) (hn : n ≠ 0) :
    f.symplecticNormalSpace hσ x hn =
      (hσ.symplecticFormAt (f x)).orthogonal (f.isImmersion.tangentRange x hn) :=
  (rfl)

omit [FiniteDimensional ℝ V] in
/-- An ambient tangent vector lies in the symplectic normal space exactly when `σ` pairs every
tangent vector of the embedded submanifold with it to zero. -/
@[simp]
theorem mem_symplecticNormalSpace_iff {f : SmoothEmbedding I J n M N} {x : M} {hn : n ≠ 0}
    {w : TangentSpace J (f x)} :
    w ∈ f.symplecticNormalSpace hσ x hn ↔
      ∀ u : TangentSpace I x, SmoothBundleForm.eval₂ σ (f x) (mfderiv I J f x u) w = 0 := by
  simp [symplecticNormalSpace_def]

/-- At a point of a symplectic submanifold embedding the symplectic normal space is a symplectic
subspace. -/
theorem isSymplectic_symplecticNormalSpace (f : SmoothEmbedding I J n M N)
    (h : hσ.HasSymplecticTangentImages I f) (x : M) (hn : n ≠ 0) :
    (hσ.symplecticFormAt (f x)).IsSymplectic (f.symplecticNormalSpace hσ x hn) := by
  have : FiniteDimensional ℝ (TangentSpace J (f x)) := inferInstanceAs (FiniteDimensional ℝ V)
  exact (IsNondegenerate.hasSymplecticTangentImages_iff_forall.1 h x).orthogonal

/-- At a point of a symplectic submanifold embedding the tangent space and the symplectic normal
space are complementary. -/
theorem isCompl_tangentRange_symplecticNormalSpace (f : SmoothEmbedding I J n M N)
    (h : hσ.HasSymplecticTangentImages I f) (x : M) (hn : n ≠ 0) :
    IsCompl (f.isImmersion.tangentRange x hn) (f.symplecticNormalSpace hσ x hn) := by
  have : FiniteDimensional ℝ (TangentSpace J (f x)) := inferInstanceAs (FiniteDimensional ℝ V)
  exact (IsNondegenerate.hasSymplecticTangentImages_iff_forall.1 h x).isCompl

/-- Symplectic representatives lie in the symplectic normal space. -/
theorem symplecticNormalRepresentative_mem_symplecticNormalSpace (f : SmoothEmbedding I J n M N)
    (h : hσ.HasSymplecticTangentImages I f) (x : M) (hn : n ≠ 0)
    (v : f.isImmersion.NormalSpace x hn) :
    f.symplecticNormalRepresentative h x hn v ∈ f.symplecticNormalSpace hσ x hn :=
  (f.symplecticNormalSpace_def hσ x hn).ge
    (f.symplecticNormalRepresentative_mem_orthogonal h x hn v)

/-- The symplectic normal space has the codimension of the embedding:
`dim (T_x M)^σ + dim M = dim N`. -/
theorem finrank_symplecticNormalSpace_add_finrank (f : SmoothEmbedding I J n M N)
    (hσ : σ.IsNondegenerate) (x : M) (hn : n ≠ 0) :
    finrank ℝ (f.symplecticNormalSpace hσ x hn) + finrank ℝ E = finrank ℝ V := by
  have h := (hσ.symplecticFormAt (f x)).finrank_add_finrank_orthogonal
    (f.isImmersion.tangentRange x hn)
  rw [IsImmersion.tangentRange_def,
    LinearMap.finrank_range_of_inj (f.isImmersion.mfderiv_injective hn x)] at h
  exact (add_comm _ _).trans h

/-- The **symplectic projection** at `x`: the projection of `T_(f x) N` onto the symplectic normal
space along the tangent space of the symplectic submanifold. It sends `v` to the symplectic
representative of the normal class of `v`. -/
def symplecticNormalProjection (f : SmoothEmbedding I J n M N)
    (h : hσ.HasSymplecticTangentImages I f) (x : M) (hn : n ≠ 0) :
    TangentSpace J (f x) →L[ℝ] f.symplecticNormalSpace hσ x hn :=
  ((f.symplecticNormalRepresentative h x hn).comp (f.isImmersion.normalClassL x hn)).codRestrict
    (f.symplecticNormalSpace hσ x hn) fun _ ↦ by
      rw [ContinuousLinearMap.comp_apply]
      exact f.symplecticNormalRepresentative_mem_symplecticNormalSpace h x hn _

/-- The symplectic projection of `v` is the symplectic representative of its normal class. -/
@[simp]
theorem coe_symplecticNormalProjection_apply (f : SmoothEmbedding I J n M N)
    (h : hσ.HasSymplecticTangentImages I f) (x : M) (hn : n ≠ 0) (v : TangentSpace J (f x)) :
    (f.symplecticNormalProjection h x hn v : TangentSpace J (f x)) =
      f.symplecticNormalRepresentative h x hn (f.isImmersion.normalClass x hn v) := by
  rw [symplecticNormalProjection, ContinuousLinearMap.coe_codRestrict_apply,
    ContinuousLinearMap.comp_apply, IsImmersion.normalClassL_apply]

/-- The symplectic projection kills exactly the tangent space. -/
theorem symplecticNormalProjection_eq_zero_iff (f : SmoothEmbedding I J n M N)
    (h : hσ.HasSymplecticTangentImages I f) (x : M) (hn : n ≠ 0) (v : TangentSpace J (f x)) :
    f.symplecticNormalProjection h x hn v = 0 ↔ v ∈ f.isImmersion.tangentRange x hn := by
  rw [← Submodule.coe_eq_zero, coe_symplecticNormalProjection_apply,
    map_eq_zero_iff _ (f.symplecticNormalRepresentative_injective h x hn),
    IsImmersion.normalClass_eq_zero_iff]

/-- The symplectic projection kills the tangent vectors of the embedded submanifold. -/
@[simp]
theorem symplecticNormalProjection_mfderiv (f : SmoothEmbedding I J n M N)
    (h : hσ.HasSymplecticTangentImages I f) (x : M) (hn : n ≠ 0) (u : TangentSpace I x) :
    f.symplecticNormalProjection h x hn (mfderiv I J f x u) = 0 :=
  (f.symplecticNormalProjection_eq_zero_iff h x hn _).2 ⟨u, rfl⟩

/-- The symplectic projection fixes the symplectic normal space. -/
@[simp]
theorem symplecticNormalProjection_coe (f : SmoothEmbedding I J n M N)
    (h : hσ.HasSymplecticTangentImages I f) (x : M) (hn : n ≠ 0)
    (w : f.symplecticNormalSpace hσ x hn) :
    f.symplecticNormalProjection h x hn w = w :=
  Subtype.ext <| by
    rw [coe_symplecticNormalProjection_apply,
      symplecticNormalRepresentative_normalClass_of_mem _ h x hn
        ((f.symplecticNormalSpace_def hσ x hn).le w.property)]

/-- The symplectic projection is surjective. -/
theorem symplecticNormalProjection_surjective (f : SmoothEmbedding I J n M N)
    (h : hσ.HasSymplecticTangentImages I f) (x : M) (hn : n ≠ 0) :
    Surjective (f.symplecticNormalProjection h x hn) :=
  fun w ↦ ⟨w, f.symplecticNormalProjection_coe h x hn w⟩

end Pointwise

/-! ### The symplectic normal bundle -/

section Bundle

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] {m : ℕ∞ω}

/-- **The symplectic projection is smooth.** For a `C^n` symplectic submanifold embedding with
`m + 1 ≤ n` and `m + 1 ≤ ∞`, the symplectic projection is a `C^m` self-map of the pulled-back
tangent bundle `f *ᵖ TN`. Both the base point and the ambient vector may vary. -/
theorem contMDiff_coe_symplecticNormalProjection (f : SmoothEmbedding I J n M N)
    (h : hσ.HasSymplecticTangentImages I f) (hn : n ≠ 0) (hm : m + 1 ≤ n) (hm' : m + 1 ≤ ∞) :
    ContMDiff (I.prod 𝓘(ℝ, V)) (I.prod 𝓘(ℝ, V)) m
      (fun p : TotalSpace V ((f : M → N) *ᵖ (TangentSpace J)) ↦
        (⟨p.proj, (f.symplecticNormalProjection h p.proj hn p.snd : TangentSpace J (f p.proj))⟩ :
          TotalSpace V ((f : M → N) *ᵖ (TangentSpace J)))) := by
  have hrep := f.contMDiff_symplecticNormalRepresentative_normalClass h hn hm hm'
  intro p
  refine (Pullback.contMDiffAt_iff f ((f.contMDiff.of_le (le_self_add.trans hm)) p.proj)).2
    ⟨contMDiffAt_proj _, (hrep p).congr_of_eventuallyEq <| .of_forall fun q ↦
      congrArg (TotalSpace.mk (f q.proj))
        (f.coe_symplecticNormalProjection_apply h q.proj hn q.snd)⟩

/-- **Local frames of the symplectic normal bundle.** For a `C^n` symplectic submanifold embedding
with `m + 1 ≤ n`, `m + 1 ≤ ∞` and `dim N = dim M + r`, the symplectic normal spaces have `C^m`
local frames of size `r` in the pulled-back tangent bundle `f *ᵖ TN`. -/
theorem hasLocalContMDiffSubbundleFrames_symplecticNormalSpace {r : ℕ}
    (f : SmoothEmbedding I J n M N) (h : hσ.HasSymplecticTangentImages I f) (hn : n ≠ 0)
    (hm : m + 1 ≤ n) (hm' : m + 1 ≤ ∞) (hr : finrank ℝ V = finrank ℝ E + r) :
    HasLocalContMDiffSubbundleFrames I m V (Fin r) (E := (f : M → N) *ᵖ (TangentSpace J))
      (fun x ↦ f.symplecticNormalSpace hσ x hn) := by
  have : IsManifold J (m + 1) N := .of_le hm'
  have := TangentBundle.contMDiffVectorBundle (I := J) (M := N) (n := m)
  have := Pullback.contMDiffVectorBundle (F := V) (E := TangentSpace J)
    (f.contMDiff.of_le (le_self_add.trans hm))
  -- Elaborate in the fibres `TangentSpace J (f x)`, not in the pullback fibres.
  have hrange (x : M) : LinearMap.range ((f.symplecticNormalSpace hσ x hn).subtype ∘ₗ
      (f.symplecticNormalProjection h x hn).toLinearMap :
        TangentSpace J (f x) →ₗ[ℝ] TangentSpace J (f x)) = f.symplecticNormalSpace hσ x hn := by
    rw [LinearMap.range_comp, LinearMap.range_eq_top.2
      (f.symplecticNormalProjection_surjective h x hn), Submodule.map_top,
      Submodule.range_subtype]
  have hfin (x : M) : finrank ℝ (f.symplecticNormalSpace hσ x hn) = r := by
    have := f.finrank_symplecticNormalSpace_add_finrank hσ x hn
    omega
  exact hasLocalContMDiffSubbundleFrames_of_contMDiff_totalSpace_range
    (E₁ := (f : M → N) *ᵖ (TangentSpace J)) (E₂ := (f : M → N) *ᵖ (TangentSpace J)) _
    (f.contMDiff_coe_symplecticNormalProjection h hn hm hm') hrange hfin

/-- The total space of the symplectic normal spaces of `f` carries the subspace topology
(`TauCeti.subbundleTopology`) of the pulled-back tangent bundle `f *ᵖ TN`. The model-fibre
parameter `P` of `Bundle.TotalSpace` plays no role. -/
instance instTopologicalSpaceTotalSpaceSymplecticNormalSpace (P : Type*)
    (f : SmoothEmbedding I J n M N) (hσ : σ.IsNondegenerate) (hn : n ≠ 0) :
    TopologicalSpace (TotalSpace P fun x ↦ f.symplecticNormalSpace hσ x hn) :=
  subbundleTopology V (E := (f : M → N) *ᵖ (TangentSpace J))
    (fun x ↦ f.symplecticNormalSpace hσ x hn)

/-- **The symplectic normal bundle `TM^σ`.** For a `C^n` symplectic submanifold embedding with
`m + 1 ≤ n`, `m + 1 ≤ ∞` and `dim N = dim M + r`, the symplectic normal spaces form a fibre bundle
over `M` with model fibre `Fin r → ℝ`, carrying the subspace topology from `f *ᵖ TN`. Install this
definition locally with `letI`. Its trivializations are those of the `C^m` local frames of the
symplectic normal spaces, so the structure depends on `m`. -/
@[instance_reducible]
def symplecticNormalFiberBundle {r : ℕ} (f : SmoothEmbedding I J n M N)
    (h : hσ.HasSymplecticTangentImages I f) (hn : n ≠ 0) (hm : m + 1 ≤ n) (hm' : m + 1 ≤ ∞)
    (hr : finrank ℝ V = finrank ℝ E + r) :
    FiberBundle (Fin r → ℝ) fun x ↦ f.symplecticNormalSpace hσ x hn :=
  (f.hasLocalContMDiffSubbundleFrames_symplecticNormalSpace h hn hm hm' hr).fiberBundle

/-- **The symplectic normal bundle is a topological vector bundle**, with the fibre bundle
structure `TauCeti.SmoothEmbedding.symplecticNormalFiberBundle` installed by `letI`. -/
theorem symplecticNormalVectorBundle {r : ℕ} (f : SmoothEmbedding I J n M N)
    (h : hσ.HasSymplecticTangentImages I f) (hn : n ≠ 0) (hm : m + 1 ≤ n) (hm' : m + 1 ≤ ∞)
    (hr : finrank ℝ V = finrank ℝ E + r) :
    letI := f.symplecticNormalFiberBundle h hn hm hm' hr
    VectorBundle ℝ (Fin r → ℝ) fun x ↦ f.symplecticNormalSpace hσ x hn :=
  (f.hasLocalContMDiffSubbundleFrames_symplecticNormalSpace h hn hm hm' hr).vectorBundle

/-- **The symplectic normal bundle is a `C^m` vector bundle**, a `C^m` subbundle of `f *ᵖ TN` of
rank `r = dim N - dim M`, with the structures `TauCeti.SmoothEmbedding.symplecticNormalFiberBundle`
and `TauCeti.SmoothEmbedding.symplecticNormalVectorBundle` installed by `letI`. -/
theorem symplecticNormalContMDiffVectorBundle {r : ℕ} (f : SmoothEmbedding I J n M N)
    (h : hσ.HasSymplecticTangentImages I f) (hn : n ≠ 0) (hm : m + 1 ≤ n) (hm' : m + 1 ≤ ∞)
    (hr : finrank ℝ V = finrank ℝ E + r) :
    letI := f.symplecticNormalFiberBundle h hn hm hm' hr
    letI := f.symplecticNormalVectorBundle h hn hm hm' hr
    ContMDiffVectorBundle m (Fin r → ℝ) (fun x ↦ f.symplecticNormalSpace hσ x hn) I := by
  have : IsManifold J (m + 1) N := .of_le hm'
  have := TangentBundle.contMDiffVectorBundle (I := J) (M := N) (n := m)
  have := Pullback.contMDiffVectorBundle (F := V) (E := TangentSpace J)
    (f.contMDiff.of_le (le_self_add.trans hm))
  exact (f.hasLocalContMDiffSubbundleFrames_symplecticNormalSpace h hn hm hm' hr
    ).contMDiffVectorBundle

/-- The canonical inclusion `TM^σ → f *ᵖ TN` of the symplectic normal bundle is `C^m`. -/
theorem contMDiff_symplecticNormalSpace_inclusion {r : ℕ} (f : SmoothEmbedding I J n M N)
    (h : hσ.HasSymplecticTangentImages I f) (hn : n ≠ 0) (hm : m + 1 ≤ n) (hm' : m + 1 ≤ ∞)
    (hr : finrank ℝ V = finrank ℝ E + r) :
    letI := f.symplecticNormalFiberBundle h hn hm hm' hr
    letI := f.symplecticNormalVectorBundle h hn hm hm' hr
    ContMDiff (I.prod 𝓘(ℝ, Fin r → ℝ)) (I.prod 𝓘(ℝ, V)) m
      (fun v : TotalSpace (Fin r → ℝ) (fun x ↦ f.symplecticNormalSpace hσ x hn) ↦
        (⟨v.proj, (v.snd : TangentSpace J (f v.proj))⟩ :
          TotalSpace V ((f : M → N) *ᵖ (TangentSpace J)))) := by
  have : IsManifold J (m + 1) N := .of_le hm'
  have := TangentBundle.contMDiffVectorBundle (I := J) (M := N) (n := m)
  have := Pullback.contMDiffVectorBundle (F := V) (E := TangentSpace J)
    (f.contMDiff.of_le (le_self_add.trans hm))
  exact (f.hasLocalContMDiffSubbundleFrames_symplecticNormalSpace h hn hm hm' hr
    ).contMDiff_totalSpace_inclusion

/-- The map `TM^σ → TN` sending a symplectic normal vector at `x` to the same vector at `f x` is
`C^m`. -/
theorem contMDiff_symplecticNormalSpace_inclusion_tangentBundle {r : ℕ}
    (f : SmoothEmbedding I J n M N) (h : hσ.HasSymplecticTangentImages I f) (hn : n ≠ 0)
    (hm : m + 1 ≤ n) (hm' : m + 1 ≤ ∞) (hr : finrank ℝ V = finrank ℝ E + r) :
    letI := f.symplecticNormalFiberBundle h hn hm hm' hr
    letI := f.symplecticNormalVectorBundle h hn hm hm' hr
    ContMDiff (I.prod 𝓘(ℝ, Fin r → ℝ)) (J.prod 𝓘(ℝ, V)) m
      (fun v : TotalSpace (Fin r → ℝ) (fun x ↦ f.symplecticNormalSpace hσ x hn) ↦
        (⟨f v.proj, (v.snd : TangentSpace J (f v.proj))⟩ : TangentBundle J N)) := by
  let := f.symplecticNormalFiberBundle h hn hm hm' hr
  let := f.symplecticNormalVectorBundle h hn hm hm' hr
  exact (Pullback.contMDiff_lift f (f.contMDiff.of_le (le_self_add.trans hm))
    (E := fun y : N ↦ TangentSpace J y)).comp
    (f.contMDiff_symplecticNormalSpace_inclusion h hn hm hm' hr)

section UniversalProperty

variable {EX HX X : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX] [TopologicalSpace HX]
  {IX : ModelWithCorners ℝ EX HX} [TopologicalSpace X] [ChartedSpace HX X] {k : ℕ∞ω}

/-- **Universal property of `TM^σ` in `f *ᵖ TN`.** For `k ≤ m`, a map with symplectic normal
values is `C^k` at `z₀` into `TM^σ` exactly when it is `C^k` at `z₀` into `f *ᵖ TN`. -/
theorem contMDiffAt_symplecticNormalSpace_mk_iff {r : ℕ} (f : SmoothEmbedding I J n M N)
    (h : hσ.HasSymplecticTangentImages I f) (hn : n ≠ 0) (hm : m + 1 ≤ n) (hm' : m + 1 ≤ ∞)
    (hr : finrank ℝ V = finrank ℝ E + r) (hk : k ≤ m) {b : X → M}
    {w : ∀ z, TangentSpace J (f (b z))} {z₀ : X}
    (hmem : ∀ z, w z ∈ f.symplecticNormalSpace hσ (b z) hn) :
    letI := f.symplecticNormalFiberBundle h hn hm hm' hr
    letI := f.symplecticNormalVectorBundle h hn hm hm' hr
    ContMDiffAt IX (I.prod 𝓘(ℝ, Fin r → ℝ)) k
        (fun z ↦ (⟨b z, ⟨w z, hmem z⟩⟩ :
          TotalSpace (Fin r → ℝ) fun x ↦ f.symplecticNormalSpace hσ x hn)) z₀ ↔
      ContMDiffAt IX (I.prod 𝓘(ℝ, V)) k
        (fun z ↦ (⟨b z, w z⟩ : TotalSpace V ((f : M → N) *ᵖ (TangentSpace J)))) z₀ := by
  let := f.symplecticNormalFiberBundle h hn hm hm' hr
  let := f.symplecticNormalVectorBundle h hn hm hm' hr
  have : IsManifold J (m + 1) N := .of_le hm'
  have := TangentBundle.contMDiffVectorBundle (I := J) (M := N) (n := m)
  have := Pullback.contMDiffVectorBundle (F := V) (E := TangentSpace J)
    (f.contMDiff.of_le (le_self_add.trans hm))
  exact ⟨fun hw ↦ ((f.contMDiff_symplecticNormalSpace_inclusion h hn hm hm' hr).of_le hk _
      ).comp z₀ hw,
    fun hw ↦ (f.hasLocalContMDiffSubbundleFrames_symplecticNormalSpace h hn hm hm' hr
      ).contMDiffWithinAt_totalSpace_mk hk hw hmem⟩

/-- **Universal property of `TM^σ` in `f *ᵖ TN`.** For `k ≤ m`, a map with symplectic normal
values is `C^k` into `TM^σ` exactly when it is `C^k` into `f *ᵖ TN`. -/
theorem contMDiff_symplecticNormalSpace_mk_iff {r : ℕ} (f : SmoothEmbedding I J n M N)
    (h : hσ.HasSymplecticTangentImages I f) (hn : n ≠ 0) (hm : m + 1 ≤ n) (hm' : m + 1 ≤ ∞)
    (hr : finrank ℝ V = finrank ℝ E + r) (hk : k ≤ m) {b : X → M}
    {w : ∀ z, TangentSpace J (f (b z))}
    (hmem : ∀ z, w z ∈ f.symplecticNormalSpace hσ (b z) hn) :
    letI := f.symplecticNormalFiberBundle h hn hm hm' hr
    letI := f.symplecticNormalVectorBundle h hn hm hm' hr
    ContMDiff IX (I.prod 𝓘(ℝ, Fin r → ℝ)) k
        (fun z ↦ (⟨b z, ⟨w z, hmem z⟩⟩ :
          TotalSpace (Fin r → ℝ) fun x ↦ f.symplecticNormalSpace hσ x hn)) ↔
      ContMDiff IX (I.prod 𝓘(ℝ, V)) k
        (fun z ↦ (⟨b z, w z⟩ : TotalSpace V ((f : M → N) *ᵖ (TangentSpace J)))) :=
  forall_congr' fun _ ↦ f.contMDiffAt_symplecticNormalSpace_mk_iff h hn hm hm' hr hk hmem

end UniversalProperty

/-- **The symplectic projection into `TM^σ` is smooth.** The projection of the pulled-back tangent
bundle `f *ᵖ TN` onto the symplectic normal bundle along the tangent spaces is `C^m`. -/
theorem contMDiff_symplecticNormalProjection {r : ℕ} (f : SmoothEmbedding I J n M N)
    (h : hσ.HasSymplecticTangentImages I f) (hn : n ≠ 0) (hm : m + 1 ≤ n) (hm' : m + 1 ≤ ∞)
    (hr : finrank ℝ V = finrank ℝ E + r) :
    letI := f.symplecticNormalFiberBundle h hn hm hm' hr
    letI := f.symplecticNormalVectorBundle h hn hm hm' hr
    ContMDiff (I.prod 𝓘(ℝ, V)) (I.prod 𝓘(ℝ, Fin r → ℝ)) m
      (fun p : TotalSpace V ((f : M → N) *ᵖ (TangentSpace J)) ↦
        (⟨p.proj, f.symplecticNormalProjection h p.proj hn p.snd⟩ :
          TotalSpace (Fin r → ℝ) fun x ↦ f.symplecticNormalSpace hσ x hn)) := by
  let := f.symplecticNormalFiberBundle h hn hm hm' hr
  let := f.symplecticNormalVectorBundle h hn hm hm' hr
  exact (f.contMDiff_symplecticNormalSpace_mk_iff (IX := I.prod 𝓘(ℝ, V)) h hn hm hm' hr le_rfl
    (b := fun p : TotalSpace V ((f : M → N) *ᵖ (TangentSpace J)) ↦ p.proj)
    (w := fun p ↦ (f.symplecticNormalProjection h p.proj hn p.snd : TangentSpace J (f p.proj)))
    fun p ↦ (f.symplecticNormalProjection h p.proj hn p.snd).property).2
    (f.contMDiff_coe_symplecticNormalProjection h hn hm hm')

/-! ### Comparison with the intrinsic normal bundle -/

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

/-- **The symplectic normal bundle is the intrinsic normal bundle.** For a `C^n` symplectic
submanifold embedding with `m + 1 ≤ n` and `m + 1 ≤ ∞`, the map `w ↦ [w]` from the symplectic
normal bundle `TM^σ` to the intrinsic normal bundle `f*TN / df(TM)` is a `C^m` diffeomorphism of
total spaces, over the identity of `M` and linear on fibres. Its inverse takes symplectic
representatives. The model fibres are `Fin r → ℝ` for `TM^σ` and any `P` of dimension
`r = dim N - dim M` for the intrinsic bundle. -/
def symplecticNormalBundleDiffeomorph {r : ℕ} (f : SmoothEmbedding I J n M N)
    (h : hσ.HasSymplecticTangentImages I f) (hn : n ≠ 0) (hm : m + 1 ≤ n) (hm' : m + 1 ≤ ∞)
    (hr : finrank ℝ V = finrank ℝ E + r) (hP : finrank ℝ P = r) :
    haveI : IsManifold I 1 M := .of_le (n := ∞) (by simp)
    letI := f.symplecticNormalFiberBundle h hn hm hm' hr
    letI := f.normalSpaceFiberBundle (P := P) hn (by omega)
    TotalSpace (Fin r → ℝ) (fun x ↦ f.symplecticNormalSpace hσ x hn) ≃ₘ^m⟮I.prod 𝓘(ℝ, Fin r → ℝ),
      I.prod 𝓘(ℝ, P)⟯ TotalSpace P (fun x ↦ f.isImmersion.NormalSpace x hn) :=
  haveI : IsManifold I 1 M := .of_le (n := ∞) (by simp)
  haveI : IsManifold J 1 N := .of_le (n := ∞) (by simp)
  haveI : IsManifold I (m + 1) M := .of_le hm'
  haveI : IsManifold J (m + 1) N := .of_le hm'
  letI := f.symplecticNormalFiberBundle h hn hm hm' hr
  letI := f.symplecticNormalVectorBundle h hn hm hm' hr
  letI := f.normalSpaceFiberBundle (P := P) hn (by omega)
  (f.normalBundleDiffeomorphOfKer (P := P) hn hm (by omega)
    (fun x ↦ f.symplecticNormalProjection h x hn)
    (f.symplecticNormalProjection_eq_zero_iff h · hn)
    (fun x ↦ by
      rw [symplecticNormalSpace_def]
      exact (f.normalSpaceSymplecticComplementEquiv h x hn).toLinearEquiv.finrank_eq)
    (f.contMDiff_symplecticNormalProjection h hn hm hm' hr)).symm

/-- The comparison diffeomorphism takes a symplectic normal vector to its normal class, over the
same base point. -/
@[simp]
theorem symplecticNormalBundleDiffeomorph_apply {r : ℕ} (f : SmoothEmbedding I J n M N)
    (h : hσ.HasSymplecticTangentImages I f) (hn : n ≠ 0) (hm : m + 1 ≤ n) (hm' : m + 1 ≤ ∞)
    (hr : finrank ℝ V = finrank ℝ E + r) (hP : finrank ℝ P = r)
    (p : TotalSpace (Fin r → ℝ) (fun x ↦ f.symplecticNormalSpace hσ x hn)) :
    haveI : IsManifold I 1 M := .of_le (n := ∞) (by simp)
    letI := f.symplecticNormalFiberBundle h hn hm hm' hr
    letI := f.normalSpaceFiberBundle (P := P) hn (by omega)
    f.symplecticNormalBundleDiffeomorph h hn hm hm' hr hP p =
      ⟨p.proj, f.isImmersion.normalClass p.proj hn p.snd⟩ := by
  have : IsManifold I 1 M := .of_le (n := ∞) (by simp)
  have : IsManifold J 1 N := .of_le (n := ∞) (by simp)
  have : IsManifold I (m + 1) M := .of_le hm'
  have : IsManifold J (m + 1) N := .of_le hm'
  let := f.symplecticNormalFiberBundle h hn hm hm' hr
  let := f.symplecticNormalVectorBundle h hn hm hm' hr
  rw [symplecticNormalBundleDiffeomorph, normalBundleDiffeomorphOfKer_symm_apply]
  refine congrArg (TotalSpace.mk p.proj) ?_
  conv_lhs => rw [← f.symplecticNormalProjection_coe h p.proj hn p.snd]
  exact IsImmersion.normalSpaceEquivOfKer_symm_apply ..

/-- The inverse comparison diffeomorphism takes a normal class to its symplectic representative,
over the same base point. -/
@[simp]
theorem symplecticNormalBundleDiffeomorph_symm_apply {r : ℕ} (f : SmoothEmbedding I J n M N)
    (h : hσ.HasSymplecticTangentImages I f) (hn : n ≠ 0) (hm : m + 1 ≤ n) (hm' : m + 1 ≤ ∞)
    (hr : finrank ℝ V = finrank ℝ E + r) (hP : finrank ℝ P = r)
    (p : TotalSpace P (fun x ↦ f.isImmersion.NormalSpace x hn)) :
    haveI : IsManifold I 1 M := .of_le (n := ∞) (by simp)
    letI := f.symplecticNormalFiberBundle h hn hm hm' hr
    letI := f.normalSpaceFiberBundle (P := P) hn (by omega)
    (f.symplecticNormalBundleDiffeomorph h hn hm hm' hr hP).symm p =
      ⟨p.proj, ⟨f.symplecticNormalRepresentative h p.proj hn p.snd,
        f.symplecticNormalRepresentative_mem_symplecticNormalSpace h p.proj hn p.snd⟩⟩ := by
  have : IsManifold I 1 M := .of_le (n := ∞) (by simp)
  have : IsManifold J 1 N := .of_le (n := ∞) (by simp)
  have : IsManifold I (m + 1) M := .of_le hm'
  have : IsManifold J (m + 1) N := .of_le hm'
  let := f.symplecticNormalFiberBundle h hn hm hm' hr
  let := f.symplecticNormalVectorBundle h hn hm hm' hr
  obtain ⟨x, w⟩ := p
  obtain ⟨v, rfl⟩ := f.isImmersion.normalClass_surjective x hn w
  rw [symplecticNormalBundleDiffeomorph]
  -- The double inverse of a diffeomorphism is the diffeomorphism itself, by structure eta.
  refine (normalBundleDiffeomorphOfKer_apply ..).trans (congrArg (TotalSpace.mk x) (Subtype.ext ?_))
  rw [IsImmersion.normalSpaceEquivOfKer_normalClass, coe_symplecticNormalProjection_apply]

end Bundle

/-! ### The fibre form -/

section Flat

/-- The fibre form of the symplectic normal bundle at `x`: the restriction of `σ_(f x)` to the
symplectic normal space, as a continuous bilinear form. -/
def symplecticNormalSpaceFlat (f : SmoothEmbedding I J n M N) (hσ : σ.IsNondegenerate) (x : M)
    (hn : n ≠ 0) :
    f.symplecticNormalSpace hσ x hn →L[ℝ] f.symplecticNormalSpace hσ x hn →L[ℝ] ℝ :=
  (ContinuousLinearMap.precomp ℝ (f.symplecticNormalSpace hσ x hn).subtypeL).comp
    ((σ.flat (f x)).comp (f.symplecticNormalSpace hσ x hn).subtypeL)

omit [FiniteDimensional ℝ V] in
/-- The fibre form of the symplectic normal bundle evaluates as `σ`. -/
@[simp]
theorem symplecticNormalSpaceFlat_apply (f : SmoothEmbedding I J n M N) (hσ : σ.IsNondegenerate)
    (x : M) (hn : n ≠ 0) (v w : f.symplecticNormalSpace hσ x hn) :
    f.symplecticNormalSpaceFlat hσ x hn v w = SmoothBundleForm.eval₂ σ (f x) v w := by
  simp [symplecticNormalSpaceFlat]

/-- **The fibre form is nondegenerate.** On the symplectic normal space of a symplectic
submanifold embedding, the flat map of `σ` is injective: a vector pairing to zero under `σ` with
every symplectic normal vector is zero. -/
theorem symplecticNormalSpaceFlat_injective (f : SmoothEmbedding I J n M N)
    (h : hσ.HasSymplecticTangentImages I f) (x : M) (hn : n ≠ 0) :
    Injective (f.symplecticNormalSpaceFlat hσ x hn) := by
  have hs := f.isSymplectic_symplecticNormalSpace h x hn
  rw [SymplecticForm.isSymplectic_iff_disjoint, Submodule.disjoint_def] at hs
  refine (injective_iff_map_eq_zero _).2 fun v hv ↦ Subtype.ext (hs v v.property ?_)
  rw [SymplecticForm.mem_orthogonal_iff']
  intro w hw
  simpa using congrArg (· ⟨w, hw⟩) hv

/-- The normal symplectic form pairs two normal classes as the fibre form of the symplectic normal
bundle pairs the symplectic projections of their representatives. So the comparison
diffeomorphism `TauCeti.SmoothEmbedding.symplecticNormalBundleDiffeomorph` is symplectic on
fibres. -/
theorem symplecticNormalFlat_normalClass_normalClass (f : SmoothEmbedding I J n M N)
    (h : hσ.HasSymplecticTangentImages I f) (x : M) (hn : n ≠ 0) (v w : TangentSpace J (f x)) :
    f.symplecticNormalFlat h x hn (f.isImmersion.normalClass x hn v)
        (f.isImmersion.normalClass x hn w) =
      f.symplecticNormalSpaceFlat hσ x hn (f.symplecticNormalProjection h x hn v)
        (f.symplecticNormalProjection h x hn w) := by
  rw [symplecticNormalFlat_apply, symplecticNormalForm_apply, symplecticNormalSpaceFlat_apply,
    coe_symplecticNormalProjection_apply, coe_symplecticNormalProjection_apply]

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] {m : ℕ∞ω}

/-- **The fibre form of the symplectic normal bundle is smooth.** For a `C^n` symplectic
submanifold embedding with `m + 1 ≤ n` and `m + 1 ≤ ∞`, the restrictions of `σ` to the symplectic
normal spaces are a `C^m` section of the bundle of bilinear forms on `TM^σ`. -/
theorem contMDiff_symplecticNormalSpaceFlat {r : ℕ} (f : SmoothEmbedding I J n M N)
    (h : hσ.HasSymplecticTangentImages I f) (hn : n ≠ 0) (hm : m + 1 ≤ n) (hm' : m + 1 ≤ ∞)
    (hr : finrank ℝ V = finrank ℝ E + r) :
    letI := f.symplecticNormalFiberBundle h hn hm hm' hr
    letI := f.symplecticNormalVectorBundle h hn hm hm' hr
    ContMDiff I (I.prod 𝓘(ℝ, (Fin r → ℝ) →L[ℝ] (Fin r → ℝ) →L[ℝ] ℝ)) m
      (fun x ↦ TotalSpace.mk' ((Fin r → ℝ) →L[ℝ] (Fin r → ℝ) →L[ℝ] ℝ)
        (E := fun x ↦ f.symplecticNormalSpace hσ x hn →L[ℝ] f.symplecticNormalSpace hσ x hn →L[ℝ] ℝ)
        x (f.symplecticNormalSpaceFlat hσ x hn)) := by
  have : ENat.LEInfty m := ⟨le_self_add.trans hm'⟩
  let := f.symplecticNormalFiberBundle h hn hm hm' hr
  let := f.symplecticNormalVectorBundle h hn hm hm' hr
  let := f.symplecticNormalContMDiffVectorBundle h hn hm hm' hr
  intro x
  let e := trivializationAt (Fin r → ℝ) (fun x ↦ f.symplecticNormalSpace hσ x hn) x
  let b := Module.Basis.ofVectorSpace ℝ (Fin r → ℝ)
  -- The frame sections, read in the ambient tangent bundle, are `C^m` tangent fields along `f`.
  have hframe (i) : ContMDiffOn I J.tangent m
      (fun y ↦ TotalSpace.mk' V (f y) (e.localFrame b i y : TangentSpace J (f y))) e.baseSet :=
    (f.contMDiff_symplecticNormalSpace_inclusion_tangentBundle h hn hm hm' hr).comp_contMDiffOn
      (e.contMDiffOn_localFrame_baseSet m b i)
  -- Test the bilinear section on two copies of the local frame.
  have hform := TauCeti.Manifold.contMDiffOn_bilinear_of_localFrame (I := I) (n := m) b
    (e := e) subset_rfl (A := fun y ↦ f.symplecticNormalSpaceFlat hσ y hn) fun i j y hy ↦ by
    have hpair := (σ.contMDiffAt_eval₂ ((hframe i y hy).contMDiffAt
      (e.open_baseSet.mem_nhds hy)) ((hframe j y hy).contMDiffAt
      (e.open_baseSet.mem_nhds hy))).contMDiffWithinAt (s := e.baseSet)
    rw [Bundle.contMDiffWithinAt_totalSpace_iff] at hpair
    simpa [Trivial.fiberBundle_trivializationAt'] using hpair.2
  exact hform.contMDiffAt (e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt _ _ x))

end Flat

end TauCeti.SmoothEmbedding
