/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Cotangent.Relation
import TauCeti.Geometry.Manifold.MFDeriv.IsInvertible
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Invertible
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# The cotangent map of a map with invertible differentials

A map `f : M → N` relates covectors of `M` and `N` by pulling them back along its differential
(`TauCeti.CotangentBundle.cotangentRel`). When every differential `df_x` is invertible, this
relation is the graph of the **cotangent map**

`T*M → T*N, (x, p) ↦ (f x, p ∘ (df_x)⁻¹)`

(`TauCeti.CotangentBundle.cotangentMap`,
`TauCeti.CotangentBundle.cotangentRel_iff_of_isInvertible_mfderiv`).

If `f` is a local diffeomorphism, then its differentials are invertible, and the cotangent map is
itself a local diffeomorphism (`IsLocalDiffeomorph.isLocalDiffeomorph_cotangentMap`). On manifolds
with boundary the hypothesis here is weaker: the inclusion of a closed ball into `ℝⁿ`, or of any
codimension-zero submanifold with boundary, has invertible differentials, but it is not a local
diffeomorphism at a boundary point `x`, since its image is not a neighbourhood of `f x`.

The cotangent map is injective, or surjective, exactly when `f` is, and its image consists of the
covectors over the image of `f` (`TauCeti.CotangentBundle.range_cotangentMap`). It is functorial
(`TauCeti.CotangentBundle.cotangentMap_id`, `TauCeti.CotangentBundle.cotangentMap_comp`), and for a
diffeomorphism it is the cotangent lift `Diffeomorph.cotangent` (`Diffeomorph.coe_cotangent`).

Let the model space `E` of `M` be complete. If `f` is `C^{m + 1}`, then its cotangent map is `C^m`
(`TauCeti.CotangentBundle.contMDiff_cotangentMap`), and if `f` is a `C¹` embedding, or closed
embedding, then so is its cotangent map, as a map of topological spaces
(`TauCeti.CotangentBundle.isEmbedding_cotangentMap`,
`TauCeti.CotangentBundle.isClosedEmbedding_cotangentMap`).

## Main definitions

* `TauCeti.CotangentBundle.cotangentMap`: the map `(x, p) ↦ (f x, p ∘ (df_x)⁻¹)`.

## References

* A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764,
  Springer, 2001, Section 2 (cotangent lifts).
* S. Ganatra, J. Pardon, V. Shende, *Covariantly functorial wrapped Floer theory on Liouville
  sectors*, Publ. Math. IHÉS 131 (2020), Example 2.7 (codimension-zero inclusions of manifolds with
  boundary).
-/

public section

noncomputable section

open Bundle Filter Function Set Topology
open scoped ContDiff Manifold

namespace TauCeti.CotangentBundle

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners 𝕜 F H'}
  {H'' : Type*} [TopologicalSpace H''] {K : ModelWithCorners 𝕜 G H''}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {P : Type*} [TopologicalSpace P] [ChartedSpace H'' P]
  {f : M → N}

variable (I J) in
/-- The **cotangent map** of a map `f : M → N` sends a covector `p` at `x` to the covector
`p ∘ (df_x)⁻¹` at `f x`. It is meant for maps whose differentials are invertible: where `df_x` is
not invertible, `ContinuousLinearMap.inverse` takes the value `0`, and so does the image
covector. -/
def cotangentMap (f : M → N) (z : CotangentBundle I M) : CotangentBundle J N :=
  TotalSpace.mk' (F →L[𝕜] 𝕜) (f z.proj) (z.snd ∘L (mfderiv I J f z.proj).inverse)

/-- The cotangent map sends a covector `p` at `x` to `p ∘ (df_x)⁻¹` at `f x`. -/
theorem cotangentMap_apply (f : M → N) (z : CotangentBundle I M) :
    cotangentMap I J f z =
      TotalSpace.mk' (F →L[𝕜] 𝕜) (f z.proj) (z.snd ∘L (mfderiv I J f z.proj).inverse) :=
  (rfl)

/-- The cotangent map of `f` covers `f`. -/
@[simp]
theorem proj_cotangentMap (f : M → N) (z : CotangentBundle I M) :
    (cotangentMap I J f z).proj = f z.proj :=
  (rfl)

/-- The image covector evaluates a tangent vector `w` at `f x` as the original covector evaluates
`(df_x)⁻¹ w`. -/
theorem cotangentMap_snd_apply (f : M → N) (z : CotangentBundle I M)
    (w : TangentSpace J (f z.proj)) :
    (cotangentMap I J f z).snd w = z.snd ((mfderiv I J f z.proj).inverse w) :=
  (rfl)

/-- **The cotangent map preserves the pairing of covectors with tangent vectors:** where `df_x` is
invertible, the image covector evaluated on `df_x v` is the original covector evaluated on `v`. -/
@[simp]
theorem cotangentMap_snd_apply_mfderiv {z : CotangentBundle I M}
    (hz : (mfderiv I J f z.proj).IsInvertible) (v : TangentSpace I z.proj) :
    (cotangentMap I J f z).snd (mfderiv I J f z.proj v) = z.snd v :=
  congrArg z.snd (hz.inverse_apply_self v)

/-- The cotangent map sends the zero covector at `x` to the zero covector at `f x`. -/
@[simp]
theorem cotangentMap_zeroSection (f : M → N) (x : M) :
    cotangentMap I J f (zeroSection (E →L[𝕜] 𝕜) (fun x : M ↦ TangentSpace I x →L[𝕜] 𝕜) x) =
      zeroSection (F →L[𝕜] 𝕜) (fun y : N ↦ TangentSpace J y →L[𝕜] 𝕜) (f x) :=
  CotangentBundle.ext rfl fun _ ↦ rfl

/-- **Where the differential is invertible, the cotangent relation is the graph of the cotangent
map.** -/
theorem cotangentRel_iff_of_isInvertible_mfderiv {z : CotangentBundle I M}
    (hz : (mfderiv I J f z.proj).IsInvertible) (w : CotangentBundle J N) :
    cotangentRel I J f z w ↔ cotangentMap I J f z = w := by
  constructor
  · intro h
    refine CotangentBundle.ext (cotangentRel_proj h) fun v ↦ ?_
    exact (cotangentMap_snd_apply f z v).trans
      ((cotangentRel_snd_apply h _).trans (congrArg w.snd (hz.self_apply_inverse v)))
  · rintro rfl
    exact (cotangentRel_iff I J f z _).2 ⟨rfl, ContinuousLinearMap.ext fun v ↦
      (cotangentMap_snd_apply_mfderiv hz v).symm⟩

/-- The cotangent map of the identity is the identity. -/
@[simp]
theorem cotangentMap_id : cotangentMap I I (id : M → M) = id :=
  funext fun z ↦ (cotangentRel_iff_of_isInvertible_mfderiv
    (by rw [mfderiv_id]; exact ContinuousLinearMap.isInvertible_id) z).1
      ((cotangentRel_id_iff I z z).2 rfl)

/-- **Functoriality at a covector:** if `f` has invertible differential at `x`, and `g` at `f x`,
then the cotangent map of `g ∘ f` agrees with the composite of the cotangent maps at every covector
over `x`. -/
theorem cotangentMap_comp_apply {g : N → P} {z : CotangentBundle I M}
    (hg : (mfderiv J K g (f z.proj)).IsInvertible) (hf : (mfderiv I J f z.proj).IsInvertible) :
    cotangentMap I K (g ∘ f) z = cotangentMap J K g (cotangentMap I J f z) := by
  refine (cotangentRel_iff_of_isInvertible_mfderiv (isInvertible_mfderiv_comp hg hf) _).1 ?_
  exact (cotangentRel_comp_iff I J K z _ (mdifferentiableAt_of_isInvertible_mfderiv hf)
    (mdifferentiableAt_of_isInvertible_mfderiv hg)).2 ⟨_,
      (cotangentRel_iff_of_isInvertible_mfderiv hf _).2 rfl,
      (cotangentRel_iff_of_isInvertible_mfderiv (by rwa [proj_cotangentMap]) _).2 rfl⟩

/-- **Functoriality:** if `f` has invertible differentials, and `g` has invertible differentials
along the image of `f`, then the cotangent map of `g ∘ f` is the composite of their cotangent
maps. -/
theorem cotangentMap_comp {g : N → P} (hg : ∀ x, (mfderiv J K g (f x)).IsInvertible)
    (hf : ∀ x, (mfderiv I J f x).IsInvertible) :
    cotangentMap I K (g ∘ f) = cotangentMap J K g ∘ cotangentMap I J f :=
  funext fun _ ↦ cotangentMap_comp_apply (hg _) (hf _)

/-- The cotangent lift of a diffeomorphism is its cotangent map. -/
theorem _root_.Diffeomorph.coe_cotangent [IsManifold I 2 M] [IsManifold J 2 N] (h : M ≃ₘ⟮I, J⟯ N) :
    ⇑h.cotangent = cotangentMap I J h :=
  funext fun z ↦ ((cotangentRel_iff_of_isInvertible_mfderiv (h.isInvertible_mfderiv (by simp)) _).1
    ((cotangentRel_diffeomorph_iff I J h z _).2 rfl)).symm

/-- The cotangent map of a map with invertible differentials is injective exactly when the map
is. -/
theorem cotangentMap_injective_iff (hf : ∀ x, (mfderiv I J f x).IsInvertible) :
    Injective (cotangentMap I J f) ↔ Injective f := by
  constructor
  · intro h x y hxy
    have h0 := h ((cotangentMap_zeroSection f x).trans
      ((congrArg (zeroSection (F →L[𝕜] 𝕜) _) hxy).trans (cotangentMap_zeroSection f y).symm))
    simpa only [zeroSection_proj] using congrArg TotalSpace.proj h0
  · intro h z z' hzz'
    -- Both covectors are related to the same covector, over the same base point.
    refine eq_of_cotangentRel_of_proj_eq
      ((cotangentRel_iff_of_isInvertible_mfderiv (hf _) _).2 rfl)
      ((cotangentRel_iff_of_isInvertible_mfderiv (hf _) _).2 hzz'.symm) (h ?_)
    simpa only [proj_cotangentMap] using congrArg TotalSpace.proj hzz'

/-- **The image of the cotangent map** of a map `f` with invertible differentials consists of the
covectors over the image of `f`. -/
theorem range_cotangentMap (hf : ∀ x, (mfderiv I J f x).IsInvertible) :
    range (cotangentMap I J f) = TotalSpace.proj ⁻¹' range f := by
  ext w
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨z.proj, (proj_cotangentMap f z).symm⟩
  · rintro ⟨x, hx⟩
    -- The covector over `x` related to `w` is the pullback of `w` along `df_x`.
    exact ⟨TotalSpace.mk' (E →L[𝕜] 𝕜) x (w.snd ∘L mfderiv I J f x),
      (cotangentRel_iff_of_isInvertible_mfderiv (hf _) w).1
        ((cotangentRel_iff I J f _ w).2 ⟨hx, rfl⟩)⟩

/-- The cotangent map of a map with invertible differentials is surjective exactly when the map
is. -/
theorem cotangentMap_surjective_iff (hf : ∀ x, (mfderiv I J f x).IsInvertible) :
    Surjective (cotangentMap I J f) ↔ Surjective f := by
  constructor
  · intro h y
    obtain ⟨z, hz⟩ := h (zeroSection (F →L[𝕜] 𝕜) (fun y : N ↦ TangentSpace J y →L[𝕜] 𝕜) y)
    exact ⟨z.proj, by
      simpa only [proj_cotangentMap, zeroSection_proj] using congrArg TotalSpace.proj hz⟩
  · intro h
    rw [← range_eq_univ, range_cotangentMap hf, h.range_eq, preimage_univ]

section Smooth

variable [IsManifold I 1 M] [IsManifold J 1 N] [CompleteSpace E] {m n : WithTop ℕ∞}

/-- The cotangent map of `f` is `C^m` at a covector over a point `x` where `f` is `C^{m + 1}` and
`df_x` is invertible, over a complete model space `E` of `M`. -/
theorem contMDiffAt_cotangentMap {z₀ : CotangentBundle I M} (hf : ContMDiffAt I J n f z₀.proj)
    (hd : (mfderiv I J f z₀.proj).IsInvertible) (hmn : m + 1 ≤ n) :
    ContMDiffAt (I.prod 𝓘(𝕜, E →L[𝕜] 𝕜)) (J.prod 𝓘(𝕜, F →L[𝕜] 𝕜)) m (cotangentMap I J f) z₀ := by
  have hb : ContMDiffAt (I.prod 𝓘(𝕜, E →L[𝕜] 𝕜)) J m (fun z : CotangentBundle I M ↦ f z.proj) z₀ :=
    (hf.of_le (le_self_add.trans hmn)).comp z₀ (contMDiffAt_proj _)
  have hd' := ContMDiffWithinAt.inCoordinates_clm_inverse (s := univ)
    (E₁ := (TangentSpace I : M → Type _)) (E₂ := (TangentSpace J : N → Type _))
    (b₁ := fun z : CotangentBundle I M ↦ z.proj) (b₂ := fun z : CotangentBundle I M ↦ f z.proj)
    (ϕ := fun z ↦ mfderiv I J f z.proj)
    ((hf.mfderiv_const hmn).comp z₀ (contMDiffAt_proj _)).contMDiffWithinAt hd
  have hz := (contMDiffAt_hom_bundle _).1
    (contMDiffAt_id (I := I.prod 𝓘(𝕜, E →L[𝕜] 𝕜)) (n := m) (x := z₀))
  -- In the bundle coordinates, `p ∘ (df_x)⁻¹` is the composite of the coordinate expressions.
  refine (contMDiffAt_hom_bundle _).2
    ⟨hb, (hz.2.clm_comp (contMDiffWithinAt_univ.1 hd')).congr_of_eventuallyEq ?_⟩
  filter_upwards [(FiberBundle.continuous_proj (E →L[𝕜] 𝕜) _).continuousAt.preimage_mem_nhds
    ((trivializationAt E (TangentSpace I) z₀.proj).open_baseSet.mem_nhds
      (FiberBundle.mem_baseSet_trivializationAt' _))] with z hz
  exact ContinuousLinearMap.inCoordinates_comp _ _ hz

/-- **The cotangent map is smooth:** the cotangent map of a `C^{m + 1}` map with invertible
differentials is `C^m`, over a complete model space `E` of `M`. -/
theorem contMDiff_cotangentMap (hf : ContMDiff I J n f)
    (hd : ∀ x, (mfderiv I J f x).IsInvertible) (hmn : m + 1 ≤ n) :
    ContMDiff (I.prod 𝓘(𝕜, E →L[𝕜] 𝕜)) (J.prod 𝓘(𝕜, F →L[𝕜] 𝕜)) m (cotangentMap I J f) :=
  fun z ↦ contMDiffAt_cotangentMap (hf z.proj) (hd z.proj) hmn

/-- The cotangent map of a `C¹` topological embedding with invertible differentials is a topological
embedding, over a complete model space `E` of `M`. -/
theorem isEmbedding_cotangentMap (hf : ContMDiff I J 1 f)
    (hd : ∀ x, (mfderiv I J f x).IsInvertible) (he : IsEmbedding f) :
    IsEmbedding (cotangentMap I J f) := by
  refine ⟨isInducing_iff_nhds.2 fun z₀ ↦ le_antisymm
    ((contMDiff_cotangentMap (m := 0) hf hd (by simp)).continuous.tendsto z₀).le_comap ?_,
    (cotangentMap_injective_iff hd).2 he.injective⟩
  -- `z` is the pullback of `T*f z` along `df` at `z.proj`, which is continuous in the pair
  -- `(T*f z, z.proj)`, and `z.proj` is determined continuously by `f z.proj`.
  let S := {p : CotangentBundle J N × M // p.1.proj = f p.2}
  let e : CotangentBundle I M → S := fun z ↦ ⟨(cotangentMap I J f z, z.proj), proj_cotangentMap f z⟩
  have hS : ContinuousAt (fun p : S ↦ (TotalSpace.mk' (E →L[𝕜] 𝕜) p.val.2
      (p.val.1.snd ∘L mfderiv I J f p.val.2) : CotangentBundle I M)) (e z₀) :=
    continuousAt_mk_comp_mfderiv (Ψ := fun p : S ↦ p.val.1) (g := fun p : S ↦ p.val.2)
      (fun p ↦ p.property) (by fun_prop) (by fun_prop) (hf _)
  have he : Tendsto e (comap (cotangentMap I J f) (𝓝 (cotangentMap I J f z₀))) (𝓝 (e z₀)) := by
    refine tendsto_subtype_rng.2 (tendsto_comap.prodMk_nhds (he.isInducing.tendsto_nhds_iff.2 ?_))
    exact ((FiberBundle.continuous_proj (F →L[𝕜] 𝕜) _).tendsto _).comp tendsto_comap
  have hpull (z : CotangentBundle I M) : (TotalSpace.mk' (E →L[𝕜] 𝕜) z.proj
      ((cotangentMap I J f z).snd ∘L mfderiv I J f z.proj) : CotangentBundle I M) = z :=
    CotangentBundle.ext rfl fun v ↦ cotangentMap_snd_apply_mfderiv (hd z.proj) v
  have := hS.tendsto.comp he
  simp only [e, comp_def, hpull] at this
  exact tendsto_id'.1 this

/-- The cotangent map of a `C¹` closed embedding with invertible differentials is a closed
embedding, over a complete model space `E` of `M`. -/
theorem isClosedEmbedding_cotangentMap (hf : ContMDiff I J 1 f)
    (hd : ∀ x, (mfderiv I J f x).IsInvertible) (hc : IsClosedEmbedding f) :
    IsClosedEmbedding (cotangentMap I J f) :=
  ⟨isEmbedding_cotangentMap hf hd hc.isEmbedding, by
    rw [range_cotangentMap hd]
    exact hc.isClosed_range.preimage (FiberBundle.continuous_proj _ _)⟩

end Smooth

end TauCeti.CotangentBundle
