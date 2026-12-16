/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import TauCeti.Geometry.Symplectic.Manifold.JHolomorphic
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import TauCeti.Geometry.Manifold.MFDeriv.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic

/-!
# Gluing almost complex structures along a family of local diffeomorphisms

Let `N` be a manifold covered by the images of a family of maps `q i : M i → N`, each a smooth
local diffeomorphism on an open set `W i`, and let `J i` be a smooth almost complex structure on
`M i`. The structures `J i` glue to `N` when they are compatible with the identifications made by
the maps `q i`: whenever two tangent vectors `v` at `x ∈ W i` and `v'` at `x' ∈ W j` have the same
image under the differentials of `q i` and `q j`, so do `J i v` and `J j v'`. The glued structure
`TauCeti.SmoothAlmostComplexStructure.glue` is then the unique almost complex structure `K` on `N`
making every differential of every `q i` on `W i` complex linear, `K (dq_i v) = dq_i (J i v)`
(`TauCeti.SmoothAlmostComplexStructure.glue_apply_mfderiv`,
`TauCeti.SmoothAlmostComplexStructure.eq_glue_iff`), equivalently the unique one for which every
`q i` is pseudoholomorphic on `W i`
(`TauCeti.SmoothAlmostComplexStructure.eq_glue_iff_isPseudoholomorphicAt`).

This is how an almost complex structure is built on a manifold given by charts of a special kind,
for instance on the total space of a line bundle given by bundle charts, from model structures in
the charts. The descent `TauCeti.SmoothAlmostComplexStructure.descend` along a single surjective
local diffeomorphism is the case of one map defined everywhere. The glued endomorphism at `y` is
`dq_i ∘ J i ∘ dq_i⁻¹` read at a chosen preimage of `y`, and its smoothness near a point is read
through a local inverse of one of the maps; this also gives smoothness in a parameter
(`TauCeti.SmoothAlmostComplexStructure.contMDiff_glue_family`).

The usual source of the compatibility hypothesis is a family of transition maps: if `f ∘ T = f'`
near `x'` for a map `T` that is pseudoholomorphic at `x'` from `J'` to `J`, then the compatibility
holds at `T x'` and `x'`
(`TauCeti.SmoothAlmostComplexStructure.mfderiv_apply_eq_of_eventuallyEq_comp`).

## Main definitions

* `TauCeti.SmoothAlmostComplexStructure.glue`: the almost complex structure on `N` glued from
  compatible structures `J i` along local diffeomorphisms `q i` whose images cover `N`.

## Main results

* `TauCeti.SmoothAlmostComplexStructure.glue_apply_mfderiv`,
  `TauCeti.SmoothAlmostComplexStructure.eq_glue_iff`: the differentials of the maps `q i` are
  complex linear for the glued structure, and this characterizes it.
* `TauCeti.SmoothAlmostComplexStructure.contMDiff_glue_family`: a family of structures depending
  smoothly on a parameter glues to a family depending smoothly on the parameter.
* `TauCeti.SmoothAlmostComplexStructure.isPseudoholomorphicAt_glue`,
  `TauCeti.SmoothAlmostComplexStructure.eq_glue_iff_isPseudoholomorphicAt`: equivalently, every
  `q i` is pseudoholomorphic on `W i` from `J i` to the glued structure, and the glued structure is
  the only almost complex structure on `N` with this property.
* `TauCeti.SmoothAlmostComplexStructure.mfderiv_apply_eq_of_eventuallyEq_comp`: pseudoholomorphic
  transition maps give the compatibility hypothesis.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  Section 2.2 (almost complex structures).
-/

public noncomputable section

open Bundle Function Filter
open scoped Manifold Topology ContDiff

namespace TauCeti.SmoothAlmostComplexStructure

variable {E H E' H' N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]

section Transition

variable {M M' : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [TopologicalSpace M'] [ChartedSpace H M'] [IsManifold I ∞ M']

/-- **Compatibility from a pseudoholomorphic transition map.** Let `T` be a map from `M'` to `M`
with `f ∘ T = f'` near `x'`, pseudoholomorphic at `x'` from `J'` to `J`, and suppose that `f` has
injective differential at `T x'`. Then any two tangent vectors at `T x'` and `x'` with the same
image under the differentials of `f` and `f'` are sent by `J` and `J'` to vectors with the same
image. -/
theorem mfderiv_apply_eq_of_eventuallyEq_comp (J : SmoothAlmostComplexStructure I M)
    (J' : SmoothAlmostComplexStructure I M') {f : M → N} {f' : M' → N} {T : M' → M} {x' : M'}
    (hfT : f ∘ T =ᶠ[𝓝 x'] f') (hT : IsPseudoholomorphicAt J' J T x')
    (hf : MDifferentiableAt I I' f (T x')) (hinj : Injective (mfderiv I I' f (T x')))
    (v : TangentSpace I (T x')) (v' : TangentSpace I x')
    (hvv' : mfderiv I I' f (T x') v = mfderiv I I' f' x' v') :
    mfderiv I I' f (T x') (J (T x') v) = mfderiv I I' f' x' (J' x' v') := by
  -- The chain rule for `f ∘ T = f'` identifies `df'` at `x'` with `df ∘ dT`.
  have hchain (w : TangentSpace I x') :
      mfderiv I I' f' x' w = mfderiv I I' f (T x') (mfderiv I I T x' w) :=
    (mfderiv_apply_mfderiv_of_eventuallyEq_comp hfT hf hT.mdifferentiableAt w).symm
  -- Injectivity of `df` at `T x'` identifies `v` with `dT v'`.
  have hv : v = mfderiv I I T x' v' := hinj (by rw [hvv', hchain])
  rw [hv, hchain, hT.mfderiv_apply_commute]

end Transition

variable {ι : Type*} {M : ι → Type*} [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
  [∀ i, IsManifold I ∞ (M i)] {q : ∀ i, M i → N}
  (W : ∀ i, Set (M i)) (hq : ∀ i, IsLocalDiffeomorphOn I I' ∞ (q i) (W i))
  (hcov : ∀ y : N, ∃ i, ∃ x ∈ W i, q i x = y) (J : ∀ i, SmoothAlmostComplexStructure I (M i))
  (hJ : ∀ ⦃i j : ι⦄ ⦃x : M i⦄ ⦃x' : M j⦄, x ∈ W i → x' ∈ W j → q i x = q j x' →
    ∀ (v : TangentSpace I x) (v' : TangentSpace I x'),
      mfderiv I I' (q i) x v = mfderiv I I' (q j) x' v' →
        mfderiv I I' (q i) x (J i x v) = mfderiv I I' (q j) x' (J j x' v'))

/-- The index of the chosen map whose image contains `y`. -/
private def glueIndex (y : N) : ι :=
  (hcov y).choose

/-- The chosen preimage of `y` in `W (glueIndex y)`. -/
private def gluePoint (y : N) : M (glueIndex W hcov y) :=
  (hcov y).choose_spec.choose

omit [TopologicalSpace N] [∀ i, TopologicalSpace (M i)] in
private theorem gluePoint_mem (y : N) : gluePoint W hcov y ∈ W (glueIndex W hcov y) :=
  (hcov y).choose_spec.choose_spec.1

omit [TopologicalSpace N] [∀ i, TopologicalSpace (M i)] in
private theorem gluePoint_apply (y : N) : q (glueIndex W hcov y) (gluePoint W hcov y) = y :=
  (hcov y).choose_spec.choose_spec.2

/-- The endomorphism `dq_i ∘ J i ∘ dq_i⁻¹` of the tangent space at `y`, read at the chosen preimage
`x` of `y` under the chosen map `q i`. Tangent spaces of `N` are all the model space, so this is an
endomorphism of the tangent space at `y` even though it is built at `q i x`. -/
private def glueEndomorphism (y : N) : TangentSpace I' y →L[ℝ] TangentSpace I' y :=
  (mfderiv I I' (q (glueIndex W hcov y)) (gluePoint W hcov y)).comp
    (((J (glueIndex W hcov y)).toEndomorphism (gluePoint W hcov y)).comp
      ((hq _ ⟨_, gluePoint_mem W hcov y⟩).mfderivToContinuousLinearEquiv
        (by simp)).symm.toContinuousLinearMap)

private theorem glueEndomorphism_apply (y : N) (w : TangentSpace I' y) :
    glueEndomorphism W hq hcov J y w =
      mfderiv I I' (q (glueIndex W hcov y)) (gluePoint W hcov y)
        (J (glueIndex W hcov y) (gluePoint W hcov y)
          (((hq _ ⟨_, gluePoint_mem W hcov y⟩).mfderivToContinuousLinearEquiv (by simp)).symm
            w)) :=
  (rfl)

include hJ in
private theorem glueEndomorphism_apply_mfderiv {i : ι} {x : M i} (hx : x ∈ W i)
    (v : TangentSpace I x) :
    glueEndomorphism W hq hcov J (q i x) (mfderiv I I' (q i) x v) =
      mfderiv I I' (q i) x (J i x v) := by
  rw [glueEndomorphism_apply]
  refine hJ (gluePoint_mem W hcov (q i x)) hx (gluePoint_apply W hcov (q i x)) _ v ?_
  exact (hq _ ⟨_, gluePoint_mem W hcov (q i x)⟩).mfderiv_mfderivToContinuousLinearEquiv_symm_apply
    (by simp) _

include hJ in
private theorem glueEndomorphism_comp_square (y : N) :
    (glueEndomorphism W hq hcov J y).comp (glueEndomorphism W hq hcov J y) =
      -ContinuousLinearMap.id ℝ _ := by
  obtain ⟨i, x, hx, rfl⟩ := hcov y
  ext w
  obtain ⟨v, rfl⟩ := ((hq i ⟨x, hx⟩).isInvertible_mfderiv (by simp)).surjective w
  simp only [ContinuousLinearMap.comp_apply, glueEndomorphism_apply_mfderiv W hq hcov J hJ hx,
    apply_apply, map_neg, _root_.neg_apply, ContinuousLinearMap.id_apply]

variable [FiniteDimensional ℝ E'] [IsManifold I' ∞ N] (hW : ∀ i, IsOpen (W i))

section Family

variable {EΛ HΛ Λ : Type*} [NormedAddCommGroup EΛ] [NormedSpace ℝ EΛ] [TopologicalSpace HΛ]
  {IΛ : ModelWithCorners ℝ EΛ HΛ} [TopologicalSpace Λ] [ChartedSpace HΛ Λ]

include hW in
/-- For a family `K λ` of compatible structures depending smoothly on a parameter in `Λ`, the
glued endomorphisms depend smoothly on the parameter and the point. -/
private theorem contMDiff_glueEndomorphism_family
    {K : Λ → ∀ i, SmoothAlmostComplexStructure I (M i)}
    (hK : ∀ (l : Λ) ⦃i j : ι⦄ ⦃x : M i⦄ ⦃x' : M j⦄, x ∈ W i → x' ∈ W j → q i x = q j x' →
      ∀ (v : TangentSpace I x) (v' : TangentSpace I x'),
        mfderiv I I' (q i) x v = mfderiv I I' (q j) x' v' →
          mfderiv I I' (q i) x (K l i x v) = mfderiv I I' (q j) x' (K l j x' v'))
    (hKs : ∀ i, ContMDiff (IΛ.prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun r : Λ × M i ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M i ↦ TangentSpace I x →L[ℝ] TangentSpace I x) r.2
        ((K r.1 i).toEndomorphism r.2))) :
    ContMDiff (IΛ.prod I') (I'.prod 𝓘(ℝ, E' →L[ℝ] E')) ∞
      (fun r : Λ × N ↦ TotalSpace.mk' (E' →L[ℝ] E')
        (E := fun y : N ↦ TangentSpace I' y →L[ℝ] TangentSpace I' y) r.2
        (glueEndomorphism W hq hcov (K r.1) r.2)) := by
  refine (TauCeti.contMDiff_hom_bundle_prod_iff _).2 fun ⟨l₀, w₀⟩ ↦ ?_
  obtain ⟨i, x₀, hx₀W, hx₀q⟩ := hcov w₀.proj
  have hx₀ := hq i ⟨x₀, hx₀W⟩
  set s := hx₀.localInverse
  have hsx₀ : s w₀.proj = x₀ := by
    rw [← hx₀q]
    exact hx₀.localInverse_left_inv hx₀.localInverse_mem_target
  -- Read near `(l₀, w₀)` through the local inverse `s` of `q i`: `K' l w = dq_i (K l i (ds w))`.
  have hs : ContMDiffAt I' I ∞ s w₀.proj := hx₀q ▸ hx₀.contMDiffAt_localInverse
  have hA : ContMDiffAt (IΛ.prod I'.tangent) (IΛ.prod I.tangent) ∞
      (fun r : Λ × TangentBundle I' N ↦ (r.1, tangentMap I' I s r.2)) (l₀, w₀) :=
    contMDiffAt_fst.prodMk ((hs.contMDiffAt_tangentMap (by simp)).comp (l₀, w₀) contMDiffAt_snd)
  have hK' : ContMDiff (IΛ.prod I.tangent) I.tangent ∞
      (fun r : Λ × TangentBundle I (M i) ↦ TotalSpace.mk' E r.2.proj (K r.1 i r.2.proj r.2.snd)) :=
    ((hKs i).comp (contMDiff_fst.prodMk ((contMDiff_proj (TangentSpace I)).comp
      contMDiff_snd))).clm_bundle_apply contMDiff_snd
  have hqi : ContMDiffAt I I' ∞ (q i) (tangentMap I' I s w₀).proj := by
    rw [tangentMap_proj, hsx₀]
    exact hx₀.contMDiffAt
  have hC := ContMDiffAt.comp (l₀, w₀) (hqi.contMDiffAt_tangentMap (m := ∞)
    (X := ⟨(tangentMap I' I s w₀).proj, K l₀ i _ (tangentMap I' I s w₀).snd⟩) (by simp))
    ((hK' _).comp (l₀, w₀) hA)
  refine hC.congr_of_eventuallyEq ?_
  -- Near `w₀` the local inverse is defined and lands in the open set `W i`.
  have hsrc : s.source ∈ 𝓝 w₀.proj := s.open_source.mem_nhds (by
    simpa only [← hx₀q] using hx₀.localInverse_mem_source)
  have hW' : s ⁻¹' W i ∈ 𝓝 w₀.proj :=
    hs.continuousAt.preimage_mem_nhds ((hW i).mem_nhds (by rwa [hsx₀]))
  have hev : ∀ᶠ r : Λ × TangentBundle I' N in 𝓝 (l₀, w₀), r.2.proj ∈ s.source ∩ s ⁻¹' W i :=
    ((FiberBundle.continuous_proj E' (TangentSpace I')).comp
      continuous_snd).continuousAt.preimage_mem_nhds (inter_mem hsrc hW')
  filter_upwards [hev] with ⟨l, z, V⟩ ⟨hz, hzW⟩
  have hqs : q i (s z) = z := hx₀.localInverse_right_inv hz
  have key (y : M i) (hy : y ∈ W i) (v : TangentSpace I y) (hyz : q i y = z)
      (hv : mfderiv I I' (q i) y v = V) :
      (⟨z, glueEndomorphism W hq hcov (K l) z V⟩ : TangentBundle I' N) =
        ⟨q i y, mfderiv I I' (q i) y (K l i y v)⟩ := by
    subst hyz
    rw [← hv, glueEndomorphism_apply_mfderiv W hq hcov (K l) (hK l) hy]
  exact key (s z) hzW _ hqs (hx₀.mfderiv_apply_mfderiv_localInverse_apply (by simp) hz V)

end Family

include hJ hW in
private theorem contMDiff_glueEndomorphism :
    ContMDiff I' (I'.prod 𝓘(ℝ, E' →L[ℝ] E')) ∞
      (fun y ↦ TotalSpace.mk' (E' →L[ℝ] E')
        (E := fun y : N ↦ TangentSpace I' y →L[ℝ] TangentSpace I' y) y
        (glueEndomorphism W hq hcov J y)) :=
  -- This is the case of the constant family, with parameter in `N` itself.
  (contMDiff_glueEndomorphism_family W hq hcov hW (IΛ := I') (K := fun _ : N ↦ J) (fun _ ↦ hJ)
    fun i ↦ (J i).toEndomorphism.contMDiff.comp contMDiff_snd).comp
    (contMDiff_id.prodMk contMDiff_id)

/-- **The glued almost complex structure.** Let `q i : M i → N` be smooth local diffeomorphisms on
open sets `W i` whose images cover `N`, and let `J i` be smooth almost complex structures on the
`M i` respecting the identifications of the maps: tangent vectors at points of the `W i` with the
same image under the differentials are sent by the `J i` to vectors with the same image. The glued
structure on `N` is characterized by `K (dq_i v) = dq_i (J i v)` on `W i`
(`TauCeti.SmoothAlmostComplexStructure.glue_apply_mfderiv`,
`TauCeti.SmoothAlmostComplexStructure.eq_glue_iff`). -/
def glue : SmoothAlmostComplexStructure I' N where
  toEndomorphism := ⟨glueEndomorphism W hq hcov J, contMDiff_glueEndomorphism W hq hcov J hJ hW⟩
  square_neg := glueEndomorphism_comp_square W hq hcov J hJ

/-- For a family `K λ` of compatible smooth almost complex structures depending smoothly on a
parameter `λ` in a manifold `Λ`, the glued structures depend smoothly on the parameter:
`(λ, y) ↦ (glue (K λ))_y` is a smooth section of the tangent endomorphism bundle along the
projection `Λ × N → N`. -/
theorem contMDiff_glue_family {EΛ HΛ Λ : Type*} [NormedAddCommGroup EΛ] [NormedSpace ℝ EΛ]
    [TopologicalSpace HΛ] {IΛ : ModelWithCorners ℝ EΛ HΛ} [TopologicalSpace Λ]
    [ChartedSpace HΛ Λ] {K : Λ → ∀ i, SmoothAlmostComplexStructure I (M i)}
    (hK : ∀ (l : Λ) ⦃i j : ι⦄ ⦃x : M i⦄ ⦃x' : M j⦄, x ∈ W i → x' ∈ W j → q i x = q j x' →
      ∀ (v : TangentSpace I x) (v' : TangentSpace I x'),
        mfderiv I I' (q i) x v = mfderiv I I' (q j) x' v' →
          mfderiv I I' (q i) x (K l i x v) = mfderiv I I' (q j) x' (K l j x' v'))
    (hKs : ∀ i, ContMDiff (IΛ.prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun r : Λ × M i ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M i ↦ TangentSpace I x →L[ℝ] TangentSpace I x) r.2
        ((K r.1 i).toEndomorphism r.2))) :
    ContMDiff (IΛ.prod I') (I'.prod 𝓘(ℝ, E' →L[ℝ] E')) ∞
      (fun r : Λ × N ↦ TotalSpace.mk' (E' →L[ℝ] E')
        (E := fun y : N ↦ TangentSpace I' y →L[ℝ] TangentSpace I' y) r.2
        ((glue W hq hcov (K r.1) (hK r.1) hW).toEndomorphism r.2)) :=
  contMDiff_glueEndomorphism_family W hq hcov hW hK hKs

/-- Every differential of every `q i` on `W i` is complex linear for `J i` and the glued
structure: `K (dq_i v) = dq_i (J i v)`. -/
@[simp]
theorem glue_apply_mfderiv {i : ι} {x : M i} (hx : x ∈ W i) (v : TangentSpace I x) :
    glue W hq hcov J hJ hW (q i x) (mfderiv I I' (q i) x v) = mfderiv I I' (q i) x (J i x v) :=
  glueEndomorphism_apply_mfderiv W hq hcov J hJ hx v

/-- The glued structure is the only almost complex structure on `N` for which every differential
of every `q i` on `W i` is complex linear. -/
theorem eq_glue_iff (K : SmoothAlmostComplexStructure I' N) :
    K = glue W hq hcov J hJ hW ↔
      ∀ (i : ι) (x : M i), x ∈ W i → ∀ v : TangentSpace I x,
        K (q i x) (mfderiv I I' (q i) x v) = mfderiv I I' (q i) x (J i x v) := by
  refine ⟨fun h i x hx v ↦ by rw [h, glue_apply_mfderiv W hq hcov J hJ hW hx],
    fun h ↦ ext fun y w ↦ ?_⟩
  obtain ⟨i, x, hx, rfl⟩ := hcov y
  obtain ⟨v, rfl⟩ := ((hq i ⟨x, hx⟩).isInvertible_mfderiv (by simp)).surjective w
  rw [h i x hx, glue_apply_mfderiv W hq hcov J hJ hW hx]

/-- Every `q i` is pseudoholomorphic at the points of `W i`, from `J i` to the glued structure. -/
theorem isPseudoholomorphicAt_glue {i : ι} {x : M i} (hx : x ∈ W i) :
    IsPseudoholomorphicAt (J i) (glue W hq hcov J hJ hW) (q i) x :=
  isPseudoholomorphicAt_iff_mfderiv.2
    ⟨(hq i ⟨x, hx⟩).mdifferentiableAt (by simp),
      fun v ↦ (glue_apply_mfderiv W hq hcov J hJ hW hx v).symm⟩

/-- The glued structure is the only almost complex structure on `N` for which every `q i` is
pseudoholomorphic at the points of `W i`. -/
theorem eq_glue_iff_isPseudoholomorphicAt (K : SmoothAlmostComplexStructure I' N) :
    K = glue W hq hcov J hJ hW ↔
      ∀ (i : ι) (x : M i), x ∈ W i → IsPseudoholomorphicAt (J i) K (q i) x := by
  refine ⟨fun h i x hx ↦ h ▸ isPseudoholomorphicAt_glue W hq hcov J hJ hW hx, fun h ↦ ?_⟩
  exact (eq_glue_iff W hq hcov J hJ hW K).2 fun i x hx v ↦
    ((h i x hx).mfderiv_apply_commute v).symm

end TauCeti.SmoothAlmostComplexStructure
