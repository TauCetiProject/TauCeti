/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Descent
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
the charts. For a single surjective local diffeomorphism it is
`TauCeti.SmoothAlmostComplexStructure.descend`, and the proof follows it: the glued endomorphism at
`y` is `dq_i ∘ J i ∘ dq_i⁻¹` read at a chosen preimage of `y`, and its smoothness near a point is
read through a local inverse of one of the maps.

The usual source of the compatibility hypothesis is a family of transition maps: if `q i ∘ T = q j`
near `x'` for a map `T` that is pseudoholomorphic at `x'` from `J j` to `J i`, then the
compatibility holds at `x'` and `T x'`
(`TauCeti.SmoothAlmostComplexStructure.mfderiv_apply_eq_of_eventuallyEq_comp`).

## Main definitions

* `TauCeti.SmoothAlmostComplexStructure.glue`: the almost complex structure on `N` glued from
  compatible structures `J i` along local diffeomorphisms `q i` whose images cover `N`.

## Main results

* `TauCeti.SmoothAlmostComplexStructure.glue_apply_mfderiv`,
  `TauCeti.SmoothAlmostComplexStructure.eq_glue_iff`: the differentials of the maps `q i` are
  complex linear for the glued structure, and this characterizes it.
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

variable {E H E' H' N ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
  {M : ι → Type*} [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
  [∀ i, IsManifold I ∞ (M i)] {q : ∀ i, M i → N}

/-- **Compatibility from a pseudoholomorphic transition map.** Let `T` be a map from `M j` to
`M i` with `q i ∘ T = q j` near `x'`, pseudoholomorphic at `x'` from `J'` to `J`, and suppose that
`q i` has injective differential at `T x'`. Then any two tangent vectors at `T x'` and `x'` with the
same image under the differentials of `q i` and `q j` are sent by `J` and `J'` to vectors with the
same image. -/
theorem mfderiv_apply_eq_of_eventuallyEq_comp {i j : ι} (J : SmoothAlmostComplexStructure I (M i))
    (J' : SmoothAlmostComplexStructure I (M j)) {T : M j → M i} {x' : M j}
    (hqT : q i ∘ T =ᶠ[𝓝 x'] q j) (hT : IsPseudoholomorphicAt J' J T x')
    (hqi : MDifferentiableAt I I' (q i) (T x')) (hinj : Injective (mfderiv I I' (q i) (T x')))
    (v : TangentSpace I (T x')) (v' : TangentSpace I x')
    (hvv' : mfderiv I I' (q i) (T x') v = mfderiv I I' (q j) x' v') :
    mfderiv I I' (q i) (T x') (J (T x') v) = mfderiv I I' (q j) x' (J' x' v') := by
  -- The chain rule for `q i ∘ T = q j` identifies `dq_j` at `x'` with `dq_i ∘ dT`.
  have hchain (w : TangentSpace I x') :
      mfderiv I I' (q j) x' w = mfderiv I I' (q i) (T x') (mfderiv I I T x' w) :=
    (mfderiv_apply_mfderiv_of_eventuallyEq_comp hqT hqi hT.mdifferentiableAt w).symm
  -- Injectivity of `dq_i` at `T x'` identifies `v` with `dT v'`.
  have hv : v = mfderiv I I T x' v' := hinj (by rw [hvv', hchain])
  rw [hv, hchain, hT.mfderiv_apply_commute]

variable (W : ∀ i, Set (M i)) (hq : ∀ i, IsLocalDiffeomorphOn I I' ∞ (q i) (W i))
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

variable [FiniteDimensional ℝ E'] [IsManifold I' ∞ N]

include hJ in
private theorem contMDiff_glueEndomorphism (hW : ∀ i, IsOpen (W i)) :
    ContMDiff I' (I'.prod 𝓘(ℝ, E' →L[ℝ] E')) ∞
      (fun y ↦ TotalSpace.mk' (E' →L[ℝ] E')
        (E := fun y : N ↦ TangentSpace I' y →L[ℝ] TangentSpace I' y) y
        (glueEndomorphism W hq hcov J y)) := by
  refine (TauCeti.contMDiff_hom_bundle_iff _).2 fun w₀ ↦ ?_
  obtain ⟨i, x₀, hx₀W, hx₀q⟩ := hcov w₀.proj
  have hx₀ := hq i ⟨x₀, hx₀W⟩
  set s := hx₀.localInverse
  have hsx₀ : s w₀.proj = x₀ := by
    rw [← hx₀q]
    exact hx₀.localInverse_left_inv hx₀.localInverse_mem_target
  -- Read near `w₀` through the local inverse `s` of `q i`: `K w = dq_i (J i (ds w))`.
  have hs : ContMDiffAt I' I ∞ s w₀.proj := hx₀q ▸ hx₀.contMDiffAt_localInverse
  have hTs : ContMDiffAt I'.tangent I.tangent ∞ (tangentMap I' I s) w₀ :=
    hs.contMDiffAt_tangentMap (by simp)
  have hJs : ContMDiff I.tangent I.tangent ∞
      (fun v : TangentBundle I (M i) ↦ TotalSpace.mk' E v.proj (J i v.proj v.snd)) :=
    (J i).toEndomorphism.contMDiff.comp (contMDiff_proj (TangentSpace I)) |>.clm_bundle_apply
      contMDiff_id
  have hqi : ContMDiffAt I I' ∞ (q i) (tangentMap I' I s w₀).proj := by
    change ContMDiffAt I I' ∞ (q i) (s w₀.proj)
    rw [hsx₀]
    exact hx₀.contMDiffAt
  have hC := ContMDiffAt.comp w₀ (hqi.contMDiffAt_tangentMap (m := ∞)
    (X := ⟨(tangentMap I' I s w₀).proj, J i _ (tangentMap I' I s w₀).snd⟩) (by simp))
    ((hJs _).comp w₀ hTs)
  refine hC.congr_of_eventuallyEq ?_
  -- Near `w₀` the local inverse is defined and lands in the open set `W i`.
  have hsrc : s.source ∈ 𝓝 w₀.proj := s.open_source.mem_nhds (by
    simpa only [← hx₀q] using hx₀.localInverse_mem_source)
  have hW' : s ⁻¹' W i ∈ 𝓝 w₀.proj :=
    hs.continuousAt.preimage_mem_nhds ((hW i).mem_nhds (by rwa [hsx₀]))
  have hev : ∀ᶠ w : TangentBundle I' N in 𝓝 w₀, w.proj ∈ s.source ∩ s ⁻¹' W i :=
    (FiberBundle.continuous_proj E' (TangentSpace I')).continuousAt.preimage_mem_nhds
      (inter_mem hsrc hW')
  filter_upwards [hev] with ⟨z, V⟩ ⟨hz, hzW⟩
  have hqs : q i (s z) = z := hx₀.localInverse_right_inv hz
  have key (y : M i) (hy : y ∈ W i) (v : TangentSpace I y) (hyz : q i y = z)
      (hv : mfderiv I I' (q i) y v = V) :
      (⟨z, glueEndomorphism W hq hcov J z V⟩ : TangentBundle I' N) =
        ⟨q i y, mfderiv I I' (q i) y (J i y v)⟩ := by
    subst hyz
    rw [← hv, glueEndomorphism_apply_mfderiv W hq hcov J hJ hy]
  exact key (s z) hzW _ hqs (hx₀.mfderiv_apply_mfderiv_localInverse_apply (by simp) hz V)

/-- **The glued almost complex structure.** Let `q i : M i → N` be smooth local diffeomorphisms on
open sets `W i` whose images cover `N`, and let `J i` be smooth almost complex structures on the
`M i` respecting the identifications of the maps: tangent vectors at points of the `W i` with the
same image under the differentials are sent by the `J i` to vectors with the same image. The glued
structure on `N` is characterized by `K (dq_i v) = dq_i (J i v)` on `W i`
(`TauCeti.SmoothAlmostComplexStructure.glue_apply_mfderiv`,
`TauCeti.SmoothAlmostComplexStructure.eq_glue_iff`). -/
def glue (hW : ∀ i, IsOpen (W i)) : SmoothAlmostComplexStructure I' N where
  toEndomorphism := ⟨glueEndomorphism W hq hcov J, contMDiff_glueEndomorphism W hq hcov J hJ hW⟩
  square_neg := glueEndomorphism_comp_square W hq hcov J hJ

variable (hW : ∀ i, IsOpen (W i))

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
