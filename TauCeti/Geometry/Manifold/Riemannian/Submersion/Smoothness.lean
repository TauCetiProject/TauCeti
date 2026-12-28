/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Submersion.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Adjoint
public import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Smooth horizontal and vertical projections

The orthogonal horizontal and vertical projections of a Riemannian submersion are regular
sections of the endomorphism bundle of its source tangent bundle. In particular, they send
regular vector fields to regular vector fields, by `ContMDiff.clm_bundle_apply`. This allows
covariant differentiation of the horizontal and vertical parts of a field, as needed in the
fundamental equations of a submersion. Projecting a global section extension
(`FiberBundle.exists_contMDiff_section_eq`) onto the vertical bundle likewise extends any vertical
tangent vector to a global `C^n` vertical vector field (`exists_contMDiff_mem_ker`), and
projecting `FiberBundle.extend` onto the horizontal (respectively vertical) bundle extends a
horizontal (respectively vertical) tangent vector to a horizontal (respectively vertical) field
differentiable at the base point (`exists_mdifferentiableAt_mem_orthogonal_ker`,
`exists_mdifferentiableAt_mem_ker`), since the horizontal and vertical parts of a field
differentiable at a point are differentiable there
(`mdifferentiableAt_starProjection_orthogonal_ker_apply`,
`mdifferentiableAt_starProjection_ker_apply`).

The projections are the native `Submodule.starProjection` maps for the kernel of the
differential and its orthogonal complement, with the given Riemannian metric. There is no
auxiliary choice of splitting. Horizontal projection is computed by differentiating and then
horizontally lifting; vertical projection is its complement. The regularity proof uses
`ContMDiffAt.mfderiv_adjoint_apply`, so it takes account of both varying metrics.

## References

* B. O'Neill, *The fundamental equations of a submersion*, Michigan Math. J. 13 (1966),
  459–469, §1.
* J. M. Lee, *Introduction to Riemannian Manifolds*, second edition, Chapter 2.
-/

public section

open Bundle Manifold
open scoped ContDiff Manifold

noncomputable section

namespace TauCeti.IsRiemannianSubmersion

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]

section Projections

variable
  [IsManifold I 1 M] [IsManifold J 1 N]
  {n : ℕ∞ω} [IsManifold I (n + 1) M]
  [IsContMDiffRiemannianBundle I n E (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle J n F (fun y : N ↦ TangentSpace J y)]
  {f : M → N} (h : IsRiemannianSubmersion I J f)

include h

/-- The horizontal orthogonal projections of a smooth Riemannian submersion form a `C^n`
endomorphism field when both metrics are `C^n`, for `n ≤ ∞`. -/
theorem contMDiff_starProjection_orthogonal_ker (hn : n + 1 ≤ ∞) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) n
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        x (mfderiv I J f x).kerᗮ.starProjection) := by
  -- At arbitrary n, this is a lemma, not a registered instance; it uses IsManifold I (n + 1) M.
  let := TangentBundle.contMDiffVectorBundle (I := I) (M := M) (n := n)
  intro a
  let e := trivializationAt E (TangentSpace I) a
  have hs := Manifold.contMDiffOn_hom_of_localFrame (I := I) (n := n) (e := e) (e' := e)
    (Module.finBasis ℝ E) (f := id) contMDiffOn_id
    (fun _ hx ↦ ⟨hx, hx⟩)
    (u := e.baseSet) (A := fun x ↦ (mfderiv I J f x).kerᗮ.starProjection) (by
      intro j x hx
      have hX := (e.contMDiffOn_localFrame_baseSet (I := I) n
        (Module.finBasis ℝ E) j).contMDiffAt
        (e.open_baseSet.mem_nhds hx)
      have hf := h.isSubmersion.contMDiff x
      have hdf : ContMDiffAt I (J.prod 𝓘(ℝ, F)) n
          (fun y ↦ TotalSpace.mk' F (f y)
            (mfderiv I J f y (e.localFrame (Module.finBasis ℝ E) j y))) x :=
        hf.mfderiv_apply_sectionAlong hX hn
      have hlift := (hf.of_le hn).mfderiv_adjoint_apply
        (W := fun y ↦ mfderiv I J f y (e.localFrame (Module.finBasis ℝ E) j y)) hdf
      simpa only [Function.id_def, ← h.horizontalLift_apply, h.horizontalLift_mfderiv]
        using hlift.contMDiffWithinAt)
  exact hs.contMDiffAt (e.open_baseSet.mem_nhds
    (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) a))

/-- The vertical orthogonal projections of a smooth Riemannian submersion form a `C^n`
endomorphism field when both metrics are `C^n`, for `n ≤ ∞`. -/
theorem contMDiff_starProjection_ker (hn : n + 1 ≤ ∞) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) n
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        x (mfderiv I J f x).ker.starProjection) := by
  have hid := TauCeti.contMDiff_id_endomorphism
    (I := I) (M := M) (F₁ := E) (V := TangentSpace I) (n := n)
  refine (hid.sub_section (h.contMDiff_starProjection_orthogonal_ker hn)).congr fun x ↦ ?_
  simp only [Pi.sub_apply, Submodule.starProjection_orthogonal]
  congr 1
  abel

end Projections

section PointwiseExtension

variable [IsManifold I 2 M] [IsManifold J 1 N]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle J 1 F (fun y : N ↦ TangentSpace J y)]
  {f : M → N} (h : IsRiemannianSubmersion I J f)

include h

/-- The horizontal part of a field differentiable at `x` is differentiable at `x`. -/
theorem mdifferentiableAt_starProjection_orthogonal_ker_apply {x : M}
    {Y : Π x : M, TangentSpace I x} (hY : MDiffAt (T% Y) x) :
    MDiffAt (T% (fun y ↦ (mfderiv I J f y).kerᗮ.starProjection (Y y))) x := by
  let : IsManifold I (1 + 1) M := by rwa [one_add_one_eq_two]
  exact ((h.contMDiff_starProjection_orthogonal_ker (n := 1) (by simp)).mdifferentiableAt
    one_ne_zero).clm_bundle_apply hY

/-- A horizontal vector extends to a field which is horizontal everywhere and differentiable at
the base point: the horizontal part of `FiberBundle.extend`. -/
theorem exists_mdifferentiableAt_mem_orthogonal_ker {x : M} {w : TangentSpace I x}
    (hw : w ∈ (mfderiv I J f x).kerᗮ) :
    ∃ Y : Π y : M, TangentSpace I y, MDiffAt (T% Y) x ∧ Y x = w ∧
      ∀ y, Y y ∈ (mfderiv I J f y).kerᗮ :=
  ⟨fun y ↦ (mfderiv I J f y).kerᗮ.starProjection (FiberBundle.extend E w y),
    h.mdifferentiableAt_starProjection_orthogonal_ker_apply
      (FiberBundle.mdifferentiableAt_extend I E w),
    by simp [Submodule.starProjection_eq_self_iff.mpr hw],
    fun _ ↦ Submodule.starProjection_apply_mem _ _⟩

/-- The vertical part of a field differentiable at `x` is differentiable at `x`. -/
theorem mdifferentiableAt_starProjection_ker_apply {x : M}
    {Y : Π x : M, TangentSpace I x} (hY : MDiffAt (T% Y) x) :
    MDiffAt (T% (fun y ↦ (mfderiv I J f y).ker.starProjection (Y y))) x := by
  let : IsManifold I (1 + 1) M := by rwa [one_add_one_eq_two]
  exact ((h.contMDiff_starProjection_ker (n := 1) (by simp)).mdifferentiableAt
    one_ne_zero).clm_bundle_apply hY

/-- A vertical vector extends to a field which is vertical everywhere and differentiable at the
base point: the vertical part of `FiberBundle.extend`. -/
theorem exists_mdifferentiableAt_mem_ker {x : M} {w : TangentSpace I x}
    (hw : w ∈ (mfderiv I J f x).ker) :
    ∃ V : Π y : M, TangentSpace I y, MDiffAt (T% V) x ∧ V x = w ∧
      ∀ y, V y ∈ (mfderiv I J f y).ker :=
  ⟨fun y ↦ (mfderiv I J f y).ker.starProjection (FiberBundle.extend E w y),
    h.mdifferentiableAt_starProjection_ker_apply (FiberBundle.mdifferentiableAt_extend I E w),
    by simp [Submodule.starProjection_eq_self_iff.mpr hw],
    fun _ ↦ Submodule.starProjection_apply_mem _ _⟩

end PointwiseExtension

section Extension

variable [T2Space M] [IsManifold I ∞ M] [IsManifold J 1 N]
  {f : M → N} (h : IsRiemannianSubmersion I J f)

include h

/-- Extend a vertical tangent vector at `x` to a global `C^n` vertical vector field on `M`, for
`C^n` metrics and `n + 1 ≤ ∞`. -/
theorem exists_contMDiff_mem_ker (n : ℕ∞ω)
    [IsContMDiffRiemannianBundle I n E (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle J n F (fun y : N ↦ TangentSpace J y)]
    {x : M} {u : TangentSpace I x} (hu : u ∈ (mfderiv I J f x).ker) (hn : n + 1 ≤ ∞) :
    ∃ U : Π y : M, TangentSpace I y, CMDiff n (T% U) ∧ U x = u ∧
      ∀ y, U y ∈ (mfderiv I J f y).ker := by
  let : IsManifold I (n + 1) M := .of_le hn
  let : ENat.LEInfty n := ⟨le_self_add.trans hn⟩
  let := TangentBundle.contMDiffVectorBundle (I := I) (M := M) (n := n)
  obtain ⟨U₀, hU₀, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E n u
  refine ⟨fun y ↦ (mfderiv I J f y).ker.starProjection (U₀ y),
    (h.contMDiff_starProjection_ker hn).clm_bundle_apply hU₀,
    Submodule.starProjection_eq_self_iff.mpr hu,
    fun _ ↦ Submodule.starProjection_apply_mem _ _⟩

end Extension

end TauCeti.IsRiemannianSubmersion
