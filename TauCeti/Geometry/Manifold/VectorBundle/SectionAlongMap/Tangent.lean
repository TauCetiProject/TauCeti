/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongMap.Basic
public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import TauCeti.Geometry.Manifold.MFDeriv.Coordinates
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

/-!
# Transport of tangent fields along maps by a differential

For a map `f : M → N` and a tangent field `V` along a map `γ : P → M`, the differential of `f`
gives the tangent field `p ↦ df_{γ p} (V p)` along `f ∘ γ`. When `f` is `C^n` at `γ t`, with
`2 ≤ n`, this transport preserves differentiability at `t`, both as a map into the tangent bundle
and in local coordinates.

The coordinate readings of a tangent field along a map in the preferred tangent-bundle
trivializations at two points differ by the tangent coordinate change between the two charts,
wherever the map lies in both base sets.

## Main results

* `TauCeti.Manifold.sectionCoord_const_self`: a tangent field along the constant map with value `x`,
  read in the trivialization at `x`, is the field itself.
* `TauCeti.Manifold.sectionCoord_model_space`: a field along a map into a normed space is its own
  coordinate reading in every tangent trivialization.
* `TauCeti.Manifold.sectionCoord_coordChange`: two chart readings of a tangent field along a map
  differ by the tangent coordinate change.
* `TauCeti.Manifold.sectionCoord_eventuallyEq_coordChange`: the same relation near a parameter
  whose image lies in both base sets.
* `ContMDiffAt.mdifferentiableWithinAt_totalSpace_mfderiv`: the transported field is
  differentiable within a set as a map into the tangent bundle.
* `ContMDiffAt.mdifferentiableAt_totalSpace_mfderiv`: the unrestricted form.
* `ContMDiffAt.mdifferentiableAt_sectionCoord_mfderiv`: the transported field has a
  differentiable coordinate reading.
* `ContMDiffAt.mdifferentiableAt_sectionCoord_mfderiv_of_mdifferentiableAt`: the field
  `y ↦ df_y (Y y)` along `f`, for a vector field `Y` on `M` differentiable at `x`, has a
  differentiable coordinate reading at `x`.
* `ContMDiffAt.sectionCoord_mfderiv_comp_eventuallyEq`: for `f` of class `C^1` at
  `γ t`, near `t` the coordinate reading of the transported field is the derivative of the
  coordinate expression of `f` applied to the coordinate reading of `V`.
-/

public section

open Bundle Filter
open scoped Manifold Topology

noncomputable section

namespace TauCeti.Manifold

variable
  {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners 𝕜 F H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]
  {HP : Type*} [TopologicalSpace HP] {K : ModelWithCorners 𝕜 G HP}
  {P : Type*} [TopologicalSpace P] [ChartedSpace HP P]
  {f : M → N} {n : WithTop ℕ∞} {γ : P → M} {V : ∀ p, TangentSpace I (γ p)}

/-- For a map into the model space `F`, the coordinate reading of a field along the map in any
tangent trivialization of `F` is the field itself, as an `F`-valued map. -/
@[simp]
theorem sectionCoord_model_space {X : Type*} (f : X → F)
    (V : Π y, TangentSpace 𝓘(𝕜, F) (f y)) (a : F) :
    sectionCoord 𝕜 (F := F) f V a = fun y ↦ (V y : F) := by
  funext t
  rw [sectionCoord_apply, TangentBundle.continuousLinearMapAt_model_space]
  exact one_apply_eq_self (F := F →L[𝕜] F) (V t : F)

section CoordChange

variable [IsManifold I 1 M] {X : Type*} (γ : X → M) (V : Π t, TangentSpace I (γ t))

/-- A tangent field along the constant map with value `x` is a map into `T_x M`, and its coordinate
reading in the trivialization at `x` is this map. -/
@[simp]
theorem sectionCoord_const_self (x : M) (V : X → TangentSpace I x) :
    sectionCoord 𝕜 (F := E) (V := (TangentSpace I : M → Type _)) (fun _ ↦ x) V x = V :=
  funext fun t ↦ (sectionCoord_apply _ _ _ _).trans
    (continuousLinearMapAt_trivializationAt_self x (V t))

/-- The coordinate readings of a tangent field along a map in the trivializations at two points
whose base sets contain `γ r` differ by the tangent coordinate change between them. -/
theorem sectionCoord_coordChange {x y : M} {r : X}
    (hx : γ r ∈ (trivializationAt E (TangentSpace I) x).baseSet)
    (hy : γ r ∈ (trivializationAt E (TangentSpace I) y).baseSet) :
    sectionCoord 𝕜 (F := E) γ V y r =
      tangentCoordChange I x y (γ r) (sectionCoord 𝕜 (F := E) γ V x r) := by
  rw [sectionCoord_apply, sectionCoord_apply, ← continuousLinearMapAt_symmL_coordChange hx hy,
    (trivializationAt E (TangentSpace I) x).symmL_continuousLinearMapAt (R := 𝕜) hx]

/-- Near a parameter whose image lies in two base sets, the coordinate readings of a tangent field
along a map are related by the tangent coordinate change. -/
theorem sectionCoord_eventuallyEq_coordChange [TopologicalSpace X] {x y : M} {s : Set X} {r : X}
    (hγ : ContinuousWithinAt γ s r)
    (hx : γ r ∈ (trivializationAt E (TangentSpace I) x).baseSet)
    (hy : γ r ∈ (trivializationAt E (TangentSpace I) y).baseSet) :
    sectionCoord 𝕜 (F := E) γ V y =ᶠ[𝓝[s] r]
      fun q ↦ tangentCoordChange I x y (γ q) (sectionCoord 𝕜 (F := E) γ V x q) := by
  filter_upwards
    [hγ.preimage_mem_nhdsWithin
      ((trivializationAt E (TangentSpace I) x).open_baseSet.mem_nhds hx),
    hγ.preimage_mem_nhdsWithin
      ((trivializationAt E (TangentSpace I) y).open_baseSet.mem_nhds hy)] with q hqx hqy
  exact sectionCoord_coordChange γ V hqx hqy

end CoordChange

section

variable [IsManifold I 1 M] [IsManifold J 1 N]

/-- The differential of a map `f` which is `C^n` at `γ t`, with `2 ≤ n`, carries a tangent field
along `γ` which is differentiable within `s` at `t` as a map into the tangent bundle to a tangent
field along `f ∘ γ` with the same property. -/
theorem _root_.ContMDiffAt.mdifferentiableWithinAt_totalSpace_mfderiv {s : Set P} {t : P}
    (hf : ContMDiffAt I J n f (γ t)) (hn : 2 ≤ n)
    (hV : MDifferentiableWithinAt K I.tangent (fun p ↦ TotalSpace.mk' E (γ p) (V p)) s t) :
    MDifferentiableWithinAt K J.tangent
      (fun p ↦ TotalSpace.mk' F (f (γ p)) (mfderiv I J f (γ p) (V p))) s t := by
  have htangent : MDifferentiableAt I.tangent J.tangent (tangentMap I J f)
      (TotalSpace.mk' E (γ t) (V t)) :=
    (hf.contMDiffAt_tangentMap (X := TotalSpace.mk' E (γ t) (V t)) (m := 1)
      (by rwa [one_add_one_eq_two])).mdifferentiableAt one_ne_zero
  have hmap : tangentMap I J f ∘ (fun p ↦ TotalSpace.mk' E (γ p) (V p)) =
      fun p ↦ TotalSpace.mk' F (f (γ p)) (mfderiv I J f (γ p) (V p)) := by
    funext p
    exact TotalSpace.ext tangentMap_proj (heq_of_eq tangentMap_snd)
  simpa only [hmap] using htangent.comp_mdifferentiableWithinAt t hV

/-- The unrestricted form of `ContMDiffAt.mdifferentiableWithinAt_totalSpace_mfderiv`. -/
theorem _root_.ContMDiffAt.mdifferentiableAt_totalSpace_mfderiv {t : P}
    (hf : ContMDiffAt I J n f (γ t)) (hn : 2 ≤ n)
    (hV : MDifferentiableAt K I.tangent (fun p ↦ TotalSpace.mk' E (γ p) (V p)) t) :
    MDifferentiableAt K J.tangent
      (fun p ↦ TotalSpace.mk' F (f (γ p)) (mfderiv I J f (γ p) (V p))) t := by
  rw [← mdifferentiableWithinAt_univ] at hV ⊢
  exact hf.mdifferentiableWithinAt_totalSpace_mfderiv hn hV

end

/-- The differential of a map `f` which is `C^n` at `γ t`, with `2 ≤ n`, carries a tangent field
along `γ` whose coordinate reading is differentiable at `t` to a tangent field along `f ∘ γ` whose
coordinate reading is differentiable at `t`. -/
theorem _root_.ContMDiffAt.mdifferentiableAt_sectionCoord_mfderiv
    [IsManifold I 2 M] [IsManifold J 2 N] {t : P}
    (hf : ContMDiffAt I J n f (γ t)) (hn : 2 ≤ n) (hγ : MDifferentiableAt K I γ t)
    (hV : MDifferentiableAt K 𝓘(𝕜, E) (sectionCoord 𝕜 (F := E) γ V (γ t)) t) :
    MDifferentiableAt K 𝓘(𝕜, F)
      (sectionCoord 𝕜 (F := F) (f ∘ γ) (fun p ↦ mfderiv I J f (γ p) (V p)) (f (γ t))) t :=
  mdifferentiableAt_sectionCoord (f ∘ γ) (fun p ↦ mfderiv I J f (γ p) (V p))
    (hf.mdifferentiableAt_totalSpace_mfderiv hn
      ((mdifferentiableAt_sectionCoord_iff γ V hγ
        (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (γ t))).1 hV))
    (FiberBundle.mem_baseSet_trivializationAt F (TangentSpace J) (f (γ t)))

/-- For a map `f` which is `C^n` at `x`, with `2 ≤ n`, and a vector field `Y` on `M`
differentiable at `x`, the field `y ↦ df_y (Y y)` along `f` has a coordinate reading which is
differentiable at `x`. -/
theorem _root_.ContMDiffAt.mdifferentiableAt_sectionCoord_mfderiv_of_mdifferentiableAt
    [IsManifold I 1 M] [IsManifold J 2 N] {x : M}
    (hf : ContMDiffAt I J n f x) (hn : 2 ≤ n) {Y : Π y : M, TangentSpace I y}
    (hY : MDiffAt (T% Y) x) :
    MDifferentiableAt I 𝓘(𝕜, F)
      (sectionCoord 𝕜 (F := F) f (fun y ↦ mfderiv I J f y (Y y)) (f x)) x :=
  mdifferentiableAt_sectionCoord f (fun y ↦ mfderiv I J f y (Y y))
    (hf.mdifferentiableAt_totalSpace_mfderiv (γ := id) (V := Y) hn hY)
    (FiberBundle.mem_baseSet_trivializationAt F (TangentSpace J) (f x))

/-- For a map `f` which is `C^1` at `γ t` and `γ` continuous at `t`, near `t` the reading in the
chart at `f (γ t)` of the tangent field `p ↦ df_{γ p} (V p)` along `f ∘ γ` is the derivative of
the coordinate expression of `f` in the charts at `γ t` and `f (γ t)`, applied to the reading of
`V` in the chart at `γ t`. -/
theorem _root_.ContMDiffAt.sectionCoord_mfderiv_comp_eventuallyEq [I.Boundaryless]
    [IsManifold I 1 M] [IsManifold J 1 N] {t : P} (hf : ContMDiffAt I J 1 f (γ t))
    (hγ : ContinuousAt γ t) :
    sectionCoord 𝕜 (F := F) (f ∘ γ) (fun p ↦ mfderiv I J f (γ p) (V p)) (f (γ t)) =ᶠ[𝓝 t]
      fun p ↦ fderiv 𝕜 (writtenInExtChartAt I J (γ t) f) (extChartAt I (γ t) (γ p))
        (sectionCoord 𝕜 (F := E) γ V (γ t) p) := by
  have hfγ : ContinuousAt (f ∘ γ) t := hf.continuousAt.comp hγ
  filter_upwards [hγ.preimage_mem_nhds (extChartAt_source_mem_nhds (I := I) (γ t)),
    hfγ.preimage_mem_nhds (extChartAt_source_mem_nhds (I := J) (f (γ t))),
    hγ.eventually ((contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 hf)] with p hp hfp hfp'
  have hp₁ : γ p ∈ (trivializationAt E (TangentSpace I) (γ t)).baseSet := by
    rwa [TangentBundle.trivializationAt_baseSet, ← extChartAt_source I]
  have hfp₀ : f (γ p) ∈ (extChartAt J (f (γ t))).source := hfp
  have hfp₁ : f (γ p) ∈ (trivializationAt F (TangentSpace J) (f (γ t))).baseSet := by
    rwa [TangentBundle.trivializationAt_baseSet, ← extChartAt_source J]
  have hfd : MDifferentiableAt I J f (γ p) := hfp'.mdifferentiableAt one_ne_zero
  have hd : DifferentiableAt 𝕜 (writtenInExtChartAt I J (γ t) f) (extChartAt I (γ t) (γ p)) := by
    simpa only [writtenInExtChartAt, I.range_eq_univ, differentiableWithinAt_univ] using
      ((mdifferentiableAt_iff_of_mem_source (by rwa [← extChartAt_source I])
        (by rwa [← extChartAt_source J])).1 hfd).2
  have h := hfd.fderiv_writtenInExtChartAt_trivializationAt_snd (x₀ := γ t) hp
      (by rwa [← extChartAt_source J]) hd (V p)
  refine (sectionCoord_apply (𝕜 := 𝕜) (F := F) (f ∘ γ) _ (f (γ t)) p).trans ?_
  rw [sectionCoord_apply, Trivialization.continuousLinearMapAt_apply_of_mem _ _ hp₁, h]
  -- The fibre over `p` of the pullback along `f ∘ γ` is `T_(f (γ p)) N` by definition.
  exact Trivialization.continuousLinearMapAt_apply_of_mem _ _ hfp₁ _

end TauCeti.Manifold
