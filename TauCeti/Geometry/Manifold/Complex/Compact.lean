/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Complex
public import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions
public import Mathlib.Topology.Perfect

import Mathlib.Geometry.Manifold.MFDeriv.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Preferred
import TauCeti.Topology.Compactness.Compact

/-!
# Compact open sets and injective holomorphic maps

By the maximum modulus principle, a holomorphic map from a complex manifold to a complex normed
space is constant on every connected compact open subset
(`MDifferentiableOn.apply_eq_of_isPreconnected_isCompact_isOpen`). If the map is injective, such a
subset is therefore a single point, which is open. On a complex manifold without isolated points,
for instance one of positive dimension, this is impossible, so every compact open subset is empty.

In particular a nonempty compact complex manifold of positive dimension admits no injective
holomorphic map to a complex normed space, so it is not a complex submanifold of `ℂᴺ`. Applied to
the affine charts of projective space, this shows that a hyperplane section of a projective
variety meets each of its connected components of positive dimension.

On a compact connected complex manifold every holomorphic function is constant, so evaluation at a
point identifies the holomorphic functions `M → F` with `F`. For continuously differentiable maps
the preferred chart at each point is enough for the maximum modulus principle, so constancy holds
with no compatibility between the charts: `ContMDiff.exists_eq_const_of_compactSpace` does not
assume `IsManifold I 1 M`, unlike Mathlib's `MDifferentiable.exists_eq_const_of_compactSpace`.

## Main results

* `ContMDiffAt.norm_eventually_eq_of_isLocalMax`: the maximum modulus principle for a map that is
  complex `C^1` at a point, without `IsManifold`.
* `ContMDiff.exists_eq_const_of_compactSpace`: a complex `C^1` map on a compact connected space
  charted on a boundaryless model is constant, without `IsManifold`.
* `MDifferentiableOn.eq_empty_of_injOn_of_isCompact_of_isOpen`: a compact open set on which a
  holomorphic map is injective is empty, on a complex manifold without isolated points.
* `MDifferentiable.isEmpty_of_injective`: a compact complex manifold without isolated points with an
  injective holomorphic map to a complex normed space is empty.
* `TauCeti.holomorphicEquivOfCompactSpace`: on a compact connected complex manifold, the complex
  `C^∞` maps `M → F` are identified with `F` by evaluation.

## Formal sources

`ContMDiffAt.norm_eventually_eq_of_isLocalMax` adapts the statement and the proof of Mathlib's
`Complex.norm_eventually_eq_of_mdifferentiableAt_of_isLocalMax`, by Heather Macbeth, in
`Mathlib.Geometry.Manifold.Complex`: `C^1` regularity at the point replaces `IsManifold I 1 M`.
`ContMDiff.exists_eq_const_of_compactSpace` is the version of
`MDifferentiable.exists_eq_const_of_compactSpace`, from the same file, that follows from it.
-/

public section

open Filter Set
open scoped Manifold ContDiff Topology

section Charted

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℂ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {f : M → F}

/-- **Maximum modulus principle.** If `f` is complex `C^1` at `c` and `‖f z‖` has a local maximum
at `c`, then `‖f z‖` is constant near `c`. Only the preferred chart at `c` is used, so the charts
of `M` need not be compatible. -/
theorem ContMDiffAt.norm_eventually_eq_of_isLocalMax {c : M} (hf : ContMDiffAt I 𝓘(ℂ, F) 1 f c)
    (hc : IsLocalMax (norm ∘ f) c) : ∀ᶠ y in 𝓝 c, ‖f y‖ = ‖f c‖ := by
  have hsymm : map (extChartAt I c).symm (𝓝 (extChartAt I c c)) = 𝓝 c := by
    rw [← map_extChartAt_symm_nhdsWithin_range (I := I) c, I.range_eq_univ, nhdsWithin_univ]
  have hd : ∀ᶠ y in 𝓝 (extChartAt I c c), DifferentiableAt ℂ (f ∘ (extChartAt I c).symm) y :=
    (hf.contDiffAt_comp_extChartAt_symm.eventually (by simp)).mono fun y hy ↦
      hy.differentiableAt (by simp)
  rw [← hsymm, eventually_map]
  simpa using Complex.norm_eventually_eq_of_isLocalMax hd (hc.comp_extChartAt_symm (I := I))

/-- A complex `C^1` map from a compact connected space charted on a boundaryless model to a complex
normed space is constant. The charts of `M` need not be compatible. -/
theorem ContMDiff.exists_eq_const_of_compactSpace [CompactSpace M] [PreconnectedSpace M]
    (hf : ContMDiff I 𝓘(ℂ, F) 1 f) : ∃ v : F, f = Function.const M v := by
  rcases isEmpty_or_nonempty M with _ | ⟨⟨b⟩⟩
  · exact ⟨0, Subsingleton.elim _ _⟩
  -- The set where `‖f - f b‖` is maximal is closed and open, and `f - f b` vanishes at `b`.
  have hg : ContMDiff I 𝓘(ℂ, F) 1 fun x ↦ f x - f b := hf.sub contMDiff_const
  obtain ⟨c, -, hc⟩ := isCompact_univ.exists_isMaxOn ⟨b, mem_univ b⟩ hg.continuous.norm.continuousOn
  have hS : IsClopen {x | ‖f x - f b‖ = ‖f c - f b‖} := by
    refine ⟨isClosed_eq hg.continuous.norm continuous_const, isOpen_iff_mem_nhds.2 fun x hx ↦ ?_⟩
    exact ((hg x).norm_eventually_eq_of_isLocalMax (Eventually.of_forall fun y ↦
      (hc (mem_univ y)).trans_eq hx.symm)).mono fun y hy ↦ hy.trans hx
  have hu (x : M) : ‖f x - f b‖ = ‖f c - f b‖ := eq_univ_iff_forall.1 (hS.eq_univ ⟨c, rfl⟩) x
  refine ⟨f b, funext fun x ↦ sub_eq_zero.1 (norm_eq_zero.1 ((hu x).trans ?_))⟩
  rw [← hu b, sub_self, norm_zero]

end Charted

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℂ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] [PerfectSpace M]
  {f : M → F}

/-- **Compact open sets carry no injective holomorphic map.** On a complex manifold without
isolated points, a compact open set on which a holomorphic map to a complex normed space is
injective is empty. -/
theorem MDifferentiableOn.eq_empty_of_injOn_of_isCompact_of_isOpen {U : Set M}
    (hf : MDifferentiableOn I 𝓘(ℂ, F) f U) (hinj : InjOn f U) (hc : IsCompact U)
    (ho : IsOpen U) : U = ∅ := by
  refine eq_empty_iff_forall_notMem.2 fun a ha ↦ ?_
  have : LocallyConnectedSpace H := I.toHomeomorph.locallyConnectedSpace
  have : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace H M
  -- The connected component of `a` in `U` is open, compact and connected, so `f` is constant
  -- on it; injectivity makes it the open singleton `{a}`.
  set K := connectedComponentIn U a
  have hKo : IsOpen K := ho.connectedComponentIn
  have hKc : IsCompact K := hc.connectedComponentIn a
  have hK : K = {a} := by
    refine eq_singleton_iff_unique_mem.2 ⟨mem_connectedComponentIn ha, fun x hx ↦ hinj
      (connectedComponentIn_subset U a hx) ha ?_⟩
    exact (hf.mono (connectedComponentIn_subset U a)).apply_eq_of_isPreconnected_isCompact_isOpen
      isPreconnected_connectedComponentIn hKc hKo hx (mem_connectedComponentIn ha)
  exact not_isOpen_singleton a (hK ▸ hKo)

/-- **No compact complex submanifolds of a normed space.** A compact complex manifold without
isolated points which admits an injective holomorphic map to a complex normed space is empty. -/
theorem MDifferentiable.isEmpty_of_injective [CompactSpace M] (hf : MDifferentiable I 𝓘(ℂ, F) f)
    (hinj : Function.Injective f) : IsEmpty M :=
  univ_eq_empty_iff.1 <| hf.mdifferentiableOn.eq_empty_of_injOn_of_isCompact_of_isOpen
    hinj.injOn isCompact_univ isOpen_univ

namespace TauCeti

section CompactSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℂ E H) [I.Boundaryless]
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [CompactSpace M] [PreconnectedSpace M] [Nonempty M]

/-- **Holomorphic functions on a compact connected complex manifold are the constants.** The
complex `C^∞` maps `M → F` are constant, so evaluation at a point identifies them with `F`. -/
noncomputable def holomorphicEquivOfCompactSpace : C^∞⟮I, M; 𝓘(ℂ, F), F⟯ ≃ₗ[ℂ] F where
  toFun g := g (Classical.arbitrary M)
  invFun c := ⟨fun _ ↦ c, contMDiff_const⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv g := ContMDiffMap.ext fun x ↦
    MDifferentiable.apply_eq_of_compactSpace (g.contMDiff.mdifferentiable (by simp)) _ _
  right_inv _ := rfl

variable {I M}

/-- The constant corresponding to a holomorphic function is its value at any point. This is not a
`simp` lemma, since the point `x` is free on the right. -/
theorem holomorphicEquivOfCompactSpace_apply (g : C^∞⟮I, M; 𝓘(ℂ, F), F⟯) (x : M) :
    holomorphicEquivOfCompactSpace I M g = g x :=
  MDifferentiable.apply_eq_of_compactSpace (g.contMDiff.mdifferentiable (by simp)) _ _

/-- The holomorphic function corresponding to a vector `c` is the constant function `c`. -/
@[simp]
theorem holomorphicEquivOfCompactSpace_symm_apply (c : F) (x : M) :
    (holomorphicEquivOfCompactSpace I M).symm c x = c :=
  (rfl)

end CompactSpace

end TauCeti
