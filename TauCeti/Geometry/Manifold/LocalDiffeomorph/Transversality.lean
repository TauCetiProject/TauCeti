/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Topology.Sets.Opens
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset

/-!
# Transversality under local diffeomorphisms

Two maps `h : X → N` and `g : Z → N` meeting at `h x = g z` are transverse there when the images
of their differentials span the tangent space at the common value. Following both maps by a local
diffeomorphism `Φ` of `N` at the common value does not change this
(`IsLocalDiffeomorphAt.sup_range_mfderiv_comp_eq_top_iff`), nor does restricting `g` to an open
subset of `Z` (`IsLocalDiffeomorphAt.sup_range_mfderiv_comp_subtypeVal_eq_top_iff`).
-/

public section

open Set TopologicalSpace
open scoped Manifold ContDiff

namespace TauCeti

variable {EX HX X EZ HZ Z EN HN N EP HP P : Type*}
  [NormedAddCommGroup EX] [NormedSpace ℝ EX] [TopologicalSpace HX]
  [NormedAddCommGroup EZ] [NormedSpace ℝ EZ] [TopologicalSpace HZ]
  [NormedAddCommGroup EN] [NormedSpace ℝ EN] [TopologicalSpace HN]
  [NormedAddCommGroup EP] [NormedSpace ℝ EP] [TopologicalSpace HP]
  {IX : ModelWithCorners ℝ EX HX} {IZ : ModelWithCorners ℝ EZ HZ}
  {IN : ModelWithCorners ℝ EN HN} {IP : ModelWithCorners ℝ EP HP}
  [TopologicalSpace X] [ChartedSpace HX X] [TopologicalSpace Z] [ChartedSpace HZ Z]
  [TopologicalSpace N] [ChartedSpace HN N] [TopologicalSpace P] [ChartedSpace HP P]

/-- Following both maps by a local diffeomorphism at their common value does not change
transversality. -/
theorem _root_.IsLocalDiffeomorphAt.sup_range_mfderiv_comp_eq_top_iff {Φ : N → P} {h : X → N}
    {g : Z → N} {x : X} {z : Z} (hz : h x = g z) (hΦ : IsLocalDiffeomorphAt IN IP ∞ Φ (h x))
    (hh : MDifferentiableAt IX IN h x) (hg : MDifferentiableAt IZ IN g z) :
    (mfderiv IX IP (Φ ∘ h) x).range ⊔
        (((tangentSpaceCast IP (Φ (g z)) (Φ (h x))).toContinuousLinearMap).comp
          (mfderiv IZ IP (Φ ∘ g) z)).range = ⊤ ↔
      (mfderiv IX IN h x).range ⊔
        (((tangentSpaceCast IN (g z) (h x)).toContinuousLinearMap).comp
          (mfderiv IZ IN g z)).range = ⊤ := by
  have hΦ' : IsLocalDiffeomorphAt IN IP ∞ Φ (g z) := hz ▸ hΦ
  rw [mfderiv_comp x (hΦ.mdifferentiableAt (by simp)) hh,
    mfderiv_comp z (hΦ'.mdifferentiableAt (by simp)) hg]
  -- Over the common value, the casts are identities and both differentials of `Φ` agree.
  have key : ∀ y y' : N, y' = y → ∀ A : TangentSpace IZ z →L[ℝ] TangentSpace IN y',
      ((tangentSpaceCast IP (Φ y') (Φ y)).toContinuousLinearMap).comp
          ((mfderiv IN IP Φ y').comp A) =
        (mfderiv IN IP Φ y).comp (((tangentSpaceCast IN y' y).toContinuousLinearMap).comp A) := by
    rintro y _ rfl A
    -- `tangentSpaceCast` between a point and itself is the identity by definition.
    rfl
  rw [key _ _ hz.symm, ContinuousLinearMap.toLinearMap_comp, ContinuousLinearMap.toLinearMap_comp,
    LinearMap.range_comp, LinearMap.range_comp, ← Submodule.map_sup,
    ← hΦ.mfderivToContinuousLinearEquiv_coe (by simp)]
  exact Submodule.map_eq_top_iff (e := (hΦ.mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv)

/-- Transversality to `Φ ∘ g` restricted to an open subset `u` of `Z`, at a point of `u`, is
transversality to `g`, when `Φ` is a local diffeomorphism at the common value. -/
theorem _root_.IsLocalDiffeomorphAt.sup_range_mfderiv_comp_subtypeVal_eq_top_iff {Φ : N → P}
    {h : X → N} {g : Z → N} {u : Opens Z} {x : X} {z : u} (hz : h x = g z)
    (hΦ : IsLocalDiffeomorphAt IN IP ∞ Φ (h x)) (hh : MDifferentiableAt IX IN h x)
    (hg : MDifferentiableAt IZ IN g z) :
    (mfderiv IX IP (Φ ∘ h) x).range ⊔
        (((tangentSpaceCast IP (Φ (g z)) (Φ (h x))).toContinuousLinearMap).comp
          (mfderiv IZ IP (Φ ∘ g ∘ Subtype.val) z)).range = ⊤ ↔
      (mfderiv IX IN h x).range ⊔
        (((tangentSpaceCast IN (g z) (h x)).toContinuousLinearMap).comp
          (mfderiv IZ IN g z)).range = ⊤ := by
  rw [← IsLocalDiffeomorphAt.sup_range_mfderiv_comp_eq_top_iff hz hΦ hh hg]
  have hval : IsLocalDiffeomorphAt IZ IZ ∞ (Subtype.val : u → Z) z :=
    isLocalDiffeomorph_subtype_val z
  rw [show Φ ∘ g ∘ Subtype.val = (Φ ∘ g) ∘ (Subtype.val : u → Z) from rfl,
    hval.mfderiv_comp (by simp), ← ContinuousLinearMap.comp_assoc,
    ContinuousLinearMap.toLinearMap_comp (_ : TangentSpace IZ (z : Z) →L[ℝ] _),
    LinearMap.range_comp_of_range_eq_top]
  exact LinearMap.range_eq_top.mpr (hval.isInvertible_mfderiv (by simp)).surjective

end TauCeti
