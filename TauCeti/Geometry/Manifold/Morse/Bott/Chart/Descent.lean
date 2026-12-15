/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Bott.Chart.Basic
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Morse–Bott charts descend along local diffeomorphisms

Let `p : N → M` be a smooth map which is a local diffeomorphism at `z`, and `f` a function on `M`.
A Morse–Bott chart `φ` of `f ∘ p` at `z` (`TauCeti.MorseBottChart`) gives the Morse–Bott chart
`L ∘ φ ∘ σ` of `f` at `p z` (`TauCeti.MorseBottChart.descend`), for a local inverse `σ` of `p` near
`p z` and the isomorphism `L = dp_z` between the model spaces of `N` and `M`. It has the weights of
`φ`, and its coordinates are those of `φ` read through `L⁻¹`. A vector field on `M` which is
`p`-related, on the image of `σ`, to a field linear in `φ` is linear in the descended chart
(`TauCeti.MorseBottChart.coord_mfderiv_descend`), since `σ` carries the one field to the other.

The model spaces of `N` and `M` may differ, as for the projection of a torus onto a Klein bottle
whose charts take values in different normed spaces.

## Main declarations

* `TauCeti.MorseBottChart.descend`: the Morse–Bott chart of `f` at `p z` induced by a Morse–Bott
  chart of `f ∘ p` at `z`.
* `TauCeti.MorseBottChart.coord_mfderiv_descend`: a vector field `p`-related to a field linear in a
  Morse–Bott chart is linear in the descended chart.
-/

public section

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff

namespace TauCeti

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] {N : Type*} [TopologicalSpace N] [ChartedSpace E' N]
  [IsManifold 𝓘(ℝ, E') ∞ N] {p : N → M} {f : M → ℝ}

namespace MorseBottChart

variable {z : N} (hp : IsLocalDiffeomorphAt 𝓘(ℝ, E') 𝓘(ℝ, E) ∞ p z)
  (φ : MorseBottChart E' (f ∘ p) z)

/-- The isomorphism `dp_z` between the model spaces of `N` and `M`. -/
private abbrev descendEquiv : E' ≃L[ℝ] E :=
  hp.mfderivToContinuousLinearEquiv (by simp)

/-- The chart `L ∘ φ ∘ σ`, for a local inverse `σ` of `p` at `p z` and `L = dp_z`, as a partial
diffeomorphism. -/
private def descendPartialDiffeomorph : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) M E ∞ :=
  (hp.localInverse.trans (φ.toChart.toPartialDiffeomorph φ.mem_maximalAtlas)).trans
    ((descendEquiv hp).toPartialDiffeomorph)

/-- **The descended Morse–Bott chart.** For a local diffeomorphism `p` at `z` and a Morse–Bott chart
`φ` of `f ∘ p` at `z`, the chart `L ∘ φ ∘ σ` of `M` at `p z`, for a local inverse `σ` of `p` near
`p z` and the isomorphism `L = dp_z` of model spaces, is a Morse–Bott chart of `f` at `p z`, with
the weights of `φ` and the coordinates of `φ` read through `L⁻¹`. -/
def descend : MorseBottChart E f (p z) where
  toChart := (descendPartialDiffeomorph hp φ).toOpenPartialHomeomorph
  mem_maximalAtlas := OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _
    (descendPartialDiffeomorph hp φ).contMDiffOn (descendPartialDiffeomorph hp φ).symm.contMDiffOn
  mem_source := by
    have h := hp.localInverse_left_inv hp.localInverse_mem_target
    simp [descendPartialDiffeomorph, hp.localInverse_mem_source, h]
  apply_self := by
    have h := hp.localInverse_left_inv hp.localInverse_mem_target
    simp [descendPartialDiffeomorph, h]
  coord := (descendEquiv hp).symm.toLinearEquiv ≪≫ₗ φ.coord ≪≫ₗ
    LinearEquiv.funCongrLeft ℝ ℝ (finCongr (descendEquiv hp).toLinearEquiv.finrank_eq.symm)
  weight i := φ.weight (finCongr (descendEquiv hp).toLinearEquiv.finrank_eq.symm i)
  weight_eq_neg_one_or_eq_zero_or_eq_one i := φ.weight_eq_neg_one_or_eq_zero_or_eq_one _
  eq_quadratic y hy := by
    have hy' : y ∈ hp.localInverse.source ∧ hp.localInverse y ∈ φ.toChart.source := by
      simpa [descendPartialDiffeomorph] using hy
    rw [← hp.localInverse_right_inv hy'.1]
    refine (φ.eq_quadratic _ hy'.2).trans ?_
    simp only [comp_apply, hp.localInverse_right_inv hy'.1]
    congr 2
    refine (Equiv.sum_comp (finCongr (descendEquiv hp).toLinearEquiv.finrank_eq.symm) _).symm.trans
      ?_
    simp [descendPartialDiffeomorph]

omit [IsManifold 𝓘(ℝ, E') ∞ N] in
/-- The descended chart is `L ∘ φ ∘ σ`. -/
@[simp]
theorem descend_toChart_apply (y : M) :
    (φ.descend hp).toChart y =
      hp.mfderivToContinuousLinearEquiv (by simp) (φ.toChart (hp.localInverse y)) := by
  simp [descend, descendPartialDiffeomorph]
  -- The isomorphism used to build the chart is `dp_z`, by definition.
  rfl

omit [IsManifold 𝓘(ℝ, E') ∞ N] in
/-- A point lies in the source of the descended chart exactly when it lies in the source of the
local inverse `σ` and `σ` carries it into the source of `φ`. -/
@[simp]
theorem mem_descend_source {y : M} :
    y ∈ (φ.descend hp).toChart.source ↔
      y ∈ hp.localInverse.source ∧ hp.localInverse y ∈ φ.toChart.source := by
  simp [descend, descendPartialDiffeomorph]

omit [IsManifold 𝓘(ℝ, E') ∞ N] in
/-- The coordinates of the descended chart are those of `φ`, read through `L⁻¹`. -/
@[simp]
theorem descend_coord_apply (v : E) (i : Fin (Module.finrank ℝ E)) :
    (φ.descend hp).coord v i =
      φ.coord ((hp.mfderivToContinuousLinearEquiv (by simp)).symm v)
        (finCongr (hp.mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv.finrank_eq.symm
          i) :=
  (rfl)

omit [IsManifold 𝓘(ℝ, E') ∞ N] in
/-- The weights of the descended chart are those of `φ`. -/
@[simp]
theorem descend_weight_apply (i : Fin (Module.finrank ℝ E)) :
    (φ.descend hp).weight i =
      φ.weight
        (finCongr (hp.mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv.finrank_eq.symm
          i) :=
  (rfl)

section Related

variable {X : (y : M) → TangentSpace 𝓘(ℝ, E) y} {Y : (z : N) → TangentSpace 𝓘(ℝ, E') z}

omit [IsManifold 𝓘(ℝ, E') ∞ N] in
/-- **Linear fields descend.** If the vector field `Y` is linear in the Morse–Bott chart `φ` of
`f ∘ p` at `z`, with the weights of `φ`, then a vector field `X` which is `p`-related to `Y` on the
image of the local inverse of `p` is linear in the descended chart `φ.descend` of `f` at `p z`: the
local inverse of `p` carries `X` to `Y`. -/
theorem coord_mfderiv_descend
    (hXY : ∀ w ∈ hp.localInverse.target, mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E) p w (Y w) = X (p w))
    (hφ : ∀ w ∈ φ.toChart.source, φ.coord (mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E') φ.toChart w (Y w)) =
      fun i ↦ -(φ.weight i * φ.coord (φ.toChart w) i))
    {y : M} (hy : y ∈ (φ.descend hp).toChart.source) :
    (φ.descend hp).coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ.descend hp).toChart y (X y)) =
      fun i ↦ -((φ.descend hp).weight i *
        (φ.descend hp).coord ((φ.descend hp).toChart y) i) := by
  set σ := hp.localInverse
  set L : E' ≃L[ℝ] E := hp.mfderivToContinuousLinearEquiv (by simp)
  obtain ⟨hyσ, hyφ⟩ := (φ.mem_descend_source hp).1 hy
  have hpσ : p (σ y) = y := hp.localInverse_right_inv hyσ
  have hσt : σ y ∈ σ.target := σ.map_source hyσ
  -- The descended chart composed with `p` is `L ∘ φ` near `σ y`.
  have heq : (φ.descend hp).toChart ∘ p =ᶠ[𝓝 (σ y)] L ∘ φ.toChart := by
    filter_upwards [σ.open_target.mem_nhds hσt] with w hw
    simp only [comp_apply, MorseBottChart.descend_toChart_apply, L,
      hp.localInverse_left_inv hw]
    -- The isomorphism used to build the descended chart is `L`, by definition.
    rfl
  have hψ : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (φ.descend hp).toChart (p (σ y)) := by
    rw [hpσ]
    exact (φ.descend hp).mdifferentiableAt_toChart hy
  have hφd : HasMFDerivAt 𝓘(ℝ, E') 𝓘(ℝ, E) (L ∘ φ.toChart) (σ y)
      ((L : E' →L[ℝ] E).comp (mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E') φ.toChart (σ y))) :=
    L.hasFDerivAt.hasMFDerivAt.comp (σ y) (φ.mdifferentiableAt_toChart hyφ).hasMFDerivAt
  -- On the target of `σ`, `p` agrees with the smooth inverse of `σ`.
  have hpd : MDifferentiableAt 𝓘(ℝ, E') 𝓘(ℝ, E) p (σ y) :=
    ((σ.symm.contMDiffOn.contMDiffAt (σ.open_target.mem_nhds hσt)).mdifferentiableAt
      (by simp)).congr_of_eventuallyEq
      (eventuallyEq_of_mem (σ.open_target.mem_nhds hσt) hp.eqOn_localInverse_symm)
  -- Differentiating `ψ ∘ p = L ∘ φ` at `σ y` and applying it to `Y (σ y)`, which `dp` carries to
  -- `X y`: the descended chart reads `X y` as `L` applied to `φ`'s reading of `Y (σ y)`.
  have hkey : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ.descend hp).toChart (p (σ y)) (X (p (σ y))) =
      L (mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E') φ.toChart (σ y) (Y (σ y))) := by
    rw [← hXY _ hσt]
    exact DFunLike.congr_fun ((mfderiv_comp (σ y) hψ hpd).symm.trans
      (heq.mfderiv_eq.trans hφd.mfderiv)) (Y (σ y))
  rw [hpσ] at hkey
  rw [hkey]
  funext i
  -- The coordinates of the descended chart are those of `φ` read through `L⁻¹`.
  rw [descend_coord_apply, descend_weight_apply, descend_coord_apply, descend_toChart_apply]
  have h := congrFun (hφ _ hyφ) (finCongr L.toLinearEquiv.finrank_eq.symm i)
  rwa [← L.symm_apply_apply (mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E') φ.toChart (σ y) (Y (σ y))),
    ← L.symm_apply_apply (φ.toChart (σ y))] at h

end Related

end MorseBottChart

end TauCeti
