/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import TauCeti.Analysis.InnerProductSpace.LeastSquares.Basic

/-!
# Pivot projections for Galerkin approximation

`TauCeti.PDE.IsPivotProjection` characterizes orthogonal projection onto the image of a trial
subspace. Using Mathlib's `Submodule.starProjection`, `TauCeti.PDE.existsUnique_isPivotProjection`
gives existence and uniqueness when the pivot map is injective on the trial subspace and its image
admits orthogonal projection (in particular for finite-dimensional trial subspaces).
`TauCeti.PDE.norm_le_of_isPivotProjection` bounds the projected norm by the norm of the data,
`TauCeti.PDE.IsPivotProjection.norm_sub_le_norm_sub` is the best approximation property, and
`TauCeti.PDE.IsPivotProjection.norm_inner_defect_le` bounds the pairing of the pivot defect with
an operator whose discrete counterpart maps into the image of the trial subspace.
-/

public section

namespace TauCeti.PDE

variable {𝕜 V H : Type*} [RCLike 𝕜] [AddCommMonoid V] [Module 𝕜 V]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- A pivot projection `p` of `g` belongs to the trial subspace `S` and matches the inner
products of `g` against all test vectors in `ι(S)`. This is the `L²` projection of Thomée,
*Galerkin Finite Element Methods for Parabolic Problems*, p. 40, in the case of the
inclusion into `L²`. -/
structure IsPivotProjection (ι : V →ₗ[𝕜] H) (S : Submodule 𝕜 V) (g : H) (p : V) : Prop where
  /-- The projected point belongs to the trial subspace. -/
  mem : p ∈ S
  /-- The residual is orthogonal to the image of every test vector. -/
  inner_eq {χ : V} (hχ : χ ∈ S) : inner 𝕜 (ι p) (ι χ) = inner 𝕜 g (ι χ)

/-- A pivot projection is exactly a point of `S` whose image is the orthogonal projection
of the data onto the image of `S`. -/
theorem isPivotProjection_iff {ι : V →ₗ[𝕜] H} {S : Submodule 𝕜 V} {g : H} {p : V}
    [(S.map ι).HasOrthogonalProjection] :
    IsPivotProjection ι S g p ↔ p ∈ S ∧ ι p = (S.map ι).starProjection g := by
  constructor
  · intro hp
    refine ⟨hp.mem, ((S.map ι).eq_starProjection_of_mem_of_inner_eq_zero
      (Submodule.mem_map_of_mem hp.mem) ?_).symm⟩
    rintro _ ⟨χ, hχ, rfl⟩
    rw [inner_sub_left, sub_eq_zero]
    exact (hp.inner_eq hχ).symm
  · rintro ⟨hp, hproj⟩
    refine ⟨hp, ?_⟩
    intro χ hχ
    have hzero : inner 𝕜 (g - (S.map ι).starProjection g) (ι χ) = 0 :=
      (S.map ι).starProjection_inner_eq_zero g (ι χ) (Submodule.mem_map_of_mem hχ)
    rw [inner_sub_left, sub_eq_zero] at hzero
    rw [hproj]
    exact hzero.symm

/-- If `ι` is injective on `S` and `S.map ι` admits orthogonal projection, then every `g`
has a unique pivot projection onto `S`. -/
theorem existsUnique_isPivotProjection {ι : V →ₗ[𝕜] H} {S : Submodule 𝕜 V}
    [(S.map ι).HasOrthogonalProjection] (hι : Set.InjOn ι S) (g : H) :
    ∃! p, IsPivotProjection ι S g p := by
  obtain ⟨p, hp, hproj⟩ := Submodule.mem_map.mp ((S.map ι).starProjection_apply_mem g)
  have hpivot : IsPivotProjection ι S g p :=
    isPivotProjection_iff.mpr ⟨hp, hproj⟩
  refine ⟨p, hpivot, fun q hq ↦ hι hq.mem hp ?_⟩
  exact (isPivotProjection_iff.mp hq).2.trans hproj.symm

/-- A pivot projection `p` of `g` has `‖ι p‖ ≤ ‖g‖`, without any injectivity or
finite-dimensionality assumption. -/
theorem norm_le_of_isPivotProjection {ι : V →ₗ[𝕜] H} {S : Submodule 𝕜 V} {g : H} {p : V}
    (hp : IsPivotProjection ι S g p) : ‖ι p‖ ≤ ‖g‖ := by
  have hzero : inner 𝕜 (g - ι p) (ι p) = 0 := by
    rw [inner_sub_left, sub_eq_zero]
    exact (hp.inner_eq hp.mem).symm
  have hsq : ‖g‖ * ‖g‖ = ‖g - ι p‖ * ‖g - ι p‖ + ‖ι p‖ * ‖ι p‖ := by
    simpa only [sub_add_cancel] using
      norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (g - ι p) (ι p) hzero
  apply (mul_self_le_mul_self_iff (norm_nonneg _) (norm_nonneg _)).mpr
  rw [hsq]
  exact le_add_of_nonneg_left (mul_self_nonneg _)

/-- **The pivot projection is a best approximation**: its image is at least as close to `g` as the
image of every other vector of the trial space. -/
theorem IsPivotProjection.norm_sub_le_norm_sub {ι : V →ₗ[𝕜] H} {S : Submodule 𝕜 V} {g : H} {p : V}
    (hp : IsPivotProjection ι S g p) {χ : V} (hχ : χ ∈ S) : ‖ι p - g‖ ≤ ‖ι χ - g‖ := by
  have hmin : (ι.domRestrict S).IsLeastSquares g ⟨p, hp.mem⟩ := by
    rw [LinearMap.isLeastSquares_iff_sub_mem_orthogonal_range, Submodule.mem_orthogonal']
    rintro _ ⟨χ, rfl⟩
    simp only [LinearMap.domRestrict_apply, inner_sub_left, hp.inner_eq χ.property, sub_self]
  simpa only [LinearMap.domRestrict_apply, norm_sub_rev g] using
    LinearMap.isLeastSquares_def.1 hmin ⟨χ, hχ⟩

/-- If `Th u` lies in the pivot image of the trial space, pairing `T u` with the pivot
defect of `g` is bounded by the operator difference `T - Th`. -/
theorem IsPivotProjection.norm_inner_defect_le {ι : V →ₗ[𝕜] H} {S : Submodule 𝕜 V} {g : H}
    {p : V} (hp : IsPivotProjection ι S g p) {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace 𝕜 E] (T Th : E →L[𝕜] H) {u : E}
    (horth : ∃ z ∈ S, Th u = ι z) :
    ‖inner 𝕜 (T u) (ι p - g)‖ ≤ ‖T - Th‖ * ‖u‖ * (2 * ‖g‖) := by
  obtain ⟨z, hz, hzEq⟩ := horth
  have he : inner 𝕜 (Th u) (ι p - g) = 0 := by
    rw [hzEq, inner_eq_zero_symm, inner_sub_left, hp.inner_eq hz, sub_self]
  have hn : ‖ι p - g‖ ≤ 2 * ‖g‖ := by
    rw [two_mul]
    exact (norm_sub_le _ _).trans (add_le_add_left (norm_le_of_isPivotProjection hp) _)
  rw [← sub_zero (inner 𝕜 (T u) (ι p - g)), ← he, ← inner_sub_left, ← sub_apply]
  exact (norm_inner_le_norm _ _).trans
    (mul_le_mul ((T - Th).le_opNorm _) hn (norm_nonneg _) (by positivity))

end TauCeti.PDE
