/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Complex.Analytic
public import TauCeti.Geometry.Manifold.Complex.SquaredDistance
public import TauCeti.Geometry.Manifold.Complex.Stein.Basic
public import TauCeti.Geometry.Manifold.Immersion.Compact

/-!
# Holomorphic immersions and potentials near compact sets in Stein manifolds

Every compact subset of a finite-dimensional Stein manifold admits finitely many global
holomorphic functions with jointly injective differential on a neighbourhood of the compact
set. We package the functions as a map to a finite-dimensional complex Euclidean space.
Its squared norm is globally smooth and nonnegative, has positive semidefinite Levi form
everywhere, and is strictly plurisubharmonic near the compact set. These finite families
supply the positive Levi forms used in constructing
strictly plurisubharmonic exhaustions by convergent sums of squared moduli.

No properness of the finite map or of its squared norm is asserted.

## References

* L. Hörmander, *An Introduction to Complex Analysis in Several Variables*, 3rd ed., §5.1.
-/

public section

open Filter Function Module Topology
open scoped ContDiff Manifold

namespace TauCeti

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ, E) 1 M] [IsSteinManifold 𝓘(ℂ, E) M]

/-- A compact set in a Stein manifold has a neighbourhood on which one finite tuple of
global holomorphic functions has jointly injective differential. -/
theorem _root_.IsCompact.exists_contMDiff_injective_mvfderiv_near_of_isSteinManifold
    {K : Set M} (hK : IsCompact K) :
    ∃ (n : ℕ) (f : M → EuclideanSpace ℂ (Fin n)),
      ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, EuclideanSpace ℂ (Fin n)) ω f ∧
        ∀ᶠ x in 𝓝ˢ K, Injective (mvfderiv 𝓘(ℂ, E) f x) := by
  obtain ⟨m, g, hg, hginj⟩ := hK.exists_contMDiff_injective_mvfderiv_near
    (F := E) (n := ω) (by simp) fun x _ ↦ by
      obtain ⟨f, hf, hfinj⟩ :=
        IsSteinManifold.exists_mdifferentiable_injective_mfderiv (I := 𝓘(ℂ, E)) x
      exact ⟨f, hf.contMDiff, injective_mvfderiv_iff.mpr hfinj⟩
  let V := Fin m → E
  let e : V ≃L[ℂ] EuclideanSpace ℂ (Fin (finrank ℂ V)) :=
    ContinuousLinearEquiv.ofFinrankEq finrank_euclideanSpace_fin.symm
  refine ⟨_, e ∘ g, e.contDiff.contMDiff.comp hg, ?_⟩
  filter_upwards [hginj] with x hx
  intro v w hvw
  rw [e.mvfderiv_comp_apply, e.mvfderiv_comp_apply] at hvw
  exact hx (e.injective hvw)

/-- Every compact subset of a Stein manifold has a globally defined smooth nonnegative
potential with positive semidefinite Levi form everywhere, strictly plurisubharmonic on a
neighbourhood of that compact set. The potential is the squared norm of a finite tuple of
global holomorphic functions. -/
theorem _root_.IsCompact.exists_contMDiff_nonneg_strictlyPlurisubharmonic_near_of_isSteinManifold
    {K : Set M} (hK : IsCompact K) :
    ∃ q : M → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ q ∧ (∀ x, 0 ≤ q x) ∧
      (∀ x v, 0 ≤ (manifoldLeviForm E q x v v).re) ∧
      ∀ᶠ x in 𝓝ˢ K, IsManifoldStrictlyPlurisubharmonicAt E q x := by
  obtain ⟨n, f, hf, hfinj⟩ :=
    hK.exists_contMDiff_injective_mvfderiv_near_of_isSteinManifold (E := E)
  have hfR : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℂ (Fin n)) ∞ f := by
    simpa using (hf.of_le (m := ∞) le_top).restrictScalars ℝ
  refine ⟨fun x ↦ ‖f x‖ ^ 2, (contDiff_norm_sq ℂ).contMDiff.comp hfR,
    fun x ↦ sq_nonneg _, ?_, ?_⟩
  · intro x v
    have h := re_manifoldLeviForm_norm_sq_sub_comp_apply_self
      (x := x) (a := 0) (hf.contMDiffAt.of_le (by simp)) v
    simp only [sub_zero] at h
    rw [h]
    exact sq_nonneg _
  · filter_upwards [hfinj] with x hx
    simpa only [sub_zero] using
      (isManifoldStrictlyPlurisubharmonicAt_norm_sq_sub_comp_iff
        (a := 0) (hf.contMDiffAt.of_le (by simp))).mpr hx

end TauCeti
