/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Laplacian.Sobolev
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic

import Mathlib.Analysis.Normed.Module.Connected

/-!
# Checks for the Laplacian on Sobolev functions on the round two-sphere

Let `S² ⊂ ℝ³` be the unit sphere with its round metric (`TauCeti.instRiemannianBundleSphere`), a
compact connected surface without boundary, and `Δ⁺ = -div grad` its nonnegative Laplacian on the
Sobolev spaces `H^t(S²)` of every real order (`TauCeti.Manifold.sobolevLaplacian`).

* **Nonnegativity.** For `s > 1`, the energy `∫ u Δ⁺u dV` of `u ∈ H^(s + 2)(S²)` is nonnegative
  (`sobolevIntegralL_sobolevInnerL_sobolevLaplacian_self_nonneg_sphere`); for smooth `u` it is
  `‖du‖²_{L²}`.
* **The kernel.** A solution of `Δ⁺u = 0` in `H^r(S²)`, of any real order `r`, is a constant
  function (`exists_ofContMDiffSection_eq_and_forall_eq_of_sobolevLaplacian_eq_zero_sphere`).
* **Invertibility on functions of mean zero.** For `f ∈ H^t(S²)` with `∫ f dV = 0` there is
  exactly one `u ∈ H^(t + 2)(S²)` with `∫ u dV = 0` and `Δ⁺u = f`
  (`existsUnique_sobolevLaplacian_eq_sphere`).

## References

* M. E. Taylor, *Partial Differential Equations I*, 2nd ed., Springer, 2011, Chapter 5, §1
  (the Laplace operator on a compact manifold).
-/

public section

open Bundle Metric Module
open scoped Manifold ContDiff

noncomputable section

namespace TauCeti.Manifold

local notation "S²" => sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

local instance instFactFinrankEuclideanSpaceFinThree :
    Fact (finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
  ⟨by simp⟩

local instance instIsManifoldSphereTwo : IsManifold 𝓘(ℝ, CoordinateSpace 2) ∞ S² :=
  IsManifold.of_le (n := ω) le_top

local instance instIsContMDiffRiemannianBundleSphereTwo :
    IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace 2) ∞ (CoordinateSpace 2)
      (fun x : S² ↦ TangentSpace 𝓘(ℝ, CoordinateSpace 2) x) :=
  IsContMDiffRiemannianBundle.of_le (n := ω) le_top

local instance instPreconnectedSpaceSphereTwo : PreconnectedSpace S² :=
  Subtype.preconnectedSpace (isConnected_sphere (by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    exact_mod_cast (by norm_num : 1 < 3)) 0 zero_le_one).isPreconnected

variable {κ : Type*} [Fintype κ]
  {A : SquareChartPartition κ 𝓘(ℝ, CoordinateSpace 2) (ℝ →L[ℝ] ℝ)
    (fun x : S² ↦ Trivial S² ℝ x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace 2) S² x)}
  {r s t : ℝ}

/-- **The energy is nonnegative on the round two-sphere**: `0 ≤ ∫ u Δ⁺u dV` for
`u ∈ H^(s + 2)(S²)`, `s > 1`. -/
theorem sobolevIntegralL_sobolevInnerL_sobolevLaplacian_self_nonneg_sphere (hs : 1 < s)
    (u : A.sobolevSpace (s + 2)) :
    0 ≤ A.sobolevIntegralL s (A.sobolevInnerL A
      (by rw [finrank_euclideanSpace_fin, Nat.cast_ofNat]; linarith)
      (A.inclusion (by linarith) u) (sobolevLaplacian A le_rfl u)) :=
  sobolevIntegralL_sobolevInnerL_sobolevLaplacian_self_nonneg _ u

/-- **Harmonic functions on the round two-sphere are constant**: a solution of `Δ⁺u = 0` in
`H^r(S²)`, for any real `r`, is a smooth function `v` with `v x = v y` for all `x` and `y`. -/
theorem exists_ofContMDiffSection_eq_and_forall_eq_of_sobolevLaplacian_eq_zero_sphere
    (h : t + 2 ≤ r) {u : A.sobolevSpace r} (hu : sobolevLaplacian A h u = 0) :
    ∃ v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace 2); ℝ, Trivial S² ℝ⟯,
      A.ofContMDiffSection r v = u ∧ ∀ x y, v x = v y :=
  exists_ofContMDiffSection_eq_and_forall_eq_of_sobolevLaplacian_eq_zero h hu

/-- **The Laplacian of the round two-sphere is invertible on functions of mean zero**: for
`f ∈ H^t(S²)` with `∫ f dV = 0` there is exactly one `u ∈ H^(t + 2)(S²)` with `∫ u dV = 0` and
`Δ⁺u = f`, for every real `t`. -/
theorem existsUnique_sobolevLaplacian_eq_sphere {f : A.sobolevSpace t}
    (hf : A.sobolevIntegralL t f = 0) :
    ∃! u : A.sobolevSpace (t + 2),
      A.sobolevIntegralL (t + 2) u = 0 ∧ sobolevLaplacian A le_rfl u = f :=
  existsUnique_sobolevLaplacian_eq rfl hf

end TauCeti.Manifold
