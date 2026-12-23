/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.Geometry.Manifold.Riemannian.Immersion.Cylinder
public import TauCeti.Geometry.Manifold.Riemannian.Immersion.KConvex

/-!
# Examples: `k`-convexity of hyperplanes, the unit sphere and the unit cylinder

For hypersurfaces of a Euclidean space, with a chosen unit normal:

* an affine map, for instance an affine hyperplane, has all principal curvatures `0`, so it is not
  `k`-convex for any `k` and any direction (`TauCeti.not_isImmersionKConvexAt_affine`);
* the unit sphere `Sⁿ`, `n ≥ 1`, has all principal curvatures `1` for the inward normal `-x`, so
  it is `k`-convex for every `k ≠ 0` (`TauCeti.isImmersionKConvexAt_subtypeVal_sphere_neg`), and
  for `k ≤ n` it is `β`-uniformly `k`-convex exactly when `β ≤ k / n`
  (`TauCeti.isImmersionUniformlyKConvexAt_subtypeVal_sphere_neg_iff`). For the outward normal `x`
  it is not `k`-convex for any `k` (`TauCeti.not_isImmersionKConvexAt_subtypeVal_sphere_self`):
  the sign of the normal matters;
* the unit cylinder in `ℝ³` has principal curvatures `1, 0` for the inward normal, so it is
  `k`-convex exactly for `k ≥ 2` (`TauCeti.CylinderCheck.isImmersionKConvexAt_cyl_neg_iff`): it is
  mean convex and not strictly convex. For the outward normal it is not `k`-convex for any `k`
  (`TauCeti.CylinderCheck.not_isImmersionKConvexAt_cyl`).
-/

public section

noncomputable section

open Bundle CovariantDerivative Manifold Metric Module
open scoped InnerProductSpace Manifold ContDiff

namespace TauCeti

/-- **Affine maps are not `k`-convex** at any point, for any `k` and any direction. -/
theorem not_isImmersionKConvexAt_affine {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] (p : F) (L : E →L[ℝ] F) (x : E)
    (ht : (leviCivitaConnection 𝓘(ℝ, F) F).IsTorsionFree) (k : ℕ)
    (ν : TangentSpace 𝓘(ℝ, F) (p + L x)) :
    ¬ IsImmersionKConvexAt 𝓘(ℝ, E) (fun y ↦ p + L y) x ht k ν := by
  rw [isImmersionKConvexAt_iff ht rfl]
  simp only [immersionPrincipalCurvatures_affine, prefixSum_def, Finset.sum_const_zero, lt_irrefl,
    not_false_eq_true]

section Sphere

variable {n k : ℕ} {β : ℝ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fact (finrank ℝ E = n + 1)]

/-- In the inward direction the shape operator of the unit sphere is the identity. -/
private theorem immersionShapeOperatorAt_subtypeVal_sphere_neg (x : sphere (0 : E) 1) :
    immersionShapeOperatorAt (I := 𝓡 n) (leviCivitaConnection 𝓘(ℝ, E) E)
      ((↑) : sphere (0 : E) 1 → E) x (-(x : E)) = (1 : ℝ) • 1 := by
  refine (immersionShapeOperatorAt_subtypeVal_sphere x _).trans ?_
  rw [inner_neg_right, inner_self_eq_one_of_norm_eq_one (norm_eq_of_mem_sphere x), neg_neg]

/-- **The unit sphere is `k`-convex for its inward normal**, for `n ≥ 1` and every `k ≠ 0`. -/
theorem isImmersionKConvexAt_subtypeVal_sphere_neg [NeZero n] (hk : k ≠ 0)
    (x : sphere (0 : E) 1) (ht : (leviCivitaConnection 𝓘(ℝ, E) E).IsTorsionFree) :
    IsImmersionKConvexAt (𝓡 n) ((↑) : sphere (0 : E) 1 → E) x ht k (-(x : E)) :=
  isImmersionKConvexAt_of_immersionShapeOperatorAt_eq_smul ht hk one_pos
    (immersionShapeOperatorAt_subtypeVal_sphere_neg x)

/-- **The uniform `k`-convexity constant of the unit sphere**: for `n ≥ 1` and `k ≤ n`, `Sⁿ` is
`β`-uniformly `k`-convex for its inward normal exactly when `β n ≤ k`. -/
theorem isImmersionUniformlyKConvexAt_subtypeVal_sphere_neg_iff [NeZero n] (hk : k ≤ n)
    (x : sphere (0 : E) 1) (ht : (leviCivitaConnection 𝓘(ℝ, E) E).IsTorsionFree) :
    IsImmersionUniformlyKConvexAt (𝓡 n) ((↑) : sphere (0 : E) 1 → E) x ht k β (-(x : E)) ↔
      β * n ≤ k := by
  have h := isImmersionUniformlyKConvexAt_iff_of_immersionShapeOperatorAt_eq_smul (I := 𝓡 n)
    (k := k) (β := β) ht (hk.trans_eq finrank_euclideanSpace_fin.symm) one_pos
    (immersionShapeOperatorAt_subtypeVal_sphere_neg x)
  rwa [finrank_euclideanSpace_fin] at h

/-- **The unit sphere is not `k`-convex for its outward normal**, for any `k`. -/
theorem not_isImmersionKConvexAt_subtypeVal_sphere_self (x : sphere (0 : E) 1)
    (ht : (leviCivitaConnection 𝓘(ℝ, E) E).IsTorsionFree) (k : ℕ) :
    ¬ IsImmersionKConvexAt (𝓡 n) ((↑) : sphere (0 : E) 1 → E) x ht k (x : E) := by
  refine (isImmersionKConvexAt_iff ht rfl).not.2 (not_lt.2 ?_)
  rw [prefixSum_def]
  exact Finset.sum_nonpos fun i _ ↦
    (immersionPrincipalCurvatures_subtypeVal_sphere_self x ht rfl i.rev).trans_le (by norm_num)

end Sphere

namespace CylinderCheck

/-- The Euclidean plane, with coordinates `(θ, z)`. -/
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
/-- Euclidean three-space. -/
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- **The unit cylinder is `k`-convex for its inward normal exactly for `k ≥ 2`**: it is mean
convex, and its principal curvature along the axis is `0`. -/
theorem isImmersionKConvexAt_cyl_neg_iff (x : ℝ²)
    (ht : (leviCivitaConnection 𝓘(ℝ, ℝ³) ℝ³).IsTorsionFree) {k : ℕ} :
    IsImmersionKConvexAt 𝓘(ℝ, ℝ²) cyl x ht k (-ν x) ↔ 2 ≤ k := by
  refine (isImmersionKConvexAt_iff ht finrank_euclideanSpace_fin).trans ?_
  rw [immersionPrincipalCurvatures_cyl_neg]
  match k with
  | 0 => simp
  | 1 => simp [prefixSum_one]
  | k + 2 => simp [prefixSum_of_le, Fin.sum_univ_two]

/-- **The unit cylinder is not `k`-convex for its outward normal**, for any `k`. -/
theorem not_isImmersionKConvexAt_cyl (x : ℝ²)
    (ht : (leviCivitaConnection 𝓘(ℝ, ℝ³) ℝ³).IsTorsionFree) (k : ℕ) :
    ¬ IsImmersionKConvexAt 𝓘(ℝ, ℝ²) cyl x ht k (ν x) := fun h ↦
  h.not_neg ((isImmersionKConvexAt_cyl_neg_iff x ht).2 le_rfl)

end CylinderCheck

end TauCeti
