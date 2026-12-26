/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Diffeomorphism.OrientationPreserving
public import TauCeti.Geometry.Diffeomorphism.Sphere.Isotopy
import TauCeti.Geometry.Diffeomorphism.Composition
import TauCeti.Geometry.Diffeomorphism.Sphere.Circle
import TauCeti.Geometry.Manifold.Orientation.Sphere.Basic
import TauCeti.Geometry.Sphere.Connected
import TauCeti.LinearAlgebra.Matrix.OrthogonalGroup.Basic
import TauCeti.Topology.PathComponent

/-!
# Orientation-preserving diffeomorphisms of a sphere

For `n ≥ 1` let `o` be an orientation of the unit sphere `Sⁿ ⊆ ℝⁿ⁺¹`, and let `m ≠ 0`. This file
compares the path components of the group `Diff⁺(Sⁿ)` of orientation-preserving `C^m`
diffeomorphisms (`Diffeomorph.orientationPreservingSubgroup`) with the image of the orthogonal
group under the reference inclusion `TauCeti.orthogonalToDiffSphere : O(n + 1) → Diff(Sⁿ)`.

**Degree of an orthogonal map.** The restriction to `Sⁿ` of an orthogonal transformation `A` has
degree `det A` (`TauCeti.degreeHom_orthogonalToDiffSphere`): it pulls the volume form of the
sphere back to `det A` times itself, so it preserves the orientation exactly when `det A = 1`
(`TauCeti.orthogonalToDiffSphere_mem_orientationPreservingSubgroup_iff`).

**Path components.** Every diffeomorphism of `Sⁿ` is isotopic to an orthogonal one exactly when
`Diff⁺(Sⁿ)` is path-connected
(`TauCeti.forall_exists_joined_orthogonalToDiffSphere_iff_pathConnectedSpace`). Since `Diff⁺(Sⁿ)` is
open and closed in `Diff(Sⁿ)`, it is path-connected exactly when each of its elements is joined
to the identity in `Diff(Sⁿ)`. If `f` preserves the orientation and is joined to an orthogonal
`A`, then `A` has the degree `1` of `f`, the degree being continuous, so `det A = 1` and `A`, hence
`f`, is joined to the identity. Conversely, a reflection `ρ` is not joined to the identity
(`TauCeti.not_joined_one_orthogonalToDiffSphere_of_det_eq_neg_one`), so under the second condition
it reverses the orientation; then `ρ⁻¹ f` preserves it for every `f` reversing it, and `f` is
joined to `ρ`.

For `n = 3` and `m = ∞` the first condition is Tau Ceti's orientation-free form of Cerf's theorem
(`TauCeti.CerfTheorem`) and the second is its classical form `π₀ Diff⁺(S³) = 0`; their
equivalence is `TauCeti.cerfTheorem_iff_pathConnectedSpace_orientationPreservingSubgroup`. For the
circle both conditions hold (`TauCeti.pathConnectedSpace_orientationPreservingSubgroup_circle`).
For `n = 0` the comparison fails: `S⁰` is two points, and for an orientation giving both the same
sign the swap preserves it, so `Diff⁺(S⁰) = Diff(S⁰)` is the discrete group of order two, which is
not path-connected although both of its elements are orthogonal.

## Main results

* `TauCeti.degreeHom_orthogonalToDiffSphere`: an orthogonal transformation `A` restricts to a
  diffeomorphism of `Sⁿ` of degree `det A`.
* `TauCeti.orthogonalToDiffSphere_mem_orientationPreservingSubgroup_iff`: it preserves the
  orientation exactly when `det A = 1`.
* `TauCeti.forall_exists_joined_orthogonalToDiffSphere_iff_pathConnectedSpace`: every
  diffeomorphism of `Sⁿ` is isotopic to an orthogonal one exactly when `Diff⁺(Sⁿ)` is
  path-connected.
* `TauCeti.pathConnectedSpace_orientationPreservingSubgroup_circle`: `Diff⁺(S¹)` is path-connected.

## References

* J. Cerf, *Sur les difféomorphismes de la sphère de dimension trois (Γ₄ = 0)*, Lecture Notes in
  Mathematics 53, Springer (1968), Théorème 1.
* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Graduate Texts in Mathematics 218,
  Springer, 2013, Chapter 15 (orientation-preserving maps) and Chapter 17 (degree theory).
-/

public section

open Metric
open scoped Manifold ContDiff EuclideanSpace TauCeti.DiffeomorphWeakWhitney

namespace TauCeti

variable {n : ℕ} [NeZero n] {m : ℕ∞ω} (hm : m ≠ 0)
  (o : Manifold.Orientation (𝓡 n) (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) (Fin n))

/-- For `n ≥ 1` the sphere `Sⁿ` is connected, which the degree homomorphism of `Diff(Sⁿ)` needs. -/
local instance : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
  connectedSpace_sphere n

/-- **The degree of an orthogonal transformation of a sphere is its determinant.** For `n ≥ 1`
and every orientation `o` of `Sⁿ`, the restriction to `Sⁿ` of an orthogonal transformation `A` of
`ℝⁿ⁺¹` has degree `det A`. -/
theorem degreeHom_orthogonalToDiffSphere (A : Matrix.orthogonalGroup (Fin (n + 1)) ℝ) :
    ((Diffeomorph.degreeHom hm o (orthogonalToDiffSphere n m A) : ℤ) : ℝ) =
      (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ).det := by
  obtain ⟨x⟩ := (inferInstance : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1))
  -- Compare `o` with the outward-normal orientation induced by the standard orientation of `ℝⁿ⁺¹`.
  set e := Matrix.UnitaryGroup.toLinearIsometryEquiv A
  set oE := (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis.orientation
  have hdet : LinearMap.det (e.toLinearEquiv : EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ] _) =
      (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ).det :=
    Matrix.UnitaryGroup.det_toLinearIsometryEquiv A
  rw [Diffeomorph.degreeHom_eq_orientationSign hm o _ x,
    Manifold.Orientation.orientationSign_self_eq o oE.sphereOrientation,
    coe_orthogonalToDiffSphere]
  rcases det_eq_one_or_neg_one_of_mem_orthogonalGroup A.property with hA | hA
  · rw [Manifold.Orientation.orientationSign_of_isOrientationPreservingAt
      (oE.isOrientationPreservingAt_unitSphereEquiv (by rw [hdet, hA]; exact one_pos) x), hA]
    simp
  · rw [Manifold.Orientation.orientationSign_of_isOrientationReversingAt
      (oE.isOrientationReversingAt_unitSphereEquiv (by rw [hdet, hA]; exact neg_one_lt_zero) x),
      hA]
    simp

variable {o} in
/-- **An orthogonal transformation preserves the orientation of a sphere exactly when it has
determinant `1`.** For `n ≥ 1` and every orientation `o` of `Sⁿ`, the restriction to `Sⁿ` of an
orthogonal transformation `A` of `ℝⁿ⁺¹` lies in `Diff⁺(Sⁿ)` exactly when `det A = 1`. -/
@[simp high]
theorem orthogonalToDiffSphere_mem_orientationPreservingSubgroup_iff
    {A : Matrix.orthogonalGroup (Fin (n + 1)) ℝ} :
    orthogonalToDiffSphere n m A ∈ Diffeomorph.orientationPreservingSubgroup o ↔
      (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ).det = 1 := by
  -- The subgroup membership depends only on the underlying map, so use its smooth representative.
  suffices orthogonalToDiffSphere n ∞ A ∈ Diffeomorph.orientationPreservingSubgroup o ↔
      (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ).det = 1 by
    simpa only [Diffeomorph.mem_orientationPreservingSubgroup_iff, coe_orthogonalToDiffSphere]
      using this
  have hreg : (∞ : ℕ∞ω) ≠ 0 := by simp
  rw [← Diffeomorph.degreeHom_eq_one_iff (hn := hreg), ← degreeHom_orthogonalToDiffSphere hreg o A]
  rcases Int.units_eq_one_or (Diffeomorph.degreeHom hreg o (orthogonalToDiffSphere n ∞ A)) with
    h | h <;> rw [h] <;> norm_num

include hm in
/-- **Isotopy classes of sphere diffeomorphisms and `π₀ Diff⁺(Sⁿ)`.** For `n ≥ 1`, `m ≠ 0` and
every orientation `o` of `Sⁿ`, every `C^m` diffeomorphism of `Sⁿ` is joined, in the weak Whitney
topology, to the restriction of an orthogonal transformation of `ℝⁿ⁺¹` exactly when the group
`Diff⁺(Sⁿ)` of orientation-preserving `C^m` diffeomorphisms is path-connected. -/
theorem forall_exists_joined_orthogonalToDiffSphere_iff_pathConnectedSpace :
    (∀ f : Diff (𝓡 n) (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) m,
        ∃ A : Matrix.orthogonalGroup (Fin (n + 1)) ℝ, Joined (orthogonalToDiffSphere n m A) f) ↔
      PathConnectedSpace (Diffeomorph.orientationPreservingSubgroup (n := m) o) := by
  set H := Diffeomorph.orientationPreservingSubgroup (n := m) o
  have hH := Diffeomorph.isClopen_orientationPreservingSubgroup hm o
  -- `Diff⁺(Sⁿ)` is clopen, so it is path-connected exactly when it lies in the path component of
  -- the identity.
  have key : PathConnectedSpace H ↔ ∀ f ∈ H, Joined 1 f :=
    isPathConnected_iff_pathConnectedSpace.symm.trans
      (hH.isPathConnected_iff_subset_pathComponent H.one_mem)
  rw [key]
  refine ⟨fun h f hf ↦ ?_, fun h f ↦ ?_⟩
  · -- `f` is joined to some `A`; the degree is continuous, so `A` preserves the orientation and
    -- has determinant `1`, hence is joined to the identity.
    obtain ⟨A, hA⟩ := h f
    have hAH : orthogonalToDiffSphere n m A ∈ H := by
      obtain ⟨γ⟩ := hA
      exact hH.pathComponent_subset f hf ⟨γ.symm⟩
    rw [orthogonalToDiffSphere_mem_orientationPreservingSubgroup_iff] at hAH
    rw [← map_one (orthogonalToDiffSphere n m)]
    refine Joined.trans ?_ hA
    rw [joined_orthogonalToDiffSphere_iff, hAH]
    simp
  · -- A reflection `ρ` is not joined to the identity, so it reverses the orientation.
    set ρ := orthogonalToDiffSphere n m (orthogonalDiagonalReflection ℝ 0)
    by_cases hf : f ∈ H
    · exact ⟨1, by rw [map_one]; exact h f hf⟩
    · have hρ : ρ ∉ H := by
        rw [orthogonalToDiffSphere_mem_orientationPreservingSubgroup_iff,
          det_orthogonalDiagonalReflection]
        norm_num
      -- `ρ⁻¹ f` preserves the orientation, so it is joined to the identity and `f` to `ρ`.
      have hρf : ρ⁻¹ * f ∈ H := by
        rw [← Diffeomorph.degreeHom_eq_one_iff (hn := hm), map_mul, map_inv,
          Diffeomorph.degreeHom_of_notMem hρ, Diffeomorph.degreeHom_of_notMem hf]
        simp
      refine ⟨orthogonalDiagonalReflection ℝ 0, ?_⟩
      simpa only [mul_one, mul_inv_cancel_left] using (h _ hρf).map (continuous_const_mul ρ)

include hm in
/-- **`Diff⁺(S¹)` is path-connected.** For `m ≠ 0` and every orientation `o` of the circle
`S¹ ⊆ ℝ²`, every orientation-preserving `C^m` diffeomorphism of `S¹` is isotopic to the identity
through orientation-preserving diffeomorphisms. -/
theorem pathConnectedSpace_orientationPreservingSubgroup_circle
    (o : Manifold.Orientation (𝓡 1) (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) (Fin 1)) :
    PathConnectedSpace (Diffeomorph.orientationPreservingSubgroup (n := m) o) :=
  (forall_exists_joined_orthogonalToDiffSphere_iff_pathConnectedSpace hm o).1
    (exists_joined_orthogonalToDiffSphere_circle hm)

end TauCeti
