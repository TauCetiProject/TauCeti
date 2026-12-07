/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.DirectionDegree
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.FixedPointIndex.Basic
import TauCeti.Analysis.Normed.Module.Ball.Retraction

/-!
# The fixed-point index as the degree of the direction of the displacement on a sphere

Let `E` be a real inner product space of dimension `n + 1 ≥ 2`, `U ⊆ E` open and `f : U → E`
continuous. If the closed ball of radius `r > 0` about `x` lies in `U` and every fixed point of
`f` lies in its interior, then the fixed-point index of `f` (`ContinuousMap.fixedPointIndex`) is
the degree of the direction of the displacement `z ↦ z - f z` on the boundary sphere,

`u : Sⁿ → Sⁿ`,   `u v = (y - f y) / ‖y - f y‖`,   `y = x + r v`,

for any orientation of the unit sphere `Sⁿ` used on source and target
(`ContinuousMap.fixedPointIndex_eq_degree_of_forall_sphere_eq`). In particular the local
fixed-point index at an isolated fixed point is the degree of this direction map on every small
enough sphere about it (`ContinuousMap.localFixedPointIndex_eq_degree_of_forall_sphere_eq`). This
is the classical description of the index of an isolated fixed point through the degree of the
map `x ↦ x - f x` on a small sphere, in every dimension at least two. In dimension one the
index is instead read off from the two endpoints of an interval
(`ContinuousMap.two_mul_fixedPointIndex_eq_sign_sub_sign`).

The fixed-point index is the local degree at `0` of the displacement, and the statement is the
corresponding one for local degrees
(`TauCeti.HomologicalOrientation.localDegree_eq_degree_of_forall_sphere_eq`), applied to the
displacement of `f` precomposed with the radial retraction onto the closed ball, a map defined on
all of `E` with the same zeros near the ball.

## Main results

* `ContinuousMap.fixedPointIndex_eq_degree_of_forall_sphere_eq`: the fixed-point index of a map
  whose fixed points lie in an open ball is the degree of the direction of its displacement on
  the boundary sphere.
* `ContinuousMap.localFixedPointIndex_eq_degree_of_forall_sphere_eq`: the local fixed-point index
  at a point is the degree of the direction of the displacement on every sphere about the point
  inside a ball containing no other fixed point.

## References

* A. Dold, *Lectures on Algebraic Topology*, Springer, 1972, Chapter VII, §5 (the fixed-point
  index of maps of open subsets of `ℝⁿ`).
* R. F. Brown, *The Lefschetz Fixed Point Theorem*, Scott, Foresman and Co., 1971, Chapter IV.
-/

public section

open Metric Module Set TauCeti TopologicalSpace

namespace ContinuousMap

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {n : ℕ} [Fact (finrank ℝ E = n + 1)] [NeZero n]
  (oS : HomologicalOrientation (sphere (0 : E) 1) (EuclideanSpace ℝ (Fin n)) n) {U : Opens E}

/-- **The fixed-point index is the degree of the direction of the displacement on a sphere.** Let
`E` be a real inner product space of dimension `n + 1 ≥ 2` and `f : U → E` continuous, agreeing
on `U` with a map `φ`. If the closed ball of radius `r > 0` about `x` lies in `U` and every fixed
point of `f` lies in the open ball, then the fixed-point index of `f` is the degree of the
direction map `v ↦ (y - φ y) / ‖y - φ y‖`, `y = x + r v`, of the unit sphere, for any orientation
of the sphere used on source and target. -/
theorem fixedPointIndex_eq_degree_of_forall_sphere_eq (f : C(U, E)) {x : E} {r : ℝ} (hr : 0 < r)
    (hU : closedBall x r ⊆ U) (hfix : ∀ z : U, f z = z → dist (z : E) x < r) {φ : E → E}
    (hφ : ∀ z : U, f z = φ z) {u : C(sphere (0 : E) 1, sphere (0 : E) 1)}
    (hu : ∀ v : sphere (0 : E) 1,
      (u v : E) = NormedSpace.normalize (x + r • (v : E) - φ (x + r • (v : E)))) :
    f.fixedPointIndex = oS.degree oS finrank_euclideanSpace_fin u := by
  have hE : finrank ℝ E = n + 1 := Fact.out
  obtain ⟨o⟩ := HomologicalOrientation.nonempty_of_simplyConnectedSpace (M := E) hE
  -- The displacement of `f` precomposed with the radial retraction onto the closed ball.
  let π : C(E, U) := ⟨fun z ↦ ⟨centeredRadialRetraction x r z,
      hU (centeredRadialRetraction_mem_closedBall hr.le z)⟩,
    (lipschitzWith_centeredRadialRetraction hr.le).continuous.subtype_mk _⟩
  have hπ (z : U) (hz : dist (z : E) x ≤ r) : π z = z :=
    Subtype.ext (centeredRadialRetraction_of_mem_closedBall hz)
  let g : C(E, E) := f.displacement.comp π
  -- The zeros of `g` are the fixed points of `f`, which lie in the open ball.
  have hg (z : E) (hz : g z = 0) : dist z x < r := by
    rw [ContinuousMap.comp_apply, displacement_apply, sub_eq_zero] at hz
    have h : dist (centeredRadialRetraction x r z) x < r := hfix (π z) hz.symm
    rwa [dist_centeredRadialRetraction hr.le, min_lt_iff, lt_self_iff_false, or_false] at h
  have hdisp : f.displacement ⁻¹' {0} ⊆ {z : U | dist (z : E) x < r} := by
    rw [preimage_displacement_zero]
    exact fun z hz ↦ hfix z hz
  have hball : IsOpen {z : U | dist (z : E) x < r} := isOpen_ball.preimage continuous_subtypeVal
  -- On the open set of points of `U` in the open ball, `g` is the displacement of `f`.
  let ι : C(U, E) := ⟨(↑), continuous_subtypeVal⟩
  have hι (z : U) : ι z = z := rfl
  rw [f.fixedPointIndex_eq_localDegree o hE,
    (o.comap U.isOpenEmbedding').localDegree_congr o hE hE (g := g.comp ι)
      (Filter.eventually_of_mem (hball.mem_nhdsSet.2 hdisp) fun z hz ↦ by
        simp [g, hι, hπ z (le_of_lt hz)])
      fun z hz ↦ by
        have hz' : dist (z : E) x < r := hg z hz
        simpa [g, hι, hπ z hz'.le] using hz]
  refine (o.localDegree_comap o hE hE (j := ι) U.isOpenEmbedding' g
    fun z hz ↦ ⟨⟨z, hU (le_of_lt (hg z hz))⟩, rfl⟩).trans
    (HomologicalOrientation.localDegree_eq_degree_of_forall_sphere_eq o oS hr
      (fun z hz hgz ↦ (hg z hgz).not_ge (by rwa [dist_eq_norm])) fun v ↦ ?_)
  -- On the boundary sphere, `g` is the displacement `y ↦ y - φ y`.
  have hv : x + r • (v : E) ∈ closedBall x r := by
    simp [norm_smul, abs_of_pos hr]
  have hgv : g (x + r • (v : E)) = x + r • (v : E) - φ (x + r • (v : E)) := by
    simp [g, π, centeredRadialRetraction_of_mem_closedBall hv, hφ]
  rw [hu v, hgv]

/-- **The local fixed-point index is the degree of the direction of the displacement on a small
sphere.** Let `E` be a real inner product space of dimension `n + 1 ≥ 2` and `f : U → E`
continuous, agreeing on `U` with a map `φ`. If the open ball of radius `r` about `x ∈ U` lies in
`U` and contains no fixed point of `f` other than `x`, then for every `0 < s < r` the local
fixed-point index of `f` at `x` is the degree of the direction map
`v ↦ (y - φ y) / ‖y - φ y‖`, `y = x + s v`, of the unit sphere, for any orientation of the
sphere used on source and target. -/
theorem localFixedPointIndex_eq_degree_of_forall_sphere_eq (f : C(U, E)) {x : U} {r s : ℝ}
    (hs : 0 < s) (hsr : s < r) (hU : ball (x : E) r ⊆ U)
    (hfix : ∀ z : U, f z = z → dist (z : E) x < r → z = x) {φ : E → E}
    (hφ : ∀ z : U, f z = φ z) {u : C(sphere (0 : E) 1, sphere (0 : E) 1)}
    (hu : ∀ v : sphere (0 : E) 1,
      (u v : E) = NormedSpace.normalize (x + s • (v : E) - φ (x + s • (v : E)))) :
    f.localFixedPointIndex x = oS.degree oS finrank_euclideanSpace_fin u := by
  let V : Opens E := ⟨ball (x : E) r, isOpen_ball⟩
  have hVU : V ≤ U := hU
  let x' : V := ⟨x, mem_ball_self (hs.trans hsr)⟩
  set f' := f.comp (inclusion hVU)
  -- The only possible fixed point of the restriction of `f` to the ball is its centre.
  have hfix' (z : V) (hz : f' z = z) : z = x' :=
    Subtype.ext (congrArg ((↑) : U → E) (hfix (inclusion hVU z) hz z.property))
  have key : f'.fixedPointIndex = oS.degree oS finrank_euclideanSpace_fin u :=
    f'.fixedPointIndex_eq_degree_of_forall_sphere_eq oS hs (closedBall_subset_ball hsr)
      (fun z hz ↦ by simpa [hfix' z hz, x'] using hs) (fun z ↦ hφ (inclusion hVU z)) hu
  have hx' : inclusion hVU x' = x := rfl
  rw [← key, ← hx', ← f.localFixedPointIndex_comp_inclusion hVU x']
  by_cases hx : f' x' = x'
  · exact (f'.fixedPointIndex_eq_localFixedPointIndex
      (Set.eq_singleton_iff_unique_mem.2 ⟨hx, hfix'⟩)).symm
  · rw [f'.localFixedPointIndex_of_ne hx, f'.fixedPointIndex_eq_zero_of_forall_ne fun z hz ↦
      hx (hfix' z hz ▸ hz)]

end ContinuousMap
