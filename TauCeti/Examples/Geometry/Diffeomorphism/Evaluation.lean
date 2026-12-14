/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Instances.Sphere
public import TauCeti.AlgebraicTopology.Sphere.SimplyConnected
public import TauCeti.AlgebraicTopology.UniversalCover.RealProjective.FundamentalGroup.Basic
public import TauCeti.Geometry.Diffeomorphism.Discrete
public import TauCeti.Geometry.Diffeomorphism.Homogeneity
public import TauCeti.Geometry.Diffeomorphism.LieGroup
public import TauCeti.Geometry.Diffeomorphism.LocalSection
public import TauCeti.Geometry.Manifold.Instances.RealProjectiveSpace

/-!
# Evaluation on diffeomorphism groups: the circle, two points, and a sphere beside `ℝP²`

Three examples of evaluation `Diff(M) → M`, `g ↦ g x₀`, at a point of a closed manifold.

* `M = S¹`, the unit circle in `ℂ`. Evaluation at `1` is the trivial bundle with fibre the
  stabilizer `Diff(S¹, 1)`: `Diff(S¹) ≃ₜ S¹ × Diff(S¹, 1)`. Its section sends `z` to the rotation
  `x ↦ z * x` by the angle of `z`, the left translation of the Lie group `S¹`
  (`TauCeti.Lie.diffeomorphHomeomorphProdStabilizer`).
* `M` two points, a manifold modelled on the zero-dimensional space. The swap of the two points is
  a diffeomorphism, so the orbit of each point is all of `M`, and only the identity fixes a point
  (`Diffeomorph.orbit_eq_univ_of_discreteTopology`,
  `Diffeomorph.stabilizer_eq_bot_of_natCard_eq_two`).
* `M = S² ⊔ ℝP²`, two closed surfaces modelled on `ℝ²`, with `x₀` on the sphere. The sphere is
  simply connected and the projective plane is not, so the two components are not homeomorphic,
  and the orbit of `x₀` is the sphere component alone
  (`TauCeti.orbit_diffeomorph_inl_eq_range_inl`). Evaluation at `x₀` is a locally trivial bundle
  over every point of the sphere and has empty fibres over the projective plane, so it has no
  trivialization over any point of the projective plane
  (`TauCeti.exists_trivialization_diffeomorph_apply_iff`): evaluation on a disconnected manifold is
  a bundle over the orbit, not over all of `M`.
-/

open MulAction Set
open scoped Manifold ContDiff TauCeti.DiffeomorphWeakWhitney

noncomputable section

/-- Evaluation `Diff(S¹) → S¹` at `1` is a trivial bundle with fibre `Diff(S¹, 1)`. -/
example : (Circle ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ Circle) ≃ₜ
    Circle × stabilizer (Circle ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ Circle) (1 : Circle) :=
  TauCeti.Lie.diffeomorphHomeomorphProdStabilizer (𝓡 1) ∞ 1

/-- The trivialization of `Diff(S¹)` evaluates at `1`. -/
example (g : Circle ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ Circle) :
    (TauCeti.Lie.diffeomorphHomeomorphProdStabilizer (𝓡 1) ∞ 1 g).1 = g 1 := by
  simp

/-- The section of evaluation at `1` on the circle sends `z` to the rotation by the angle of `z`. -/
example (z x : Circle) : TauCeti.Lie.leftTranslationSection (𝓡 1) (∞ : ℕ∞ω) (1 : Circle) z x =
    z * x := by
  simp

attribute [local instance] ChartedSpace.ofDiscreteTopology

/-- On two points every point has the whole manifold as orbit under diffeomorphisms. -/
example : orbit (Fin 2 ≃ₘ^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 0)), 𝓘(ℝ, EuclideanSpace ℝ (Fin 0))⟯ Fin 2)
    (0 : Fin 2) = univ :=
  Diffeomorph.orbit_eq_univ_of_discreteTopology _ _ 0

/-- On two points only the identity fixes a point. -/
example : stabilizer
    (Fin 2 ≃ₘ^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 0)), 𝓘(ℝ, EuclideanSpace ℝ (Fin 0))⟯ Fin 2)
      (0 : Fin 2) = ⊥ :=
  Diffeomorph.stabilizer_eq_bot_of_natCard_eq_two _ _ (by simp) 0

namespace TauCeti.Examples.SphereSumProjectivePlane

open Metric

/-- The unit sphere `S²` of `ℝ³`. -/
local notation "S²" => sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- The real projective plane. -/
local notation "ℝP²" => RealProjectiveSpace 2

/-- The diffeomorphism group of `S² ⊔ ℝP²`. -/
local notation "Diff" => (S² ⊕ ℝP²) ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ (S² ⊕ ℝP²)

/-- On `S² ⊔ ℝP²` the orbit of a point of the sphere is the sphere component: the sphere is simply
connected and the projective plane is not, so no homeomorphism, let alone diffeomorphism, carries
one component onto the other. -/
public theorem orbit_inl_sphere_sum_realProjectiveSpace (x : S²) :
    orbit Diff (Sum.inl x : S² ⊕ ℝP²) = range Sum.inl := by
  have : SimplyConnectedSpace S² := simplyConnectedSpace_sphere_euclideanSpace le_rfl
  refine orbit_diffeomorph_inl_eq_range_inl (m := ⊤) le_top ⟨fun e ↦ ?_⟩ x
  exact RealProjectiveSpace.not_simplyConnectedSpace 2 le_rfl
    e.symm.toHomotopyEquiv.simplyConnectedSpace

/-- No diffeomorphism of `S² ⊔ ℝP²` carries a point of the sphere into the projective plane: the
fibre of evaluation over a point of `ℝP²` is empty. -/
example (x : S²) (z : ℝP²) : (fun g : Diff ↦ g (Sum.inl x)) ⁻¹' {Sum.inr z} = ∅ := by
  refine eq_empty_of_forall_notMem fun g hg ↦ ?_
  have hmem : g • (Sum.inl x : S² ⊕ ℝP²) ∈ range Sum.inl :=
    orbit_inl_sphere_sum_realProjectiveSpace x ▸ mem_orbit _ g
  rw [Diffeomorph.smul_def, mem_singleton_iff.1 (mem_preimage.1 hg)] at hmem
  simp at hmem

/-- Evaluation at a point of the sphere is trivial over a neighbourhood of every point of the
sphere. -/
example (x y : S²) : ∃ e : Bundle.Trivialization (stabilizer Diff (Sum.inl x : S² ⊕ ℝP²))
    (fun g : Diff ↦ g (Sum.inl x)), Sum.inl y ∈ e.baseSet := by
  rw [exists_trivialization_diffeomorph_apply_iff (m := ⊤) le_top,
    orbit_inl_sphere_sum_realProjectiveSpace]
  exact mem_range_self y

/-- Evaluation at a point of the sphere has no trivialization over any point of the projective
plane, so it is not a bundle over all of `S² ⊔ ℝP²`. -/
example (x : S²) (z : ℝP²) : ¬ ∃ e : Bundle.Trivialization
    (stabilizer Diff (Sum.inl x : S² ⊕ ℝP²)) (fun g : Diff ↦ g (Sum.inl x)),
      Sum.inr z ∈ e.baseSet := by
  rw [exists_trivialization_diffeomorph_apply_iff (m := ⊤) le_top,
    orbit_inl_sphere_sum_realProjectiveSpace]
  simp

end TauCeti.Examples.SphereSumProjectivePlane

end
