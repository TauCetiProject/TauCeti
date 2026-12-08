/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Amenable.Action
public import TauCeti.Topology.Algebra.Group.UCB.Orbit

/-!
# Barycenters of means along compact orbits

A mean on the bounded uniformly continuous functions of a topological group averages the orbit
of a point in a compact convex set. This average is a point of the set at which every continuous
affine scalar function takes the mean value of its orbit function. The construction is used in
the fixed point theorem of Day and Rickert.
-/

public section

noncomputable section

open Set
open scoped BoundedContinuousFunction

namespace TauCeti.Mean

/-- The average of an orbit under a mean is represented by a point of the compact convex set
when tested against continuous affine scalar functions. -/
theorem exists_orbit_barycenter {G E : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [AddCommMonoid E] [SMul ℝ E] [TopologicalSpace E] {K : Set E}
    [CompactSpace K] [MulAction G K] [ContinuousSMul G K] (m : Mean G) (hK : Convex ℝ K) (x₀ : K) :
    ∃ x : K, ∀ f : C(K, ℝ),
      (∀ (y z : K) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1),
        f ⟨a • (y : E) + b • (z : E), hK y.property z.property ha hb hab⟩ =
          a * f y + b * f z) →
      f x = m (UCB.orbit x₀ f) := by
  let A := {f : C(K, ℝ) // ∀ (y z : K) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1),
    f ⟨a • (y : E) + b • (z : E), hK y.property z.property ha hb hab⟩ = a * f y + b * f z}
  let e (x : K) (f : A) := f.val x
  let P : WeakDual ℝ (UCB G) →ₗ[ℝ] (A → ℝ) :=
    LinearMap.pi fun f => (WeakDual.pairing ℝ (UCB G)).flip (UCB.orbit x₀ f.val)
  have hP (φ : WeakDual ℝ (UCB G)) (f : A) : P φ f = φ (UCB.orbit x₀ f.val) := by
    simp [P]
  have hP_cont : Continuous P := continuous_pi fun f => by
    simpa only [hP, id_eq] using
      WeakDual.continuous_eval continuous_id (UCB.orbit (G := G) x₀ f.val)
  have he_closed : IsClosed (range e) :=
    (isCompact_range (continuous_pi fun f : A => f.val.continuous)).isClosed
  have he_convex : Convex ℝ (range e) := by
    rintro _ ⟨y, rfl⟩ _ ⟨z, rfl⟩ a b ha hb hab
    refine ⟨⟨a • (y : E) + b • (z : E), hK y.property z.property ha hb hab⟩, funext fun f => ?_⟩
    exact f.property y z a b ha hb hab
  -- The evaluation image of `K` is compact and convex in the product of its affine tests.
  -- Its preimage under `P` contains the point evaluations and hence their closed convex hull.
  have hle : closedConvexHull ℝ (range fun g : G => (eval G g).toWeakDual) ⊆ P ⁻¹' range e := by
    refine closedConvexHull_min ?_ (he_convex.linear_preimage P) (he_closed.preimage hP_cont)
    rintro _ ⟨g, rfl⟩
    exact ⟨g • x₀, funext fun f => by simp [e, hP]⟩
  rw [closedConvexHull_range_eval_toWeakDual] at hle
  obtain ⟨x, hx⟩ := hle (mem_range_self m)
  exact ⟨x, fun f hf => by simpa only [e, hP, toWeakDual_apply] using congrFun hx (⟨f, hf⟩ : A)⟩

end TauCeti.Mean
