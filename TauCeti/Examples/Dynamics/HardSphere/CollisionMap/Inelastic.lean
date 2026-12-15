/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.Dynamics.HardSphere.CollisionMap.FixedTime

/-!
# Examples: the totally inelastic two-body rule

The totally inelastic rule (`TauCeti.Examples.HardSphere.inelasticTwoBodyMap`) replaces the
reflected velocity of the two-body map at a nongrazing contact `q` by its tangential part, the
orthogonal projection of `u` onto `(ℝ ∙ q)ᗮ`, and then moves freely from `q`. In dimension one
with `ε = 1` the tangential part vanishes, so a colliding state stops at the contact point `1`
(`TauCeti.Examples.HardSphere.inelasticTwoBodyMap_real`).
-/

public section

noncomputable section

namespace TauCeti.Examples.HardSphere

open TauCeti.HardSphere

section Inelastic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The **totally inelastic** two-body rule: at a nongrazing contact by time `s`, the relative
velocity is replaced by its tangential part, the orthogonal projection of `u` onto `(ℝ ∙ q)ᗮ` at
the contact point `q`, and the motion continues freely from `q`; otherwise the motion is free. -/
def inelasticTwoBodyMap (ε s : ℝ) (a u : E) : E × E := by
  classical
  exact if HasCollisionBy ε s a u then
    let q := collisionPoint ε a u
    let w := (ℝ ∙ q)ᗮ.starProjection u
    (q + (s - collisionTime ε a u) • w, w)
  else (a + s • u, u)

/-- When `HasCollisionBy ε s a u` holds, the totally inelastic rule keeps the tangential part of
the velocity at `collisionPoint ε a u` and moves freely from there for the remaining time
`s - collisionTime ε a u`. -/
theorem inelasticTwoBodyMap_of_hasCollisionBy {ε s : ℝ} {a u : E} (h : HasCollisionBy ε s a u) :
    inelasticTwoBodyMap ε s a u =
      (collisionPoint ε a u +
          (s - collisionTime ε a u) • (ℝ ∙ collisionPoint ε a u)ᗮ.starProjection u,
        (ℝ ∙ collisionPoint ε a u)ᗮ.starProjection u) := by
  simp [inelasticTwoBodyMap, h]

/-- When `HasCollisionBy ε s a u` fails, the totally inelastic rule is free transport. -/
theorem inelasticTwoBodyMap_of_not_hasCollisionBy {ε s : ℝ} {a u : E}
    (h : ¬ HasCollisionBy ε s a u) : inelasticTwoBodyMap ε s a u = (a + s • u, u) := by
  simp [inelasticTwoBodyMap, h]

end Inelastic

/-- In dimension one with `ε = 1`, the totally inelastic rule stops a colliding state at the
contact point `1`. -/
theorem inelasticTwoBodyMap_real {a u s : ℝ} (ha : 0 < a) (hu : u < 0) (hs : (1 - a) / u < s) :
    inelasticTwoBodyMap 1 s a u = (1, 0) := by
  rw [inelasticTwoBodyMap_of_hasCollisionBy
    (hasCollisionBy_of_mem_collidesBefore (mem_collidesBefore_real ha hu hs)),
    collisionPoint_real hu]
  -- The tangential part vanishes: `ℝ ∙ 1` is all of `ℝ`, so its orthogonal complement is `⊥`.
  have hP : (ℝ ∙ (1 : ℝ))ᗮ.starProjection u = 0 := by simp
  rw [hP]
  simp

end TauCeti.Examples.HardSphere
