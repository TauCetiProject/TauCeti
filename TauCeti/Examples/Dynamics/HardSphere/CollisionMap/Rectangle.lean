/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.Dynamics.HardSphere.CollisionMap.FixedTime
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.LinearAlgebra.Prod

/-!
# Examples: the two-body map preserves the area of a rectangle in dimension one

In dimension one with diameter `ε = 1` and time `s = 4`, every state of the rectangle
`R = (2, 3) × (−1, −1/2)`, of area `1/2`
(`TauCeti.Examples.HardSphere.volume_collisionRectangle`), collides strictly before time `4`
(`TauCeti.Examples.HardSphere.collisionRectangle_subset_collidesBefore`), since
`τ = (a − 1)/(−u) < 2/(1/2) = 4`. On `R` the two-body map is the affine map
`B_4(a, u) = (2 − a − 4u, −u)` (`TauCeti.Examples.HardSphere.twoBodyMap_collisionRectangle`), of
determinant `(−1)(−1) = 1`, so its image again has area `1/2`
(`TauCeti.Examples.HardSphere.volume_image_twoBodyMap_collisionRectangle`), and it lies in the
physical region `{a > 1}`, since `2 − a − 4u > 2 − 3 + 2 = 1`
(`TauCeti.Examples.HardSphere.image_twoBodyMap_collisionRectangle_subset`).

**Non-example: the totally inelastic rule.** Replacing the reflected velocity at contact by its
tangential part `u − ⟪u, q⟫ q / ε²` (`TauCeti.Examples.HardSphere.inelasticTwoBodyMap`) loses
the measure preservation: in dimension one the tangential part vanishes, so this rule sends the
whole rectangle `R` to the single state `(1, 0)`
(`TauCeti.Examples.HardSphere.image_inelasticTwoBodyMap_collisionRectangle`), of area `0`
(`TauCeti.Examples.HardSphere.volume_image_inelasticTwoBodyMap_collisionRectangle`).
-/

public section

noncomputable section

open MeasureTheory Set
open scoped InnerProductSpace

namespace TauCeti.Examples.HardSphere

open TauCeti.HardSphere

/-- The rectangle `(2, 3) × (−1, −1/2)` of relative states in dimension one. -/
def collisionRectangle : Set (ℝ × ℝ) :=
  Ioo (2 : ℝ) 3 ×ˢ Ioo (-1 : ℝ) (-1 / 2)

/-- **Check: the rectangle has area `1/2`.** -/
theorem volume_collisionRectangle : volume collisionRectangle = ENNReal.ofReal (1 / 2) := by
  rw [collisionRectangle, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo,
    Real.volume_Ioo, ← ENNReal.ofReal_mul (by norm_num)]
  norm_num

/-- On the rectangle, the collision time `(1 − a)/u` is less than `4`. -/
theorem collisionTime_lt_four {p : ℝ × ℝ} (hp : p ∈ collisionRectangle) : (1 - p.1) / p.2 < 4 := by
  obtain ⟨⟨_, ha'⟩, hu, hu'⟩ := hp
  rw [div_lt_iff_of_neg (by linarith)]
  linarith

/-- **Check: every state of the rectangle collides strictly before time `4`.** -/
theorem collisionRectangle_subset_collidesBefore :
    collisionRectangle ⊆ (collidesBefore 1 4 : Set (ℝ × ℝ)) := fun p hp ↦
  mem_collidesBefore_real (by linarith [hp.1.1]) (by linarith [hp.2.2])
    (collisionTime_lt_four hp)

/-- **Check: on the rectangle, `B_4(a, u) = (2 − a − 4u, −u)`.** -/
theorem twoBodyMap_collisionRectangle {p : ℝ × ℝ} (hp : p ∈ collisionRectangle) :
    twoBodyMap 1 4 p.1 p.2 = (2 - p.1 - 4 * p.2, -p.2) :=
  twoBodyMap_real (by linarith [hp.1.1]) (by linarith [hp.2.2]) (collisionTime_lt_four hp)

/-- **Check: the image of the rectangle lies in the physical region `{a > 1}`.** -/
theorem image_twoBodyMap_collisionRectangle_subset :
    (fun p : ℝ × ℝ ↦ twoBodyMap 1 4 p.1 p.2) '' collisionRectangle ⊆ {p | 1 < p.1} := by
  rintro _ ⟨p, hp, rfl⟩
  change 1 < (twoBodyMap 1 4 p.1 p.2).1
  rw [twoBodyMap_collisionRectangle hp]
  obtain ⟨⟨_, ha'⟩, _, hu'⟩ := hp
  dsimp only
  linarith

/-- **Check: the two-body map preserves the area of the rectangle.** The image of
`(2, 3) × (−1, −1/2)` under `B_4` again has area `1/2`. -/
theorem volume_image_twoBodyMap_collisionRectangle :
    volume ((fun p : ℝ × ℝ ↦ twoBodyMap 1 4 p.1 p.2) '' collisionRectangle) =
      ENNReal.ofReal (1 / 2) := by
  -- On the rectangle, `B_4 = (2, 0) + L` with `L = −S` and `S` the shear `(a, u) ↦ (a + 4u, u)`.
  let S : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) := ((4 : ℝ) • ContinuousLinearMap.id ℝ ℝ).shearEquiv
  let L : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) := S.trans (ContinuousLinearEquiv.neg ℝ)
  have himage : (fun p : ℝ × ℝ ↦ twoBodyMap 1 4 p.1 p.2) '' collisionRectangle =
      (fun z ↦ ((2 : ℝ), (0 : ℝ)) + z) '' (L '' collisionRectangle) := by
    rw [image_image]
    refine image_congr fun p hp ↦ ?_
    rw [twoBodyMap_collisionRectangle hp]
    simp only [L, S, ContinuousLinearEquiv.trans_apply, ContinuousLinearMap.shearEquiv_apply]
    refine Prod.ext ?_ (by simp)
    simp only [Prod.fst_add, ContinuousLinearEquiv.coe_neg, Pi.neg_apply, id_eq, Prod.fst_neg,
      smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
    ring
  have hdet : LinearMap.det (L : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) = 1 := by
    have hL : (L : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) =
        (-1 : ℝ) • ((((4 : ℝ) • ContinuousLinearMap.id ℝ ℝ : ℝ →L[ℝ] ℝ) : ℝ →ₗ[ℝ] ℝ).shear :
          (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) :=
      LinearMap.ext fun _ ↦ by simp [L, S]
    rw [hL, LinearMap.det_smul, LinearMap.det_coe_shear, Module.finrank_prod,
      Module.finrank_self]
    norm_num
  rw [himage, image_add_left, Measure.volume_eq_prod, measure_preimage_add,
    Measure.addHaar_image_continuousLinearEquiv, hdet, ← Measure.volume_eq_prod,
    volume_collisionRectangle]
  simp

/-- The **totally inelastic** two-body rule: at a nongrazing contact by time `s`, the relative
velocity is replaced by its tangential part `u − ⟪u, q⟫ q / ε²` at the contact point `q`, and the
motion continues freely from `q`; otherwise the motion is free. -/
def inelasticTwoBodyMap {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ε s : ℝ) (a u : E) : E × E := by
  classical
  exact if HasCollisionBy ε s a u then
    let q := collisionPoint ε a u
    let w := u - (⟪u, q⟫_ℝ / ε ^ 2) • q
    (q + (s - collisionTime ε a u) • w, w)
  else (a + s • u, u)

/-- In dimension one with `ε = 1`, the totally inelastic rule stops a colliding state at the
contact point `1`. -/
theorem inelasticTwoBodyMap_real {a u s : ℝ} (ha : 0 < a) (hu : u < 0) (hs : (1 - a) / u < s) :
    inelasticTwoBodyMap 1 s a u = (1, 0) := by
  have h : HasCollisionBy 1 s a u :=
    hasCollisionBy_of_mem_collidesBefore (mem_collidesBefore_real ha hu hs)
  simp [inelasticTwoBodyMap, h, collisionPoint_real hu]

/-- **Non-example: the totally inelastic rule sends the whole rectangle to the state `(1, 0)`.** -/
theorem image_inelasticTwoBodyMap_collisionRectangle :
    (fun p : ℝ × ℝ ↦ inelasticTwoBodyMap 1 4 p.1 p.2) '' collisionRectangle = {(1, 0)} := by
  have hne : collisionRectangle.Nonempty := ⟨(5 / 2, -3 / 4), by norm_num [collisionRectangle]⟩
  refine (hne.image _).subset_singleton_iff.1 ?_
  rintro _ ⟨p, hp, rfl⟩
  exact inelasticTwoBodyMap_real (by linarith [hp.1.1]) (by linarith [hp.2.2])
    (collisionTime_lt_four hp)

/-- **Non-example: the totally inelastic rule sends the rectangle, of area `1/2`, to a set of
area `0`.** -/
theorem volume_image_inelasticTwoBodyMap_collisionRectangle :
    volume ((fun p : ℝ × ℝ ↦ inelasticTwoBodyMap 1 4 p.1 p.2) '' collisionRectangle) = 0 := by
  rw [image_inelasticTwoBodyMap_collisionRectangle, Measure.volume_eq_prod, measure_singleton]

end TauCeti.Examples.HardSphere
