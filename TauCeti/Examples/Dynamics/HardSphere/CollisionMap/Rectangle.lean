/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.Dynamics.HardSphere.CollisionMap.Inelastic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.LinearAlgebra.Determinant.Prod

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
tangential part (`TauCeti.Examples.HardSphere.inelasticTwoBodyMap`) loses the measure
preservation: in dimension one the tangential part vanishes, so this rule sends the whole
rectangle `R` to the single state `(1, 0)`
(`TauCeti.Examples.HardSphere.image_inelasticTwoBodyMap_collisionRectangle`), of area `0`
(`TauCeti.Examples.HardSphere.volume_image_inelasticTwoBodyMap_collisionRectangle`).
-/

public section

noncomputable section

open MeasureTheory Set

namespace TauCeti.Examples.HardSphere

open TauCeti.HardSphere

/-- The rectangle `(2, 3) × (−1, −1/2)` of relative states in dimension one. -/
def collisionRectangle : Set (ℝ × ℝ) :=
  Ioo (2 : ℝ) 3 ×ˢ Ioo (-1 : ℝ) (-1 / 2)

/-- Membership in the rectangle `(2, 3) × (−1, −1/2)`. -/
@[simp]
theorem mem_collisionRectangle {p : ℝ × ℝ} :
    p ∈ collisionRectangle ↔ 2 < p.1 ∧ p.1 < 3 ∧ -1 < p.2 ∧ p.2 < -1 / 2 := by
  simp [collisionRectangle, and_assoc]

/-- **Check: the rectangle has area `1/2`.** -/
theorem volume_collisionRectangle : volume collisionRectangle = ENNReal.ofReal (1 / 2) := by
  rw [collisionRectangle, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo,
    Real.volume_Ioo, ← ENNReal.ofReal_mul (by norm_num)]
  norm_num

/-- On the rectangle, `a > 0`, `u < 0` and the collision time `(1 − a)/u` is less than `4`: the
hypotheses of the dimension-one lemmas `mem_collidesBefore_real` and `twoBodyMap_real`. -/
private theorem fst_pos_and_snd_neg_and_div_lt_four_of_mem_collisionRectangle {p : ℝ × ℝ}
    (hp : p ∈ collisionRectangle) : 0 < p.1 ∧ p.2 < 0 ∧ (1 - p.1) / p.2 < 4 := by
  obtain ⟨ha, ha', hu, hu'⟩ := mem_collisionRectangle.1 hp
  refine ⟨by linarith, by linarith, ?_⟩
  rw [div_lt_iff_of_neg (by linarith)]
  linarith

/-- **Check: every state of the rectangle collides strictly before time `4`.** -/
theorem collisionRectangle_subset_collidesBefore :
    collisionRectangle ⊆ (collidesBefore 1 4 : Set (ℝ × ℝ)) := fun _ hp ↦
  let ⟨ha, hu, hs⟩ := fst_pos_and_snd_neg_and_div_lt_four_of_mem_collisionRectangle hp
  mem_collidesBefore_real ha hu hs

/-- **Check: on the rectangle, `B_4(a, u) = (2 − a − 4u, −u)`.** -/
theorem twoBodyMap_collisionRectangle {p : ℝ × ℝ} (hp : p ∈ collisionRectangle) :
    twoBodyMap 1 4 p.1 p.2 = (2 - p.1 - 4 * p.2, -p.2) :=
  let ⟨ha, hu, hs⟩ := fst_pos_and_snd_neg_and_div_lt_four_of_mem_collisionRectangle hp
  twoBodyMap_real ha hu hs

/-- **Check: the image of the rectangle lies in the physical region `{a > 1}`.** -/
theorem image_twoBodyMap_collisionRectangle_subset :
    (fun p : ℝ × ℝ ↦ twoBodyMap 1 4 p.1 p.2) '' collisionRectangle ⊆ {p | 1 < p.1} := by
  rintro _ ⟨p, hp, rfl⟩
  simp only [mem_ofPred_eq, twoBodyMap_collisionRectangle hp]
  obtain ⟨_, ha', _, hu'⟩ := mem_collisionRectangle.1 hp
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
    refine Prod.ext ?_ (by simp [L, S])
    simp [L, S, sub_eq_add_neg, add_assoc, add_comm, add_left_comm]
  have hdet : LinearMap.det (L : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) = 1 := by
    have hL : (L : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) =
        (-1 : ℝ) • ((((4 : ℝ) • ContinuousLinearMap.id ℝ ℝ : ℝ →L[ℝ] ℝ) : ℝ →ₗ[ℝ] ℝ).shear :
          (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) :=
      LinearMap.ext fun _ ↦ by simp [L, S]
    rw [hL, LinearMap.det_smul, LinearMap.det_coe_shear, Module.finrank_prod,
      Module.finrank_self]
    norm_num
  -- Translation invariance of `volume` on `ℝ × ℝ`.
  have htrans : volume ((fun z ↦ ((2 : ℝ), (0 : ℝ)) + z) '' (L '' collisionRectangle)) =
      volume (L '' collisionRectangle) := by
    rw [Measure.volume_eq_prod, image_add_left, measure_preimage_add]
  -- `L` has determinant `1`, so it preserves `volume`.
  have hvolL : volume (L '' collisionRectangle) = volume collisionRectangle := by
    rw [Measure.volume_eq_prod, Measure.addHaar_image_continuousLinearEquiv, hdet]
    simp
  rw [himage, htrans, hvolL, volume_collisionRectangle]

/-- **Non-example: the totally inelastic rule sends the whole rectangle to the state `(1, 0)`.** -/
theorem image_inelasticTwoBodyMap_collisionRectangle :
    (fun p : ℝ × ℝ ↦ inelasticTwoBodyMap 1 4 p.1 p.2) '' collisionRectangle = {(1, 0)} := by
  have hne : collisionRectangle.Nonempty := ⟨(5 / 2, -3 / 4), by norm_num⟩
  refine (hne.image _).subset_singleton_iff.1 ?_
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨ha, hu, hs⟩ := fst_pos_and_snd_neg_and_div_lt_four_of_mem_collisionRectangle hp
  exact inelasticTwoBodyMap_real ha hu hs

/-- **Non-example: the totally inelastic rule sends the rectangle, of area `1/2`, to a set of
area `0`.** -/
theorem volume_image_inelasticTwoBodyMap_collisionRectangle :
    volume ((fun p : ℝ × ℝ ↦ inelasticTwoBodyMap 1 4 p.1 p.2) '' collisionRectangle) = 0 := by
  rw [image_inelasticTwoBodyMap_collisionRectangle, Measure.volume_eq_prod, measure_singleton]

end TauCeti.Examples.HardSphere
