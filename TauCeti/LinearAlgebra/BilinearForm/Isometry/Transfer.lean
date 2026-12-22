/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.BilinearForm.Isometry.Transvection.Basic
public import TauCeti.LinearAlgebra.BilinearForm.Restrict
public import TauCeti.LinearAlgebra.Projection.LeftInverse

/-!
# Primitive intersection numbers and the two lifts of a twist

Let `transfer` and `push` be adjoint for bilinear forms upstairs and downstairs.
Assume the upstairs form is reflexive and that pushing forward a transferred
class multiplies it by a unit `q`. The projection
onto the **primitive part** `ker push` along `range transfer` subtracts
`q⁻¹` times the transfer of the pushforward. The pairing of projected
vectors is thus the original pairing minus `q⁻¹` times the pairing
of their pushforwards, as in Lawrence–Venkatesh (8.6).

For a degree-one lift `v`, suppose the lift of degree `q - 1` has class `z`,
so that `transfer (push v) = v + z`. The two twists of multiplicities
`q - 1` and `1` act on the primitive part by a single transvection along
the projection of `v`. Its parameter is `-q` because the transvection API
pairs its direction with the argument in that order. The projection is
nonzero precisely when `z ≠ (q - 1) • v`. Orthogonality of the lifts already
follows over a commutative semiring when the degree is regular.

## References

* B. Lawrence and A. Venkatesh, *Diophantine problems and p-adic period
  mappings*, Invent. Math. 221 (2020), §8.3, especially (8.6).
-/

public section

open Submodule

namespace LinearMap

section Ring

variable {R V W : Type*} [Ring R] [AddCommGroup V] [Module R V]
  [AddCommGroup W] [Module R W] {push : V →ₗ[R] W} {transfer : W →ₗ[R] V}
  {q : Rˣ} (hdeg : ∀ y, push (transfer y) = (q : R) • y)

include hdeg

variable {v z : V} (hlift : transfer (push v) = v + z)

include hlift

/-- Multiplication by the degree clears the denominator in the primitive
component of a degree-one lift. -/
theorem smul_projection_ker_of_transfer_eq_add :
    (q : R) • (ker push).projection (range transfer) (isCompl_ker_range_of_comp_eq_smul hdeg) v =
      ((q : R) - 1) • v - z := by
  rw [projection_ker_range_apply_of_comp_eq_smul hdeg, smul_sub, smul_smul]
  simp [hlift, sub_smul, sub_sub]

/-- The primitive component of a degree-one lift vanishes exactly when the
other lift is its expected multiple. In particular independent lifts give
a nonzero primitive component. -/
theorem projectionOnto_ker_eq_zero_iff_of_transfer_eq_add :
    (ker push).projectionOnto (range transfer) (isCompl_ker_range_of_comp_eq_smul hdeg) v = 0 ↔
      ((q : R) - 1) • v = z := by
  rw [← Submodule.coe_eq_zero, ← q.isUnit.smul_eq_zero,
    coe_projectionOnto_apply, smul_projection_ker_of_transfer_eq_add hdeg hlift, sub_eq_zero]

end Ring

section CommSemiring

variable {R V W : Type*} [CommSemiring R] [AddCommMonoid V] [Module R V]
  [AddCommMonoid W] [Module R W] {push : V → W} {transfer : W → V}
  {q : R} {v z : V} (hq : IsLeftRegular q)
  (hdeg : push (transfer (push v)) = q • push v)
  (hlift : transfer (push v) = v + z)
  {B : LinearMap.BilinForm R V} {C : LinearMap.BilinForm R W}
  (hadj : IsAdjointPair C B transfer push) (hB : B.IsAlt)

include hq hdeg hlift hadj hB

/-- When the transfer of the pushforward of `v` is the sum of two lifts
`v` and `z`, the lifts are orthogonal for the alternating form upstairs.
Only the degree relation at `push v` is needed, and the degree can be
any regular scalar. -/
theorem IsAdjointPair.apply_eq_zero_of_transfer_eq_add : B v z = 0 := by
  have hp : B (transfer (push v)) (transfer (push v)) = 0 := hB.self_eq_zero _
  rw [hadj, hdeg, map_smul, smul_eq_mul, hq.mul_left_eq_zero_iff] at hp
  have he : B (transfer (push v)) v = 0 := (hadj _ _).trans hp
  have hz : B (transfer (push v)) (v + z) = 0 := by rw [← hlift, hB.self_eq_zero]
  rw [map_add, he, zero_add] at hz
  simpa [hlift, hB.self_eq_zero] using hz

end CommSemiring

variable {R V W : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  [AddCommGroup W] [Module R W] {push : V →ₗ[R] W} {transfer : W →ₗ[R] V}
  {q : Rˣ} (hdeg : ∀ y, push (transfer y) = (q : R) • y)
  {v z : V} (hlift : transfer (push v) = v + z)

variable {B : LinearMap.BilinForm R V} {C : LinearMap.BilinForm R W}
  (hadj : IsAdjointPair C B transfer push)

include hdeg hadj
/-- The pairing of primitive components, Lawrence–Venkatesh (8.6).
Reflexivity is enough for the pairing formula. -/
theorem IsAdjointPair.restrict_apply_projectionOnto_ker (hB : B.IsRefl) (x y : V) :
    B.restrict (ker push)
      ((ker push).projectionOnto (range transfer) (isCompl_ker_range_of_comp_eq_smul hdeg) x)
      ((ker push).projectionOnto (range transfer) (isCompl_ker_range_of_comp_eq_smul hdeg) y) =
      B x y - (↑q⁻¹ : R) * C (push x) (push y) := by
  set pr := (ker push).projectionOnto (range transfer) (isCompl_ker_range_of_comp_eq_smul hdeg)
  have hz : B (pr x) (transfer (push y)) = 0 := by
    apply hB.eq_zero
    rw [hadj, mem_ker.mp (pr x).property, map_zero]
  rw [BilinForm.restrict_apply, LinearMap.domRestrict_apply,
    coe_projectionOnto_apply _ y, projection_ker_range_apply_of_comp_eq_smul hdeg y]
  simp only [map_sub, map_smul, hz, smul_zero, sub_zero]
  rw [coe_projectionOnto_apply, projection_ker_range_apply_of_comp_eq_smul hdeg x]
  simp [hadj (push x) y]

variable (hB : B.IsAlt)

include hB hlift

/-- Two twists of multiplicities `q - 1` and `1` on a pair of lifts act on
the primitive part as a single transvection with parameter `-q` along the
projection of the first lift. -/
theorem BilinForm.IsAlt.symplecticTransvection_mul_apply_ker (x : ker push) :
    (hB.symplecticTransvection v (1 - (q : R)) *
      hB.symplecticTransvection z (-1)).val x =
        (((hB.restrict (ker push)).symplecticTransvection
          ((ker push).projectionOnto (range transfer) (isCompl_ker_range_of_comp_eq_smul hdeg) v)
          (-(q : R))).val x : V) := by
  set pr := (ker push).projectionOnto (range transfer) (isCompl_ker_range_of_comp_eq_smul hdeg)
  have hx : B (transfer (push v)) x = 0 := by
    rw [hadj, mem_ker.mp x.property, map_zero]
  have hz : B z x = -B v x := by
    rw [hlift, map_add, LinearMap.add_apply] at hx
    exact eq_neg_of_add_eq_zero_right hx
  have hp : B.restrict (ker push) (pr v) x = B v x := by
    have he := hadj.restrict_apply_projectionOnto_ker hdeg hB.isRefl v x
    simpa only [projectionOnto_apply_left, mem_ker.mp x.property, map_zero, mul_zero,
      sub_zero] using he
  have hv := smul_projection_ker_of_transfer_eq_add hdeg hlift
  rw [Submodule.projection_apply] at hv
  have hortho := hadj.apply_eq_zero_of_transfer_eq_add q.isRegular.left (hdeg _) hlift hB
  simp only [Subgroup.coe_mul, mul_apply_eq_comp, hB.symplecticTransvection_apply,
    (hB.restrict (ker push)).symplecticTransvection_apply, map_add, map_smul,
    hortho, smul_zero, add_zero, hz, hp, Submodule.coe_add, Submodule.coe_smul_of_tower]
  linear_combination (norm := module) (B v x) • hv

end LinearMap
