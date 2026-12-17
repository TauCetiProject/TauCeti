/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Determinant

import TauCeti.LinearAlgebra.Determinant.Prod

/-!
# The image and the determinant of `id - f` for an invertible `f`

For endomorphisms `P` and `Q` of a module with `Q ∘ₗ P = id`, the endomorphism `id - Q` factors as
`(-Q) ∘ₗ (id - P)`, and `-Q` has a unit determinant, inverse to that of `-P`. So `det (id - Q)` is
nonzero exactly when `det (id - P)` is, over every commutative ring. For instance, the condition
`det (1 - φ_*) ≠ 0` on the map induced by a homeomorphism `φ` is the same for `φ` and `φ⁻¹`.
Likewise, when `P` and `Q` are inverse to each other, `id - Q` and `id - P` have the same image,
so `φ` and `φ⁻¹` have the same coinvariants `H ⧸ (1 - φ_*)`.

For the second iterate of any endomorphism `f`, the factorization `1 - f ∘ₗ f = (1 - f) ∘ₗ (1 + f)`
gives `det (1 - f ∘ₗ f) = det (1 - f) * det (1 + f)`. For every power, `1 - f` divides
`1 - f ^ n`, so `det (1 - f)` divides `det (1 - f ^ n)`.

For two endomorphisms `A` and `B` of a finite free module `M`, the endomorphism
`(u, w) ↦ (A u - w, B w - u)` of `M × M`, whose kernel is the set of orbits `u ↦ w ↦ u` of the
pair, has determinant `det (1 - B ∘ₗ A)` times that of the exchange of factors. It is the
derivative of the displacement whose zeros are the orbits of period two of a map, and `B ∘ₗ A` the
derivative of the second iterate.

## Main results

* `LinearMap.det_id_sub_ne_zero_iff_of_comp_eq_id`: if `Q ∘ₗ P = id`, then `det (id - Q) ≠ 0`
  exactly when `det (id - P) ≠ 0`.
* `LinearMap.range_id_sub_eq_of_comp_eq_id`: if `P` and `Q` are inverse to each other, then
  `id - Q` and `id - P` have the same image.
* `LinearMap.det_one_sub_comp_self`: `det (1 - f ∘ₗ f) = det (1 - f) * det (1 + f)`.
* `LinearMap.det_one_sub_dvd_det_one_sub_pow`: `det (1 - f)` divides `det (1 - f ^ n)`.
* `LinearMap.det_prodMap_sub_prodComm`: the determinant of `(u, w) ↦ (A u - w, B w - u)` is
  `det (1 - B ∘ₗ A)` times that of the exchange of factors.
-/

public section

namespace LinearMap

/-- If `P` and `Q` are inverse to each other, then `id - Q` and `id - P` have the same image, since
`id - Q = -(id - P) ∘ₗ Q` and `id - P = -(id - Q) ∘ₗ P`. -/
theorem range_id_sub_eq_of_comp_eq_id {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    {P Q : M →ₗ[R] M} (hQP : Q ∘ₗ P = id) (hPQ : P ∘ₗ Q = id) :
    range (id - Q) = range (id - P) := by
  apply le_antisymm
  · rintro _ ⟨z, rfl⟩
    exact ⟨-Q z, by simp [← comp_apply P Q, hPQ, neg_add_eq_sub]⟩
  · rintro _ ⟨z, rfl⟩
    exact ⟨-P z, by simp [← comp_apply Q P, hQP, neg_add_eq_sub]⟩

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- If `Q ∘ₗ P = id`, then `det (id - Q) ≠ 0` exactly when `det (id - P) ≠ 0`, since
`id - Q = (-Q) ∘ₗ (id - P)` and `det (-Q)` is a unit, with inverse `det (-P)`. -/
theorem det_id_sub_ne_zero_iff_of_comp_eq_id {P Q : M →ₗ[R] M} (hQP : Q ∘ₗ P = id) :
    (id - Q).det ≠ 0 ↔ (id - P).det ≠ 0 := by
  have hsplit : id - Q = (-Q) ∘ₗ (id - P) := by
    rw [comp_sub, comp_id, neg_comp, hQP]
    abel
  have hunit : IsUnit (-Q).det :=
    .of_mul_eq_one _ (by rw [← det_comp, neg_comp, comp_neg, neg_neg, hQP, det_id])
  rw [hsplit, det_comp, ne_eq, ne_eq, hunit.mul_right_eq_zero]

/-- The determinant of `1 - f ∘ₗ f` is `det (1 - f) * det (1 + f)`, by the factorization
`1 - f ∘ₗ f = (1 - f) ∘ₗ (1 + f)`. -/
theorem det_one_sub_comp_self (f : M →ₗ[R] M) :
    (1 - f ∘ₗ f).det = (1 - f).det * (1 + f).det := by
  rw [← Module.End.mul_eq_comp, ← map_mul, mul_add, mul_one, sub_mul, one_mul, sub_add_sub_cancel]

/-- The determinant of `1 - f` divides that of `1 - f ^ n`, since `1 - f` divides `1 - f ^ n`
(`one_sub_dvd_one_sub_pow`). In particular `1 - f` is nondegenerate when `1 - f ^ n` is. -/
theorem det_one_sub_dvd_det_one_sub_pow (f : M →ₗ[R] M) (n : ℕ) :
    (1 - f).det ∣ (1 - f ^ n).det :=
  map_dvd LinearMap.det (one_sub_dvd_one_sub_pow f n)

/-- **The determinant of `(u, w) ↦ (A u - w, B w - u)`** is `det (1 - B ∘ₗ A)` times the
determinant of the exchange of the two factors, which is `±1`. The shear `(x, y) ↦ (x, y + B x)`
and the exchange carry the map to the block triangular map `(u, w) ↦ (-u + A w, (B ∘ₗ A - 1) w)`.
-/
theorem det_prodMap_sub_prodComm [Module.Free R M] [Module.Finite R M] (A B : M →ₗ[R] M) :
    (A.prodMap B - (LinearEquiv.prodComm R M M : M × M →ₗ[R] M × M)).det =
      (LinearEquiv.prodComm R M M : M × M →ₗ[R] M × M).det * (1 - B ∘ₗ A).det := by
  set c : Module.End R (M × M) := (LinearEquiv.prodComm R M M : M × M →ₗ[R] M × M)
  set L : Module.End R (M × M) := id + inr R M M ∘ₗ B ∘ₗ fst R M M
  have hL : L.det = 1 := by
    rw [det_eq_det_snd_comp_comp_inr fun z ↦ by simp [L]]
    convert det_id (A := R) (M := M)
    ext
    simp [L]
  have hcc : c.det * c.det = 1 := by
    rw [← det_comp, show c ∘ₗ c = id from LinearMap.ext fun _ ↦ rfl, det_id]
  -- The shear and the exchange make the map block triangular.
  have hblock : L ∘ₗ (A.prodMap B - c) ∘ₗ c =
      Module.End.blockTriangular (-1 : Module.End R M) (B ∘ₗ A - 1) A := by
    refine LinearMap.ext fun z ↦ Prod.ext ?_ ?_
    · simp [L, c]
      abel
    · simp [L, c]
  have hneg : (B ∘ₗ A - 1).det = (-1 : Module.End R M).det * (1 - B ∘ₗ A).det := by
    rw [← det_comp]
    congr 1
    ext
    simp
  have hdet : (A.prodMap B - c).det * c.det = (1 - B ∘ₗ A).det := by
    have h := congrArg LinearMap.det hblock
    simp only [det_comp, hL, one_mul, Module.End.det_blockTriangular, hneg] at h
    rw [h, ← mul_assoc, ← det_comp,
      show (-1 : Module.End R M) ∘ₗ (-1) = 1 from LinearMap.ext fun _ ↦ by simp,
      Module.End.one_eq_id, det_id, one_mul]
  rw [← hdet]
  calc (A.prodMap B - c).det = (A.prodMap B - c).det * (c.det * c.det) := by rw [hcc, mul_one]
    _ = c.det * ((A.prodMap B - c).det * c.det) := mul_left_comm _ _ _

end LinearMap
