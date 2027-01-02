/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Ray

/-!
# The antipodal map and open hemispheres of rays

The antipodal map of the rays `Module.Ray R M` of a module over an ordered ring is negation. It is
also the action of `-1 : ℤˣ` (`Module.Ray.neg_one_intUnits_smul`).

A linear form `f` on `M` has a sign on each ray. The rays on which `f` is positive form the open
hemisphere `Module.Ray.openHemisphere f`. The hemispheres of `f` and `-f` are disjoint and exchanged
by the antipodal map. Linear group actions and linear equivalences carry hemispheres to hemispheres.

## Main definitions

* `Module.Ray.openHemisphere`: the rays on which a linear form is positive.

## Main results

* `Module.Ray.rayOfNeZero_mem_openHemisphere_iff`: the ray of `v` lies in the hemisphere of `f`
  exactly when `f v` is positive.
* `Module.Ray.smul_openHemisphere`, `Module.Ray.image_map_openHemisphere`: linear group actions and
  linear equivalences carry hemispheres to hemispheres.
* `Module.Ray.disjoint_openHemisphere_neg`: opposite hemispheres are disjoint.

## References

* P.-L. Blayac, G. Viaggi, *Divisible convex sets with properly embedded cones*, Publ. Math. IHÉS
  141 (2025), 99–189, §3.1, which treats convex sets in the sphere of rays.
-/

public section

open Set
open scoped Pointwise

namespace Module.Ray

section Antipodal

variable {R M : Type*} [CommRing R] [PartialOrder R] [IsStrictOrderedRing R] [AddCommGroup M]
  [Module R M]

/-- The antipodal map is the action of `-1 : ℤˣ`. -/
@[simp]
theorem neg_one_intUnits_smul (x : Module.Ray R M) : (-1 : ℤˣ) • x = -x := by
  induction x using Module.Ray.ind with | h v hv => simp [Units.smul_def]

end Antipodal

section Semiring

variable {R M : Type*} [CommSemiring R] [LinearOrder R] [IsStrictOrderedRing R] [AddCommMonoid M]
  [Module R M]

/-- The open hemisphere of a linear form `f`: the rays on which `f` is positive. -/
def openHemisphere (f : M →ₗ[R] R) : Set (Module.Ray R M) :=
  {x | 0 < f x.someVector}

/-- A ray lies in the open hemisphere of `f` exactly when `f` is positive on its chosen vector. -/
theorem mem_openHemisphere_iff {f : M →ₗ[R] R} {x : Module.Ray R M} :
    x ∈ openHemisphere f ↔ 0 < f x.someVector :=
  .rfl

/-- The ray of `v` lies in the open hemisphere of `f` exactly when `f v` is positive. -/
@[simp]
theorem rayOfNeZero_mem_openHemisphere_iff {f : M →ₗ[R] R} {v : M} (hv : v ≠ 0) :
    rayOfNeZero R v hv ∈ openHemisphere f ↔ 0 < f v := by
  have h : SameRay R (rayOfNeZero R v hv).someVector v :=
    (ray_eq_iff (someVector_ne_zero _) hv).1 (someVector_ray _)
  obtain ⟨r, s, hr, hs, h⟩ := h.exists_pos (someVector_ne_zero _) hv
  have h' : r * f (rayOfNeZero R v hv).someVector = s * f v := by
    simpa only [map_smul, smul_eq_mul] using congr(f $h)
  rw [mem_openHemisphere_iff, ← mul_pos_iff_of_pos_left hr, h', mul_pos_iff_of_pos_left hs]

/-- The zero form is positive on no ray. -/
@[simp]
theorem openHemisphere_zero : openHemisphere (0 : M →ₗ[R] R) = ∅ := by
  ext x
  simp [mem_openHemisphere_iff]

/-- A linear group action moves a ray into the hemisphere of `f` exactly when the ray lies in the
hemisphere of the pulled back form. -/
theorem smul_mem_openHemisphere_iff {G : Type*} [Group G] [DistribMulAction G M]
    [SMulCommClass G R M] [SMulCommClass R G M] {f : M →ₗ[R] R} {g : G} {x : Module.Ray R M} :
    g • x ∈ openHemisphere f ↔ x ∈ openHemisphere (f ∘ₗ DistribSMul.toLinearMap R M g) := by
  induction x using Module.Ray.ind with | h v hv => simp

/-- A linear group action carries the hemisphere of `f` to the hemisphere of `f ∘ g⁻¹`. -/
theorem smul_openHemisphere {G : Type*} [Group G] [DistribMulAction G M]
    [SMulCommClass G R M] [SMulCommClass R G M] (f : M →ₗ[R] R) (g : G) :
    g • openHemisphere f = openHemisphere (f ∘ₗ DistribSMul.toLinearMap R M g⁻¹) := by
  ext x
  rw [mem_smul_set_iff_inv_smul_mem, smul_mem_openHemisphere_iff]

/-- A linear equivalence moves a ray into the hemisphere of `f` exactly when the ray lies in the
hemisphere of the pulled back form. -/
@[simp]
theorem map_mem_openHemisphere_iff {N : Type*} [AddCommMonoid N] [Module R N] {e : M ≃ₗ[R] N}
    {f : N →ₗ[R] R} {x : Module.Ray R M} :
    map e x ∈ openHemisphere f ↔ x ∈ openHemisphere (f ∘ₗ e.toLinearMap) := by
  induction x using Module.Ray.ind with | h v hv => simp

/-- A linear equivalence `e` carries the hemisphere of `f` to the hemisphere of `f ∘ e⁻¹`. -/
theorem image_map_openHemisphere {N : Type*} [AddCommMonoid N] [Module R N] (e : M ≃ₗ[R] N)
    (f : M →ₗ[R] R) :
    map e '' openHemisphere f = openHemisphere (f ∘ₗ e.symm.toLinearMap) := by
  ext x
  rw [(map e).image_eq_preimage_symm, mem_preimage, map_symm, map_mem_openHemisphere_iff]

end Semiring

section Ring

variable {R M : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] [AddCommGroup M]
  [Module R M] {f : M →ₗ[R] R} {x : Module.Ray R M}

/-- The opposite of a ray lies in the hemisphere of `f` exactly when the ray lies in the hemisphere
of `-f`. -/
@[simp]
theorem neg_mem_openHemisphere_iff : -x ∈ openHemisphere f ↔ x ∈ openHemisphere (-f) := by
  induction x using Module.Ray.ind with | h v hv => simp

/-- The hemisphere of `-f` consists of the opposites of the rays in the hemisphere of `f`. -/
theorem openHemisphere_neg (f : M →ₗ[R] R) : openHemisphere (-f) = -openHemisphere f := by
  ext x
  rw [Set.mem_neg, neg_mem_openHemisphere_iff]

/-- Opposite hemispheres are disjoint. -/
theorem disjoint_openHemisphere_neg (f : M →ₗ[R] R) :
    Disjoint (openHemisphere f) (openHemisphere (-f)) := by
  rw [Set.disjoint_left]
  intro x
  induction x using Module.Ray.ind with | h v hv => simpa using le_of_lt

end Ring

end Module.Ray
