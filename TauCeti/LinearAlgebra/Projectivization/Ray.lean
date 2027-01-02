/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Projectivization.Action
public import TauCeti.LinearAlgebra.Projectivization.Basic
public import TauCeti.LinearAlgebra.Ray.Hemisphere

/-!
# Rays and lines

Over an ordered field `K`, a ray of a vector space `V` spans a line. This gives a surjection
`Module.Ray.toProjectivization : Module.Ray K V → ℙ K V` from the sphere of rays to projective
space. Over a linearly ordered field it is two-to-one: its fibres are the pairs `{x, -x}` of
opposite rays. It commutes with every linear group action and with linear equivalences.

The preimage of the affine chart `Projectivization.linearProjectionDomain f`, the lines on which a
linear form `f` does not vanish, is the union of the disjoint open hemispheres
`Module.Ray.openHemisphere f` and `Module.Ray.openHemisphere (-f)`. Each of the two is mapped
bijectively onto that chart. So a subset of an affine chart has two lifts to the sphere of rays, one
in each hemisphere; this is how convex subsets of projective space are compared with convex cones.

## Main definitions

* `Module.Ray.toProjectivization`: the line spanned by a ray.

## Main results

* `Module.Ray.toProjectivization_eq_iff`: two rays span the same line exactly when they are equal
  or opposite.
* `Module.Ray.ncard_preimage_toProjectivization_singleton`: every line contains exactly two rays.
* `Module.Ray.preimage_toProjectivization_linearProjectionDomain`: the preimage of an affine chart
  is the union of two opposite hemispheres.
* `Module.Ray.bijOn_toProjectivization_openHemisphere`: a hemisphere is mapped bijectively onto the
  affine chart.

## References

* P.-L. Blayac, G. Viaggi, *Divisible convex sets with properly embedded cones*, Publ. Math. IHÉS
  141 (2025), 99–189, §3.1, which treats convex sets in the sphere of rays.
-/

public section

open Set
open scoped LinearAlgebra.Projectivization

namespace Module.Ray

section Field

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

section PartialOrder

variable [PartialOrder K] [IsStrictOrderedRing K]

/-- The line spanned by a ray. -/
def toProjectivization : Module.Ray K V → ℙ K V :=
  Quotient.lift (fun v ↦ Projectivization.mk K (v : V) v.property) fun v w h ↦ by
    obtain ⟨r, s, hr, -, h⟩ := SameRay.exists_pos h v.property w.property
    refine (Projectivization.mk_eq_mk_iff' K _ _ _ _).2 ⟨r⁻¹ * s, ?_⟩
    rw [mul_smul, ← h, inv_smul_smul₀ hr.ne']

/-- The ray of `v` spans the line of `v`. -/
@[simp]
theorem toProjectivization_rayOfNeZero {v : V} (hv : v ≠ 0) :
    toProjectivization (rayOfNeZero K v hv) = .mk K v hv :=
  (rfl)

/-- The line of a ray is the line of its chosen vector. -/
theorem toProjectivization_eq_mk_someVector (x : Module.Ray K V) :
    toProjectivization x = .mk K x.someVector x.someVector_ne_zero := by
  rw [← toProjectivization_rayOfNeZero, someVector_ray]

/-- Every line is spanned by a ray. -/
theorem toProjectivization_surjective :
    Function.Surjective (toProjectivization : Module.Ray K V → ℙ K V) := fun y ↦
  ⟨rayOfNeZero K y.rep y.rep_ne_zero, by simp⟩

/-- Opposite rays span the same line. -/
@[simp]
theorem toProjectivization_neg (x : Module.Ray K V) :
    toProjectivization (-x) = toProjectivization x := by
  induction x using Module.Ray.ind with | h v hv =>
  rw [neg_rayOfNeZero, toProjectivization_rayOfNeZero, toProjectivization_rayOfNeZero]
  exact (Projectivization.mk_eq_mk_iff' K _ _ _ _).2 ⟨-1, by simp⟩

/-- Taking the line of a ray commutes with every linear group action. -/
@[simp]
theorem toProjectivization_smul {G : Type*} [Group G] [DistribMulAction G V] [SMulCommClass G K V]
    [SMulCommClass K G V] (g : G) (x : Module.Ray K V) :
    toProjectivization (g • x) = g • toProjectivization x := by
  induction x using Module.Ray.ind with | h v hv => simp

/-- Taking the line of a ray commutes with linear equivalences. -/
@[simp]
theorem toProjectivization_map {W : Type*} [AddCommGroup W] [Module K W] (e : V ≃ₗ[K] W)
    (x : Module.Ray K V) :
    toProjectivization (map e x) = e.mapProjectivization (toProjectivization x) := by
  induction x using Module.Ray.ind with | h v hv => simp

end PartialOrder

section LinearOrder

variable [LinearOrder K] [IsStrictOrderedRing K] {x y : Module.Ray K V}

/-- Two rays span the same line exactly when they are equal or opposite. -/
theorem toProjectivization_eq_iff :
    toProjectivization x = toProjectivization y ↔ x = y ∨ x = -y := by
  refine ⟨fun h ↦ ?_, by rintro (rfl | rfl) <;> simp⟩
  induction x using Module.Ray.ind with | h v hv =>
  induction y using Module.Ray.ind with | h w hw =>
  rw [toProjectivization_rayOfNeZero, toProjectivization_rayOfNeZero,
    Projectivization.mk_eq_mk_iff] at h
  obtain ⟨a, rfl⟩ := h
  rcases lt_or_gt_of_ne a.ne_zero with ha | ha
  · exact .inr <| by rw [← smul_rayOfNeZero a w hw, units_smul_of_neg a ha]
  · exact .inl <| by rw [← smul_rayOfNeZero a w hw, units_smul_of_pos a ha]

/-- The rays spanning the line of `x` are `x` and its opposite. -/
theorem preimage_toProjectivization_singleton (x : Module.Ray K V) :
    toProjectivization ⁻¹' {toProjectivization x} = {x, -x} := by
  ext y
  simp [toProjectivization_eq_iff]

/-- Every line contains exactly two rays. -/
theorem ncard_preimage_toProjectivization_singleton (y : ℙ K V) :
    (toProjectivization ⁻¹' {y} : Set (Module.Ray K V)).ncard = 2 := by
  obtain ⟨x, rfl⟩ := toProjectivization_surjective y
  rw [preimage_toProjectivization_singleton, ncard_pair x.ne_neg_self]

/-- The rays spanning a line of the affine chart of `f` are those on which `f` is positive and those
on which it is negative. -/
theorem preimage_toProjectivization_linearProjectionDomain (f : V →ₗ[K] K) :
    toProjectivization ⁻¹' Projectivization.linearProjectionDomain f =
      openHemisphere f ∪ openHemisphere (-f) := by
  ext x
  induction x using Module.Ray.ind with | h v hv => simp [lt_or_lt_iff_ne, eq_comm]

/-- The representative of a line of the affine chart of `f` on which `f` is one spans a ray in the
hemisphere of `f`. -/
theorem rayOfNeZero_normalizedRep_mem_openHemisphere {f : V →ₗ[K] K} {y : ℙ K V}
    (hy : y ∈ Projectivization.linearProjectionDomain f) :
    rayOfNeZero K (y.normalizedRep f) (Projectivization.normalizedRep_ne_zero hy) ∈
      openHemisphere f := by
  rw [rayOfNeZero_mem_openHemisphere_iff, Projectivization.apply_normalizedRep hy]
  exact one_pos

/-- **A hemisphere is a copy of the affine chart**: every line on which `f` does not vanish is
spanned by exactly one ray on which `f` is positive. -/
theorem bijOn_toProjectivization_openHemisphere (f : V →ₗ[K] K) :
    BijOn toProjectivization (openHemisphere f) (Projectivization.linearProjectionDomain f) := by
  refine ⟨fun x hx ↦ (preimage_toProjectivization_linearProjectionDomain f).ge (.inl hx),
    fun x hx y hy h ↦ ?_,
    fun y hy ↦ ⟨_, rayOfNeZero_normalizedRep_mem_openHemisphere hy, by simp [hy]⟩⟩
  refine (toProjectivization_eq_iff.1 h).resolve_right ?_
  rintro rfl
  exact (disjoint_openHemisphere_neg f).notMem_of_mem_left hy (neg_mem_openHemisphere_iff.1 hx)

/-- The opposite hemisphere of `f` is also mapped bijectively onto the affine chart of `f`. -/
theorem bijOn_toProjectivization_openHemisphere_neg (f : V →ₗ[K] K) :
    BijOn toProjectivization (openHemisphere (-f)) (Projectivization.linearProjectionDomain f) := by
  -- The antipodal map exchanges the two hemispheres and preserves lines.
  have h : BijOn (Equiv.neg (Module.Ray K V)) (openHemisphere (-f)) (openHemisphere f) :=
    (Equiv.neg _).bijOn fun _ ↦ neg_mem_openHemisphere_iff
  exact ((bijOn_toProjectivization_openHemisphere f).comp h).congr fun x _ ↦ by simp

end LinearOrder

end Field

end Module.Ray
