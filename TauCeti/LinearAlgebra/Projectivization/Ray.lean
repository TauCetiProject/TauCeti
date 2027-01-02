/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Projectivization.Action
public import TauCeti.LinearAlgebra.Projectivization.Basic
public import TauCeti.LinearAlgebra.Ray

/-!
# Rays and lines

Over an ordered field `K`, a ray of a vector space `V` spans a line. This gives a surjection
`Module.Ray.toProjectivization : Module.Ray K V → ℙ K V` from the sphere of rays to projective
space. Over a linearly ordered field it is two-to-one: its fibres are the pairs `{x, -x}` of
opposite rays. It commutes with every linear group action and with linear equivalences.

A linear form `f` on `V` has a sign on each ray. The rays on which `f` is positive form the open
hemisphere `Module.Ray.openHemisphere f`. The hemispheres of `f` and `-f` are disjoint and
exchanged by negation, and together they are the preimage of the affine chart
`Projectivization.linearProjectionDomain f` of the lines on which `f` does not vanish. Each of the
two is mapped bijectively onto that chart. So a subset of an affine chart has two lifts to the
sphere of rays, one in each hemisphere; this is how convex subsets of projective space are compared
with convex cones.

## Main definitions

* `Module.Ray.toProjectivization`: the line spanned by a ray.
* `Module.Ray.openHemisphere`: the rays on which a linear form is positive.

## Main results

* `Module.Ray.toProjectivization_eq_iff`: two rays span the same line exactly when they are equal
  or opposite.
* `Module.Ray.ncard_preimage_toProjectivization_singleton`: every line contains exactly two rays.
* `Module.Ray.preimage_toProjectivization_linearProjectionDomain`: the preimage of an affine chart
  is the union of two opposite hemispheres.
* `Module.Ray.bijOn_toProjectivization_openHemisphere`: a hemisphere is mapped bijectively onto the
  affine chart.
* `Module.Ray.smul_openHemisphere`: a linear group action carries hemispheres to hemispheres.

## References

* P.-L. Blayac, G. Viaggi, *Divisible convex sets with properly embedded cones*, Publ. Math. IHÉS
  141 (2025), 99–189, §3.1, which treats convex sets in the sphere of rays.
-/

public section

open Set
open scoped LinearAlgebra.Projectivization Pointwise

namespace Module.Ray

section Hemisphere

variable {R M : Type*} [CommSemiring R] [LinearOrder R] [IsStrictOrderedRing R]

section Semiring

variable [AddCommMonoid M] [Module R M]

/-- The open hemisphere of a linear form `f`: the rays on which `f` is positive. -/
def openHemisphere (f : M →ₗ[R] R) : Set (Module.Ray R M) :=
  {x | 0 < f x.someVector}

/-- The ray of `v` lies in the open hemisphere of `f` exactly when `f v` is positive. -/
@[simp]
theorem rayOfNeZero_mem_openHemisphere_iff {f : M →ₗ[R] R} {v : M} (hv : v ≠ 0) :
    rayOfNeZero R v hv ∈ openHemisphere f ↔ 0 < f v := by
  have h : SameRay R (rayOfNeZero R v hv).someVector v :=
    (ray_eq_iff (someVector_ne_zero _) hv).1 (someVector_ray _)
  obtain ⟨r, s, hr, hs, h⟩ := h.exists_pos (someVector_ne_zero _) hv
  have h' : r * f (rayOfNeZero R v hv).someVector = s * f v := by
    simpa only [map_smul, smul_eq_mul] using congr(f $h)
  rw [openHemisphere, mem_ofPred_eq, ← mul_pos_iff_of_pos_left hr, h', mul_pos_iff_of_pos_left hs]

/-- The zero form is positive on no ray. -/
@[simp]
theorem openHemisphere_zero : openHemisphere (0 : M →ₗ[R] R) = ∅ := by
  ext x
  simp [openHemisphere]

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

end Semiring

end Hemisphere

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
  have h : Projectivization.linearProjectionDomain (-f) =
      Projectivization.linearProjectionDomain f := by
    ext y
    simp [Projectivization.mem_linearProjectionDomain_iff]
  simpa only [h] using bijOn_toProjectivization_openHemisphere (-f)

end LinearOrder

end Field

end Module.Ray
