/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Prod

/-!
# The intersection and projection of an odd glued lattice

In an odd graded string, only the middle coordinate is mixed with the last definite
coordinate by gluing. Intersecting with the string leaves its original scaled coordinate
lattice. When the level element `π * π'` belongs to the coefficient ring, projecting
onto the string enlarges the middle lattice by its inverse, while intersecting with
the definite block requires the last coordinate to lie in `π O`.

The lattice uses the odd case of `New.gradedLatticeBasis` in
[`AdmissibleCombinations.lean`][glued-basis]. The membership formulas follow
`New.Grading.SpansLattice.mem_lattice_iff` and `New.gradedLatticeBasis_mulVec_apply_inl`
and `New.gradedLatticeBasis_mulVec_apply_inr` in [`StandardLines.lean`][standard-lines].
The intersection and projection computations follow the lemmas
`New.Grading.SpansLattice.mem_latticeMinus_iff`, `mem_latticePlus_iff` and
`mem_lattice_and_stringProj_eq_zero_iff` in the same file.

[glued-basis]: https://github.com/lsernau/grh-lean/blob/72fead1/grh/src/New/UpperBound/Seesaw/AdmissibleCombinations.lean
[standard-lines]: https://github.com/lsernau/grh-lean/blob/72fead1/grh/src/New/UpperBound/Seesaw/StandardLines.lean
-/

public section

namespace TauCeti

variable {R X I : Type*} [CommRing R] [DecidableEq I]

/-- The coordinate map from integral coefficients to the odd glued basis. -/
private def oddGluedCoordinates (O : Subring R) (mid : I) (u π π' : Rˣ) :
    ((X → O) × (I → O) × O) →ₗ[O] ((X → R) × (I → R) × R) :=
  let incl := Algebra.linearMap O R
  let scale := LinearMap.mulLeft O (u : R) ∘ₗ incl
  let middle := LinearMap.mulLeft O ((u : R) * ↑(π * π')⁻¹) ∘ₗ incl
  let last := LinearMap.mulLeft O (↑π'⁻¹ : R) ∘ₗ incl
  let definite : (X → O) →ₗ[O] (X → R) := LinearMap.pi fun j ↦ incl ∘ₗ LinearMap.proj j
  let string : ((I → O) × O) →ₗ[O] (I → R) :=
    LinearMap.pi fun i ↦ (scale ∘ₗ LinearMap.proj i).coprod (if i = mid then middle else 0)
  definite.prodMap (string.prod (last ∘ₗ LinearMap.snd O (I → O) O))

/-- The lattice in coordinates `(definite, string, last)` after gluing the last vector to
`mid`. The string basis is scaled by `u`; the last basis vector has last coordinate
`π'⁻¹` and middle coordinate `u * (π * π')⁻¹`. In the Hermitian application `π'`
is the conjugate of `π`, but the coordinate description uses no involution. -/
def oddGluedLattice (O : Subring R) (mid : I) (u π π' : Rˣ) :
    Submodule O ((X → R) × (I → R) × R) :=
  LinearMap.range (oddGluedCoordinates O mid u π π')

/-- A vector belongs to the glued lattice exactly when it is the indicated combination
with integral coordinates `x`, integral string coefficients `c` and integral last
coefficient `t`. In finite dimensions this describes the span of the glued basis. -/
theorem mem_oddGluedLattice_iff_exists_coefficients (O : Subring R) (mid : I) (u π π' : Rˣ)
    (x : X → R) (y : I → R) (z : R) :
    (x, y, z) ∈ oddGluedLattice O mid u π π' ↔
      (∀ j, x j ∈ O) ∧ ∃ (c : I → O) (t : O),
        z = (↑π'⁻¹ : R) * t ∧ ∀ i, y i = (u : R) * (c i : R) +
          if i = mid then (u : R) * (↑(π * π')⁻¹ : R) * t else 0 := by
  simp only [oddGluedLattice, LinearMap.mem_range, Prod.exists, oddGluedCoordinates,
    LinearMap.coe_prodMap, Prod.map_apply, LinearMap.prod_apply, Function.prod_apply,
    LinearMap.pi_apply, LinearMap.coprod_apply, LinearMap.comp_apply, LinearMap.proj_apply,
    LinearMap.snd_apply, LinearMap.mulLeft_apply,
    (apply_ite (DFunLike.coe : (O →ₗ[O] R) → O → R)), ite_apply, LinearMap.zero_apply,
    Algebra.linearMap_apply, Algebra.algebraMap_ofSubring, Subring.subtype_apply, Prod.mk.injEq,
    funext_iff]
  constructor
  · rintro ⟨a, c, t, hx, hy, hz⟩
    exact ⟨fun j ↦ hx j ▸ (a j).property, c, t, hz.symm, fun i ↦ (hy i).symm⟩
  · rintro ⟨hx, c, t, hz, hy⟩
    exact ⟨fun j ↦ ⟨x j, hx j⟩, c, t, fun _ ↦ rfl, fun i ↦ (hy i).symm, hz.symm⟩

/-- Membership means that the three blocks of coefficients in the glued basis are integral. -/
theorem mem_oddGluedLattice_iff (O : Subring R) (mid : I) (u π π' : Rˣ)
    (v : (X → R) × (I → R) × R) :
    v ∈ oddGluedLattice O mid u π π' ↔ (∀ x, v.1 x ∈ O) ∧ (π' : R) * v.2.2 ∈ O ∧
      ∀ i, (↑u⁻¹ : R) * v.2.1 i - (if i = mid then (↑π⁻¹ : R) * v.2.2 else 0) ∈ O := by
  obtain ⟨x, y, z⟩ := v
  have hInv (t : R) : (↑π⁻¹ : R) * ((↑π'⁻¹ : R) * t) = (↑(π * π')⁻¹ : R) * t := by
    simp [mul_left_comm, mul_assoc]
  rw [mem_oddGluedLattice_iff_exists_coefficients]
  constructor
  · rintro ⟨hx, c, t, rfl, hy⟩
    refine ⟨hx, by simp, fun i ↦ ?_⟩
    change (↑u⁻¹ : R) * y i - (if i = mid then _ else 0) ∈ O
    rw [hy i]
    by_cases hi : i = mid <;> simp [hi, hInv, mul_add, ← mul_assoc]
  · rintro ⟨hx, hz, hy⟩
    let t : O := ⟨(π' : R) * z, hz⟩
    have ht : z = (↑π'⁻¹ : R) * t := by simp [t]
    refine ⟨hx, fun i ↦ ⟨_, hy i⟩, t, ht, fun i ↦ ?_⟩
    have hmid : (↑π⁻¹ : R) * z = (↑(π * π')⁻¹ : R) * t := by rw [ht, hInv]
    by_cases hi : i = mid <;> simp [hi, hmid, mul_sub, ← mul_assoc]

/-- In the intersection with the string itself, the gluing contributes no enlargement:
all string coordinates belong to the single scaled coordinate lattice. -/
@[simp] theorem string_mem_oddGluedLattice_iff (O : Subring R) (mid : I) (u π π' : Rˣ) (y : I → R) :
    ((0 : X → R), y, 0) ∈ oddGluedLattice O mid u π π' ↔ ∀ i, (↑u⁻¹ : R) * y i ∈ O := by
  simp [mem_oddGluedLattice_iff]

/-- Multiplying the last-coordinate correction by the level leaves just the other factor. -/
private theorem oddGluedLevel_mul_correction {M : Type*} [CommMonoid M] (π π' : Mˣ) (z : M) :
    (π : M) * (π' : M) * ((↑π⁻¹ : M) * z) = (π' : M) * z := by
  rw [mul_comm (π : M) (π' : M), mul_assoc, Units.mul_inv_cancel_left]

/-- In the projection onto the string, only the middle lattice is enlarged, by
`(π * π')⁻¹`. The level element `π * π'` must belong to the coefficient ring. -/
@[simp high] theorem mem_map_oddGluedLattice_iff (O : Subring R) (mid : I) (u π π' : Rˣ)
    (hN : (π : R) * (π' : R) ∈ O) (y : I → R) :
    y ∈ (oddGluedLattice (X := X) O mid u π π').map
      (LinearMap.fst O (I → R) R ∘ₗ LinearMap.snd O (X → R) ((I → R) × R)) ↔
      ((π : R) * (π' : R)) * ((↑u⁻¹ : R) * y mid) ∈ O ∧
      ∀ i ≠ mid, (↑u⁻¹ : R) * y i ∈ O := by
  rw [Submodule.mem_map]
  simp only [LinearMap.comp_apply, LinearMap.fst_apply, LinearMap.snd_apply]
  constructor
  · rintro ⟨⟨x, y, z⟩, hv, rfl⟩
    obtain ⟨-, hz, hy⟩ := (mem_oddGluedLattice_iff O mid u π π' (x, y, z)).mp hv
    refine ⟨?_, fun i hi ↦ by simpa [hi] using hy i⟩
    have hm := O.add_mem (O.mul_mem hN (hy mid)) hz
    simpa only [ite_true, mul_sub, oddGluedLevel_mul_correction, sub_add_cancel] using hm
  · rintro ⟨hm, hy⟩
    let z : R := (π : R) * ((↑u⁻¹ : R) * y mid)
    refine ⟨(0, y, z), (mem_oddGluedLattice_iff O mid u π π' _).mpr
      ⟨fun _ ↦ O.zero_mem, ?_, ?_⟩, rfl⟩
    · simpa only [z, mul_assoc, mul_left_comm (π : R) (π' : R)] using hm
    · intro i
      obtain rfl | hi := eq_or_ne i mid
      · simp [z, ← mul_assoc]
      · simpa [hi] using hy i hi

/-- When the level element `π * π'` belongs to the coefficient ring, the last coordinate
in the intersection with the definite block ranges over `π O`. The other definite
coordinates remain integral. -/
@[simp] theorem definite_mem_oddGluedLattice_iff (O : Subring R) (mid : I) (u π π' : Rˣ)
    (hN : (π : R) * (π' : R) ∈ O) (x : X → R) (z : R) :
    (x, (0 : I → R), z) ∈ oddGluedLattice O mid u π π' ↔
      (∀ i, x i ∈ O) ∧ (↑π⁻¹ : R) * z ∈ O := by
  rw [mem_oddGluedLattice_iff]
  simp only [Pi.zero_apply, mul_zero, zero_sub]
  constructor
  · exact fun ⟨hx, _, h⟩ ↦ ⟨hx, by simpa using h mid⟩
  · rintro ⟨hx, hz⟩
    refine ⟨hx, ?_, fun i ↦ ?_⟩
    · simpa only [oddGluedLevel_mul_correction] using O.mul_mem hN hz
    · obtain rfl | hi := eq_or_ne i mid
      · simpa using hz
      · simp [hi]

end TauCeti
