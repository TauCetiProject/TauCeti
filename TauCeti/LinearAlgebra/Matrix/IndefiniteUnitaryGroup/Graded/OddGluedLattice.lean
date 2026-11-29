/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Pi

/-!
# The intersection and projection of an odd glued lattice

In an odd graded string, only the middle coordinate is mixed with the last definite
coordinate by gluing. Intersecting with the string leaves its original scaled coordinate
lattice. Projecting onto the string instead enlarges the middle lattice by the inverse
of the level element. The intersection with the definite block has the opposite effect:
its last coordinate must be divisible by the gluing parameter.

The coordinate computations follow `New.Grading.SpansLattice.mem_latticeMinus_iff`,
`mem_latticePlus_iff` and `mem_lattice_and_stringProj_eq_zero_iff` in
[`New/UpperBound/Seesaw/StandardLines.lean`][short-proof] of lsernau/grh-lean (revision `72fead1`).

[short-proof]: https://github.com/lsernau/grh-lean/tree/72fead1/grh
-/

public section

namespace TauCeti

variable {R X I : Type*} [CommRing R] [DecidableEq I]

/-- The lattice in coordinates `(definite, string, last)` after gluing the last vector to
`mid`. The string basis is scaled by `u`; the last basis vector has last coordinate
`π'⁻¹` and middle coordinate `u * (π * π')⁻¹`. In the Hermitian application `π'`
is the conjugate of `π`, but the coordinate description uses no involution. -/
def oddGluedLattice (O : Subring R) (mid : I) (u π π' : Rˣ) :
    Submodule O ((X → R) × (I → R) × R) where
  carrier := {v | (∀ x, v.1 x ∈ O) ∧ (π' : R) * v.2.2 ∈ O ∧
    ∀ i, (↑u⁻¹ : R) * v.2.1 i - (if i = mid then (↑π⁻¹ : R) * v.2.2 else 0) ∈ O}
  zero_mem' := by simp
  add_mem' := by
    rintro a b ⟨ha, ha', ha''⟩ ⟨hb, hb', hb''⟩
    refine ⟨fun x ↦ O.add_mem (ha x) (hb x), ?_, fun i ↦ ?_⟩
    · simpa only [Prod.snd_add, mul_add] using O.add_mem ha' hb'
    · by_cases hi : i = mid <;>
        simpa [hi, mul_add, add_sub_add_comm] using O.add_mem (ha'' i) (hb'' i)
  smul_mem' := by
    rintro c a ⟨ha, ha', ha''⟩
    refine ⟨fun x ↦ O.mul_mem c.property (ha x), ?_, fun i ↦ ?_⟩
    · simpa [Subring.smul_def, smul_eq_mul, mul_left_comm (π' : R)] using O.mul_mem c.property ha'
    · by_cases hi : i = mid <;>
        simpa [hi, Subring.smul_def, smul_eq_mul, mul_sub, mul_left_comm (↑u⁻¹ : R),
          mul_left_comm (↑π⁻¹ : R)] using O.mul_mem c.property (ha'' i)

/-- Membership means that the three blocks of coefficients in the glued basis are integral. -/
theorem mem_oddGluedLattice_iff (O : Subring R) (mid : I) (u π π' : Rˣ)
    (v : (X → R) × (I → R) × R) :
    v ∈ oddGluedLattice O mid u π π' ↔ (∀ x, v.1 x ∈ O) ∧ (π' : R) * v.2.2 ∈ O ∧
      ∀ i, (↑u⁻¹ : R) * v.2.1 i - (if i = mid then (↑π⁻¹ : R) * v.2.2 else 0) ∈ O := Iff.rfl

/-- A vector belongs to the glued lattice exactly when it is the indicated combination
with integral coordinates `x`, integral string coefficients `c` and integral last
coefficient `t`. In finite dimensions this describes the span of the glued basis. -/
theorem mem_oddGluedLattice_iff_exists_coefficients (O : Subring R) (mid : I) (u π π' : Rˣ)
    (x : X → R) (y : I → R) (z : R) :
    (x, y, z) ∈ oddGluedLattice O mid u π π' ↔
      (∀ j, x j ∈ O) ∧ ∃ (c : I → O) (t : O),
        z = (↑π'⁻¹ : R) * t ∧ ∀ i, y i = (u : R) * (c i : R) +
          if i = mid then (u : R) * (↑(π * π')⁻¹ : R) * t else 0 := by
  have hInv (t : R) : (↑π⁻¹ : R) * ((↑π'⁻¹ : R) * t) = (↑(π * π')⁻¹ : R) * t := by
    simp [mul_left_comm, mul_assoc]
  rw [mem_oddGluedLattice_iff]
  constructor
  · rintro ⟨hx, hz, hy⟩
    let t : O := ⟨(π' : R) * z, hz⟩
    have ht : z = (↑π'⁻¹ : R) * t := by simp [t, ← mul_assoc]
    refine ⟨hx, fun i ↦ ⟨_, hy i⟩, t, ht, fun i ↦ ?_⟩
    have hmid : (↑π⁻¹ : R) * z = (↑(π * π')⁻¹ : R) * t := by rw [ht, hInv]
    by_cases hi : i = mid <;> simp [hi, hmid, mul_sub, ← mul_assoc]
  · rintro ⟨hx, c, t, rfl, hy⟩
    refine ⟨hx, by simp [← mul_assoc], fun i ↦ ?_⟩
    dsimp only
    rw [hy i]
    by_cases hi : i = mid <;> simp [hi, hInv, mul_add, ← mul_assoc]

/-- In the intersection with the string itself, the gluing contributes no enlargement:
all string coordinates belong to the single scaled coordinate lattice. -/
@[simp] theorem string_mem_oddGluedLattice_iff (O : Subring R) (mid : I) (u π π' : Rˣ) (y : I → R) :
    ((0 : X → R), y, 0) ∈ oddGluedLattice O mid u π π' ↔ ∀ i, (↑u⁻¹ : R) * y i ∈ O := by
  simp [mem_oddGluedLattice_iff]

/-- In the projection onto the string, only the middle lattice is enlarged, by
`(π * π')⁻¹`. The level element `π * π'` must belong to the coefficient ring. -/
theorem mem_map_oddGluedLattice_iff (O : Subring R) (mid : I) (u π π' : Rˣ)
    (hN : (π : R) * (π' : R) ∈ O) (y : I → R) :
    y ∈ (oddGluedLattice (X := X) O mid u π π').map
      (LinearMap.fst O (I → R) R ∘ₗ LinearMap.snd O (X → R) ((I → R) × R)) ↔
      ((π : R) * (π' : R)) * ((↑u⁻¹ : R) * y mid) ∈ O ∧
      ∀ i ≠ mid, (↑u⁻¹ : R) * y i ∈ O := by
  constructor
  · rintro ⟨⟨x, y, z⟩, hv, rfl⟩
    obtain ⟨-, hz, hy⟩ := (mem_oddGluedLattice_iff O mid u π π' (x, y, z)).mp hv
    simp only [LinearMap.comp_apply, LinearMap.fst_apply, LinearMap.snd_apply]
    refine ⟨?_, fun i hi ↦ by simpa [hi] using hy i⟩
    have hm := O.add_mem (O.mul_mem hN (hy mid)) hz
    simpa only [ite_true, mul_sub, mul_comm (π : R) (π' : R), mul_assoc,
      ← mul_assoc (π : R) (↑π⁻¹ : R) z, Units.mul_inv, one_mul, sub_add_cancel] using hm
  · rintro ⟨hm, hy⟩
    let z : R := (π : R) * ((↑u⁻¹ : R) * y mid)
    refine ⟨(0, y, z), (mem_oddGluedLattice_iff O mid u π π' _).mpr
      ⟨fun _ ↦ O.zero_mem, ?_, ?_⟩, rfl⟩
    · simpa only [z, mul_assoc, mul_left_comm (π : R) (π' : R)] using hm
    · intro i
      obtain rfl | hi := eq_or_ne i mid
      · simp [z, ← mul_assoc]
      · simpa [hi] using hy i hi

/-- In the intersection with the definite block, the last coordinate belongs to `π O`.
The other definite coordinates remain integral. -/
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
    · simpa only [mul_comm (π : R) (π' : R), mul_assoc, ← mul_assoc (π : R) (↑π⁻¹ : R) z,
        Units.mul_inv, one_mul] using O.mul_mem hN hz
    · obtain rfl | hi := eq_or_ne i mid
      · simpa using hz
      · simp [hi]

end TauCeti
