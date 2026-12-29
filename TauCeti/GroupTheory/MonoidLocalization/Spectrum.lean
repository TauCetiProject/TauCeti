/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.MonoidLocalization.Basic
public import TauCeti.Algebra.Group.MonoidSpectrum

/-!
# Prime ideals of monoid localizations

Pullback identifies the primes of a localization with the primes avoiding all denominators.
In particular, localizing at a face gives exactly the primes below its complementary prime.
This describes the points of the local affine chart at a point of a Kato fan.

The statements work for any localization map. No cancellation is needed, since equality
after adding a denominator preserves membership in a prime disjoint from the denominators.
-/

public section

namespace TauCeti.AddMonoidSpectrum

variable {M N : Type*} [AddCommMonoid M] [AddCommMonoid N] {S : AddSubmonoid M}

variable (f : S.LocalizationMap N)

/-- Membership of a fraction in a prime is detected on any numerator. -/
theorem mem_iff_of_add_eq {p : AddMonoidSpectrum N} {z : N} {d : S} {x : M}
    (h : z + f d = f x) : z ∈ p.asIdeal ↔ f x ∈ p.asIdeal := by
  rw [← h, add_mem_iff, or_iff_left (p.notMem_of_isAddUnit (f.map_addUnits d))]

/-- Pullback along a localization reflects and preserves inclusion of primes. -/
@[simp]
theorem comap_localization_le_iff {p q : AddMonoidSpectrum N} :
    comap f.toAddMonoidHom p ≤ comap f.toAddMonoidHom q ↔ p ≤ q := by
  refine ⟨fun h z hz ↦ ?_, fun h ↦ comap_mono f.toAddMonoidHom h⟩
  have he := AddSubmonoid.LocalizationMap.sec_spec (f := f) z
  apply (mem_iff_of_add_eq f he).mpr
  exact mem_comap.mp (h (mem_comap.mpr ((mem_iff_of_add_eq f he).mp hz)))

private theorem exists_comap_eq {p : AddMonoidSpectrum M} (hp : S ≤ p.face.toAddSubmonoid) :
    ∃ q, comap f.toAddMonoidHom q = p := by
  let A : Set N := {z | (f.sec z).1 ∈ p.asIdeal}
  have hA (x : M) (s : S) : f.mk' x s ∈ A ↔ x ∈ p.asIdeal := by
    obtain ⟨c, hc⟩ := f.exists_of_sec_mk' x s
    have h (d : S) : (d : M) ∉ p.asIdeal := mem_face.mp (hp d.property)
    simpa only [A, Set.mem_ofPred_eq, add_mem_iff, h, false_or] using
      (Iff.of_eq (congrArg (fun y ↦ y ∈ p.asIdeal) hc.symm))
  have hmap (x : M) : f x ∈ A ↔ x ∈ p.asIdeal := by
    rw [← f.mk'_zero, hA]
  have hadd (z w : N) : z + w ∈ A ↔ z ∈ A ∨ w ∈ A := by
    simpa only [A, Set.mem_ofPred_eq, f.mk'_add, f.mk'_sec] using
      (hA ((f.sec z).1 + (f.sec w).1) ((f.sec z).2 + (f.sec w).2)).trans add_mem_iff
  let I : AddSemigroupIdeal N := {
    carrier := A
    vadd_mem' := fun x y hy ↦ (hadd x y).mpr (.inr hy) }
  have hI : AddSemigroupIdeal.IsPrime I := by
    refine AddSemigroupIdeal.isPrime_iff.mpr ⟨?_, hadd⟩
    have h0 := hmap 0
    rw [map_zero] at h0
    exact mt h0.mp p.zero_notMem
  refine ⟨⟨I, hI⟩, ?_⟩
  ext x
  exact mem_comap.trans (hmap x)

/-- A prime comes from the localization exactly when it avoids every denominator. -/
theorem mem_range_comap_localization_iff {p : AddMonoidSpectrum M} :
    p ∈ Set.range (comap f.toAddMonoidHom) ↔ S ≤ p.face.toAddSubmonoid := by
  refine ⟨?_, exists_comap_eq f⟩
  rintro ⟨q, rfl⟩ x hx
  exact mem_face.mpr (mt mem_comap.mp (q.notMem_of_isAddUnit (f.map_addUnits ⟨x, hx⟩)))

/-- Localizing at the complementary face gives precisely the primes below a point. -/
theorem range_comap_localization_face (p : AddMonoidSpectrum M)
    (g : p.face.toAddSubmonoid.LocalizationMap N) :
    Set.range (comap g.toAddMonoidHom) = Set.Iic p := by
  ext q
  rw [mem_range_comap_localization_iff, Set.mem_Iic]
  exact (AddSubmonoid.giSaturation M).u_le_u_iff.trans face_le_face_iff

end TauCeti.AddMonoidSpectrum
