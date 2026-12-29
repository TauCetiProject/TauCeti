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
theorem comap_localization_le_iff {p q : AddMonoidSpectrum N} :
    comap f.toAddMonoidHom p ≤ comap f.toAddMonoidHom q ↔ p ≤ q := by
  refine ⟨fun h z hz ↦ ?_, fun h _ hx ↦ mem_comap.mpr (h (mem_comap.mp hx))⟩
  have he := AddSubmonoid.LocalizationMap.sec_spec (f := f) z
  apply (mem_iff_of_add_eq f he).mpr
  exact mem_comap.mp (h (mem_comap.mpr ((mem_iff_of_add_eq f he).mp hz)))

private theorem numerator_mem_iff {p : AddMonoidSpectrum M} (hp : S ≤ p.face.toAddSubmonoid)
    {z : N} {a b : M} {d e : S} (ha : z + f d = f a) (hb : z + f e = f b) :
    a ∈ p.asIdeal ↔ b ∈ p.asIdeal := by
  have heq : f (a + e) = f (b + d) := by
    rw [map_add, map_add, ← ha, ← hb]
    exact add_right_comm ..
  obtain ⟨c, hc⟩ := f.exists_of_eq heq
  have h (s : S) : (s : M) ∉ p.asIdeal := mem_face.mp (hp s.property)
  simpa only [add_mem_iff, h, false_or, or_false] using
    (Iff.of_eq (congrArg (fun x ↦ x ∈ p.asIdeal) hc))

private theorem exists_comap_eq {p : AddMonoidSpectrum M} (hp : S ≤ p.face.toAddSubmonoid) :
    ∃ q, comap f.toAddMonoidHom q = p := by
  let A : Set N := {z | (f.sec z).1 ∈ p.asIdeal}
  have hA {z : N} {x : M} {s : S} (h : z + f s = f x) : z ∈ A ↔ x ∈ p.asIdeal :=
    numerator_mem_iff f hp (AddSubmonoid.LocalizationMap.sec_spec z) h
  have hmap (x : M) : f x ∈ A ↔ x ∈ p.asIdeal := hA (s := 0) (by simp)
  have hadd (z w : N) : z + w ∈ A ↔ z ∈ A ∨ w ∈ A := by
    have h : z + w + f ↑((f.sec z).2 + (f.sec w).2) = f ((f.sec z).1 + (f.sec w).1) := by
      rw [AddSubmonoid.coe_add, map_add, add_add_add_comm]
      simp only [AddSubmonoid.LocalizationMap.sec_spec, map_add]
    exact (hA h).trans add_mem_iff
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
  rw [mem_range_comap_localization_iff, Set.mem_Iic, ← face_le_face_iff]
  rfl

end TauCeti.AddMonoidSpectrum
