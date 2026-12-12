/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Cyclotomic.Character
public import TauCeti.NumberTheory.ClassFieldTheory.Local.UnitFiltration
public import TauCeti.NumberTheory.Padics.UnitFiltration
import TauCeti.NumberTheory.ClassFieldTheory.Local.ExplicitCyclotomicSymbol.ArtinMap

/-!
# Upper ramification in the cyclotomic tower of ℚₚ

At integer depth `n`, the absolute upper ramification group acts on the roots of unity of
`p`-power order through precisely the units congruent to one modulo `p ^ n`.
This follows from unit-filtration reciprocity and the inverse-unit normalization of the
cyclotomic character on Artin symbols. On the `p ^ k`-th roots, the resulting exponents form
the kernel of reduction modulo `p ^ min n k`. For example, on ninth roots over `ℚ₃`,
depth one gives the exponents `1, 4, 7`, and depth two fixes every root.

## References

* J.-P. Serre, *Local Fields*, Chapter XV, §2 (the ramification theorem).
-/

public section

namespace TauCeti.ClassFieldTheory

variable (p : ℕ) [Fact p.Prime]

/-- The cyclotomic character maps the absolute upper ramification group of `ℚ_p` at depth
`n` onto the principal units of level `n`. At depth zero its image is all of `ℤ_pˣ`. -/
theorem map_localCyclotomicCharacter_localAbsoluteUpperRamificationGroup (n : ℕ) :
    (localAbsoluteUpperRamificationGroup ℚ_[p] ⟨n, Nat.cast_mem_ramificationIndexDomain n⟩).map
      (localCyclotomicCharacter p ℚ_[p]) = unitsPrincipal p n := by
  let q := QuotientGroup.mk' (commutator (Field.absoluteGaloisGroup ℚ_[p])).topologicalClosure
  let χ := (abelianizedLocalCyclotomicCharacter p ℚ_[p]).toMonoidHom
  have hχ : χ.comp q = localCyclotomicCharacter p ℚ_[p] :=
    MonoidHom.ext (abelianizedLocalCyclotomicCharacter_mk p ℚ_[p])
  rw [← hχ, ← Subgroup.map_map, ← map_artinMap_unitFiltration_eq_upper,
    ← map_unitsPrincipal_eq_unitFiltration, Subgroup.map_map, Subgroup.map_map]
  let ι := Units.map (algebraMap ℤ_[p] ℚ_[p]).toMonoidHom
  have hunit (u : ℤ_[p]ˣ) : χ (artinMap ℚ_[p] (ι u)) = u⁻¹ :=
    abelianizedLocalCyclotomicCharacter_artinMap_padic p (k := 0) (by simp [ι])
  ext u
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact hunit v ▸ (unitsPrincipal p n).inv_mem hv
  · intro hu
    exact ⟨u⁻¹, (unitsPrincipal p n).inv_mem hu, (hunit u⁻¹).trans (inv_inv u)⟩

/-- On the `p ^ k`-th roots of unity over `ℚ_p`, the exponents of automorphisms in upper
ramification depth `n` are exactly the units congruent to one modulo `p ^ min n k`. -/
theorem map_localModularCyclotomicCharacter_localAbsoluteUpperRamificationGroup (n k : ℕ) :
    (localAbsoluteUpperRamificationGroup ℚ_[p] ⟨n, Nat.cast_mem_ramificationIndexDomain n⟩).map
      (localModularCyclotomicCharacter ℚ_[p] (p ^ k)) =
        (ZMod.unitsMap (pow_dvd_pow p (min_le_right n k))).ker := by
  have hred : (PadicInt.unitsToZModPow k).toMonoidHom.comp (localCyclotomicCharacter p ℚ_[p]) =
      localModularCyclotomicCharacter ℚ_[p] (p ^ k) := by
    ext σ : 1
    apply Units.ext
    refine (PadicInt.coe_unitsToZModPow_apply k _).trans ?_
    rw [localCyclotomicCharacter_apply, localModularCyclotomicCharacter_apply,
      cyclotomicCharacter.toZModPow]
  rw [← hred, ← Subgroup.map_map, map_localCyclotomicCharacter_localAbsoluteUpperRamificationGroup]
  ext a
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact (PadicInt.unitsMap_unitsToZModPow _ u).trans
      (unitsToZModPow_eq_one_iff.mpr (unitsPrincipal_antitone p (min_le_left n k) hu))
  · intro ha
    obtain ⟨u, rfl⟩ := PadicInt.unitsToZModPow_surjective k a
    rw [MonoidHom.mem_ker, PadicInt.unitsMap_unitsToZModPow] at ha
    rcases le_total n k with h | h
    · rw [min_eq_left h] at ha
      exact ⟨u, unitsToZModPow_eq_one_iff.mp ha, rfl⟩
    · rw [min_eq_right h] at ha
      rw [ha]
      exact Subgroup.one_mem _

end TauCeti.ClassFieldTheory
