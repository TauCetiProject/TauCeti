/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Local.UnitFiltration
public import TauCeti.NumberTheory.Padics.UnitFiltration
public import TauCeti.NumberTheory.Cyclotomic.Tower
import TauCeti.NumberTheory.ClassFieldTheory.Local.ExplicitCyclotomicSymbol.ArtinMap
import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Cyclotomic.Surjectivity
import TauCeti.NumberTheory.LocalField.Herbrand.Bounds

/-!
# Upper ramification in the cyclotomic tower of ℚₚ

At integer depth `n`, the absolute upper ramification group acts on the roots of unity of
`p`-power order through precisely the units congruent to one modulo `p ^ n`.
This follows from unit-filtration reciprocity and the inverse-unit normalization of the
cyclotomic character on Artin symbols. On the `p ^ k`-th roots, the resulting exponents form
the kernel of reduction modulo `p ^ min n k`. For example, on ninth roots over `ℚ₃`,
depth one gives the exponents `1, 4, 7`, and depth two fixes every root. For finite
subextensions of the cyclotomic tower, the principal-unit index gives a uniform bound on the
upper ramification index and on the integral inverse Herbrand value.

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
  rw [← unitsToZModPow_comp_localCyclotomicCharacter, ← Subgroup.map_map,
    map_localCyclotomicCharacter_localAbsoluteUpperRamificationGroup]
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

section FiniteSubextension

open _root_.ValuativeRel _root_.IsLocalRing TauCeti.LocalFieldsRamification _root_.IntermediateField

variable (L : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p]))
  [Module.Finite ℚ_[p] L]
  [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [ValuativeExtension ℚ_[p] L]

/-- Every finite subextension of the full cyclotomic tower has upper ramification
index bounded by the principal-unit index, uniformly in the chosen subextension. -/
theorem index_upperRamificationGroup_le_index_unitsPrincipal_of_le_cyclotomicTower
    (hL : L ≤ cyclotomicTower p ℚ_[p] (AlgebraicClosure ℚ_[p])) (n : ℕ) :
    haveI : IsAbelianGalois ℚ_[p] L := IsAbelianGalois.of_algHom (IntermediateField.inclusion hL)
    (upperRamificationGroup ℚ_[p] L ⟨n, Nat.cast_mem_ramificationIndexDomain n⟩).index ≤
      (unitsPrincipal p n).index := by
  have : IsAbelianGalois ℚ_[p] L := IsAbelianGalois.of_algHom (IntermediateField.inclusion hL)
  let G := Field.absoluteGaloisGroup ℚ_[p]
  let H := localAbsoluteUpperRamificationGroup ℚ_[p]
    ⟨n, Nat.cast_mem_ramificationIndexDomain n⟩
  let χ := localCyclotomicCharacter p ℚ_[p]
  let ρ : G →* (L ≃ₐ[ℚ_[p]] L) := AlgEquiv.restrictNormalHom L
  have hχ : Function.Surjective χ := surjective_localCyclotomicCharacter_ratPadic p
  have hρ : Function.Surjective ρ :=
    AlgEquiv.restrictNormalHom_surjective (F := ℚ_[p]) (K₁ := L) (AlgebraicClosure ℚ_[p])
  have hχker : χ.ker = (cyclotomicTower p ℚ_[p] (AlgebraicClosure ℚ_[p])).fixingSubgroup := by
    rw [fixingSubgroup_cyclotomicTower]
    exact congrArg (fun f : G →* ℤ_[p]ˣ ↦ f.ker)
      (MonoidHom.ext (localCyclotomicCharacter_apply p ℚ_[p]))
  have hρker : ρ.ker = L.fixingSubgroup := L.restrictNormalHom_ker
  have hker : χ.ker ≤ ρ.ker :=
    hχker.le.trans ((IntermediateField.fixingSubgroup_le hL).trans hρker.symm.le)
  have hdiv : (H.map ρ).index ∣ (H.map χ).index := by
    rw [H.index_map ρ, H.index_map χ, ρ.range_eq_top_of_surjective hρ,
      χ.range_eq_top_of_surjective hχ]
    simp only [Subgroup.index_top, mul_one]
    exact Subgroup.index_dvd_of_le (sup_le_sup_left hker H)
  -- Expose the group and the two maps together so the absolute-filtration rewrites
  -- match their types, including the underlying absolute Galois group of `ρ`.
  change ((localAbsoluteUpperRamificationGroup ℚ_[p]
    ⟨n, Nat.cast_mem_ramificationIndexDomain n⟩).map (AlgEquiv.restrictNormalHom L)).index ∣
      ((localAbsoluteUpperRamificationGroup ℚ_[p]
        ⟨n, Nat.cast_mem_ramificationIndexDomain n⟩).map
        (localCyclotomicCharacter p ℚ_[p])).index at hdiv
  rw [map_restrictNormalHom_localAbsoluteUpperRamificationGroup,
    map_localCyclotomicCharacter_localAbsoluteUpperRamificationGroup] at hdiv
  exact Nat.le_of_dvd (unitsPrincipal p n).index_pos hdiv

/-- At each fixed integral upper depth, the integral inverse Herbrand value of
every finite cyclotomic subextension is bounded independently of the level. -/
theorem psiNat_le_mul_index_unitsPrincipal_of_le_cyclotomicTower
    (hL : L ≤ cyclotomicTower p ℚ_[p] (AlgebraicClosure ℚ_[p])) (n : ℕ) :
    haveI : IsAbelianGalois ℚ_[p] L := IsAbelianGalois.of_algHom (IntermediateField.inclusion hL)
    psiNat ℚ_[p] L n ≤ n * (unitsPrincipal p n).index := by
  have : IsAbelianGalois ℚ_[p] L := IsAbelianGalois.of_algHom (IntermediateField.inclusion hL)
  exact (psiNat_le_mul_index_upperRamificationGroup ℚ_[p] L n).trans
    (Nat.mul_le_mul_left n
      (index_upperRamificationGroup_le_index_unitsPrincipal_of_le_cyclotomicTower p L hL n))

end FiniteSubextension

end TauCeti.ClassFieldTheory
