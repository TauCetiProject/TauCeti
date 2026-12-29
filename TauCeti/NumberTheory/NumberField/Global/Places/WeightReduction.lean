/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Places.Weight
public import Mathlib.Topology.Instances.AddCircle.Defs
public import Mathlib.Algebra.Exact.Basic

/-!
# Integral weights and reduction modulo integers

The degree-zero integral families embed into the global weights. Their image is the
kernel of reduction modulo integers at every place. This gives the left part of
the weight sequence, before identifying local invariants with Brauer classes.

## References

* R. Kottwitz, *B(G) for all local and global fields* (2014), §10.6, pp. 47–48.
-/

public section

open Finsupp

namespace TauCeti.GlobalNumberFields

variable {K : Type*} [Field K]

/-- Both coefficient changes below commute with the finite sum defining degree. -/
private theorem degree_map {ι A B : Type*} [AddCommMonoid A] [AddCommMonoid B]
    (f : A →+ B) (x : ι →₀ A) : (mapRange f f.map_zero x).degree = f x.degree := by
  -- Express both degrees as finsupp sums so that the homomorphism passes through the sum.
  change (mapRange f f.map_zero x).sum (fun _ q ↦ q) = f (x.sum fun _ z ↦ z)
  rw [sum_mapRange_index (fun _ ↦ rfl), map_finsuppSum]

variable (K)

/-- Include the integral families of degree zero among the global weights. -/
noncomputable def integralWeight :
    (degree : (Place K →₀ ℤ) →+ ℤ).ker →+ globalWeight K :=
  ((mapRange.addMonoidHom (Int.castAddHom ℚ)).comp
    (degree : (Place K →₀ ℤ) →+ ℤ).ker.subtype).codRestrict (globalWeight K) fun x ↦ by
      refine (mem_globalWeight K _).mpr ⟨?_, fun w ↦ ?_⟩
      · exact (degree_map (Int.castAddHom ℚ) x.val).trans
          (by rw [AddMonoidHom.mem_ker.mp x.property, map_zero])
      · refine ⟨x.val (.inr w) + x.val (.inr w), ?_, fun _ ↦ ⟨_, rfl⟩⟩
        simp only [AddMonoidHom.comp_apply, AddSubgroup.subtype_apply,
          mapRange.addMonoidHom_apply, mapRange_apply, Int.coe_castAddHom, Int.cast_add,
          add_self_div_two]

/-- The slope of an integral weight is the given integer viewed in the rationals. -/
@[simp] theorem integralWeight_apply (x : (degree : (Place K →₀ ℤ) →+ ℤ).ker) (v : Place K) :
    (integralWeight K x).val v = (x.val v : ℚ) := by
  -- Projecting the codomain restriction gives the underlying map on finitely supported families.
  change mapRange (Int.castAddHom ℚ) (map_zero _) x.val v = _
  rw [mapRange_apply, Int.coe_castAddHom]

/-- Reduction of a global weight modulo integers at each place. -/
noncomputable def weightResidue : globalWeight K →+ (Place K →₀ AddCircle (1 : ℚ)) :=
  (mapRange.addMonoidHom (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℚ)))).comp
    (globalWeight K).subtype

/-- The residue at a place is the class of its slope modulo integers. -/
@[simp] theorem weightResidue_apply (x : globalWeight K) (v : Place K) :
    weightResidue K x v = (x.val v : AddCircle (1 : ℚ)) := by
  simp only [weightResidue, AddMonoidHom.comp_apply, AddSubgroup.subtype_apply,
    mapRange.addMonoidHom_apply, mapRange_apply, QuotientAddGroup.mk'_apply]

/-- The sum of the residues is zero, as required by the global invariant sequence. -/
theorem degree_weightResidue (x : globalWeight K) : (weightResidue K x).degree = 0 := by
  let f := QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℚ))
  exact (degree_map f x.val).trans (by rw [((mem_globalWeight K _).mp x.property).1, map_zero])

/-- Inclusion of the integral families loses no information. -/
theorem integralWeight_injective : Function.Injective (integralWeight K) := by
  intro x y h
  apply Subtype.ext
  exact mapRange_injective (Int.castAddHom ℚ) (map_zero _) Int.cast_injective
    (congrArg Subtype.val h)

/-- The weights with zero residues are exactly the integral families of degree zero. -/
theorem exact_integralWeight_weightResidue :
    Function.Exact (integralWeight K) (weightResidue K) := by
  intro x
  have hx : weightResidue K x = 0 ↔
      x.val ∈ Set.range (mapRange (Int.castAddHom ℚ) (map_zero _)) := by
    rw [range_mapRange, Finsupp.ext_iff]
    simp only [Set.mem_ofPred_eq, Set.mem_range, zero_apply]
    apply forall_congr'
    intro v
    rw [weightResidue_apply, AddCircle.coe_eq_zero_iff]
    simp only [zsmul_eq_mul, mul_one, Int.coe_castAddHom]
  rw [hx]
  constructor
  · rintro ⟨y, hy⟩
    have hz : y.degree = 0 := by
      apply Int.cast_injective (α := ℚ)
      rw [Int.cast_zero]
      -- Expose the bundled cast so that degree_map rewrites the degree of the lift.
      change Int.castAddHom ℚ y.degree = 0
      rw [← degree_map, hy]
      exact ((mem_globalWeight K _).mp x.property).1
    exact ⟨⟨y, AddMonoidHom.mem_ker.mpr hz⟩, Subtype.ext hy⟩
  · rintro ⟨y, rfl⟩
    exact ⟨y.val, rfl⟩

end TauCeti.GlobalNumberFields
