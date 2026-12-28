/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Field.Subfield.Defs
public import Mathlib.GroupTheory.Index
import TauCeti.GroupTheory.Index.Two

/-!
# Units outside a subfield and subgroups of index two

An index-two subgroup of the multiplicative group of a division ring cannot be contained in
the units of a proper subfield. We prove this for preimages under homomorphisms.
-/

public section

namespace Subfield

/-- If the image of the units of `E` lies in `H` and `C ∩ H` has index two in `H`,
some unit outside the proper subfield `K` maps into `C`. -/
theorem exists_unit_notMem_and_map_mem_of_relIndex_eq_two
    {E G : Type*} [DivisionRing E] [Group G] (K : Subfield E) {x : E} (hx : x ∉ K)
    {C H : Subgroup G} (f : Eˣ →* G) (hf : ∀ u, f u ∈ H) (hi : C.relIndex H = 2) :
    ∃ u : Eˣ, (u : E) ∉ K ∧ f u ∈ C := by
  -- The images of x, x⁻¹ + 1 and their product x + 1 cannot all lie outside C.
  have hadd {y : E} (hy : y ∉ K) : y + 1 ∉ K :=
    mt (add_mem_cancel_right (y := y) K.one_mem).mp hy
  have hinv : x⁻¹ ∉ K := inv_mem_iff.not.mpr hx
  have hx0 : x ≠ 0 := fun h ↦ hx (h ▸ K.zero_mem)
  let a := Units.mk0 x hx0
  let d := Units.mk0 (x⁻¹ + 1) (fun h ↦ hadd hinv (h ▸ K.zero_mem))
  by_cases ha : f a ∈ C
  · exact ⟨a, hx, ha⟩
  by_cases hd : f d ∈ C
  · exact ⟨d, hadd hinv, hd⟩
  have had : (a : E) * d = x + 1 := by
    simp only [a, d, Units.val_mk0]
    rw [mul_add, mul_inv_cancel₀ hx0, mul_one, add_comm]
  refine ⟨a * d, ?_, ?_⟩
  · rw [Units.val_mul, had]
    exact hadd hx
  · rw [map_mul, Subgroup.mul_mem_iff_of_relIndex_eq_two hi (hf a) (hf d)]
    exact iff_of_false ha hd

end Subfield
