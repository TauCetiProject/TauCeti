/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Submodule.Saturation

import TauCeti.Algebra.Module.Submodule.Lattice
import TauCeti.Algebra.Module.Torsion.Localization

/-!
# The division hull of a subgroup

The division hull of a subgroup `Δ` of an abelian group `G` is the subgroup of elements of `G`
with a nonzero integer multiple in `Δ`. It is the saturation `Submodule.saturation ℤ⁰` of the
`ℤ`-submodule of `Δ`, seen as a subgroup. So it is a closure operator on subgroups.

## Main definitions

* `AddSubgroup.divisionHull`: the elements of `G` with a nonzero integer multiple in a subgroup.

## Main results

* `AddSubgroup.mem_divisionHull`: `x ∈ Δ.divisionHull ↔ ∃ n : ℤ, n ≠ 0 ∧ n • x ∈ Δ`.
* `AddSubgroup.le_divisionHull`, `AddSubgroup.divisionHull_mono` and
  `AddSubgroup.divisionHull_divisionHull`: the closure operator facts.
* `AddSubgroup.divisionHull_bot`: the division hull of `⊥` is the torsion subgroup.
* `AddSubgroup.comap_divisionHull` and `AddSubgroup.map_divisionHull_le`: the division hull and
  homomorphisms.
* `AddSubgroup.baseChange_toIntSubmodule_divisionHull`: a subgroup and its division hull have the
  same span after tensoring with `ℚ`.
-/

public section

open scoped nonZeroDivisors

namespace AddSubgroup

variable {G H : Type*} [AddCommGroup G] [AddCommGroup H]

/-- The division hull of `Δ`: the elements of `G` with a nonzero integer multiple in `Δ`. It is
the saturation of the `ℤ`-submodule of `Δ` by the nonzero integers. -/
def divisionHull (Δ : AddSubgroup G) : AddSubgroup G :=
  (Submodule.saturation ℤ⁰ Δ.toIntSubmodule).toAddSubgroup

/-- The `ℤ`-submodule of the division hull of `Δ` is the saturation of the `ℤ`-submodule of `Δ`
by the nonzero integers. -/
theorem toIntSubmodule_divisionHull (Δ : AddSubgroup G) :
    Δ.divisionHull.toIntSubmodule = Submodule.saturation ℤ⁰ Δ.toIntSubmodule := by
  rw [divisionHull, Submodule.toAddSubgroup_toIntSubmodule]

/-- An element lies in the division hull of `Δ` exactly when a nonzero integer multiple of it
lies in `Δ`. -/
@[simp]
theorem mem_divisionHull {Δ : AddSubgroup G} {x : G} :
    x ∈ Δ.divisionHull ↔ ∃ n : ℤ, n ≠ 0 ∧ n • x ∈ Δ := by
  simp [divisionHull, mem_nonZeroDivisors_iff_ne_zero]

/-- A subgroup lies in its division hull. -/
theorem le_divisionHull (Δ : AddSubgroup G) : Δ ≤ Δ.divisionHull :=
  fun x hx ↦ mem_divisionHull.2 ⟨1, one_ne_zero, by simpa using hx⟩

/-- The division hull is monotone. -/
theorem divisionHull_mono : Monotone (divisionHull (G := G)) := fun _ _ h _ hx ↦
  let ⟨n, hn, hx⟩ := mem_divisionHull.1 hx
  mem_divisionHull.2 ⟨n, hn, h hx⟩

/-- The division hull of the division hull is the division hull. -/
@[simp]
theorem divisionHull_divisionHull (Δ : AddSubgroup G) :
    Δ.divisionHull.divisionHull = Δ.divisionHull := by
  apply AddSubgroup.toIntSubmodule.injective
  rw [toIntSubmodule_divisionHull, toIntSubmodule_divisionHull]
  exact (Submodule.saturation ℤ⁰).idempotent _

/-- The division hull of the trivial subgroup is the torsion subgroup. -/
@[simp]
theorem divisionHull_bot : (⊥ : AddSubgroup G).divisionHull = AddCommGroup.torsion G := by
  rw [divisionHull, OrderIso.map_bot, Submodule.bot_saturation, Submodule.torsion_int]

/-- The preimage of the division hull of `Δ` under `f` is the division hull of the preimage
of `Δ`. -/
theorem comap_divisionHull (f : G →+ H) (Δ : AddSubgroup H) :
    Δ.divisionHull.comap f = (Δ.comap f).divisionHull := by
  ext x
  simp

/-- The image of the division hull of `Δ` under `f` lies in the division hull of the image
of `Δ`. -/
theorem map_divisionHull_le (f : G →+ H) (Δ : AddSubgroup G) :
    Δ.divisionHull.map f ≤ (Δ.map f).divisionHull :=
  map_le_iff_le_comap.2 <| (comap_divisionHull f _).symm ▸ divisionHull_mono (le_comap_map f Δ)

/-- A subgroup and its division hull have the same span after tensoring with `ℚ`, or with any
`ℚ`-algebra. -/
@[simp]
theorem baseChange_toIntSubmodule_divisionHull {B : Type*} [Ring B] [Algebra ℚ B]
    (Δ : AddSubgroup G) :
    Δ.divisionHull.toIntSubmodule.baseChange B = Δ.toIntSubmodule.baseChange B := by
  rw [toIntSubmodule_divisionHull]
  exact Submodule.baseChange_saturation
    (fun _ ↦ TauCeti.isUnit_algebraMap_int_of_mem_nonZeroDivisors) _

end AddSubgroup
