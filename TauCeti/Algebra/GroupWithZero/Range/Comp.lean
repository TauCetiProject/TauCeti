/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.GroupWithZero.Range

/-!
# The value group of a composite of monoid-with-zero homomorphisms

For monoid-with-zero homomorphisms `f : M →*₀ G` into a group with zero and `g : G →*₀ H` into a
nontrivial monoid with zero, the value group of `g.comp f` is the image of the value group of `f`
under the map `Gˣ →* Hˣ` induced by `g`. For instance, for valuations `v` and `w = g ∘ v` with `w`
coarser than `v`, the value group of `w` is the image of the value group of `v`.

This complements `TauCeti.Algebra.GroupWithZero.Range`.

## Main results

* `MonoidWithZeroHom.valueGroup_comp`: `(g.comp f).valueGroup` is the image of `f.valueGroup`
  under `Units.map g`.
-/

public section

namespace MonoidWithZeroHom

variable {M G H : Type*} [MonoidWithZero M] [GroupWithZero G] [MonoidWithZero H] [Nontrivial H]

/-- The value group of `g.comp f` is the image of the value group of `f` under the map
`Gˣ →* Hˣ` induced by `g`. -/
theorem valueGroup_comp (g : G →*₀ H) (f : M →*₀ G) :
    (g.comp f).valueGroup = f.valueGroup.map (Units.map (g : G →* H)) := by
  rw [valueGroup_def, valueGroup_def, MonoidHom.map_closure]
  congr 1
  ext δ
  simp only [Set.mem_image, SetLike.mem_coe, mem_valueMonoid_iff, Set.mem_preimage,
    Set.mem_range, comp_apply]
  constructor
  · rintro ⟨m, hm⟩
    have h0 : f m ≠ 0 := fun h0 ↦ δ.ne_zero (by rw [← hm, h0, map_zero])
    exact ⟨Units.mk0 _ h0, ⟨m, rfl⟩, Units.ext (by simpa using hm)⟩
  · rintro ⟨γ, ⟨m, hm⟩, rfl⟩
    exact ⟨m, by simp [hm]⟩

end MonoidWithZeroHom
