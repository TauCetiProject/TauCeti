/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.OfAssociative
public import TauCeti.Algebra.Lie.LowerCentralSeries
public import TauCeti.LinearAlgebra.Submodule.OppositeFiltration

/-!
# A normalizer and the opposite filtration

If the representation space is Noetherian and each operator is nilpotent, Engel’s
theorem gives a depth at which the lower central series vanishes. The argument
applies at any such depth. Each element of the Lie
algebra takes a layer into the next layer. A map that normalizes the Lie algebra
preserves every layer. If the difference of that map from the identity maps each complement
`C (k + 1)` of the next term into the complement `C k` of the current term,
the map is the identity.

For a split action with distinct weights on the successive quotients, this is the
linear algebra step that excludes a nontrivial normalizer in the opposite
unipotent group.

## References

* G. A. Margulis and G. M. Tomanov, *Invariant measures for actions of unipotent groups
  over local fields on homogeneous spaces*, Invent. Math. 116 (1994), §6, Lemma 6.8.
-/

public section

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]

namespace LieModule

variable (L : Type*) [LieRing L]

/-- If the lower central series vanishes at depth `d`, an intertwining map is
the identity when its difference from the identity lowers the complements. -/
theorem eq_id_of_lowerCentralSeries_eq_bot_of_intertwines [LieAlgebra K L] [LieRingModule L V]
    [LieModule K L V] {d : ℕ} (hd : lowerCentralSeries K L V d = ⊥)
    {C : ℕ → Submodule K V} (hc : ∀ k ≤ d, IsCompl (lowerCentralSeries K L V k).toSubmodule (C k))
    (g : Module.End K V) (hg : ∀ x : L, ∃ y : L, ∀ v, g ⁅x, v⁆ = ⁅y, g v⁆)
    (hu : ∀ k < d, ∀ v ∈ C (k + 1), g v - v ∈ C k) : g = LinearMap.id := by
  refine LinearMap.eq_id_of_isCompl_of_mapsTo_of_sub_mem ?_ ?_ hc g ?_ hu
  · rw [lowerCentralSeries_zero, LieSubmodule.top_toSubmodule]
  · rw [hd, LieSubmodule.bot_toSubmodule]
  · exact fun k _ _ hv ↦ lowerCentralSeries_le_comap L g hg k hv

end LieModule

namespace LieSubalgebra

variable (L : LieSubalgebra K (Module.End K V))

/-- Suppose the lower central series vanishes at depth `d`. If `g ∘ x = y ∘ g` for
each `x ∈ L` and some `y ∈ L`, and `g - 1` lowers the complements, then `g` is the identity.
For Noetherian `V` with each operator in `L` nilpotent, Engel's theorem gives such a depth. -/
theorem eq_id_of_lowerCentralSeries_eq_bot_of_intertwines {d : ℕ}
    (hd : LieModule.lowerCentralSeries K L V d = ⊥) {C : ℕ → Submodule K V}
    (hc : ∀ k ≤ d, IsCompl (LieModule.lowerCentralSeries K L V k).toSubmodule (C k))
    (g : Module.End K V) (hg : ∀ x ∈ L, ∃ y ∈ L, ∀ v, g (x v) = y (g v))
    (hu : ∀ k < d, ∀ v ∈ C (k + 1), g v - v ∈ C k) : g = LinearMap.id := by
  refine LieModule.eq_id_of_lowerCentralSeries_eq_bot_of_intertwines L hd hc g ?_ hu
  intro x
  obtain ⟨y, hy, he⟩ := hg x.val x.property
  refine ⟨⟨y, hy⟩, fun v ↦ ?_⟩
  simpa only [LieSubalgebra.coe_bracket_of_module, Module.End.lie_apply] using he v

end LieSubalgebra
