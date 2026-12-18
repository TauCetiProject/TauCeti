/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Engel
public import TauCeti.Algebra.Lie.LowerCentralSeries
public import TauCeti.LinearAlgebra.Submodule.OppositeFiltration

/-!
# A normalizer and the opposite filtration

Consider a Lie algebra of nilpotent endomorphisms. Its lower central series on the
representation space gives a finite decreasing filtration. Each element of the Lie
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

/-- A linear map that intertwines each action operator with another one preserves
each term of the lower central series of the module. -/
theorem lowerCentralSeries_le_comap [LieAlgebra K L] [LieRingModule L V] [LieModule K L V]
    (g : Module.End K V)
    (hg : ∀ x : L, ∃ y : L, ∀ v, g ⁅x, v⁆ = ⁅y, g v⁆) (k : ℕ) :
    (lowerCentralSeries K L V k).toSubmodule ≤
      (lowerCentralSeries K L V k).toSubmodule.comap g := by
  induction k with
  | zero => simp
  | succ k ih =>
    apply TauCeti.toSubmodule_lowerCentralSeries_succ_le
    intro x v hv
    obtain ⟨y, he⟩ := hg x
    rw [Submodule.mem_comap, he, LieSubmodule.mem_toSubmodule, lowerCentralSeries_succ]
    exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top y)
      (ih hv)

/-- For a nilpotent module, choose a depth where the lower central series vanishes.
An intertwining map is the identity if its difference from the identity maps the
complement at each positive index into the preceding complement up to this depth. -/
theorem exists_lowerCentralSeries_eq_bot_and_eq_id_of_intertwines (K V : Type*)
    [CommRing K] [LieAlgebra K L] [AddCommGroup V] [Module K V] [LieRingModule L V]
    [LieModule K L V] [IsNilpotent L V] :
    ∃ d, lowerCentralSeries K L V d = ⊥ ∧
      ∀ C : ℕ → Submodule K V,
      (∀ k ≤ d, IsCompl (lowerCentralSeries K L V k).toSubmodule (C k)) →
      ∀ g : Module.End K V, (∀ x : L, ∃ y : L, ∀ v, g ⁅x, v⁆ = ⁅y, g v⁆) →
      (∀ k < d, ∀ v ∈ C (k + 1), g v - v ∈ C k) → g = LinearMap.id := by
  obtain ⟨d, hd⟩ := (isNilpotent_iff K L V).mp inferInstance
  refine ⟨d, hd, fun C hc g hg hu ↦ ?_⟩
  apply LinearMap.eq_id_of_mapsTo_filtration_of_sub_mem_compl _ _ hc g _ hu
  · rw [lowerCentralSeries_zero, LieSubmodule.top_toSubmodule]
  · rw [hd, LieSubmodule.bot_toSubmodule]
  · exact fun k _ hv ↦ lowerCentralSeries_le_comap L g hg k hv

end LieModule

namespace LieSubalgebra

variable (L : LieSubalgebra K (Module.End K V))

/-- If each operator in `L` is nilpotent, there is a depth `d` where the lower central
series vanishes. Let `C k` complement its terms for `k ≤ d`. If for each `x ∈ L` we
have `g ∘ x = y ∘ g` for some `y ∈ L`, and `g - 1` maps `C (k + 1)` into `C k` for
`k < d`, then `g` is the identity. The depth is independent of `C` and `g`. -/
theorem exists_lowerCentralSeries_eq_bot_and_eq_id_of_intertwines [IsNoetherian K V]
    (hn : ∀ x ∈ L, IsNilpotent x) :
    ∃ d, LieModule.lowerCentralSeries K L V d = ⊥ ∧
      ∀ C : ℕ → Submodule K V,
      (∀ k ≤ d, IsCompl (LieModule.lowerCentralSeries K L V k).toSubmodule (C k)) →
      ∀ g : Module.End K V, (∀ x ∈ L, ∃ y ∈ L, ∀ v, g (x v) = y (g v)) →
      (∀ k < d, ∀ v ∈ C (k + 1), g v - v ∈ C k) → g = LinearMap.id := by
  have h : LieModule.IsNilpotent L V :=
    (LieModule.isNilpotent_iff_forall' (R := K)).mpr fun x ↦ hn x.val x.property
  obtain ⟨d, hd, ht⟩ :=
    LieModule.exists_lowerCentralSeries_eq_bot_and_eq_id_of_intertwines L K V
  refine ⟨d, hd, fun C hc g hg hu ↦ ht C hc g (fun x ↦ ?_) hu⟩
  obtain ⟨y, hy, he⟩ := hg x.val x.property
  exact ⟨⟨y, hy⟩, fun v ↦ he v⟩

end LieSubalgebra
