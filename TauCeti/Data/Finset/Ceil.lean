/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Set.Finite.Basic

/-!
# Rounding up to a finite set

For a finite set `D` of a linear order `ι` and `t : WithTop ι`, `Finset.ceil D t` is the least
element of `D` which is at least `t`, and `⊤` if there is none. For a random time
`τ : Ω → WithTop ι`, the composite `D.ceil ∘ τ` rounds `τ` up to `D`; it takes finitely many
values, and it is the discretization of a stopping time used to approximate it by stopping times
with finite range. Its convergence as `D` grows is in `TauCeti.Topology.Order.DenseSet`.

## Main definitions

* `Finset.ceil D t`: the least element of the finite set `D` above `t : WithTop ι`, or `⊤`.

## Main statements

* `Finset.ceil_le_coe_iff`: `D.ceil t ≤ u` iff some point of `D` lies in `[t, u]`.
* `Finset.ceil_eq_top_iff`: `D.ceil t = ⊤` iff no point of `D` is at least `t`.
* `Finset.ceil_mono`, `Finset.ceil_le_ceil_of_subset`: the ceiling is monotone in `t` and
  antitone in `D`.
* `Finset.finite_range_ceil`: the ceiling takes finitely many values.

## Provenance

Adapted from brownian-motion (https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne:
file `BrownianMotion/Auxiliary/DenseCountable.lean` by Rémy Degenne, declarations
`Finset.ceil`, `Finset.le_ceil`, `Finset.ceil_le`, `Finset.mem_of_ceil_eq_coe`,
`Finset.ceil_le_coe_iff`, `Finset.ceil_ne_top`, `Finset.ceil_coe_of_mem`, `Finset.ceil_mono`,
`Finset.ceil_le_ceil_of_subset`, `Finset.finite_range_ceil`, `Finset.finite_range_ceil_comp`,
`Finset.untopA_ceil_mem`, `Finset.le_untopA_ceil`, `Finset.untopA_ceil_le`,
`Finset.coe_untopA_ceil`.
-/

public section

namespace Finset

section Ceil

variable {ι : Type*} [LinearOrder ι] {D D' : Finset ι} {t : WithTop ι} {u : ι}

/-- The ceiling of `t : WithTop ι` in the finite set `D`: the least element of `D` which is at
least `t`, or `⊤` if there is none. For a random time `τ`, `D.ceil ∘ τ` rounds `τ` up to `D`. -/
noncomputable def ceil (D : Finset ι) (t : WithTop ι) : WithTop ι :=
  (D.filter fun u : ι ↦ t ≤ (u : WithTop ι)).min

lemma le_ceil (D : Finset ι) (t : WithTop ι) : t ≤ D.ceil t :=
  Finset.le_min fun _ hu ↦ (Finset.mem_filter.1 hu).2

lemma ceil_le (hu : u ∈ D) (htu : t ≤ u) : D.ceil t ≤ u :=
  Finset.min_le (Finset.mem_filter.2 ⟨hu, htu⟩)

/-- A finite value of the ceiling is a point of `D`. -/
lemma mem_of_ceil_eq_coe (h : D.ceil t = u) : u ∈ D :=
  (Finset.mem_filter.1 (Finset.mem_of_min h)).1

lemma ceil_le_coe_iff : D.ceil t ≤ u ↔ ∃ v ∈ D, v ≤ u ∧ t ≤ v := by
  refine ⟨fun h ↦ ?_, fun ⟨v, hv, hvu, htv⟩ ↦ (ceil_le hv htv).trans (WithTop.coe_le_coe.2 hvu)⟩
  obtain ⟨v, hv⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_le_ne_top WithTop.coe_ne_top h)
  exact ⟨v, mem_of_ceil_eq_coe hv.symm, WithTop.coe_le_coe.1 (hv ▸ h), hv ▸ le_ceil D t⟩

lemma ceil_ne_top (hu : u ∈ D) (htu : t ≤ u) : D.ceil t ≠ ⊤ :=
  ne_top_of_le_ne_top WithTop.coe_ne_top (ceil_le hu htu)

/-- The ceiling is `⊤` exactly when no point of `D` is at least `t`. -/
lemma ceil_eq_top_iff : D.ceil t = ⊤ ↔ ∀ u ∈ D, ¬ t ≤ u := by
  refine ⟨fun h u hu htu ↦ ceil_ne_top hu htu h, fun h ↦ ?_⟩
  by_contra hne
  obtain ⟨v, hv⟩ := WithTop.ne_top_iff_exists.1 hne
  exact h v (mem_of_ceil_eq_coe hv.symm) (hv ▸ le_ceil D t)

@[simp]
lemma ceil_empty (t : WithTop ι) : (∅ : Finset ι).ceil t = ⊤ :=
  ceil_eq_top_iff.2 fun _ hu ↦ absurd hu (Finset.notMem_empty _)

@[simp]
lemma ceil_top (D : Finset ι) : D.ceil ⊤ = ⊤ :=
  top_le_iff.1 (le_ceil D ⊤)

@[simp]
lemma ceil_coe_of_mem (hu : u ∈ D) : D.ceil u = u :=
  le_antisymm (ceil_le hu le_rfl) (le_ceil D u)

lemma ceil_mono (D : Finset ι) : Monotone D.ceil := fun _ _ hst ↦
  Finset.le_min fun _ hv ↦ ceil_le (Finset.mem_filter.1 hv).1 (hst.trans (Finset.mem_filter.1 hv).2)

/-- The ceiling in a larger finite set is smaller. -/
lemma ceil_le_ceil_of_subset (h : D ⊆ D') (t : WithTop ι) : D'.ceil t ≤ D.ceil t :=
  Finset.min_mono (Finset.filter_subset_filter _ h)

/-- The ceiling in `D` takes its values in `D` and `⊤`, hence finitely many values. -/
lemma finite_range_ceil (D : Finset ι) : (Set.range D.ceil).Finite := by
  refine ((D.finite_toSet.image ((↑) : ι → WithTop ι)).insert ⊤).subset ?_
  rintro _ ⟨t, rfl⟩
  rcases eq_or_ne (D.ceil t) ⊤ with h | h
  · exact h ▸ Set.mem_insert _ _
  · obtain ⟨u, hu⟩ := WithTop.ne_top_iff_exists.1 h
    exact hu ▸ Set.mem_insert_of_mem _ ⟨u, mem_of_ceil_eq_coe hu.symm, rfl⟩

lemma finite_range_ceil_comp {Ω : Type*} (D : Finset ι) (τ : Ω → WithTop ι) :
    (Set.range (D.ceil ∘ τ)).Finite :=
  D.finite_range_ceil.subset (Set.range_comp_subset_range τ D.ceil)

end Ceil

/-! The ceiling of a time `t : ι` in a finite set containing a point above `t` is not `⊤`, and the
following lemmas describe it as an element of `ι`. -/

section CeilUntop

variable {ι : Type*} [LinearOrder ι] [Nonempty ι] {D : Finset ι} {t u : ι}

lemma untopA_ceil_mem (hu : u ∈ D) (htu : t ≤ u) : (D.ceil t).untopA ∈ D := by
  obtain ⟨v, hv⟩ := WithTop.ne_top_iff_exists.1 (ceil_ne_top hu (WithTop.coe_le_coe.2 htu))
  rw [← hv]
  exact mem_of_ceil_eq_coe hv.symm

lemma le_untopA_ceil (hu : u ∈ D) (htu : t ≤ u) : t ≤ (D.ceil t).untopA :=
  (WithTop.le_untopA_iff (ceil_ne_top hu (WithTop.coe_le_coe.2 htu))).2 (le_ceil D t)

lemma untopA_ceil_le (hu : u ∈ D) (htu : t ≤ u) : (D.ceil t).untopA ≤ u :=
  WithTop.untopA_le (ceil_le hu (WithTop.coe_le_coe.2 htu))

lemma coe_untopA_ceil (hu : u ∈ D) (htu : t ≤ u) :
    ((D.ceil t).untopA : WithTop ι) = D.ceil t := by
  rw [WithTop.untopA_eq_untop (ceil_ne_top hu (WithTop.coe_le_coe.2 htu)), WithTop.coe_untop]

end CeilUntop

end Finset
