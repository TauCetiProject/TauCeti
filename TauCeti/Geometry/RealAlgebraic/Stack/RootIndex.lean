/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.RealAlgebraic.Stack.Delineation
public import TauCeti.Data.Finset.Sort

/-!
# The roots of one member of a delineation

For a delineation `D` of a family `P k x` of real polynomials, the distinct real roots of a member
are the stack values `D.root i x` at the positions `i` where the member has positive multiplicity.
These positions `D.rootIndices k` do not depend on `x`. So the increasing enumeration of the roots
of the member at `x` is the stack root at the corresponding position of the increasing
enumeration `D.rootOrderEmb k` of `D.rootIndices k`, uniformly over the base: the root with
exactly `a` distinct roots of the member below it is `D.root (D.rootOrderEmb k a) x`. In
particular a member has the same number of distinct real roots at every point.

## Main declarations

* `TauCeti.Delineation.rootIndices`: the stack positions of the roots of one member.
* `TauCeti.Delineation.rootOrderEmb`: their increasing enumeration.
* `TauCeti.Delineation.roots_toFinset_eq_image`: the distinct roots of a member are the stack
  values at its root positions.
* `TauCeti.Delineation.orderEmbOfFin_roots_toFinset`: the increasing enumeration of the roots of a
  member at `x` is `fun b ↦ D.root (D.rootOrderEmb k b) x`.
* `TauCeti.Delineation.mem_roots_toFinset_and_card_filter_lt_iff`: the root of a member with
  exactly `a` distinct roots below it is the stack root at position `D.rootOrderEmb k a`.
-/

public section

open Finset Polynomial

namespace TauCeti.Delineation

variable {X ι : Type*} [TopologicalSpace X] {P : ι → X → ℝ[X]} (D : Delineation P)

/-- The positions in the stack of the roots of the `k`-th member: the root functions in which it
has positive multiplicity. -/
def rootIndices (k : ι) : Finset (Fin D.count) :=
  {i | 0 < D.multiplicity k i}

/-- The increasing enumeration of the stack positions of the roots of the `k`-th member. -/
noncomputable def rootOrderEmb (k : ι) : Fin #(D.rootIndices k) ↪o Fin D.count :=
  (D.rootIndices k).orderEmbOfFin rfl

theorem mem_rootIndices {k : ι} {i : Fin D.count} :
    i ∈ D.rootIndices k ↔ 0 < D.multiplicity k i := by
  simp [rootIndices]

/-- The distinct real roots of a member are the stack values at its root positions. -/
theorem roots_toFinset_eq_image (k : ι) (x : X) :
    (P k x).roots.toFinset = (D.rootIndices k).image fun i ↦ D.root i x := by
  ext t
  simp only [Multiset.mem_toFinset, mem_roots', mem_image, mem_rootIndices]
  constructor
  · rintro ⟨hk, ht⟩
    obtain ⟨i, rfl⟩ := D.exists_root_eq k x hk t ht
    exact ⟨i, (D.multiplicity_pos_iff x).2 ⟨hk, ht⟩, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    exact (D.multiplicity_pos_iff x).1 hi

/-- A member has `#(D.rootIndices k)` distinct real roots at every point. -/
theorem card_roots_toFinset (k : ι) (x : X) :
    #(P k x).roots.toFinset = #(D.rootIndices k) := by
  rw [D.roots_toFinset_eq_image k x, card_image_of_injective _ (D.strictMono_root x).injective]

/-- The increasing enumeration of the distinct real roots of the `k`-th member at `x` is the
stack root at the corresponding root position of the member. -/
theorem orderEmbOfFin_roots_toFinset (k : ι) (x : X) (b : Fin #(D.rootIndices k)) :
    (P k x).roots.toFinset.orderEmbOfFin (D.card_roots_toFinset k x) b =
      D.root (D.rootOrderEmb k b) x := by
  refine (congrFun (orderEmbOfFin_unique (D.card_roots_toFinset k x) (fun b ↦ ?_)
    ((D.strictMono_root x).comp (D.rootOrderEmb k).strictMono)) b).symm
  rw [D.roots_toFinset_eq_image k x]
  exact mem_image_of_mem _ (orderEmbOfFin_mem _ _ _)

/-- **Root indices.** The root of the `k`-th member at `x` with exactly `a` distinct roots of
the member below it is the stack root at position `D.rootOrderEmb k a`. The enumeration does not
depend on the point. -/
theorem mem_roots_toFinset_and_card_filter_lt_iff {k : ι} {x : X} {a : ℕ} {t : ℝ} :
    t ∈ (P k x).roots.toFinset ∧ #{s ∈ (P k x).roots.toFinset | s < t} = a ↔
      ∃ h : a < #(D.rootIndices k), D.root (D.rootOrderEmb k ⟨a, h⟩) x = t := by
  simp only [← D.orderEmbOfFin_roots_toFinset k x, orderEmbOfFin_eq_iff]
  refine ⟨fun ⟨ht, hcard⟩ ↦ ⟨?_, ht, hcard⟩, fun ⟨_, h⟩ ↦ h⟩
  rw [← hcard, ← D.card_roots_toFinset k x]
  exact card_lt_card (filter_ssubset.2 ⟨t, ht, lt_irrefl t⟩)

end TauCeti.Delineation
