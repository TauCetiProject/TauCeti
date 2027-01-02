/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.HyperplaneArrangement.Geometric

/-!
# The localization of a hyperplane arrangement

The *localization* of an arrangement `A` at a set `s` of points is the arrangement of the
hyperplanes of `A` that contain `s`. It is central when `s` is nonempty. For an element `Y` of the
intersection poset `L(A)`, the elements of `L(A)` below `Y`, that is the flats containing `Y`, are
exactly the flats of the localization at `Y`. So every lower interval of an intersection poset is
the intersection poset of a central arrangement, and statements about central arrangements apply
locally to every arrangement. As an example, for a finite index type the codimension is submodular
on any two flats that meet.

## Main definitions

* `TauCeti.Arrangement.localization`: the arrangement of the hyperplanes that contain a set.
* `TauCeti.Arrangement.IntersectionPoset.iicOrderIsoLocalization`: the order isomorphism from the
  flats containing `Y` onto the intersection poset of the localization at `Y`.

## Main results

* `TauCeti.Arrangement.isCentral_localization`: the localization at a nonempty set is central.
* `TauCeti.Arrangement.IntersectionPoset.codim_add_codim_inf_le`: for a finite index type, if `Z`
  is the intersection of the flats `X` and `Y`, then
  `codim Z + codim (X ⊓ Y) ≤ codim X + codim Y`.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 1*, second edition, §3.11 (the subarrangement
  `𝒜_x`) and Proposition 3.11.2.
* P. Orlik, H. Terao, *Arrangements of Hyperplanes*, Springer, 1992, Chapter 1.
-/

public section

open OrderDual

namespace TauCeti.Arrangement

section Semiring

variable {K ι d : Type*} [Semiring K] [Fintype d] (A : Arrangement K ι d) (s : Set (d → K))

/-- The localization of `A` at a set `s` of points: the arrangement of the hyperplanes of `A` that
contain `s`, with the same equations. -/
def localization : Arrangement K {i // s ⊆ A.hyperplane i} d where
  normal i := A.normal i
  offset i := A.offset i
  normal_ne_zero i := A.normal_ne_zero i

@[simp]
theorem localization_normal (i : {i // s ⊆ A.hyperplane i}) :
    (A.localization s).normal i = A.normal i :=
  (rfl)

@[simp]
theorem localization_offset (i : {i // s ⊆ A.hyperplane i}) :
    (A.localization s).offset i = A.offset i :=
  (rfl)

@[simp]
theorem hyperplane_localization (i : {i // s ⊆ A.hyperplane i}) :
    (A.localization s).hyperplane i = A.hyperplane i := by
  ext x
  simp

/-- The flat of a set of indices of the localization is the flat of the same indices in `A`. -/
@[simp]
theorem flat_localization (B : Finset {i // s ⊆ A.hyperplane i}) :
    (A.localization s).flat B = A.flat (B.map (Function.Embedding.subtype _)) := by
  ext x
  simp

variable {A s}

/-- The localization at a nonempty set is central. -/
theorem isCentral_localization (hs : s.Nonempty) : (A.localization s).IsCentral :=
  let ⟨p, hp⟩ := hs
  (isCentral_iff_exists _).2 ⟨p, fun i ↦ by simpa using mem_hyperplane.1 (i.property hp)⟩

/-- The flats of the localization at `s` are the flats of `A` that contain `s`.

The priority is high so that `simp` uses this lemma before `mem_intersectionPoset_iff`, which would
give a flat indexed by a set of indices of the localization. -/
@[simp high]
theorem mem_intersectionPoset_localization_iff {X : (Set (d → K))ᵒᵈ} :
    X ∈ (A.localization s).IntersectionPoset ↔ X ∈ A.IntersectionPoset ∧ s ⊆ ofDual X := by
  classical
  simp only [mem_intersectionPoset_iff, flat_localization]
  constructor
  · rintro ⟨B, hB, rfl⟩
    refine ⟨⟨_, hB, rfl⟩, subset_flat_iff.2 fun i hi ↦ ?_⟩
    obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 hi
    exact j.property
  · rintro ⟨⟨B, hB, rfl⟩, hs⟩
    have hmap : (B.subtype (s ⊆ A.hyperplane ·)).map (Function.Embedding.subtype _) = B :=
      Finset.subtype_map_of_mem (subset_flat_iff.1 hs)
    exact ⟨B.subtype _, hmap.symm ▸ hB, by rw [hmap]⟩

namespace IntersectionPoset

/-- The flats of `A` that contain the flat `Y`, which are the elements of the intersection poset
below `Y`, are the elements of the intersection poset of the localization at `Y`. -/
def iicOrderIsoLocalization (Y : A.IntersectionPoset) :
    Set.Iic Y ≃o (A.localization (ofDual Y.val)).IntersectionPoset where
  toEquiv := (Equiv.subtypeSubtypeEquivSubtypeInter (· ∈ A.IntersectionPoset) (· ≤ Y.val)).trans
    (Equiv.subtypeEquivRight fun _ ↦ mem_intersectionPoset_localization_iff.symm)
  map_rel_iff' := Iff.rfl

/-- The isomorphism with the intersection poset of the localization does not change the underlying
set of a flat. -/
@[simp]
theorem val_iicOrderIsoLocalization (Y : A.IntersectionPoset) (X : Set.Iic Y) :
    (iicOrderIsoLocalization Y X).val = X.val.val :=
  (rfl)

/-- The inverse of the isomorphism with the intersection poset of the localization does not change
the underlying set of a flat. -/
@[simp]
theorem val_iicOrderIsoLocalization_symm (Y : A.IntersectionPoset)
    (Z : (A.localization (ofDual Y.val)).IntersectionPoset) :
    ((iicOrderIsoLocalization Y).symm Z).val.val = Z.val :=
  (rfl)

end IntersectionPoset

end Semiring

namespace IntersectionPoset

variable {K ι d : Type*} [Field K] [Fintype d] {A : Arrangement K ι d}

/-- A flat has the same codimension in `A` and in a localization of `A`. -/
@[simp]
theorem codim_iicOrderIsoLocalization (Y : A.IntersectionPoset) (X : Set.Iic Y) :
    codim (iicOrderIsoLocalization Y X) = codim X.val := by
  rw [codim_def, codim_def, val_iicOrderIsoLocalization]

/-- For a finite arrangement, codimension is submodular on flats that meet: if the flat `Z` is the
intersection of the flats `X` and `Y`, then `codim Z + codim (X ⊓ Y) ≤ codim X + codim Y`. The
arrangement need not be central. -/
theorem codim_add_codim_inf_le [Finite ι] {X Y Z : A.IntersectionPoset}
    (hZ : ofDual Z.val = ofDual X.val ∩ ofDual Y.val) :
    codim Z + codim (X ⊓ Y) ≤ codim X + codim Y := by
  -- `X` and `Y` are flats of the localization at `Z`, which is central.
  let e := iicOrderIsoLocalization Z
  let X' : Set.Iic Z := ⟨X, le_iff.2 (hZ.trans_subset Set.inter_subset_left)⟩
  let Y' : Set.Iic Z := ⟨Y, le_iff.2 (hZ.trans_subset Set.inter_subset_right)⟩
  have hA : (A.localization (ofDual Z.val)).IsCentral := isCentral_localization (nonempty Z)
  have hsup : supCentral hA (e X') (e Y') = e ⟨Z, Set.self_mem_Iic⟩ := by
    ext1
    simp [e, X', Y', hZ]
  have h := codim_supCentral_add_codim_inf_le hA (e X') (e Y')
  rwa [hsup, ← e.map_inf, codim_iicOrderIsoLocalization, codim_iicOrderIsoLocalization,
    codim_iicOrderIsoLocalization, codim_iicOrderIsoLocalization, Set.Iic.coe_inf] at h

end IntersectionPoset

end TauCeti.Arrangement
