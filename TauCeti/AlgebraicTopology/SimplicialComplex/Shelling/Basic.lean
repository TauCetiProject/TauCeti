/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialComplex.Pure
import Mathlib.Data.Finset.Sort

/-!
# Shellings of simplicial complexes

A shelling of a finite simplicial complex, pure of dimension `d`, is a linear order of its facets
in which every facet after the first meets the union of the earlier ones in a nonempty union of
its own ridges (faces of dimension `d - 1`). A complex is shellable when it has a shelling. A
shelling builds the complex one simplex at a time with control over each attachment, and it
is a finite certificate for topological properties of the realization.

The definition `PreAbstractSimplicialComplex.IsShelling` is the usual combinatorial form: for
facets `F i`, `F j` with `i < j` there is `k < j` such that `F i ∩ F j ⊆ F k` and `F k ∩ F j` has
`d` vertices. It makes sense in dimension `0`, where the ridge is the empty face and every order
is a shelling. `PreAbstractSimplicialComplex.isShelling_succ_iff` is the equivalence with the
geometric form in positive dimension. The void complex is shellable in every dimension, as it
is pure in every dimension.

The facets are indexed by an arbitrary linear order `κ`. This allows the shelling of a link to be
indexed by a subtype and the shelling of a join by a lexicographic product; shellability itself is
defined with `κ = Fin t`, and any finite linear order may be used to prove it.

## Main definitions

* `PreAbstractSimplicialComplex.IsShelling K d F`: the family `F` is a shelling of `K`.
* `PreAbstractSimplicialComplex.IsShellable K d`: `K` has a shelling with finitely many facets of
  dimension `d`.

## Main statements

* `PreAbstractSimplicialComplex.isShelling_succ_iff`: the geometric form of the definition.
* `PreAbstractSimplicialComplex.isShelling_map_iff`,
  `PreAbstractSimplicialComplex.isShellable_map_iff`: injective relabelling preserves and reflects
  shellings and shellability.
* `PreAbstractSimplicialComplex.isShelling_zero_iff`,
  `PreAbstractSimplicialComplex.isShellable_zero_iff`: in dimension `0` every order of the vertices
  is a shelling, and the shellable complexes are the finite pure ones.
* `PreAbstractSimplicialComplex.isShellable_simplex`,
  `PreAbstractSimplicialComplex.isShelling_simplexBoundary`: a simplex is shellable, and
  every order of the facets of the boundary of a simplex is a shelling.

## References

* M. L. Wachs, *Poset topology: tools and applications*, arXiv:math/0602226v2, Lecture 3, §3.1.
* A. Björner, *Posets, regular CW complexes and Bruhat order*, European J. Combin. 5 (1984), 7–16.
-/

public section

open Finset
open TauCeti.PreAbstractSimplicialComplex (ofGenerators mem_ofGenerators)

namespace PreAbstractSimplicialComplex

variable {ι κ : Type*} [DecidableEq ι] [LinearOrder κ]
  {K : PreAbstractSimplicialComplex ι} {d : ℕ} {F : κ → Finset ι}

/-- A **shelling** of a complex `K` that is pure of dimension `d`: a family `F` of faces with
`d + 1` vertices, indexed by a linear order, such that every face lies in a member of the family
and, for `i < j`, the intersection `F i ∩ F j` lies in some `F k` with `k < j` that shares a ridge
(`d` vertices) with `F j`. The members are distinct (`IsShelling.injective`) and are exactly the
facets of `K` (`IsShelling.mem_range_iff`). -/
structure IsShelling (K : PreAbstractSimplicialComplex ι) (d : ℕ) (F : κ → Finset ι) : Prop where
  /-- The members of a shelling are faces. -/
  mem : ∀ j, F j ∈ K
  /-- The members of a shelling have `d + 1` vertices. -/
  card_eq : ∀ j, #(F j) = d + 1
  /-- Every face lies in a member of the shelling. -/
  exists_subset : ∀ σ ∈ K, ∃ j, σ ⊆ F j
  /-- The intersection with an earlier facet lies in a ridge shared with an earlier facet. -/
  exists_card_inter_eq : ∀ ⦃i j⦄, i < j → ∃ k < j, F i ∩ F j ⊆ F k ∧ #(F k ∩ F j) = d

/-- A complex is **shellable** in dimension `d` when finitely many facets with `d + 1` vertices form
a shelling. The void complex is shellable in every dimension. -/
def IsShellable (K : PreAbstractSimplicialComplex ι) (d : ℕ) : Prop :=
  ∃ (t : ℕ) (F : Fin t → Finset ι), IsShelling K d F

/-- Shellability unfolds to the existence of a shelling indexed by some `Fin t`. -/
theorem isShellable_iff : IsShellable K d ↔ ∃ (t : ℕ) (F : Fin t → Finset ι), IsShelling K d F :=
  (Iff.rfl)

namespace IsShelling

/-- The facets in a shelling are pairwise distinct. -/
theorem injective (h : IsShelling K d F) : Function.Injective F := by
  refine .of_lt_imp_ne fun i j hij heq => ?_
  obtain ⟨k, -, hsub, hcard⟩ := h.exists_card_inter_eq hij
  rw [heq, inter_self] at hsub
  rw [inter_eq_right.mpr hsub, h.card_eq] at hcard
  omega

/-- A complex with a shelling of dimension `d` is pure of dimension `d`. -/
theorem isPure (h : IsShelling K d F) : IsPure K d := isPure_iff.mpr fun σ hσ =>
  (h.exists_subset σ hσ).elim fun j hj => ⟨F j, h.mem j, hj, h.card_eq j⟩

/-- The members of a shelling are exactly the faces with `d + 1` vertices. -/
theorem mem_range_iff (h : IsShelling K d F) {σ : Finset ι} :
    σ ∈ Set.range F ↔ σ ∈ K ∧ #σ = d + 1 := by
  refine ⟨by rintro ⟨j, rfl⟩; exact ⟨h.mem j, h.card_eq j⟩, fun ⟨hσ, hcard⟩ => ?_⟩
  obtain ⟨j, hj⟩ := h.exists_subset σ hσ
  exact ⟨j, (eq_of_subset_of_card_le hj (by rw [h.card_eq, hcard])).symm⟩

/-- The index type of a shelling is nonempty exactly when the complex is not void. -/
theorem nonempty_iff (h : IsShelling K d F) : Nonempty κ ↔ K ≠ ⊥ := by
  refine ⟨fun ⟨j⟩ hK => notMem_bot (hK ▸ h.mem j), fun hK => ?_⟩
  obtain ⟨σ, hσ, -⟩ := exists_mem_notMem_of_lt (bot_lt_iff_ne_bot.mpr hK)
  exact ⟨(h.exists_subset σ hσ).choose⟩

/-- Reindexing a shelling along an order isomorphism gives a shelling. -/
theorem comp_orderIso {κ' : Type*} [LinearOrder κ'] (h : IsShelling K d F) (e : κ' ≃o κ) :
    IsShelling K d (F ∘ e) where
  mem j := h.mem (e j)
  card_eq j := h.card_eq (e j)
  exists_subset σ hσ :=
    let ⟨j, hj⟩ := h.exists_subset σ hσ
    ⟨e.symm j, by simpa using hj⟩
  exists_card_inter_eq i j hij :=
    let ⟨k, hk, hkj⟩ := h.exists_card_inter_eq (e.lt_iff_lt.mpr hij)
    ⟨e.symm k, e.symm_apply_lt.mpr hk, by simpa using hkj⟩

/-- A shelling indexed by any finite linear order shows that the complex is shellable. -/
theorem isShellable [Finite κ] (h : IsShelling K d F) : IsShellable K d :=
  have := Fintype.ofFinite κ
  ⟨_, _, h.comp_orderIso (Fintype.orderIsoFinOfCardEq κ rfl)⟩

end IsShelling

/-- A shellable complex is pure. -/
theorem IsShellable.isPure (h : IsShellable K d) : IsPure K d :=
  let ⟨_, _, hF⟩ := h
  hF.isPure

/-- A shellable complex has finitely many faces. -/
theorem IsShellable.finite_faces (h : IsShellable K d) : K.faces.Finite := by
  obtain ⟨t, F, hF⟩ := h
  refine (univ.biUnion fun j => (F j).powerset).finite_toSet.subset fun σ hσ => ?_
  simpa using hF.exists_subset σ hσ

/-- The void complex is shellable in every dimension. -/
@[simp]
theorem isShellable_bot : IsShellable (⊥ : PreAbstractSimplicialComplex ι) d :=
  ⟨0, Fin.elim0, fun j => j.elim0, fun j => j.elim0, fun _ hσ => (notMem_bot hσ).elim,
    fun i => i.elim0⟩

/-- **The geometric form of a shelling.** In dimension `d + 1`, a family of distinct facets
covering `K` is a shelling exactly when each facet other than the first meets the complex generated
by the earlier ones in a nonvoid complex that is pure of dimension `d`. -/
theorem isShelling_succ_iff :
    IsShelling K (d + 1) F ↔
      Function.Injective F ∧ (∀ j, F j ∈ K ∧ #(F j) = d + 2) ∧ (∀ σ ∈ K, ∃ j, σ ⊆ F j) ∧
        ∀ j, (∃ i, i < j) → simplex (F j) ⊓ ofGenerators (F '' Set.Iio j) ≠ ⊥ ∧
          IsPure (simplex (F j) ⊓ ofGenerators (F '' Set.Iio j)) d := by
  have hmem {j : κ} {ρ : Finset ι} : ρ ∈ simplex (F j) ⊓ ofGenerators (F '' Set.Iio j) ↔
      ρ.Nonempty ∧ ∃ k < j, ρ ⊆ F k ∩ F j := by
    simp only [mem_inf, mem_simplex, mem_ofGenerators, Set.exists_mem_image, Set.mem_Iio,
      subset_inter_iff]
    grind
  refine ⟨fun h => ⟨h.injective, fun j => ⟨h.mem j, h.card_eq j⟩, h.exists_subset, ?_⟩,
    fun ⟨hinj, hF, hcov, h⟩ => ⟨fun j => (hF j).1, fun j => (hF j).2, hcov, ?_⟩⟩
  · -- The ridges provided by the shelling are faces of the intersection.
    have hridge {i j : κ} (hij : i < j) : ∃ τ ∈ simplex (F j) ⊓ ofGenerators (F '' Set.Iio j),
        F i ∩ F j ⊆ τ ∧ #τ = d + 1 := by
      obtain ⟨k, hk, hsub, hcard⟩ := h.exists_card_inter_eq hij
      exact ⟨F k ∩ F j, hmem.mpr ⟨card_pos.mp (by omega), k, hk, Subset.rfl⟩,
        subset_inter hsub inter_subset_right, hcard⟩
    rintro j ⟨i, hij⟩
    refine ⟨fun hbot => ?_, isPure_iff.mpr fun ρ hρ => ?_⟩
    · obtain ⟨τ, hτ, -⟩ := hridge hij
      exact notMem_bot (hbot ▸ hτ)
    · obtain ⟨-, l, hl, hρl⟩ := hmem.mp hρ
      obtain ⟨τ, hτ, hsub, hcard⟩ := hridge hl
      exact ⟨τ, hτ, hρl.trans hsub, hcard⟩
  · intro i j hij
    obtain ⟨hne, hpure⟩ := h j ⟨i, hij⟩
    -- Extend `F i ∩ F j`, or any face if this is empty, to a ridge in the intersection.
    obtain ⟨τ, hτ, hsub, hcard⟩ : ∃ τ ∈ simplex (F j) ⊓ ofGenerators (F '' Set.Iio j),
        F i ∩ F j ⊆ τ ∧ #τ = d + 1 := by
      rcases (F i ∩ F j).eq_empty_or_nonempty with hempty | hnonempty
      · obtain ⟨σ, hσ, -⟩ := exists_mem_notMem_of_lt (bot_lt_iff_ne_bot.mpr hne)
        obtain ⟨τ, hτ, -, hcard⟩ := hpure.exists_coface hσ
        exact ⟨τ, hτ, hempty ▸ empty_subset τ, hcard⟩
      · exact hpure.exists_coface (hmem.mpr ⟨hnonempty, i, hij, Subset.rfl⟩)
    obtain ⟨-, k, hk, hτk⟩ := hmem.mp hτ
    refine ⟨k, hk, hsub.trans (hτk.trans inter_subset_left), le_antisymm ?_ ?_⟩
    · by_contra! hlt
      have hkj : F k ⊆ F j := inter_eq_left.mp <|
        eq_of_subset_of_card_le inter_subset_left (by rw [(hF k).2]; omega)
      exact hk.ne (hinj (eq_of_subset_of_card_le hkj (by rw [(hF k).2, (hF j).2])))
    · exact hcard ▸ card_le_card hτk

/-- **Shellings in dimension zero.** Every order of the vertices is a shelling: a family is a
shelling of dimension `0` exactly when it lists distinct singletons that cover the complex. -/
theorem isShelling_zero_iff :
    IsShelling K 0 F ↔
      Function.Injective F ∧ (∀ j, F j ∈ K ∧ #(F j) = 1) ∧ ∀ σ ∈ K, ∃ j, σ ⊆ F j := by
  refine ⟨fun h => ⟨h.injective, fun j => ⟨h.mem j, h.card_eq j⟩, h.exists_subset⟩,
    fun ⟨hinj, hF, hcov⟩ => ⟨fun j => (hF j).1, fun j => (hF j).2, hcov, fun i j hij =>
      ⟨i, hij, inter_subset_left, ?_⟩⟩⟩
  have hne := hinj.ne hij.ne
  -- Distinct singletons are disjoint.
  obtain ⟨a, ha⟩ := card_eq_one.mp (hF i).2
  obtain ⟨b, hb⟩ := card_eq_one.mp (hF j).2
  rw [ha, hb] at hne ⊢
  grind

/-- In dimension `0` a complex is shellable exactly when it is pure and has finitely many
faces. -/
theorem isShellable_zero_iff : IsShellable K 0 ↔ IsPure K 0 ∧ K.faces.Finite := by
  refine ⟨fun h => ⟨h.isPure, h.finite_faces⟩, fun ⟨hpure, hfin⟩ => ?_⟩
  have := hfin.to_subtype
  obtain ⟨t, ⟨e⟩⟩ := Finite.exists_equiv_fin K.faces
  refine ⟨t, fun j => (e.symm j).val, isShelling_zero_iff.mpr
    ⟨Subtype.val_injective.comp e.symm.injective, fun j => ⟨(e.symm j).property, ?_⟩,
      fun σ hσ => ⟨e ⟨σ, hσ⟩, by simp⟩⟩⟩
  exact le_antisymm (hpure.card_le (e.symm j).property)
    (card_pos.mpr (K.isRelLowerSet_faces (e.symm j).property).1)

/-- For an injective relabelling `f` of the vertices, the images of the members of a family form a
shelling of the image complex exactly when the family is a shelling. -/
@[simp]
theorem isShelling_map_iff {ι' : Type*} [DecidableEq ι'] {f : ι → ι'} (hf : Function.Injective f) :
    IsShelling (K.map f) d (fun j => (F j).image f) ↔ IsShelling K d F := by
  have hmem : (∀ j, (F j).image f ∈ K.map f) ↔ ∀ j, F j ∈ K := by
    simp only [image_mem_map_iff hf]
  have hcard : (∀ j, #((F j).image f) = d + 1) ↔ ∀ j, #(F j) = d + 1 := by
    simp only [card_image_of_injective _ hf]
  have hcov : (∀ τ ∈ K.map f, ∃ j, τ ⊆ (F j).image f) ↔ ∀ σ ∈ K, ∃ j, σ ⊆ F j := by
    simp [mem_map_iff, image_subset_image_iff hf]
  have hinter : (∀ ⦃i j⦄, i < j → ∃ k < j, (F i).image f ∩ (F j).image f ⊆ (F k).image f ∧
      #((F k).image f ∩ (F j).image f) = d) ↔
      ∀ ⦃i j⦄, i < j → ∃ k < j, F i ∩ F j ⊆ F k ∧ #(F k ∩ F j) = d := by
    simp only [← image_inter _ _ hf, image_subset_image_iff hf, card_image_of_injective _ hf]
  exact ⟨fun ⟨h₁, h₂, h₃, h₄⟩ => ⟨hmem.mp h₁, hcard.mp h₂, hcov.mp h₃, hinter.mp h₄⟩,
    fun ⟨h₁, h₂, h₃, h₄⟩ => ⟨hmem.mpr h₁, hcard.mpr h₂, hcov.mpr h₃, hinter.mpr h₄⟩⟩

/-- Injective relabelling of the vertices preserves and reflects shellability. -/
@[simp]
theorem isShellable_map_iff {ι' : Type*} [DecidableEq ι'] {f : ι → ι'} (hf : Function.Injective f) :
    IsShellable (K.map f) d ↔ IsShellable K d := by
  refine ⟨fun ⟨t, G, hG⟩ => ?_, fun ⟨t, F, hF⟩ => ⟨t, _, (isShelling_map_iff hf).mpr hF⟩⟩
  choose F _ hFG using fun j => mem_map_iff.mp (hG.mem j)
  obtain rfl : (fun j => (F j).image f) = G := funext hFG
  exact ⟨t, F, (isShelling_map_iff hf).mp hG⟩

/-- A simplex is shellable: its only facet is a shelling. -/
theorem isShellable_simplex {V : Finset ι} (hV : #V = d + 1) : IsShellable (simplex V) d :=
  ⟨1, fun _ => V, fun _ => self_mem_simplex.mpr (card_pos.mp (by omega)), fun _ => hV,
    fun _ hσ => ⟨0, (mem_simplex.mp hσ).2⟩, fun i j hij => by omega⟩

/-- Every order of the facets of the boundary of a simplex is a shelling. The facets are the
complements of the vertices, so an order of the facets is given by an enumeration `e` of the
vertices. -/
theorem isShelling_simplexBoundary {V : Finset ι} (hV : #V = d + 2) (e : κ ≃ V) :
    IsShelling (simplexBoundary V) d fun j => V.erase (e j) where
  mem j := mem_simplexBoundary.mpr
    ⟨card_pos.mp (by rw [card_erase_of_mem (e j).property]; omega), erase_ssubset (e j).property⟩
  card_eq j := by rw [card_erase_of_mem (e j).property]; omega
  exists_subset σ hσ := by
    obtain ⟨v, hv, hvσ⟩ := ssubset_iff_exists_subset_erase.mp (mem_simplexBoundary.mp hσ).2
    exact ⟨e.symm ⟨v, hv⟩, by simpa using hvσ⟩
  exists_card_inter_eq i j hij := by
    refine ⟨i, hij, inter_subset_left, ?_⟩
    have hne : (e j : ι) ≠ e i := fun h => hij.ne' (e.injective (Subtype.ext h))
    rw [erase_inter, inter_eq_right.mpr (erase_subset _ _),
      card_erase_of_mem (mem_erase.mpr ⟨hne.symm, (e i).property⟩),
      card_erase_of_mem (e j).property]
    omega

/-- The boundary of a simplex is shellable. -/
theorem isShellable_simplexBoundary {V : Finset ι} (hV : #V = d + 2) :
    IsShellable (simplexBoundary V) d :=
  (isShelling_simplexBoundary hV (V.equivFinOfCardEq hV).symm).isShellable

end PreAbstractSimplicialComplex
