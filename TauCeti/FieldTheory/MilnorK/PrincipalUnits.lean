/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IntermediateField.Basic
public import Mathlib.Order.Directed
public import TauCeti.RingTheory.MilnorK.PrincipalUnits
import Mathlib.Data.Set.Finite.Lattice
import TauCeti.FieldTheory.IntermediateField.Inclusion
import TauCeti.RingTheory.Valuation.UnitGroup

/-!
# Symbols with principal unit entries in a union of fields

Let the field `K` be the union of a directed family of subfields `E`, and let `V` be a set of
valuation rings of `K`. A class of `K_nᴹ(K)` that is a sum of symbols having a principal unit entry
at every member of `V` involves only finitely many units of `K`, so it comes from such a class of
one field `E` of the family, for the restrictions to `E` of the members of `V`.

## Main results

* `TauCeti.MilnorK.exists_mem_principalUnitSymbolSubgroup_map_eq`: a class of
  `TauCeti.MilnorK.principalUnitSymbolSubgroup` over a directed union of fields comes from one of
  the fields.
-/

public section

open IntermediateField

namespace TauCeti.MilnorK

variable {F K : Type*} [Field F] [Field K] [Algebra F K]

/-- **Principal unit symbols over a directed union of fields.** Let `S` be a directed set of
intermediate fields of `K / F` with union `K`, and let `V` be a set of valuation rings of `K`. Every
sum of symbols over `K` that have a principal unit entry at all members of `V` is the image of such
a sum over some `E ∈ S`, for the restrictions to `E` of the members of `V`. -/
theorem exists_mem_principalUnitSymbolSubgroup_map_eq {S : Set (IntermediateField F K)}
    (hS : DirectedOn (· ≤ ·) S) (hK : ∀ x : K, ∃ E ∈ S, x ∈ E) {V : Set (ValuationSubring K)}
    {n : ℕ} {x : MilnorK K} (hx : x ∈ principalUnitSymbolSubgroup V n) :
    ∃ E ∈ S, ∃ y ∈ principalUnitSymbolSubgroup ((·.comap (algebraMap E K)) '' V) n,
      map (algebraMap E K) y = x := by
  rw [principalUnitSymbolSubgroup_def] at hx
  induction hx using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨l, rfl, hl, rfl⟩ := hx
    obtain ⟨E, hE, hlE⟩ : ∃ E ∈ S, ∀ u ∈ l, (u : K) ∈ E := by
      classical
      obtain ⟨E, hE, h⟩ := DirectedOn.exists_mem_subset_of_finset_subset_biUnion
        (f := fun E : IntermediateField F K ↦ (E : Set K)) (s := (l.map Units.val).toFinset)
        ((hK 0).imp fun _ h ↦ h.1) hS fun x _ ↦ by simpa using hK x
      exact ⟨E, hE, fun u hu ↦ h (by simpa using ⟨u, hu, rfl⟩)⟩
    obtain ⟨l, rfl⟩ : l ∈ Set.range (List.map (Units.map (algebraMap E K : E →* K))) := by
      rw [Set.range_list_map]
      exact fun u hu ↦ ⟨Units.mk0 ⟨u, hlE u hu⟩ fun h ↦ u.ne_zero (congrArg Subtype.val h),
        Units.ext rfl⟩
    refine ⟨E, hE, symbol l, ?_, map_symbol _ _⟩
    rw [List.length_map]
    refine symbol_mem_principalUnitSymbolSubgroup ?_
    rintro _ ⟨W, hW, rfl⟩
    obtain ⟨_, hu, huW⟩ := hl W hW
    obtain ⟨u, hul, rfl⟩ := List.mem_map.1 hu
    exact ⟨u, hul, ValuationSubring.mem_principalUnitGroup_comap_iff.2 huW⟩
  | zero =>
    obtain ⟨E, hE, -⟩ := hK 0
    exact ⟨E, hE, 0, zero_mem _, map_zero _⟩
  | add x x' _ _ hx hx' =>
    obtain ⟨E, hE, y, hy, rfl⟩ := hx
    obtain ⟨E', hE', y', hy', rfl⟩ := hx'
    obtain ⟨E'', hE'', h, h'⟩ := hS E hE E' hE'
    have key {E₁ : IntermediateField F K} (h : E₁ ≤ E'') {z : MilnorK E₁}
        (hz : z ∈ principalUnitSymbolSubgroup ((·.comap (algebraMap E₁ K)) '' V) n) :
        map (inclusion h : E₁ →+* E'') z ∈
            principalUnitSymbolSubgroup ((·.comap (algebraMap E'' K)) '' V) n ∧
          map (algebraMap E'' K) (map (inclusion h : E₁ →+* E'') z) = map (algebraMap E₁ K) z := by
      refine ⟨map_mem_principalUnitSymbolSubgroup _ ?_ hz, by
        rw [map_map, algebraMap_comp_inclusion]⟩
      rintro _ ⟨W, hW, rfl⟩
      exact ⟨W, hW, by rw [ValuationSubring.comap_comap, algebraMap_comp_inclusion]⟩
    exact ⟨E'', hE'', _, add_mem (key h hy).1 (key h' hy').1, by
      rw [map_add, (key h hy).2, (key h' hy').2]⟩
  | neg x _ hx =>
    obtain ⟨E, hE, y, hy, rfl⟩ := hx
    exact ⟨E, hE, -y, neg_mem hy, map_neg _ _⟩

end TauCeti.MilnorK
