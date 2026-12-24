/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.EquivFin

/-!
# Reduction along triangular coordinates

Let `c : G → ∀ i, V i` be coordinates on a group `G`, indexed by a finite type `ι`, with values in
additive left-cancellative monoids and graded by a degree `deg : ι → α` into a linear order. Let
them tell the elements of a subgroup `Γ` apart, and let `Γ` act on them from the right in a
triangular way: if the coordinates of `γ ∈ Γ` of degree less than `deg i` are those of `1`, then
`c γ i` lies in a submonoid `L i`, and right multiplication by `γ` adds `c γ i` to coordinate `i`.
If every coordinate has a strict fundamental domain `F i` for `L i`, and `Γ` reaches every element
of `L i` one coordinate at a time, then every `x : G` has exactly one `γ ∈ Γ` with `c (x * γ)` in
the box `Set.univ.pi F`.

This is the reduction step behind fundamental domains of unipotent groups: the coordinates of a
unipotent element can be moved into a box one at a time, from the lowest degree up.

## Main results

* `Subgroup.existsUnique_mul_mem_pi`: exactly one `γ ∈ Γ` moves `x` into the box.

The reduction of upper-unitriangular matrices by transvections
(`TauCeti.UpperUnitriangularGroup.existsUnique_forall_upperUnitriangularEntries_mul_mem`) is the
case of the entries above the diagonal, graded by decreasing row index.

## References

Adapted from `New.Filling.existsUnique_mul_mem_box` in
`src/Lib/General/NumberTheory/LatticeCovolumes.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
Copyright 2026 Anthropic, PBC, descended from https://github.com/lsernau/grh-lean). Here the
coordinates need to be injective only on `Γ`.
-/

public section

namespace Subgroup

variable {G ι α : Type*} [Group G] [Finite ι] [LinearOrder α] {V : ι → Type*}
  [∀ i, AddLeftCancelMonoid (V i)]

/-- **Reduction along triangular coordinates.** Let `c` be coordinates on `G` with values in the
additive left-cancellative monoids `V i`, graded by `deg`, that tell the elements of `Γ` apart, and
let `F i` be a strict fundamental domain of the submonoid `L i` of `V i`. Suppose that `Γ` acts on
the coordinates from the right in a triangular way:
* every `l ∈ L i` is coordinate `i` of some `γ ∈ Γ` whose other coordinates of degree at most
  `deg i` are those of `1` (`h_onto`);
* if the coordinates of `γ ∈ Γ` of degree less than `deg i` are those of `1`, then `c γ i ∈ L i`
  (`h_mem`), and right multiplication by `γ` adds `c γ i` to coordinate `i` (`h_transl`).

Then for every `x : G` exactly one `γ ∈ Γ` puts `c (x * γ)` in the box over the `F i`. -/
theorem existsUnique_mul_mem_pi (deg : ι → α) (c : G → ∀ i, V i) (Γ : Subgroup G)
    (h_inj : ∀ γ ∈ Γ, c γ = c 1 → γ = 1) (L : ∀ i, AddSubmonoid (V i)) (F : ∀ i, Set (V i))
    (hF : ∀ (i : ι) (v : V i), ∃! l : L i, (l : V i) + v ∈ F i)
    (h_onto : ∀ i, ∀ l ∈ L i, ∃ γ ∈ Γ, c γ i = l ∧ ∀ j ≠ i, deg j ≤ deg i → c γ j = c 1 j)
    (h_mem : ∀ γ ∈ Γ, ∀ i, (∀ j, deg j < deg i → c γ j = c 1 j) → c γ i ∈ L i)
    (h_transl : ∀ γ ∈ Γ, ∀ i, (∀ j, deg j < deg i → c γ j = c 1 j) →
      ∀ x : G, c (x * γ) i = c γ i + c x i)
    (x : G) :
    ∃! γ : Γ, c (x * γ) ∈ Set.univ.pi F := by
  classical
  have := Fintype.ofFinite ι
  have h_one (i : ι) : c 1 i = 0 := by
    simpa using h_transl 1 Γ.one_mem i (fun _ _ ↦ rfl) 1
  -- Existence: move the coordinates into their domains in the order of increasing degree.
  obtain ⟨γ, hγ⟩ : ∃ γ : Γ, ∀ i ∈ Finset.univ, c (x * γ) i ∈ F i := by
    refine Finset.univ.induction_on_max_value deg (by simp) fun a s ha h_max ⟨γ, hγ⟩ ↦ ?_
    obtain ⟨l, hl⟩ := (hF a (c (x * γ) a)).exists
    obtain ⟨δ, hδΓ, hδ, hδ_one⟩ := h_onto a l l.property
    refine ⟨γ * ⟨δ, hδΓ⟩, fun i hi ↦ ?_⟩
    -- `δ` shifts coordinate `a` by `l` and leaves the coordinates of `s` unchanged.
    have h_deg : deg i ≤ deg a := by
      obtain rfl | hi := Finset.mem_insert.1 hi
      exacts [le_rfl, h_max i hi]
    have h_low (j : ι) (hj : deg j < deg i) : c δ j = c 1 j :=
      hδ_one j (fun h ↦ (h ▸ hj.trans_le h_deg).false) (hj.trans_le h_deg).le
    have h_shift : c (x * γ * δ) i = c δ i + c (x * γ) i := h_transl δ hδΓ i h_low (x * γ)
    rw [Subgroup.coe_mul, ← mul_assoc, h_shift]
    obtain rfl | hi_s := Finset.mem_insert.1 hi
    · rwa [hδ]
    · rw [hδ_one i (fun h ↦ ha (h ▸ hi_s)) (h_max i hi_s), h_one, zero_add]
      exact hγ i hi_s
  refine ⟨γ, fun i _ ↦ hγ i (Finset.mem_univ i), fun γ' hγ' ↦ ?_⟩
  -- Uniqueness: if `x * γ` and `x * γ * δ` both lie in the box, the coordinates of `δ` are those
  -- of `1`, by induction on the degree.
  obtain ⟨δ, rfl⟩ := mul_left_surjective γ γ'
  have h_coord (i : ι) : c δ i = c 1 i := by
    have h_wf : WellFounded fun j k : ι ↦ deg j < deg k :=
      @Finite.wellFounded_of_trans_of_irrefl ι _ _ ⟨fun _ _ _ ↦ lt_trans⟩ ⟨fun _ ↦ lt_irrefl _⟩
    induction i using h_wf.induction with | _ i ih => ?_
    have h_box : c δ i + c (x * γ) i ∈ F i := by
      simpa [← h_transl δ δ.property i ih (x * γ), mul_assoc] using hγ' i (Set.mem_univ i)
    have h_zero : (⟨c δ i, h_mem δ δ.property i ih⟩ : L i) = 0 :=
      (hF i (c (x * γ) i)).unique h_box (by simpa using hγ i (Finset.mem_univ i))
    simpa [h_one] using h_zero
  have h_δ : δ = 1 := Subtype.ext (h_inj δ δ.property (funext h_coord))
  simp [h_δ]

end Subgroup
