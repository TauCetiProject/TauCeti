/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finsupp.Defs
import Mathlib.Data.Finset.Union
import Mathlib.Data.Set.Lattice.Indexed

/-!
# The finite twisting set of a theta chain

The initial twisting set contains the support of the two signed indices (of the base
lattices and of their projections), the support of the bulk terms, and the conjugates of
all these places. Thus outside this set no index or bulk term has to be compensated. The
set only records which places must be allowed to twist; it does not select the characters.
The construction uses nothing about places, so it is stated for any type `α` with a map `c`.

The set is the one used in the chain construction of L. Alpöge's
[published formalization of Dirichlet GRH][alpoege], in particular the lattice-index support
in `GlobalTheory.T.extendedData_nonzero_index_places_correspond_alt`.

[alpoege]: https://github.com/leanprover-community/riemann-hypothesis/tree/40e56bab026552e089d7afcfeff08d2defb9c005
-/

public section

namespace TauCeti.ThetaLift

variable {α ι : Type*}

/-- The finite set of places forced by the lattice indices `index` and `projectedIndex`
at the steps in `J` and the union `bulk` of the bulk supports. Include the images of
those places under `c`, the conjugation on the field of places. -/
noncomputable def twistingPlaces (c : α → α) (J : Finset ι) (index projectedIndex : ι → α →₀ ℤ)
    (bulk : Finset α) : Finset α := by
  classical
  let S := bulk ∪ J.biUnion (fun j ↦ (index j).support ∪ (projectedIndex j).support)
  exact S ∪ S.image c

/-- A place is forced precisely when it or its conjugate has nonzero index or bulk. -/
theorem mem_twistingPlaces_iff {c : α → α} (hc : Function.Involutive c)
    {J : Finset ι} {index projectedIndex : ι → α →₀ ℤ} {bulk : Finset α} {v : α} :
    v ∈ twistingPlaces c J index projectedIndex bulk ↔
      (v ∈ bulk ∨ ∃ j ∈ J, index j v ≠ 0 ∨ projectedIndex j v ≠ 0) ∨
      (c v ∈ bulk ∨ ∃ j ∈ J, index j (c v) ≠ 0 ∨ projectedIndex j (c v) ≠ 0) := by
  classical
  simp only [twistingPlaces, Finset.mem_union, ← Finset.mem_coe (s := Finset.image _ _),
    Finset.coe_image, Set.mem_image_iff_of_inverse hc.leftInverse hc.rightInverse,
    Finset.mem_coe, Finset.mem_biUnion, Finsupp.mem_support_iff]

/-- The twisting set is stable under conjugation. -/
@[simp] theorem conj_mem_twistingPlaces_iff {c : α → α} (hc : Function.Involutive c)
    {J : Finset ι} {index projectedIndex : ι → α →₀ ℤ} {bulk : Finset α} {v : α} :
    c v ∈ twistingPlaces c J index projectedIndex bulk ↔
      v ∈ twistingPlaces c J index projectedIndex bulk := by
  simp only [mem_twistingPlaces_iff hc, hc v, or_comm]

/-- The twisting set lies in a conjugation-stable set `T` exactly when `T` contains the bulk
support and the supports of both indices at every step in `J`. When `c` is involutive the
twisting set is itself conjugation-stable (`conj_mem_twistingPlaces_iff`), so it is the least such
set. -/
theorem twistingPlaces_subset_iff {c : α → α} {J : Finset ι}
    {index projectedIndex : ι → α →₀ ℤ} {bulk : Finset α} {T : Set α} (hT : Set.MapsTo c T T) :
    (twistingPlaces c J index projectedIndex bulk : Set α) ⊆ T ↔
      (bulk : Set α) ⊆ T ∧
        ∀ j ∈ J, ((index j).support : Set α) ⊆ T ∧
          ((projectedIndex j).support : Set α) ⊆ T := by
  classical
  have hclosure (S : Set α) : S ∪ c '' S ⊆ T ↔ S ⊆ T := by
    rw [Set.union_subset_iff]
    exact ⟨And.left, fun h ↦ ⟨h, (hT.mono_left h).image_subset⟩⟩
  simp only [twistingPlaces, Finset.coe_union, Finset.coe_image, hclosure,
    Set.union_subset_iff, Finset.coe_biUnion, Set.iUnion_subset_iff, Finset.mem_coe]

/-- Outside the twisting set neither the place nor its conjugate has a bulk term,
and both indices vanish there at every step. -/
theorem notMem_twistingPlaces_iff {c : α → α} (hc : Function.Involutive c)
    {J : Finset ι} {index projectedIndex : ι → α →₀ ℤ} {bulk : Finset α} {v : α} :
    v ∉ twistingPlaces c J index projectedIndex bulk ↔
      (v ∉ bulk ∧ ∀ j ∈ J, index j v = 0 ∧ projectedIndex j v = 0) ∧
      (c v ∉ bulk ∧ ∀ j ∈ J, index j (c v) = 0 ∧ projectedIndex j (c v) = 0) := by
  rw [mem_twistingPlaces_iff hc]
  push Not
  rfl

end TauCeti.ThetaLift
