/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finsupp.Defs
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.Data.Finset.Union

/-!
# The finite twisting set of a theta chain

The initial twisting set contains the support of the two signed indices (of the base
lattices and of their projections), the support of the bulk terms, and the conjugates of
all these places. Thus outside this set no index or bulk term has to be compensated. The
set only records which places must be allowed to twist; it does not select the characters.

The set is the one used in the chain construction of L. Alpöge's
[published formalization of Dirichlet GRH][alpoege], in particular the lattice-index support
in `GlobalTheory.T.extendedData_nonzero_index_places_correspond_alt`.

[alpoege]: https://github.com/leanprover-community/riemann-hypothesis/tree/40e56bab026552e089d7afcfeff08d2defb9c005
-/

public section

open IsDedekindDomain

namespace TauCeti.ThetaLift

variable {R : Type*} [CommRing R] {ι : Type*}

/-- The finite set of places forced by the lattice indices `index` and `projectedIndex`
at the steps in `J` and the union `bulk` of the bulk supports. Include the images of
those places under `c`, the conjugation on the field of places. -/
noncomputable def twistingPlaces (c : HeightOneSpectrum R → HeightOneSpectrum R) (J : Finset ι)
    (index projectedIndex : ι → HeightOneSpectrum R →₀ ℤ) (bulk : Finset (HeightOneSpectrum R)) :
    Finset (HeightOneSpectrum R) := by
  classical
  let S := bulk ∪ J.biUnion (fun j ↦ (index j).support ∪ (projectedIndex j).support)
  exact S ∪ S.image c

/-- A place is forced precisely when it or its conjugate has nonzero index or bulk. -/
theorem mem_twistingPlaces_iff {c : HeightOneSpectrum R → HeightOneSpectrum R}
    (hc : Function.Involutive c) {J : Finset ι}
    {index projectedIndex : ι → HeightOneSpectrum R →₀ ℤ}
    {bulk : Finset (HeightOneSpectrum R)} {v : HeightOneSpectrum R} :
    v ∈ twistingPlaces c J index projectedIndex bulk ↔
      (v ∈ bulk ∨ ∃ j ∈ J, index j v ≠ 0 ∨ projectedIndex j v ≠ 0) ∨
      (c v ∈ bulk ∨ ∃ j ∈ J, index j (c v) ≠ 0 ∨ projectedIndex j (c v) ≠ 0) := by
  classical
  have himage (S : Finset (HeightOneSpectrum R)) : v ∈ S.image c ↔ c v ∈ S := by
    rw [Finset.mem_image]
    exact ⟨fun ⟨w, hw, he⟩ ↦ by simpa only [← he, hc w] using hw,
      fun hv ↦ ⟨c v, hv, hc v⟩⟩
  simp only [twistingPlaces, Finset.mem_union, himage, Finset.mem_biUnion, Finsupp.mem_support_iff]

/-- The twisting set is stable under conjugation. -/
@[simp] theorem conj_mem_twistingPlaces_iff {c : HeightOneSpectrum R → HeightOneSpectrum R}
    (hc : Function.Involutive c) {J : Finset ι}
    {index projectedIndex : ι → HeightOneSpectrum R →₀ ℤ}
    {bulk : Finset (HeightOneSpectrum R)} {v : HeightOneSpectrum R} :
    c v ∈ twistingPlaces c J index projectedIndex bulk ↔
      v ∈ twistingPlaces c J index projectedIndex bulk := by
  simp only [mem_twistingPlaces_iff hc, hc v, or_comm]

/-- Among conjugation-stable sets, the twisting set is the least one containing the bulk
support and the supports of both indices at every step in `J`. -/
theorem twistingPlaces_subset_iff {c : HeightOneSpectrum R → HeightOneSpectrum R}
    {J : Finset ι} {index projectedIndex : ι → HeightOneSpectrum R →₀ ℤ}
    {bulk : Finset (HeightOneSpectrum R)} {T : Set (HeightOneSpectrum R)}
    (hT : Set.MapsTo c T T) :
    (twistingPlaces c J index projectedIndex bulk : Set (HeightOneSpectrum R)) ⊆ T ↔
      (bulk : Set (HeightOneSpectrum R)) ⊆ T ∧
        ∀ j ∈ J, ((index j).support : Set (HeightOneSpectrum R)) ⊆ T ∧
          ((projectedIndex j).support : Set (HeightOneSpectrum R)) ⊆ T := by
  classical
  have hclosure (S : Set (HeightOneSpectrum R)) : S ∪ c '' S ⊆ T ↔ S ⊆ T := by
    rw [Set.union_subset_iff]
    exact ⟨And.left, fun h ↦ ⟨h, (hT.mono_left h).image_subset⟩⟩
  simp only [twistingPlaces, Finset.coe_union, Finset.coe_image, hclosure,
    Set.union_subset_iff, Finset.coe_biUnion, Set.iUnion_subset_iff, Finset.mem_coe]

/-- Outside the twisting set neither the place nor its conjugate has a bulk term,
and both indices vanish there at every step. -/
theorem not_mem_twistingPlaces_iff {c : HeightOneSpectrum R → HeightOneSpectrum R}
    (hc : Function.Involutive c) {J : Finset ι}
    {index projectedIndex : ι → HeightOneSpectrum R →₀ ℤ}
    {bulk : Finset (HeightOneSpectrum R)} {v : HeightOneSpectrum R} :
    v ∉ twistingPlaces c J index projectedIndex bulk ↔
      (v ∉ bulk ∧ ∀ j ∈ J, index j v = 0 ∧ projectedIndex j v = 0) ∧
      (c v ∉ bulk ∧ ∀ j ∈ J, index j (c v) = 0 ∧ projectedIndex j (c v) = 0) := by
  rw [mem_twistingPlaces_iff hc]
  push Not
  rfl

end TauCeti.ThetaLift
