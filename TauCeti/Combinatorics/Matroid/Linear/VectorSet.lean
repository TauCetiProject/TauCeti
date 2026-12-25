/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Matroid.Linear.Basic

/-!
# The geometric lattice of a set of vectors

Let `S` be a set of vectors of a vector space `V` over a division ring `K`. The intersections
`S ∩ W` of `S` with the linear subspaces `W` of `V`, ordered by inclusion, form a lattice `L(S)`.
This file realizes it as the lattice of flats `(TauCeti.linearMatroidOn K S).Flat` of a matroid on
`V` with ground set `S`, whose independent sets are the linearly independent subsets of `S`.

The structure of `L(S)` is then that of a lattice of flats. The meet of two members is their
intersection, and their join is the intersection of `S` with the span of their union. If `S` is
finite, then `L(S)` is a geometric lattice: it is finite, upper semimodular
(`Matroid.Flat.instIsUpperModularLattice`) and atomistic (`Matroid.Flat.instIsAtomistic`), and
the rank of a member is the dimension of its span. The rank grades `L(S)` whenever `S` spans a
finite-dimensional space, even if `S` is infinite.

The lattice of flats of the linear matroid of a family of vectors depends only on the set `S` of
its values, and is isomorphic to `L(S)`. In particular this applies to the inclusion of `S`, which
is a family indexed by `S` itself.

## Main definitions

* `TauCeti.linearMatroidOn K S`: the matroid on `V` with ground set `S` whose independent sets are
  the linearly independent subsets of `S`.
* `Matroid.IsLinearMatroid.flatOrderIsoRestrict`: reindexing a family of vectors along a
  surjection onto a set of indices does not change the lattice of flats.
* `Matroid.IsLinearMatroid.flatOrderIsoLinearMatroidOn`: the lattice of flats of the linear matroid
  of a family of vectors is `L(S)`, for `S` the set of its values.

## Main results

* `TauCeti.isFlat_linearMatroidOn_iff`: the flats of `linearMatroidOn K S` are the sets `S ∩ W`
  for the linear subspaces `W`.
* `TauCeti.isFlat_linearMatroidOn_iff_eq_inter_span`: they are the sets `T` with
  `T = S ∩ span T`.
* `TauCeti.mem_closure_linearMatroidOn_iff`: closure in `linearMatroidOn K S` is linear span.
* `TauCeti.grade_flat_linearMatroidOn`: the rank function of `L(S)` is the dimension of the span.

## References

* Richard P. Stanley, *Enumerative Combinatorics, Volume 1*, second edition, Cambridge University
  Press, 2012, §3.3 (the lattice `L(S)`, a basic example of a geometric lattice).
* Federico Ardila, *Algebraic and geometric methods in enumerative combinatorics*, in *Handbook
  of Enumerative Combinatorics*, CRC Press, 2015, §4.2 (the lattice of flats of a vector
  configuration).
* Colin Defant and AxiomProver, *Enumerative Combinatorics* in Lean,
  <https://github.com/AxiomMath/EnumerativeCombinatorics>, commit
  21382f1a5df31de0b713e59fd2bd0f8318cd6bfa, `EnumerativeCombinatorics/Poset/Lattice/Flats.lean` and
  the type `Flats` of `EnumerativeCombinatorics/Definitions.lean`. The statements about `L(S)`
  here follow that file, which builds the lattice for finite `S` without matroids.
-/

public section

open Set Submodule

namespace Matroid.IsLinearMatroid

variable {K V ι κ : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
  {M : Matroid κ} {N : Matroid ι} {v : ι → V} {p : κ → ι} {S F : Set ι}

/-! ### Restriction to a set of indices -/

/-- The flats of the restriction of a linear matroid to a set `S` of indices are the intersections
of `S` with the preimages of the linear subspaces. -/
theorem isFlat_restrict_iff (h : N.IsLinearMatroid K v) :
    (N ↾ S).IsFlat F ↔ ∃ W : Submodule K V, F = S ∩ v ⁻¹' W := by
  rw [isFlat_restrict_iff_exists (h.ground_eq ▸ subset_univ S)]
  simp_rw [h.isFlat_iff, inter_comm S]
  exact ⟨fun ⟨_, ⟨W, hW⟩, hF⟩ ↦ ⟨W, hW ▸ hF⟩, fun ⟨W, hF⟩ ↦ ⟨_, ⟨W, rfl⟩, hF⟩⟩

/-- An index is in the closure of `A` in the restriction of a linear matroid to a set `S` of indices
exactly when it is in `S` and its vector is in the span of the vectors of `A ∩ S`. -/
theorem mem_closure_restrict_iff (h : N.IsLinearMatroid K v) {A : Set ι} {i : ι} :
    i ∈ (N ↾ S).closure A ↔ i ∈ S ∧ v i ∈ span K (v '' (A ∩ S)) := by
  simp [h.ground_eq, h.mem_closure_iff, and_comm]

/-- **Reindexing a family of vectors does not change the lattice of flats.** If `p` maps `κ` onto
the set `S`, then the flats of the linear matroid of the family `v ∘ p` correspond to the flats of
the restriction to `S` of the linear matroid of `v`, a flat going to its image under `p`. -/
def flatOrderIsoRestrict (hN : N.IsLinearMatroid K v) (hM : M.IsLinearMatroid K (v ∘ p))
    (hS : range p = S) : M.Flat ≃o (N ↾ S).Flat where
  toFun F := ⟨p '' F, by
    obtain ⟨W, hW⟩ := hM.isFlat_iff.1 F.isFlat
    exact hN.isFlat_restrict_iff.2
      ⟨W, by rw [hW, preimage_comp, image_preimage_eq_range_inter, hS]⟩⟩
  invFun F := ⟨p ⁻¹' F, by
    obtain ⟨W, hW⟩ := hN.isFlat_restrict_iff.1 F.isFlat
    exact hM.isFlat_iff.2
      ⟨W, by rw [hW, preimage_inter, ← hS, preimage_range, univ_inter, preimage_comp]⟩⟩
  left_inv F := SetLike.coe_injective <| by
    obtain ⟨W, hW⟩ := hM.isFlat_iff.1 F.isFlat
    simp only [Flat.coe_mk]
    rw [hW, preimage_comp, preimage_image_preimage]
  right_inv F := SetLike.coe_injective <|
    image_preimage_eq_of_subset (hS ▸ F.coe_subset_ground)
  map_rel_iff' {F G} := by
    obtain ⟨W, hW⟩ := hM.isFlat_iff.1 G.isFlat
    simp only [Equiv.coe_fn_mk, ← SetLike.coe_subset_coe, Flat.coe_mk]
    rw [image_subset_iff, hW, preimage_comp, preimage_image_preimage]

/-- The flat of the restriction corresponding to a flat `F` is the image of `F`. -/
@[simp]
theorem coe_flatOrderIsoRestrict_apply (hN : N.IsLinearMatroid K v)
    (hM : M.IsLinearMatroid K (v ∘ p)) (hS : range p = S) (F : M.Flat) :
    (hN.flatOrderIsoRestrict hM hS F : Set ι) = p '' F := (rfl)

/-- The flat corresponding to a flat `F` of the restriction is the preimage of `F`. -/
@[simp]
theorem coe_flatOrderIsoRestrict_symm_apply (hN : N.IsLinearMatroid K v)
    (hM : M.IsLinearMatroid K (v ∘ p)) (hS : range p = S) (F : (N ↾ S).Flat) :
    ((hN.flatOrderIsoRestrict hM hS).symm F : Set κ) = p ⁻¹' F := (rfl)

/-- Reindexing a family of vectors preserves rank: if `p` maps `κ` into `S`, then the rank of the
image of `A` under `p` in the restriction to `S` of the linear matroid of `v` is the rank of `A` in
the linear matroid of `v ∘ p`. -/
theorem eRk_restrict_image (hN : N.IsLinearMatroid K v) (hM : M.IsLinearMatroid K (v ∘ p))
    (hS : range p ⊆ S) (A : Set κ) : (N ↾ S).eRk (p '' A) = M.eRk A := by
  rw [restrict_eRk_eq _ ((image_subset_range p A).trans hS), hN.eRk_eq_toENat_rank,
    hM.eRk_eq_toENat_rank, image_comp]

end Matroid.IsLinearMatroid

namespace TauCeti

open Matroid

variable (K : Type*) {V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V] (S : Set V)

/-- The linear matroid of a set `S` of vectors: the matroid on the vector space `V` with ground set
`S` whose independent sets are the linearly independent subsets of `S`. Its lattice of flats is the
lattice `L(S)` of the intersections of `S` with the linear subspaces of `V`. -/
noncomputable def linearMatroidOn : Matroid V := linearMatroid K (id : V → V) ↾ S

/-- The ground set of the linear matroid of a set of vectors is that set. -/
@[simp]
theorem linearMatroidOn_ground : (linearMatroidOn K S).E = S := (rfl)

/-- The independent sets of the linear matroid of `S` are the linearly independent subsets of
`S`. -/
@[simp]
theorem linearMatroidOn_indep_iff {I : Set V} :
    (linearMatroidOn K S).Indep I ↔ LinearIndepOn K id I ∧ I ⊆ S := by
  simp [linearMatroidOn]

/-- The linear matroid of a set of vectors is finitary. -/
instance : (linearMatroidOn K S).Finitary := restrict_finitary S

/-- The linear matroid of a finite set of vectors is finite. -/
instance [Finite S] : (linearMatroidOn K S).Finite := restrict_finite S.toFinite

variable {K S} {A T : Set V} {x : V}

/-- A vector is in the closure of `A` in the linear matroid of `S` exactly when it is in `S` and in
the span of `A ∩ S`. -/
theorem mem_closure_linearMatroidOn_iff :
    x ∈ (linearMatroidOn K S).closure A ↔ x ∈ S ∧ x ∈ span K (A ∩ S) := by
  rw [linearMatroidOn, (isLinearMatroid_linearMatroid K id).mem_closure_restrict_iff, image_id,
    id]

/-- **Closure is linear span**: the closure of a subset `A` of `S` in the linear matroid of `S` is
the intersection of `S` with the span of `A`. -/
theorem closure_linearMatroidOn_eq (hA : A ⊆ S) :
    (linearMatroidOn K S).closure A = S ∩ span K A := by
  ext x
  rw [mem_closure_linearMatroidOn_iff, inter_eq_left.2 hA, mem_inter_iff, SetLike.mem_coe]

/-- **The members of `L(S)`**: the flats of the linear matroid of `S` are the intersections of `S`
with the linear subspaces. -/
theorem isFlat_linearMatroidOn_iff :
    (linearMatroidOn K S).IsFlat T ↔ ∃ W : Submodule K V, T = S ∩ W :=
  (isLinearMatroid_linearMatroid K (id : V → V)).isFlat_restrict_iff

/-- A set is a flat of the linear matroid of `S` exactly when it is the intersection of `S` with its
own span. -/
theorem isFlat_linearMatroidOn_iff_eq_inter_span :
    (linearMatroidOn K S).IsFlat T ↔ T = S ∩ span K T := by
  refine ⟨fun h ↦ ?_, fun h ↦ isFlat_linearMatroidOn_iff.2 ⟨_, h⟩⟩
  have hTS : T ⊆ S := by simpa using h.subset_ground
  rw [← closure_linearMatroidOn_eq hTS, h.closure]

/-- The loops of the linear matroid of `S`: the only possible one is the zero vector. -/
@[simp]
theorem isLoop_linearMatroidOn_iff : (linearMatroidOn K S).IsLoop x ↔ x ∈ S ∧ x = 0 := by
  rw [Matroid.isLoop_iff, ← closure_empty, mem_closure_linearMatroidOn_iff, empty_inter, span_empty,
    mem_bot]

/-- The nonloops of the linear matroid of `S` are the nonzero vectors of `S`. The atoms of `L(S)`
are their closures, by `Matroid.Flat.isAtom_iff_exists_isNonloop`. -/
@[simp]
theorem isNonloop_linearMatroidOn_iff : (linearMatroidOn K S).IsNonloop x ↔ x ∈ S ∧ x ≠ 0 := by
  rw [isNonloop_iff, isLoop_linearMatroidOn_iff, linearMatroidOn_ground]
  tauto

/-! ### Rank -/

/-- **Rank is dimension**: the rank of a subset `A` of `S` in the linear matroid of `S` is the
dimension of the span of `A`, as an extended natural number. -/
theorem eRk_linearMatroidOn_eq_toENat_rank (hA : A ⊆ S) :
    (linearMatroidOn K S).eRk A = (Module.rank K (span K A)).toENat := by
  rw [linearMatroidOn, restrict_eRk_eq _ hA,
    (isLinearMatroid_linearMatroid K id).eRk_eq_toENat_rank, image_id]

/-- **Rank is dimension**: if a subset `A` of `S` spans a finite-dimensional space, then the rank of
`A` in the linear matroid of `S` is the `Module.finrank` of that span. -/
theorem eRk_linearMatroidOn_eq_finrank (hA : A ⊆ S) [Module.Finite K (span K A)] :
    (linearMatroidOn K S).eRk A = Module.finrank K (span K A) := by
  rw [eRk_linearMatroidOn_eq_toENat_rank hA, ← Module.finrank_eq_rank, map_natCast]

/-- The linear matroid of a set of vectors spanning a finite-dimensional space has finite rank. -/
instance [Module.Finite K (span K S)] : (linearMatroidOn K S).RankFinite := by
  rw [← eRank_ne_top_iff, ← eRk_ground, linearMatroidOn_ground,
    eRk_linearMatroidOn_eq_finrank Subset.rfl]
  exact ENat.natCast_ne_top _

/-- **The rank function of `L(S)`** is the dimension of the span. -/
theorem grade_flat_linearMatroidOn [(linearMatroidOn K S).RankFinite]
    (F : (linearMatroidOn K S).Flat) : grade ℕ F = Module.finrank K (span K (F : Set V)) := by
  have hF : (F : Set V) ⊆ S := by simpa using F.coe_subset_ground
  rw [Flat.grade_eq_toNat_eRk, eRk_linearMatroidOn_eq_toENat_rank hF, Cardinal.toNat_toENat,
    Module.finrank]

end TauCeti

namespace Matroid.IsLinearMatroid

variable {K V ι : Type*} [DivisionRing K] [AddCommGroup V] [Module K V] {M : Matroid ι} {v : ι → V}
  {S : Set V}

/-- **The lattice of flats of a family of vectors is `L(S)`**, for `S` the set of values of the
family: a flat of the linear matroid of the family goes to the set of its vectors. For the inclusion
of `S`, take `hS` to be `Subtype.range_coe`. -/
noncomputable def flatOrderIsoLinearMatroidOn (h : M.IsLinearMatroid K v) (hS : range v = S) :
    M.Flat ≃o (TauCeti.linearMatroidOn K S).Flat :=
  (TauCeti.isLinearMatroid_linearMatroid K (id : V → V)).flatOrderIsoRestrict h hS

/-- The member of `L(S)` corresponding to a flat is the set of its vectors. -/
@[simp]
theorem coe_flatOrderIsoLinearMatroidOn_apply (h : M.IsLinearMatroid K v) (hS : range v = S)
    (F : M.Flat) : (h.flatOrderIsoLinearMatroidOn hS F : Set V) = v '' F := (rfl)

/-- The flat corresponding to a member of `L(S)` consists of the indices of its vectors. -/
@[simp]
theorem coe_flatOrderIsoLinearMatroidOn_symm_apply (h : M.IsLinearMatroid K v) (hS : range v = S)
    (F : (TauCeti.linearMatroidOn K S).Flat) :
    ((h.flatOrderIsoLinearMatroidOn hS).symm F : Set ι) = v ⁻¹' F := (rfl)

end Matroid.IsLinearMatroid
