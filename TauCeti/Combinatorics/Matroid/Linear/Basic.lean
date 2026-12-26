/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Matroid.IndepAxioms
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import TauCeti.Combinatorics.Matroid.Flat.Lattice
import TauCeti.LinearAlgebra.LinearIndependent.Exchange

/-!
# The linear matroid of a family of vectors

A family `v : ι → V` of vectors of a vector space over a division ring `K` determines a matroid
on `ι`, its linear matroid: every element of `ι` is in the ground set, and the independent sets
are the sets `I` for which the subfamily `v i`, `i ∈ I`, is linearly independent. The family may
be infinite, and may repeat vectors or contain `0`.

The matroid notions become those of linear algebra: closure is linear span, rank is dimension, the
loops are the indices of the zero vector, and the flats are the preimages of subspaces, so that the
lattice of flats is isomorphic to the poset of the subspaces spanned by subfamilies of `v`.

## Main definitions

* `Matroid.IsLinearMatroid K M v`: `M` is the linear matroid of the family `v`.
* `TauCeti.linearMatroid K v`: the linear matroid of `v`.
* `Matroid.IsLinearMatroid.flatOrderIso`: the order isomorphism from the lattice of flats to the
  subspaces spanned by subfamilies of `v`.

## Main results

* `TauCeti.exists_isLinearMatroid`: every family of vectors has a linear matroid, and
  `Matroid.IsLinearMatroid.eq`: it is unique.
* `Matroid.IsLinearMatroid.closure_eq`: the closure of `A` consists of the `i` for which `v i` is
  in the span of the vectors of `A`.
* `Matroid.IsLinearMatroid.eRk_eq_toENat_rank`: the rank of `A` is the dimension of the span of the
  vectors of `A`, and `Matroid.IsLinearMatroid.eRk_eq_finrank`: the same with `Module.finrank` when
  that span is finite-dimensional.
* `Matroid.IsLinearMatroid.isFlat_iff`: the flats are the preimages of subspaces.

## References

* Federico Ardila, *Algebraic and geometric methods in enumerative combinatorics*, in *Handbook
  of Enumerative Combinatorics*, CRC Press, 2015, §4.2 (the lattice of flats of a vector
  configuration) and §7.3, item 1a (linear matroids).
* Richard P. Stanley, *Enumerative Combinatorics, Volume 1*, second edition, Cambridge University
  Press, 2012, §3.3 (the lattice of the intersections of a finite set of vectors with subspaces).
* Colin Defant and AxiomProver, *Enumerative Combinatorics* in Lean,
  <https://github.com/AxiomMath/EnumerativeCombinatorics>, commit
  21382f1a5df31de0b713e59fd2bd0f8318cd6bfa, `EnumerativeCombinatorics/Poset/Lattice/Flats.lean`,
  which formalizes that lattice for a finite set of vectors directly, without matroids.
* Peter Nelson and contributors, *Matroid* in Lean, <https://github.com/apnelson1/Matroid>, commit
  fcb55204990e70fd94683c02a9edbbd64db11820, `Matroid/Representation/Basic.lean` and
  `Matroid/Representation/Map.lean`, where `Module.matroid`, `Matroid.ofFun` and `Matroid.Rep` are
  the corresponding notions, developed with parallel proofs.
-/

public section

open Set Submodule

namespace Matroid

variable {K V W ι : Type*} [DivisionRing K] [AddCommGroup V] [Module K V] [AddCommGroup W]
  [Module K W] {M M' : Matroid ι} {v : ι → V} {A F : Set ι} {i : ι}

/-- `M` is the linear matroid of the family of vectors `v`: its ground set is everything, and a set
of indices is independent exactly when the subfamily it indexes is linearly independent. -/
structure IsLinearMatroid (K : Type*) [DivisionRing K] [Module K V] (M : Matroid ι) (v : ι → V) :
    Prop where
  /-- Every index is in the ground set of a linear matroid. -/
  ground_eq : M.E = univ
  /-- The independent sets of a linear matroid index the linearly independent subfamilies. -/
  indep_iff {I : Set ι} : M.Indep I ↔ LinearIndepOn K v I

namespace IsLinearMatroid

/-- A family of vectors has at most one linear matroid. -/
theorem eq (h : M.IsLinearMatroid K v) (h' : M'.IsLinearMatroid K v) : M = M' :=
  ext_indep (h.ground_eq.trans h'.ground_eq.symm) fun _ _ ↦ h.indep_iff.trans h'.indep_iff.symm

/-- The linear matroid of a finite family is finite. -/
theorem finite [Finite ι] (h : M.IsLinearMatroid K v) : M.Finite :=
  ⟨h.ground_eq ▸ finite_univ⟩

/-- A linear matroid is finitary: a family is linearly independent as soon as its finite
subfamilies are. -/
theorem finitary (h : M.IsLinearMatroid K v) : M.Finitary :=
  ⟨fun I hI ↦ h.indep_iff.2 <| linearIndepOn_of_finite I fun J hJ hJfin ↦
    h.indep_iff.1 (hI J hJ hJfin)⟩

/-- Applying a linear map to a family of vectors does not change its linear matroid, if the map is
injective on the span of the family. -/
theorem _root_.LinearMap.isLinearMatroid_comp_iff (f : V →ₗ[K] W)
    (hf : InjOn f (span K (range v))) :
    M.IsLinearMatroid K (f ∘ v) ↔ M.IsLinearMatroid K v := by
  have h (I : Set ι) : LinearIndepOn K (f ∘ v) I ↔ LinearIndepOn K v I :=
    f.linearIndepOn_iff_of_injOn (hf.mono (span_mono (image_subset_range v I)))
  exact ⟨fun hM ↦ ⟨hM.ground_eq, hM.indep_iff.trans (h _)⟩,
    fun hM ↦ ⟨hM.ground_eq, hM.indep_iff.trans (h _).symm⟩⟩

/-! ### Closure and rank -/

private theorem mem_closure_iff_of_indep (h : M.IsLinearMatroid K v) (hA : M.Indep A) :
    i ∈ M.closure A ↔ v i ∈ span K (v '' A) := by
  rw [hA.mem_closure_iff', h.ground_eq, h.indep_iff, (h.indep_iff.1 hA).mem_span_iff]
  exact and_iff_right (mem_univ i)

private theorem span_image_eq_of_isBasis' (h : M.IsLinearMatroid K v) {I : Set ι}
    (hI : M.IsBasis' I A) : span K (v '' I) = span K (v '' A) := by
  refine le_antisymm (span_mono (image_mono hI.subset)) (span_le.2 ?_)
  rintro _ ⟨i, hi, rfl⟩
  rw [SetLike.mem_coe, ← h.mem_closure_iff_of_indep hI.indep, hI.closure_eq_closure]
  exact M.mem_closure_of_mem' hi (h.ground_eq ▸ mem_univ i)

/-- An index is in the closure of `A` in a linear matroid exactly when its vector is in the span of
the vectors of `A`. -/
theorem mem_closure_iff (h : M.IsLinearMatroid K v) :
    i ∈ M.closure A ↔ v i ∈ span K (v '' A) := by
  obtain ⟨I, hI⟩ := M.exists_isBasis' A
  rw [← hI.closure_eq_closure, h.mem_closure_iff_of_indep hI.indep, h.span_image_eq_of_isBasis' hI]

/-- **Closure is linear span**: the closure of `A` in a linear matroid is the preimage of the span
of the vectors of `A`. -/
theorem closure_eq (h : M.IsLinearMatroid K v) (A : Set ι) :
    M.closure A = v ⁻¹' span K (v '' A) :=
  ext fun _ ↦ h.mem_closure_iff

/-- The loops of a linear matroid are the indices of the zero vector. -/
theorem isLoop_iff (h : M.IsLinearMatroid K v) : M.IsLoop i ↔ v i = 0 := by
  simp [Matroid.isLoop_iff, ← closure_empty, h.mem_closure_iff]

/-- **Rank is dimension**: the rank of `A` in a linear matroid is the dimension of the span of the
vectors of `A`, as an extended natural number. -/
theorem eRk_eq_toENat_rank (h : M.IsLinearMatroid K v) (A : Set ι) :
    M.eRk A = (Module.rank K (span K (v '' A))).toENat := by
  obtain ⟨I, hI⟩ := M.exists_isBasis' A
  rw [hI.eRk_eq_encard, ← h.span_image_eq_of_isBasis' hI,
    toENat_rank_span_set (h.indep_iff.1 hI.indep)]

/-- **Rank is dimension**: if the vectors of `A` span a finite-dimensional space, for instance if
`A` is finite, then the rank of `A` in a linear matroid is the `Module.finrank` of that span. -/
theorem eRk_eq_finrank (h : M.IsLinearMatroid K v) (A : Set ι)
    [Module.Finite K (span K (v '' A))] : M.eRk A = Module.finrank K (span K (v '' A)) := by
  rw [h.eRk_eq_toENat_rank, ← Module.finrank_eq_rank, map_natCast]

/-! ### Flats -/

/-- A set is a flat of a linear matroid exactly when it contains every index whose vector is in the
span of its vectors. -/
theorem isFlat_iff_eq_preimage_span (h : M.IsLinearMatroid K v) :
    M.IsFlat F ↔ F = v ⁻¹' span K (v '' F) := by
  rw [isFlat_iff_closure_eq, h.closure_eq, eq_comm]

/-- **The flats of a linear matroid** are the preimages of the linear subspaces. -/
theorem isFlat_iff (h : M.IsLinearMatroid K v) :
    M.IsFlat F ↔ ∃ U : Submodule K V, F = v ⁻¹' U :=
  h.isFlat_iff_eq_preimage_span.trans
    ((Set.image_preimage (f := v)).compose (Submodule.gi K V).gc |>.exists_eq_u F).symm

/-- The lattice of flats of a linear matroid is isomorphic to the poset of the subspaces spanned by
subfamilies, a flat going to the span of its vectors. The rank of a flat is the dimension of the
corresponding subspace, by `Matroid.IsLinearMatroid.eRk_eq_toENat_rank`. -/
def flatOrderIso (h : M.IsLinearMatroid K v) :
    M.Flat ≃o range fun A : Set ι ↦ span K (v '' A) :=
  Equiv.toOrderIso
    { toFun F := ⟨span K (v '' F), mem_range_self _⟩
      invFun U := ⟨v ⁻¹' (U : Submodule K V), h.isFlat_iff.2 ⟨U, rfl⟩⟩
      left_inv F := SetLike.coe_injective (h.isFlat_iff_eq_preimage_span.1 F.isFlat).symm
      right_inv := by
        rintro ⟨_, A, rfl⟩
        exact Subtype.ext <|
          ((Set.image_preimage (f := v)).compose (Submodule.gi K V).gc).l_u_l_eq_l A }
    (fun _ _ hFG ↦ span_mono (image_mono hFG))
    (fun _ _ hUV ↦ preimage_mono hUV)

/-- The subspace corresponding to a flat is the span of its vectors. -/
@[simp]
theorem coe_flatOrderIso_apply (h : M.IsLinearMatroid K v) (F : M.Flat) :
    (h.flatOrderIso F : Submodule K V) = span K (v '' F) := (rfl)

/-- The flat corresponding to a subspace consists of the indices of the vectors in it. -/
@[simp]
theorem coe_flatOrderIso_symm_apply (h : M.IsLinearMatroid K v)
    (U : range fun A : Set ι ↦ span K (v '' A)) :
    (h.flatOrderIso.symm U : Set ι) = v ⁻¹' (U : Submodule K V) := (rfl)

/-- An index is in the flat corresponding to a subspace exactly when its vector is in it. -/
@[simp]
theorem mem_flatOrderIso_symm_apply (h : M.IsLinearMatroid K v)
    (U : range fun A : Set ι ↦ span K (v '' A)) :
    i ∈ h.flatOrderIso.symm U ↔ v i ∈ (U : Submodule K V) := (Iff.rfl)

end IsLinearMatroid

end Matroid

namespace TauCeti

open Matroid

variable (K : Type*) {V ι : Type*} [DivisionRing K] [AddCommGroup V] [Module K V] (v : ι → V)

/-- The linear matroid of the family of vectors `v : ι → V`: the matroid on all of `ι` whose
independent sets index the linearly independent subfamilies. -/
noncomputable def linearMatroid : Matroid ι :=
  (IndepMatroid.ofFinitaryCardAugment univ (LinearIndepOn K v)
    (linearIndepOn_empty K v)
    (fun _ _ hJ hIJ ↦ hJ.mono hIJ)
    (fun I J hI hIfin hJ hJfin hlt ↦ by
      rw [← Nat.cast_lt (α := ℕ∞), hIfin.cast_ncard_eq, hJfin.cast_ncard_eq] at hlt
      simpa [and_assoc] using hI.exists_insert_of_encard_lt hJ hlt)
    (fun I h ↦ linearIndepOn_of_finite I h)
    (fun _ _ ↦ subset_univ _)).matroid

/-- Every index is in the ground set of the linear matroid. -/
@[simp]
theorem linearMatroid_ground : (linearMatroid K v).E = univ := (rfl)

/-- The independent sets of the linear matroid index the linearly independent subfamilies. -/
@[simp]
theorem linearMatroid_indep_iff {I : Set ι} :
    (linearMatroid K v).Indep I ↔ LinearIndepOn K v I := by
  simp [linearMatroid]

/-- `linearMatroid K v` is the linear matroid of `v`. -/
theorem isLinearMatroid_linearMatroid : (linearMatroid K v).IsLinearMatroid K v :=
  ⟨linearMatroid_ground K v, linearMatroid_indep_iff K v⟩

/-- The linear matroid is finitary. -/
instance : (linearMatroid K v).Finitary :=
  (isLinearMatroid_linearMatroid K v).finitary

/-- The linear matroid of a finite family is finite. -/
instance [Finite ι] : (linearMatroid K v).Finite :=
  (isLinearMatroid_linearMatroid K v).finite

/-- Every family of vectors has a linear matroid; it is unique by `Matroid.IsLinearMatroid.eq`. -/
theorem exists_isLinearMatroid : ∃ M : Matroid ι, M.IsLinearMatroid K v :=
  ⟨linearMatroid K v, isLinearMatroid_linearMatroid K v⟩

variable {K v} in
/-- A matroid is the linear matroid of `v` exactly when it is `linearMatroid K v`. -/
theorem isLinearMatroid_iff_eq_linearMatroid {M : Matroid ι} :
    M.IsLinearMatroid K v ↔ M = linearMatroid K v :=
  ⟨fun h ↦ h.eq (isLinearMatroid_linearMatroid K v),
    fun h ↦ h ▸ isLinearMatroid_linearMatroid K v⟩

end TauCeti
