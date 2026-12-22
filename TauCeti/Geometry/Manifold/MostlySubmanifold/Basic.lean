/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.MostlySubmanifold.LowerDimensional
import Mathlib.Topology.Baire.BaireMeasurable
import Mathlib.Topology.Baire.CompleteMetrizable
import TauCeti.Geometry.Manifold.ContMDiff.Parametrization
import TauCeti.Geometry.Manifold.Immersion.Differential

/-!
# Closed sets which are submanifolds off a lower-dimensional subset

Let `P` be a condition on the subspaces of the tangent spaces of a manifold `M`. A closed subset
`A` of `M` is **mostly a `d`-dimensional submanifold** with tangent spaces satisfying `P`
(`TauCeti.IsMostlySubmanifold I d P A`) when `A = (A ∖ C) ∪ C` for a closed set `C` which is
contained in the image of a smooth map from a second-countable manifold of dimension `< d`, and
`A ∖ C` is an embedded `d`-dimensional submanifold with tangent spaces satisfying `P`. Mostly
Lagrangian subsets of symplectic manifolds and mostly Legendrian subsets of contact manifolds are
the cases of interest (`TauCeti.Geometry.Symplectic.Lagrangian.Mostly` and
`TauCeti.Geometry.Contact.Legendrian.Mostly`).

The decomposition is not unique, but there is one with the largest submanifold part: that part is
the submanifold locus of `A` (`TauCeti.submanifoldLocus`). So `A` is mostly a submanifold exactly
when the complement in `A` of its submanifold locus is lower-dimensional
(`TauCeti.isMostlySubmanifold_iff_isLowerDimensional`).

A closed set with a finite stratification by submanifolds of dimension at most `d` satisfying `P`,
in which the closure of a stratum meets other strata only in strictly smaller dimension
(`TauCeti.IsSubmanifoldStratification`), is mostly a submanifold
(`TauCeti.IsSubmanifoldStratification.isMostlySubmanifold`).

## Main declarations

* `TauCeti.IsMostlySubmanifold`, `TauCeti.isMostlySubmanifold_iff_isLowerDimensional`.
* `TauCeti.IsMostlySubmanifold.union`: unions of two such sets with lower-dimensional
  intersection.
* `TauCeti.isMostlySubmanifold_zero_iff`: for `d = 0` these are the closed discrete subsets.
* `TauCeti.IsMostlySubmanifold.interior_eq_empty`: for `d < dim M` they have empty interior.
* `TauCeti.IsSubmanifoldStratification` and
  `TauCeti.IsSubmanifoldStratification.isMostlySubmanifold`.

## References

* S. Ganatra, J. Pardon, V. Shende, *Sectorial descent for wrapped Fukaya categories*, J. Amer.
  Math. Soc. 37 (2024), Definition 1.7 and Example 1.9.
-/

public section

open Function Module Set Topology
open scoped ContDiff Manifold

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] {d : ℕ}
  {P Q : ∀ x : M, Submodule ℝ (TangentSpace I x) → Prop} {A B : Set M}

variable (I d) in
/-- A subset `A` of a manifold `M` is **mostly a submanifold** of dimension `d` with tangent spaces
satisfying `P` when it is closed and has a closed subset `C`, contained in the image of a smooth
map from a second-countable manifold of dimension `< d`, for which `A \ C` is an embedded
submanifold of dimension `d` with tangent spaces satisfying `P`. -/
def IsMostlySubmanifold (P : ∀ x : M, Submodule ℝ (TangentSpace I x) → Prop) (A : Set M) : Prop :=
  IsClosed A ∧ ∃ C ⊆ A, IsClosed C ∧ IsLowerDimensional I d C ∧ IsEmbeddedSubmanifold I d P (A \ C)

/-- The defining property of `TauCeti.IsMostlySubmanifold`. -/
theorem isMostlySubmanifold_iff : IsMostlySubmanifold I d P A ↔
    IsClosed A ∧ ∃ C ⊆ A, IsClosed C ∧ IsLowerDimensional I d C ∧
      IsEmbeddedSubmanifold I d P (A \ C) :=
  Iff.rfl

/-- A set which is mostly a submanifold is closed. -/
theorem IsMostlySubmanifold.isClosed (h : IsMostlySubmanifold I d P A) : IsClosed A :=
  h.1

/-- **The largest decomposition.** A closed set is mostly a submanifold exactly when the complement
of its submanifold locus is lower-dimensional. The submanifold locus is then the largest
submanifold part of a decomposition, by
`TauCeti.IsEmbeddedSubmanifold.sdiff_subset_submanifoldLocus`. -/
theorem isMostlySubmanifold_iff_isLowerDimensional : IsMostlySubmanifold I d P A ↔
    IsClosed A ∧ IsLowerDimensional I d (A \ submanifoldLocus I d P A) := by
  refine and_congr_right fun hA ↦ ⟨fun ⟨C, _, hC, hCd, h⟩ ↦ hCd.mono ?_, fun h ↦
    ⟨_, sdiff_subset, hA.sdiff_submanifoldLocus, h, ?_⟩⟩
  · exact sdiff_subset_comm.1 (h.sdiff_subset_submanifoldLocus hC)
  · rw [sdiff_sdiff_cancel_left submanifoldLocus_subset]
    exact isEmbeddedSubmanifold_submanifoldLocus

/-- The complement of the submanifold locus in a set which is mostly a submanifold is
lower-dimensional. -/
theorem IsMostlySubmanifold.isLowerDimensional_sdiff (h : IsMostlySubmanifold I d P A) :
    IsLowerDimensional I d (A \ submanifoldLocus I d P A) :=
  (isMostlySubmanifold_iff_isLowerDimensional.1 h).2

/-- The condition on tangent spaces matters only for `d`-dimensional subspaces. -/
theorem isMostlySubmanifold_congr
    (h : ∀ x (L : Submodule ℝ (TangentSpace I x)), finrank ℝ L = d → (P x L ↔ Q x L)) :
    IsMostlySubmanifold I d P A ↔ IsMostlySubmanifold I d Q A := by
  simp only [isMostlySubmanifold_iff_isLowerDimensional, submanifoldLocus_congr h]

/-- A closed embedded submanifold is mostly a submanifold, with empty lower-dimensional part. -/
theorem IsEmbeddedSubmanifold.isMostlySubmanifold (h : IsEmbeddedSubmanifold I d P A)
    (hA : IsClosed A) : IsMostlySubmanifold I d P A := by
  rw [isMostlySubmanifold_iff_isLowerDimensional, h.submanifoldLocus_eq, sdiff_self]
  exact ⟨hA, isLowerDimensional_empty I d⟩

variable (I d P) in
/-- The empty set is mostly a submanifold of every dimension. -/
@[simp]
theorem isMostlySubmanifold_empty : IsMostlySubmanifold I d P (∅ : Set M) :=
  (isEmbeddedSubmanifold_empty I d P).isMostlySubmanifold isClosed_empty

/-- A closed lower-dimensional set is mostly a submanifold, with empty submanifold part. -/
theorem IsLowerDimensional.isMostlySubmanifold (h : IsLowerDimensional I d A) (hA : IsClosed A) :
    IsMostlySubmanifold I d P A :=
  isMostlySubmanifold_iff_isLowerDimensional.2 ⟨hA, h.mono sdiff_subset⟩

/-- **Unions.** The union of two sets which are mostly `d`-dimensional submanifolds, and whose
intersection is lower-dimensional for `d`, is mostly a `d`-dimensional submanifold. -/
theorem IsMostlySubmanifold.union (hA : IsMostlySubmanifold I d P A)
    (hB : IsMostlySubmanifold I d P B) (hAB : IsLowerDimensional I d (A ∩ B)) :
    IsMostlySubmanifold I d P (A ∪ B) := by
  rw [isMostlySubmanifold_iff_isLowerDimensional]
  -- Off `B` the union agrees with `A`, so there its locus is that of `A`.
  have key {A B : Set M} (hB : IsClosed B) :
      submanifoldLocus I d P A \ B ⊆ submanifoldLocus I d P (A ∪ B) := by
    rw [sdiff_eq, submanifoldLocus_inter_congr hB.isOpen_compl (T := A ∪ B)
      (by rw [union_inter_distrib_right, inter_compl_self, union_empty])]
    exact inter_subset_left
  refine ⟨hA.isClosed.union hB.isClosed, (isLowerDimensional_union_iff.2
    ⟨isLowerDimensional_union_iff.2 ⟨hA.isLowerDimensional_sdiff, hB.isLowerDimensional_sdiff⟩,
      hAB⟩).mono ?_⟩
  have h₁ := key (A := A) hB.isClosed
  have h₂ := key (A := B) hA.isClosed
  rw [union_comm B A] at h₂
  intro x hx
  have h₁x := @h₁ x
  have h₂x := @h₂ x
  simp only [mem_union, mem_inter_iff, mem_sdiff] at hx h₁x h₂x ⊢
  tauto

/-- **Transport by diffeomorphisms.** If the differential of a diffeomorphism `Φ` matches the
condition `P` with the condition `P₂`, then `Φ '' A` is mostly a submanifold for `P₂` exactly when
`A` is mostly a submanifold for `P`. -/
theorem _root_.Diffeomorph.isMostlySubmanifold_image_iff {M₂ : Type*} [TopologicalSpace M₂]
    [ChartedSpace H M₂] [IsManifold I ∞ M] [IsManifold I ∞ M₂]
    {P₂ : ∀ x : M₂, Submodule ℝ (TangentSpace I x) → Prop} (Φ : M ≃ₘ⟮I, I⟯ M₂)
    (hP : ∀ x L, P₂ (Φ x) (L.map (mfderiv I I Φ x).toLinearMap) ↔ P x L) :
    IsMostlySubmanifold I d P₂ (Φ '' A) ↔ IsMostlySubmanifold I d P A := by
  rw [isMostlySubmanifold_iff_isLowerDimensional, isMostlySubmanifold_iff_isLowerDimensional,
    Φ.submanifoldLocus_image hP, ← image_sdiff (EquivLike.injective Φ)]
  refine and_congr Φ.toHomeomorph.isClosed_image ⟨fun h ↦ ?_, fun h ↦ h.image Φ.contMDiff⟩
  simpa only [image_image, Φ.symm_apply_apply, image_id'] using h.image Φ.symm.contMDiff

/-! ### Dimension -/

/-- **Dimension zero.** If the zero subspace of every tangent space satisfies `P`, then the sets
which are mostly a submanifold of dimension `0` are the closed discrete subsets. -/
theorem isMostlySubmanifold_zero_iff [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M]
    (hP : ∀ x : M, P x ⊥) :
    IsMostlySubmanifold I 0 P A ↔ IsClosed A ∧ IsDiscrete A := by
  rw [isMostlySubmanifold_iff_isLowerDimensional, isLowerDimensional_zero_iff, sdiff_eq_empty,
    isDiscrete_iff_forall_mem_exists_isOpen]
  refine and_congr_right fun _ ↦ ⟨fun h x hx ↦ ?_, fun h x hx ↦ ?_⟩
  · obtain ⟨-, U, hU, hxU, f, -, hfU, -⟩ := mem_submanifoldLocus.1 (h hx)
    refine ⟨U, hU, ?_⟩
    rw [inter_comm, ← hfU]
    exact ((subsingleton_range f).eq_singleton_of_mem (hfU.superset ⟨hx, hxU⟩))
  · obtain ⟨U, hU, hUA⟩ := h x hx
    have hxU : x ∈ U := (hUA.superset (mem_singleton x)).1
    have hinj (y : EuclideanSpace ℝ (Fin 0)) :
        Injective (mfderiv (𝓡 0) I (fun _ : EuclideanSpace ℝ (Fin 0) ↦ x) y) :=
      have : Subsingleton (TangentSpace (𝓡 0) y) :=
        inferInstanceAs (Subsingleton (EuclideanSpace ℝ (Fin 0)))
      injective_of_subsingleton _
    refine mem_submanifoldLocus.2 ⟨hx, U, hU, hxU, fun _ ↦ x,
      ⟨contMDiff_const.isImmersion_of_injective_mfderiv (by simp) hinj, .of_subsingleton _⟩, ?_,
      fun y ↦ ?_⟩
    · rw [range_const, inter_comm, hUA]
    · rw [mfderiv_const, ContinuousLinearMap.toLinearMap_zero, LinearMap.range_zero]
      exact hP x

/-- A nonempty open subset of a finite-dimensional manifold without boundary is not meagre. -/
private theorem not_isMeagre_of_isOpen_of_boundaryless (I : ModelWithCorners ℝ E H)
    [I.Boundaryless] [FiniteDimensional ℝ E] {U : Set M} (hU : IsOpen U) (hne : U.Nonempty) :
    ¬ IsMeagre U := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨V, hV, hxV, ⟨e⟩⟩ := exists_isOpen_mem_nonempty_homeomorph_euclideanSpace I x
  have hp : IsOpenEmbedding (Subtype.val ∘ e.symm) :=
    hV.isOpenEmbedding_subtypeVal.comp e.symm.isOpenEmbedding
  intro h
  exact not_isMeagre_of_isOpen (hU.preimage hp.continuous) ⟨e ⟨x, hxV⟩, by simpa using hx⟩
    (h.preimage_of_isOpenMap hp.continuous hp.isOpenMap)

/-- **Empty interior.** In a manifold of dimension greater than `d`, a set which is mostly a
submanifold of dimension `d` has empty interior. -/
theorem IsMostlySubmanifold.interior_eq_empty [I.Boundaryless] [IsManifold I ∞ M]
    (h : IsMostlySubmanifold I d P A) (hd : d < finrank ℝ E) : interior A = ∅ := by
  have : FiniteDimensional ℝ E := .of_finrank_pos (d.zero_le.trans_lt hd)
  by_contra hne
  obtain ⟨-, C, -, hC, hCd, hS⟩ := h
  -- The lower-dimensional part is closed and meagre, so `A \ C` contains a nonempty open set.
  have hint : (interior A \ C).Nonempty := by
    by_contra hempty
    exact not_isMeagre_of_isOpen_of_boundaryless I isOpen_interior (ne_empty_iff_nonempty.1 hne)
      ((hCd.isMeagre hd.le).mono (sdiff_eq_empty.1 (not_nonempty_iff_eq_empty.1 hempty)))
  obtain ⟨x, hx, hxC⟩ := hint
  obtain ⟨-, U, hU, hxU, f, hf, hfU, -⟩ := mem_submanifoldLocus.1
    (hS.mem_submanifoldLocus ⟨interior_subset hx, hxC⟩)
  -- Near `x` this open set is contained in the image of `ℝᵈ`, which is meagre.
  have hf' : IsMeagre (range f) :=
    (isLowerDimensional_range (d := d + 1) hf.contMDiff (by simp)).isMeagre hd
  refine not_isMeagre_of_isOpen_of_boundaryless I ((isOpen_interior.sdiff hC).inter hU)
    ⟨x, ⟨hx, hxC⟩, hxU⟩ (hf'.mono ?_)
  rw [hfU]
  exact inter_subset_inter_left _ (sdiff_subset_sdiff_left interior_subset)

/-! ### Stratified sets -/

variable (I P) in
/-- A family `S` of subsets of `M` is a **stratification by submanifolds** of `A`, of dimensions
`dim i` and with tangent spaces satisfying `P`, when its members, the strata, cover `A`, each `S i`
is an embedded submanifold of dimension `dim i` with tangent spaces satisfying `P`, and the closure
of each stratum meets the other strata only in strata of strictly smaller dimension. The strata are
then pairwise disjoint (`TauCeti.IsSubmanifoldStratification.pairwise_disjoint`). -/
structure IsSubmanifoldStratification {ι : Type*} (S : ι → Set M) (dim : ι → ℕ) (A : Set M) :
    Prop where
  /-- The strata cover `A`. -/
  iUnion_eq : ⋃ i, S i = A
  /-- Each stratum is an embedded submanifold. -/
  isEmbeddedSubmanifold (i : ι) : IsEmbeddedSubmanifold I (dim i) P (S i)
  /-- The closure of a stratum meets the other strata only in smaller dimension. -/
  dim_lt {i j : ι} : i ≠ j → (closure (S i) ∩ S j).Nonempty → dim j < dim i

namespace IsSubmanifoldStratification

variable {ι : Type*} {S : ι → Set M} {dim : ι → ℕ}

/-- The strata are pairwise disjoint. -/
theorem pairwise_disjoint (h : IsSubmanifoldStratification I P S dim A) :
    Pairwise (Disjoint on S) := by
  intro i j hij
  rw [onFun, disjoint_iff_inter_eq_empty, ← not_nonempty_iff_eq_empty]
  intro hne
  have hji := h.dim_lt hij (hne.mono (inter_subset_inter_left _ subset_closure))
  rw [inter_comm] at hne
  exact hji.asymm (h.dim_lt hij.symm (hne.mono (inter_subset_inter_left _ subset_closure)))

/-- **Stratified sets are mostly submanifolds.** Let `A` be a closed subset of a second-countable
manifold with a finite stratification by submanifolds with tangent spaces satisfying `P`. If the
nonempty strata have dimension at most `d`, then `A` is mostly a submanifold of dimension `d`. -/
theorem isMostlySubmanifold [Finite ι] [SecondCountableTopology M]
    (h : IsSubmanifoldStratification I P S dim A) (hA : IsClosed A)
    (hd : ∀ i, (S i).Nonempty → dim i ≤ d) : IsMostlySubmanifold I d P A := by
  rw [isMostlySubmanifold_iff_isLowerDimensional]
  refine ⟨hA, (isLowerDimensional_iUnion_iff.2 fun i : {i // dim i < d} ↦
    (h.isEmbeddedSubmanifold i).isLowerDimensional i.property).mono ?_⟩
  rintro x ⟨hxA, hx⟩
  obtain ⟨i, hxi⟩ := mem_iUnion.1 (h.iUnion_eq.superset hxA)
  refine mem_iUnion.2 ⟨⟨i, (hd i ⟨x, hxi⟩).lt_of_ne fun hid ↦ hx ?_⟩, hxi⟩
  subst hid
  -- A stratum of top dimension is open in `A`: no other stratum accumulates at `x`.
  have hU : IsOpen (⋂ j : {j // j ≠ i}, (closure (S j))ᶜ) :=
    isOpen_iInter_of_finite fun j ↦ isClosed_closure.isOpen_compl
  have hxU : x ∈ ⋂ j : {j // j ≠ i}, (closure (S j))ᶜ := mem_iInter.2 fun j hxj ↦
    (h.dim_lt j.property ⟨x, hxj, hxi⟩).not_ge (hd j (closure_nonempty_iff.1 ⟨x, hxj⟩))
  refine ((submanifoldLocus_inter_congr hU ?_).subset
    ⟨(h.isEmbeddedSubmanifold i).mem_submanifoldLocus hxi, hxU⟩).1
  rw [← h.iUnion_eq, iUnion_inter]
  refine (subset_iUnion (fun j ↦ S j ∩ _) i).antisymm (iUnion_subset fun j y hy ↦ ?_)
  by_cases hji : j = i
  · exact hji ▸ hy
  · exact absurd (subset_closure hy.1) (mem_iInter.1 hy.2 ⟨j, hji⟩)

end IsSubmanifoldStratification

end TauCeti
