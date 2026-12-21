/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialComplex.OrderComplex
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Restriction

import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Finite

/-!
# Dual cells of the realization of an order complex

For a partial order `P`, the support of a point `x` of the realization `|Δ P|` of the order
complex is a finite nonempty chain, so it has a least element, the *least vertex*
`x.leastVertex`. The *dual cell* `dualCell p` of `p : P` is the set of points whose least vertex
is `p`: the union of the open simplices of the chains with least element `p`. The dual cells
partition `|Δ P|`, and the dual cell of `p` contains the vertex `p`.

For a set `A ⊆ P`, the union of the dual cells of the elements of `A` is the preimage
`Realization.leastVertex ⁻¹' A`. For an upper set it is the realization of the full subcomplex on
`A`, the points supported in `A` (`preimage_leastVertex_eq_of_isUpperSet`), so it is closed, and
compact when `P` is finite; for a lower set it is open. The closure of the dual cell of `p` is the
realization of the full subcomplex on `Ici p` (`closure_dualCell`).

For the face poset of a simplicial complex ordered by inclusion, `|Δ P|` is the barycentric
subdivision and the dual cell of a face `σ` is its dual cell in the classical sense; ordered by
reverse inclusion, it is the open simplex of `σ`.

## Main declarations

* `AbstractSimplicialComplex.Realization.leastVertex`, `leastVertex_mem_support`,
  `leastVertex_le`, `eq_leastVertex`, `leastVertex_vertex`.
* `AbstractSimplicialComplex.dualCell`, `mem_dualCell_iff`, `pairwise_disjoint_dualCell`,
  `vertex_mem_dualCell`.
* `AbstractSimplicialComplex.preimage_leastVertex_eq_of_isUpperSet`,
  `isClosed_preimage_leastVertex`, `isCompact_preimage_leastVertex`, `isOpen_preimage_leastVertex`.
* `AbstractSimplicialComplex.closure_dualCell`.

## References

* C. P. Rourke and B. J. Sanderson, *Introduction to Piecewise-Linear Topology*, Chapter 2.
-/

public section

noncomputable section

open Set Topology TauCeti.SetLike TauCeti.AbstractSimplicialComplex

namespace AbstractSimplicialComplex

variable {P : Type*} [PartialOrder P]

namespace Realization

/-- The support of a point of the realization of an order complex is a chain. -/
theorem isChain_support (x : Realization (orderComplex P)) :
    IsChain (· ≤ ·) (x.val.support : Set P) :=
  (mem_orderComplex_iff.mp (support_mem _ x)).2

theorem exists_le_of_mem_support (x : Realization (orderComplex P)) :
    ∃ p ∈ x.val.support, ∀ q ∈ x.val.support, p ≤ q := by
  obtain ⟨m, hm⟩ := x.val.support.exists_minimal (support_nonempty _ x)
  refine ⟨m, hm.prop, fun q hq => ?_⟩
  rcases x.isChain_support.total (by exact_mod_cast hm.prop) (by exact_mod_cast hq) with h | h
  · exact h
  · exact (hm.eq_of_le hq h).ge

/-- The **least vertex** of a point of the realization of an order complex: the least element of
its support, which is a finite nonempty chain. -/
def leastVertex (x : Realization (orderComplex P)) : P :=
  x.exists_le_of_mem_support.choose

theorem leastVertex_mem_support (x : Realization (orderComplex P)) :
    x.leastVertex ∈ x.val.support :=
  x.exists_le_of_mem_support.choose_spec.1

theorem leastVertex_le (x : Realization (orderComplex P)) {q : P} (hq : q ∈ x.val.support) :
    x.leastVertex ≤ q :=
  x.exists_le_of_mem_support.choose_spec.2 q hq

/-- A support vertex below every support vertex is the least vertex. -/
theorem eq_leastVertex (x : Realization (orderComplex P)) {p : P} (hp : p ∈ x.val.support)
    (h : ∀ q ∈ x.val.support, p ≤ q) : p = x.leastVertex :=
  le_antisymm (h _ x.leastVertex_mem_support) (x.leastVertex_le hp)

end Realization

open Realization

@[simp]
theorem leastVertex_vertex (p : P) : (vertex (orderComplex P) p).leastVertex = p := by
  classical
  exact ((vertex (orderComplex P) p).eq_leastVertex (by simp) (by simp)).symm

theorem leastVertex_surjective :
    Function.Surjective (Realization.leastVertex : Realization (orderComplex P) → P) :=
  fun p => ⟨_, leastVertex_vertex p⟩

/-- The **dual cell** of `p` in the realization of the order complex of `P`: the points whose
least vertex is `p`, the union of the open simplices of the chains with least element `p`. -/
def dualCell (p : P) : Set (Realization (orderComplex P)) :=
  {x | x.leastVertex = p}

theorem mem_dualCell {p : P} {x : Realization (orderComplex P)} :
    x ∈ dualCell p ↔ x.leastVertex = p :=
  Iff.rfl

theorem mem_dualCell_iff {p : P} {x : Realization (orderComplex P)} :
    x ∈ dualCell p ↔ p ∈ x.val.support ∧ ∀ q ∈ x.val.support, p ≤ q :=
  mem_dualCell.trans ⟨fun h => h ▸ ⟨x.leastVertex_mem_support, fun _ => x.leastVertex_le⟩,
    fun h => (x.eq_leastVertex h.1 h.2).symm⟩

theorem preimage_leastVertex_singleton (p : P) :
    Realization.leastVertex ⁻¹' {p} = dualCell (P := P) p := by
  ext x
  exact mem_dualCell.symm

/-- The dual cells are pairwise disjoint. -/
theorem pairwise_disjoint_dualCell :
    Pairwise fun p q : P => Disjoint (dualCell p) (dualCell q) :=
  fun _ _ h => Set.disjoint_left.mpr fun _ hp hq =>
    h ((mem_dualCell.mp hp).symm.trans (mem_dualCell.mp hq))

theorem vertex_mem_dualCell (p : P) : vertex (orderComplex P) p ∈ dualCell p :=
  mem_dualCell.mpr (leastVertex_vertex p)

/-- On an upper set `A`, the union of the dual cells of the elements of `A` is the realization of
the full subcomplex on `A`, the points supported in `A`. -/
theorem preimage_leastVertex_eq_of_isUpperSet {A : Set P} (hA : IsUpperSet A) :
    Realization.leastVertex ⁻¹' A =
      {x : Realization (orderComplex P) | (x.val.support : Set P) ⊆ A} := by
  ext x
  exact ⟨fun h _ hq => hA (x.leastVertex_le hq) h, fun h => h x.leastVertex_mem_support⟩

/-- The union of the dual cells of the elements of an upper set is closed. -/
theorem isClosed_preimage_leastVertex {A : Set P} (hA : IsUpperSet A) :
    IsClosed (Realization.leastVertex ⁻¹' A : Set (Realization (orderComplex P))) :=
  preimage_leastVertex_eq_of_isUpperSet hA ▸ isClosed_setOf_support_subset _ A

/-- For a finite partial order, the union of the dual cells of the elements of an upper set is
compact. -/
theorem isCompact_preimage_leastVertex [Finite P] {A : Set P} (hA : IsUpperSet A) :
    IsCompact (Realization.leastVertex ⁻¹' A : Set (Realization (orderComplex P))) :=
  (isClosed_preimage_leastVertex hA).isCompact

/-- The union of the dual cells of the elements of a lower set is open. -/
theorem isOpen_preimage_leastVertex {A : Set P} (hA : IsLowerSet A) :
    IsOpen (Realization.leastVertex ⁻¹' A : Set (Realization (orderComplex P))) := by
  rw [← isClosed_compl_iff, ← preimage_compl]
  exact isClosed_preimage_leastVertex hA.compl

/-! ### The closure of a dual cell -/

/-- Every point supported in `Ici p` is a limit of points of the dual cell of `p`: slide it
along the segment towards the vertex `p`. -/
theorem setOf_support_subset_Ici_subset_closure_dualCell (p : P) :
    {x : Realization (orderComplex P) | (x.val.support : Set P) ⊆ Ici p} ⊆
      closure (dualCell p) := by
  classical
  intro x hx
  have hσ : insert p x.val.support ∈ orderComplex P := by
    have hle : ∀ a ∈ insert p x.val.support, p ≤ a := fun a ha =>
      (Finset.mem_insert.mp ha).elim (fun h => h.ge) (fun h => hx h)
    refine mem_orderComplex_iff'.mpr ⟨Finset.insert_nonempty _ _, fun a ha b hb => ?_⟩
    rcases Finset.mem_insert.mp ha with ha' | ha'
    · exact Or.inl (ha' ▸ hle b hb)
    rcases Finset.mem_insert.mp hb with hb' | hb'
    · exact Or.inr (hb' ▸ hle a ha)
    exact x.isChain_support.total (by exact_mod_cast ha') (by exact_mod_cast hb')
  let σ : Face (orderComplex P) := ⟨_, hσ⟩
  let x' : StandardSimplex σ.val := ⟨x.val, by
    rw [Finset.coe_image]
    exact mem_standardSimplex_iff.mpr ⟨x.nonneg _, x.sum_eq_one _, Finset.subset_insert _ _⟩⟩
  let b : StandardSimplex σ.val := ⟨Finsupp.single p 1, subset_convexHull ℝ _
    (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨p, Finset.mem_insert_self _ _, rfl⟩))⟩
  let γ : ℝ → Realization (orderComplex P) := fun s =>
    faceInclusion _ σ (StandardSimplex.lineMap x' b (projIcc 0 1 zero_le_one s))
  have hγ : Continuous γ :=
    (continuous_faceInclusion _ σ).comp
      ((StandardSimplex.continuous_lineMap _ _).comp continuous_projIcc)
  have h0 : γ 0 = x := Subtype.ext (by simp [γ, x'])
  have hpos : γ '' Ioi 0 ⊆ dualCell p := by
    rintro _ ⟨s, hs, rfl⟩
    set t := projIcc (0 : ℝ) 1 zero_le_one s with ht_def
    have ht : 0 < (t : ℝ) := by
      rw [ht_def, coe_projIcc]
      exact lt_max_of_lt_right (lt_min one_pos hs)
    have hval (w : P) : (γ s).val w = (1 - t) * x.val w + t * Finsupp.single p (1 : ℝ) w := by
      simp only [γ, faceInclusion_val]
      exact StandardSimplex.lineMap_apply _ _ _ w
    refine mem_dualCell_iff.mpr ⟨?_, fun q hq => ?_⟩
    · rw [Finsupp.mem_support_iff, hval, Finsupp.single_eq_same]
      have : 0 ≤ (1 - (t : ℝ)) * x.val p := mul_nonneg (by linarith [t.property.2]) (x.nonneg _ p)
      linarith
    · rw [Finsupp.mem_support_iff, hval] at hq
      by_cases hqp : q = p
      · exact hqp.ge
      exact hx (Finsupp.mem_support_iff.mpr fun h => hq (by simp [h, Ne.symm hqp]))
  rw [← h0]
  exact closure_mono hpos (hγ.continuousWithinAt.mem_closure_image (by simp))

/-- The closure of the dual cell of `p` is the realization of the full subcomplex on `Ici p`. -/
theorem closure_dualCell (p : P) :
    closure (dualCell p) =
      {x : Realization (orderComplex P) | (x.val.support : Set P) ⊆ Ici p} := by
  refine (closure_minimal ?_ (isClosed_setOf_support_subset _ _)).antisymm
    (setOf_support_subset_Ici_subset_closure_dualCell p)
  intro x hx q hq
  exact mem_dualCell.mp hx ▸ x.leastVertex_le hq

end AbstractSimplicialComplex
