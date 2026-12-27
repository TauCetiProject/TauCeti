/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.PosetPolytope.Volume
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Order.Atoms
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.LinearAlgebra.Pi
import TauCeti.Order.Chain.Maximal

/-!
# Cover predecessors and the linear pieces of inverse transfer

For a monotone function on a finite poset, Stanley's transfer at `x` only needs the values at
the elements covered by `x`. On the sorting cell of a linear extension, the last such element
in the extension works simultaneously for every point of the cell.

Following these predecessors down from `x` gives a maximal chain in the principal ideal of
`x`. On the transfer image of the cell, this one chain attains the maximum defining
`TauCeti.inverseTransfer` at `x`, even on the boundary where other chains may tie. Thus
`TauCeti.exists_eqOn_inverseTransfer_image_sortingCell` gives a linear formula on each piece
of a finite cover of the chain polytope.

## References

* R. P. Stanley, *Two poset polytopes*, Discrete Comput. Geom. 1 (1986), 9–23,
  Definition 3.1 and Theorem 3.2.
-/

public section

namespace TauCeti

open Set

variable {P : Type*} {n : ℕ}

/-- **Stanley's cover formula.** For a monotone function, transfer subtracts the supremum of
zero and the values at the lower covers. This also works on infinite orders in which every
strict predecessor lies below a lower cover. -/
theorem transfer_apply_eq_sub_sSup_covBy [Preorder P] [IsStronglyCoatomic P] {f : P → ℝ}
    (hf : Monotone f) (x : P) :
    transfer f x = f x - sSup (insert 0 (f '' {y | y ⋖ x})) := by
  rw [transfer_apply]
  congr 1
  apply csSup_eq_csSup_of_forall_exists_le
  · rintro _ (rfl | ⟨z, hz, rfl⟩)
    · exact ⟨0, mem_insert _ _, le_rfl⟩
    obtain ⟨y, hzy, hyx⟩ := exists_le_covBy_of_lt hz
    exact ⟨f y, mem_insert_of_mem _ ⟨y, hyx, rfl⟩, hf hzy⟩
  · exact fun r hr ↦ ⟨r, insert_subset_insert (image_mono fun _ h ↦ CovBy.lt h) hr, le_rfl⟩

/-- On the sorting cell of a linear extension, a single lower cover of a nonminimal element
`x` realizes the difference formula for transfer at `x` throughout the cell. -/
theorem exists_covBy_transfer_eq_sub_on_sortingCell [Preorder P] {e : P ≃ Fin n}
    (he : Monotone e) {x : P} (hx : ¬IsMin x) :
    ∃ y, y ⋖ x ∧ ∀ f ∈ sortingCell e, transfer f x = f x - f y := by
  have : Finite P := .of_equiv _ e.symm
  obtain ⟨y, hy, hmax⟩ := Set.exists_max_image {y | y ⋖ x} e (toFinite _)
    (exists_covBy_of_wellFoundedGT hx)
  refine ⟨y, hy, fun f hf ↦ ?_⟩
  obtain ⟨hbox, hsort⟩ := mem_sortingCell.1 hf
  have hmono : Monotone f := by simpa [Function.comp_def] using hsort.comp he
  rw [transfer_apply_eq_sub_sSup_covBy hmono]
  congr 1
  refine IsGreatest.csSup_eq ⟨mem_insert_of_mem _ ⟨y, hy, rfl⟩, ?_⟩
  rintro _ (rfl | ⟨v, hv, rfl⟩)
  · exact hbox.1 y
  · simpa using hsort (hmax v hv)

variable [PartialOrder P] {e : P ≃ Fin n}

/-- For each coordinate, one maximal chain in its principal ideal computes the inverse
transfer on the entire image of the sorting cell of a linear extension. -/
theorem exists_isMaxChain_inverseTransfer_eq_finsum_on_image_sortingCell
    (he : Monotone e) (x : P) :
    ∃ C : Set (Iic x), IsMaxChain (· ≤ ·) C ∧
      ∀ g ∈ transfer '' sortingCell e, inverseTransfer g x = ∑ᶠ y ∈ Subtype.val '' C, g y := by
  have : Finite P := .of_equiv _ e.symm
  induction x using WellFoundedLT.induction with
  | _ x ih =>
  by_cases hx : IsMin x
  · let t : Iic x := ⟨x, le_rfl⟩
    refine ⟨{t}, isMaxChain_le_iff_forall.2 ⟨IsChain.singleton, fun z _ ↦ ?_⟩, fun g _ ↦ ?_⟩
    · exact Subtype.ext (hx.eq_of_le z.property)
    · rw [inverseTransfer_apply_of_isMin g hx, image_singleton, finsum_mem_singleton]
  obtain ⟨y, hy, hdiff⟩ := exists_covBy_transfer_eq_sub_on_sortingCell he hx
  obtain ⟨C, hC, hsum⟩ := ih y hy.lt
  refine ⟨_, hC.insert_image_inclusion hy, ?_⟩
  rintro _ ⟨f, hf, rfl⟩
  have hnot : x ∉ Subtype.val '' C := fun h ↦ hy.lt.not_ge (Subtype.coe_image_subset _ _ h)
  rw [image_insert_eq, ← image_comp, val_comp_inclusion, finsum_mem_insert _ hnot (toFinite _)]
  -- The new term is the difference between the two endpoints of this cover.
  rw [← hsum _ ⟨f, hf, rfl⟩, inverseTransfer_transfer, hdiff f hf, sub_add_cancel]

/-- **Inverse transfer is piecewise linear.** On the transfer image of each sorting cell of
a linear extension it agrees with a linear map whose rows are indicators of maximal chains
in the corresponding principal ideals. -/
theorem exists_eqOn_inverseTransfer_image_sortingCell (he : Monotone e) :
    ∃ L : (P → ℝ) →ₗ[ℝ] P → ℝ, EqOn inverseTransfer L (transfer '' sortingCell e) ∧
      ∀ x, ∃ C : Set (Iic x), IsMaxChain (· ≤ ·) C ∧
        ∀ g, L g x = ∑ᶠ y ∈ Subtype.val '' C, g y := by
  have : Finite P := .of_equiv _ e.symm
  choose C hC hsum using exists_isMaxChain_inverseTransfer_eq_finsum_on_image_sortingCell he
  let L : (P → ℝ) →ₗ[ℝ] P → ℝ :=
    LinearMap.pi fun x ↦ ∑ y ∈ (toFinite (Subtype.val '' C x)).toFinset, LinearMap.proj y
  have hL (g : P → ℝ) (x : P) : L g x = ∑ᶠ y ∈ Subtype.val '' C x, g y := by
    rw [finsum_mem_eq_finite_toFinset_sum _ (toFinite _)]
    simp [L, LinearMap.sum_apply]
  exact ⟨L, fun g hg ↦ funext fun x ↦ (hsum x g hg).trans (hL g x).symm,
    fun x ↦ ⟨C x, hC x, fun g ↦ hL g x⟩⟩

/-- The linear pieces of inverse transfer indexed by the linear extensions cover the
chain polytope. -/
theorem iUnion_image_transfer_sortingCell_subtype_monotone [Fintype P] :
    ⋃ e : {e : P ≃ Fin (Fintype.card P) // Monotone e}, transfer '' sortingCell e.val =
      chainPolytope P := by
  rw [← image_iUnion, iUnion_sortingCell_subtype_monotone,
    ← orderPolytope_eq_Icc_inter_setOf_monotone, image_transfer_orderPolytope]

end TauCeti
