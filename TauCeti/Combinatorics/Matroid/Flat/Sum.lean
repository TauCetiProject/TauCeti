/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Matroid.Minor.Contract
public import TauCeti.Combinatorics.Matroid.Flat.Lattice
public import TauCeti.Combinatorics.Matroid.Sum
import TauCeti.Combinatorics.Matroid.Flat.Interval
import TauCeti.Order.Interval.Set.Prod

/-!
# Flats of a direct sum of matroids

`Matroid.Flat.sumOrderIso` restricts `Set.sumEquiv` to an order isomorphism between the
flats of `M.sum N` and pairs of flats of `M` and `N`. The coercion and membership lemmas
describe both projections and the inverse. The component ranks add to the rank of the flat
(`Matroid.Flat.eRk_sumOrderIso_fst_add_eRk_sumOrderIso_snd`), and
`Matroid.Flat.eRk_sumOrderIso_symm` computes the rank of the flat corresponding to a pair.
For finite matroids this lets us reindex a sum over flats of the direct sum by pairs of flats
and compute the rank in each term.

The restriction and the contraction of `M.sum N` at a flat `F` have the same flats as the direct
sums of the restrictions and of the contractions at the two components of `F`
(`Matroid.Flat.sumRestrictOrderIso`, `Matroid.Flat.sumContractOrderIso`). Both isomorphisms keep the
underlying set.
-/

public section

open Set

namespace Matroid.Flat

variable {α β : Type*} (M : Matroid α) (N : Matroid β)

/-- A flat of a binary direct sum corresponds to its two preimages under the sum injections.
The inverse takes the union of the images of the two flats. -/
def sumOrderIso : (M.sum N).Flat ≃o M.Flat × N.Flat where
  toFun F := (⟨Sum.inl ⁻¹' (F : Set (α ⊕ β)), (sum_isFlat_iff.mp F.isFlat).1⟩,
    ⟨Sum.inr ⁻¹' (F : Set (α ⊕ β)), (sum_isFlat_iff.mp F.isFlat).2⟩)
  invFun P := ⟨Set.sumEquiv.symm (P.1, P.2), by
    have h := Set.sumEquiv.apply_symm_apply ((P.1 : Set α), (P.2 : Set β))
    rw [Set.sumEquiv_apply, Prod.mk.injEq] at h
    rw [sum_isFlat_iff, h.1, h.2]
    exact ⟨P.1.isFlat, P.2.isFlat⟩⟩
  left_inv F := by
    simpa only [SetLike.ext'_iff, coe_mk, Set.sumEquiv_apply] using
      Set.sumEquiv.symm_apply_apply (F : Set (α ⊕ β))
  right_inv P := by
    apply SetLike.coe_injective.prodMap SetLike.coe_injective
    simpa only [Prod.map_apply', coe_mk, Set.sumEquiv_apply] using
      Set.sumEquiv.apply_symm_apply (Prod.map SetLike.coe SetLike.coe P)
  map_rel_iff' {F G} := by
    simpa only [Equiv.coe_fn_mk, Prod.mk_le_mk, ← SetLike.coe_subset_coe, coe_mk,
      Set.sumEquiv_apply] using
      (Set.sumEquiv.le_iff_le (x := (F : Set (α ⊕ β))) (y := (G : Set (α ⊕ β))))

variable (F : (M.sum N).Flat) (P : M.Flat × N.Flat)

/-- The left flat is the preimage under the left injection. -/
@[simp] lemma coe_sumOrderIso_fst :
    ((sumOrderIso M N F).1 : Set α) = Sum.inl ⁻¹' (F : Set (α ⊕ β)) := (rfl)

/-- The right flat is the preimage under the right injection. -/
@[simp] lemma coe_sumOrderIso_snd :
    ((sumOrderIso M N F).2 : Set β) = Sum.inr ⁻¹' (F : Set (α ⊕ β)) := (rfl)

/-- The flat corresponding to a pair is the disjoint union of their images. -/
@[simp] lemma coe_sumOrderIso_symm :
    ((sumOrderIso M N).symm P : Set (α ⊕ β)) =
      Sum.inl '' (P.1 : Set α) ∪ Sum.inr '' (P.2 : Set β) :=
  Set.sumEquiv_symm_apply

/-- An element belongs to the left component exactly when its left injection belongs to `F`. -/
@[simp] lemma mem_sumOrderIso_fst {x : α} :
    x ∈ (sumOrderIso M N F).1 ↔ Sum.inl x ∈ F := by
  simp [← SetLike.mem_coe]

/-- An element belongs to the right component exactly when its right injection belongs to `F`. -/
@[simp] lemma mem_sumOrderIso_snd {y : β} :
    y ∈ (sumOrderIso M N F).2 ↔ Sum.inr y ∈ F := by
  simp [← SetLike.mem_coe]

/-- Membership of a left injection in the inverse flat is membership in the first flat. -/
@[simp] lemma inl_mem_sumOrderIso_symm {x : α} :
    Sum.inl x ∈ (sumOrderIso M N).symm P ↔ x ∈ P.1 := by
  simp [← SetLike.mem_coe]

/-- Membership of a right injection in the inverse flat is membership in the second flat. -/
@[simp] lemma inr_mem_sumOrderIso_symm {y : β} :
    Sum.inr y ∈ (sumOrderIso M N).symm P ↔ y ∈ P.2 := by
  simp [← SetLike.mem_coe]

/-- The ranks of the two components of a flat of a binary direct sum add to its rank. -/
lemma eRk_sumOrderIso_fst_add_eRk_sumOrderIso_snd :
    M.eRk (sumOrderIso M N F).1 + N.eRk (sumOrderIso M N F).2 = (M.sum N).eRk F := by
  rw [coe_sumOrderIso_fst, coe_sumOrderIso_snd, eRk_sum]

/-- The flat corresponding to a pair has rank equal to the sum of their ranks. -/
@[simp↓] lemma eRk_sumOrderIso_symm :
    (M.sum N).eRk ((sumOrderIso M N).symm P) = M.eRk P.1 + N.eRk P.2 := by
  rw [← eRk_sumOrderIso_fst_add_eRk_sumOrderIso_snd, OrderIso.apply_symm_apply]

/-! ### Minors of a direct sum at a flat -/

/-- The flats of the restriction of `M.sum N` to a flat `F` are the flats of the direct sum of the
restrictions to the two components of `F`. The underlying set does not change. -/
def sumRestrictOrderIso :
    (M.sum N ↾ (F : Set (α ⊕ β))).Flat ≃o
      ((M ↾ ((sumOrderIso M N F).1 : Set α)).sum (N ↾ ((sumOrderIso M N F).2 : Set β))).Flat :=
  (iicOrderIso F).symm.trans <| ((sumOrderIso M N).Iic F).trans <| (Prod.iicOrderIso _).trans <|
    ((iicOrderIso _).prodCongr (iicOrderIso _)).trans (sumOrderIso _ _).symm

/-- `Matroid.Flat.sumRestrictOrderIso` keeps the underlying set. -/
@[simp] lemma coe_sumRestrictOrderIso (X : (M.sum N ↾ (F : Set (α ⊕ β))).Flat) :
    (sumRestrictOrderIso M N F X : Set (α ⊕ β)) = X := by
  ext (x | y) <;> simp [sumRestrictOrderIso, OrderIso.Iic]

/-- The inverse of `Matroid.Flat.sumRestrictOrderIso` keeps the underlying set. -/
@[simp] lemma coe_sumRestrictOrderIso_symm
    (X : ((M ↾ ((sumOrderIso M N F).1 : Set α)).sum
      (N ↾ ((sumOrderIso M N F).2 : Set β))).Flat) :
    ((sumRestrictOrderIso M N F).symm X : Set (α ⊕ β)) = X := by
  rw [← coe_sumRestrictOrderIso, OrderIso.apply_symm_apply]

/-- The flats of the contraction of `M.sum N` by a flat `F` are the flats of the direct sum of the
contractions by the two components of `F`. The underlying set does not change. -/
def sumContractOrderIso :
    (M.sum N ／ (F : Set (α ⊕ β))).Flat ≃o
      ((M ／ ((sumOrderIso M N F).1 : Set α)).sum (N ／ ((sumOrderIso M N F).2 : Set β))).Flat :=
  (iciOrderIso F).symm.trans <| ((sumOrderIso M N).Ici F).trans <| (Prod.iciOrderIso _).trans <|
    ((iciOrderIso _).prodCongr (iciOrderIso _)).trans (sumOrderIso _ _).symm

/-- `Matroid.Flat.sumContractOrderIso` keeps the underlying set. -/
@[simp] lemma coe_sumContractOrderIso (X : (M.sum N ／ (F : Set (α ⊕ β))).Flat) :
    (sumContractOrderIso M N F X : Set (α ⊕ β)) = X := by
  have hX : Disjoint (X : Set (α ⊕ β)) F := ((isFlat_contract_iff F.coe_subset_ground).1 X.isFlat).2
  have hXF {z : α ⊕ β} (hz : z ∈ X) : z ∉ F := hX.notMem_of_mem_left hz
  ext (x | y) <;> simp [sumContractOrderIso, OrderIso.Ici] <;> grind

/-- The inverse of `Matroid.Flat.sumContractOrderIso` keeps the underlying set. -/
@[simp] lemma coe_sumContractOrderIso_symm
    (X : ((M ／ ((sumOrderIso M N F).1 : Set α)).sum
      (N ／ ((sumOrderIso M N F).2 : Set β))).Flat) :
    ((sumContractOrderIso M N F).symm X : Set (α ⊕ β)) = X := by
  rw [← coe_sumContractOrderIso, OrderIso.apply_symm_apply]

end Matroid.Flat
