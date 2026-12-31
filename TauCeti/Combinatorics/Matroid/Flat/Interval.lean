/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Combinatorics.Matroid.Minor.Contract
public import Mathlib.Order.KrullDimension
public import TauCeti.Combinatorics.Matroid.Flat.Lattice
import TauCeti.Combinatorics.Matroid.Minor.Rank
import TauCeti.Combinatorics.Matroid.Rank.ENat
import TauCeti.Order.Grade.Height

/-!
# Intervals of the lattice of flats

For flats `F ⊆ G` of a matroid `M`, the interval minor `(M ↾ G) ／ F` has ground set `G \ F`, and
its flats are the sets `H \ F` for the flats `H` of `M` with `F ⊆ H ⊆ G`. This file builds the
resulting order isomorphism `Matroid.Flat.iccOrderIso` between the interval `[F, G]` of the
lattice of flats of `M` and the lattice of flats of `(M ↾ G) ／ F`, and shows that it shifts ranks
by the rank of `F`: the rank of `H \ F` in the interval minor plus the rank of `F` is the rank of
`H`. In particular the rank of the interval minor plus the rank of `F` is the rank of `G`, so when
`M` has finite rank, the rank of the interval minor is the difference of the ranks of `G` and `F`
and the grading shifts down by the rank of `F`. A contraction by a flat has no loops.

Through this isomorphism, quantities attached to intervals of the lattice of flats, such as
Möbius function values, are compared with the same quantities for the bottom-to-top interval of
an interval minor; this is how the characteristic polynomials of the minors `(M ↾ G) ／ F` are
expanded over the intervals `[F, G]`. Likewise, the flats below a flat `G` are the flats of
`M ↾ G`, which identifies the rank of a flat with its height, so the lattice of flats determines
the ranks.

The two descriptions of flats behind it hold more generally: for `C ⊆ M.E`, the flats of a
contraction `M ／ C` are the sets `X` disjoint from `C` with `X ∪ C` a flat of `M`
(`Matroid.isFlat_contract_iff`), and the flats of a restriction `M ↾ R` to a flat `R` are the
flats of `M` contained in `R` (`Matroid.IsFlat.isFlat_restrict_iff`).

## Main declarations

* `Matroid.isFlat_contract_iff`: the flats of a contraction by a subset of the ground set.
* `Matroid.IsFlat.isFlat_restrict_iff`: the flats of the restriction to a flat.
* `Matroid.IsFlat.contract_loopless`: a contraction by a flat has no loops.
* `Matroid.Flat.iccOrderIso`: the order isomorphism between `[F, G]` and the lattice of flats of
  `(M ↾ G) ／ F`.
* `Matroid.Flat.iicOrderIso`, `Matroid.Flat.iciOrderIso`: the order isomorphisms from the flats
  below `G` to the flats of `M ↾ G`, and from the flats above `F` to the flats of `M ／ F`.
* `Matroid.Flat.iciOrderIso_mk_top`, `Matroid.Flat.coe_iciOrderIso_symm_top`: these
  isomorphisms match the top flats; `Matroid.Flat.iicOrderIso_mk_self` and
  `Matroid.Flat.iciOrderIso_mk_self` send `G` and `F` to the top and bottom flats, with inverse
  forms `Matroid.Flat.coe_iicOrderIso_symm_top` and `Matroid.Flat.coe_iciOrderIso_symm_bot`.
* `Matroid.Flat.finsum_mem_eq_finsum_mem_restrict`,
  `Matroid.Flat.finsum_mem_eq_finsum_mem_contract`: a sum over flats of `M` of a family vanishing
  away from the flats below `G` (resp. above `F`) is a sum over the flats of `M ↾ G`
  (resp. `M ／ F`).
* `Matroid.Flat.eRk_iciOrderIso_add_eRk`: the second of these shifts ranks by the rank of `F`.
* `Matroid.Flat.eRank_contract_eq_zero_iff`: a contraction by a flat has rank zero only when the
  flat is the whole ground set.
  `Matroid.Flat.toNat_eRank_contract_eq_zero_iff` is the form with natural-number ranks for a
  matroid of finite rank.
* `Matroid.Flat.instFiniteFlatRestrict`, `Matroid.Flat.instFiniteContract`: restricting to a flat
  and contracting a flat keep the lattice of flats finite.
* `Matroid.Flat.eRk_iccOrderIso_add_eRk`: it shifts ranks by the rank of `F`, additively.
* `Matroid.Flat.grade_iccOrderIso`: for a matroid of finite rank, it shifts the grading down by
  the rank of `F`.
* `Matroid.Flat.eRank_restrict_contract_add_eRk`: the rank of the interval minor plus the rank
  of `F` is the rank of `G`; `Matroid.Flat.toNat_eRank_restrict_contract` is the form with natural
  subtraction for a matroid of finite rank.
* `Matroid.Flat.restrict_contract_loopless`: the interval minors have no loops.
* `Matroid.Flat.eRk_eq_height`, `Matroid.Flat.eRk_orderIso_apply`: the rank of a flat is its
  height, both possibly infinite, so order isomorphisms of lattices of flats preserve rank.

## References

* J. G. Oxley, *Matroid Theory*, 2nd ed., Oxford University Press, 2011, Proposition 3.3.7 (the
  flats of a contraction).
-/

public section

open Set

namespace Matroid

variable {α : Type*} {M : Matroid α} {C R X : Set α}

/-- For `C ⊆ M.E`, a set `X` is a flat of the contraction `M ／ C` exactly when it is disjoint from
`C` and `X ∪ C` is a flat of `M`. -/
lemma isFlat_contract_iff (hC : C ⊆ M.E := by aesop_mat) :
    (M ／ C).IsFlat X ↔ M.IsFlat (X ∪ C) ∧ Disjoint X C := by
  rw [isFlat_iff_closure_eq, contract_closure_eq]
  refine ⟨fun h ↦ ⟨?_, h ▸ disjoint_sdiff_left⟩, fun ⟨h, hXC⟩ ↦ ?_⟩
  · -- The closure of `X ∪ C` consists of its part outside `C`, which is `X`, and of `C`.
    have hXE : X ⊆ M.E := h ▸ sdiff_subset.trans (M.closure_subset_ground _)
    exact isFlat_iff_closure_eq.2 (((subset_sdiff_union _ C).trans_eq (by rw [h])).antisymm
      (M.subset_closure _ (union_subset hXE hC)))
  · rw [h.closure, union_sdiff_right, hXC.sdiff_eq_left]

/-- The flats of the restriction of `M` to a flat `R` are the flats of `M` contained in `R`. -/
lemma IsFlat.isFlat_restrict_iff (hR : M.IsFlat R) :
    (M ↾ R).IsFlat X ↔ M.IsFlat X ∧ X ⊆ R := by
  refine ⟨fun h ↦ ?_, fun ⟨hX, hXR⟩ ↦ ?_⟩
  · have hXR : X ⊆ R := h.subset_ground
    have h' := h.closure
    rw [restrict_closure_eq _ hXR hR.subset_ground] at h'
    refine ⟨isFlat_iff_closure_eq.2 ((inter_eq_left.2 ?_).symm.trans h'), hXR⟩
    exact (M.closure_subset_closure hXR).trans_eq hR.closure
  · rw [isFlat_iff_closure_eq, restrict_closure_eq _ hXR hR.subset_ground, hX.closure,
      inter_eq_left.2 hXR]

/-- A contraction of a matroid by a flat has no loops. -/
lemma IsFlat.contract_loopless {F : Set α} (hF : M.IsFlat F) : (M ／ F).Loopless :=
  ⟨by rw [contract_loops_eq, hF.closure, sdiff_self]⟩

namespace Flat

variable {F G : M.Flat}

/-- The flats of `M` contained in a flat `G` are the flats of the restriction `M ↾ G`. -/
def iicOrderIso (G : M.Flat) : Iic G ≃o (M ↾ (G : Set α)).Flat where
  toFun H := ⟨(H : M.Flat), G.isFlat.isFlat_restrict_iff.2 ⟨H.val.isFlat, H.property⟩⟩
  invFun X := ⟨⟨X, (G.isFlat.isFlat_restrict_iff.1 X.isFlat).1⟩,
    mem_Iic.2 <| SetLike.coe_subset_coe.1 (G.isFlat.isFlat_restrict_iff.1 X.isFlat).2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

@[simp] lemma coe_iicOrderIso (G : M.Flat) (H : Iic G) :
    (iicOrderIso G H : Set α) = ((H : M.Flat) : Set α) := (rfl)

@[simp] lemma coe_iicOrderIso_symm (G : M.Flat) (X : (M ↾ (G : Set α)).Flat) :
    (((iicOrderIso G).symm X : M.Flat) : Set α) = X := (rfl)

@[simp] lemma mem_iicOrderIso_symm (G : M.Flat) {X : (M ↾ (G : Set α)).Flat} {e : α} :
    e ∈ ((iicOrderIso G).symm X : M.Flat) ↔ e ∈ X :=
  Iff.rfl

/-- The flat `G`, viewed as a flat below itself, corresponds to the top flat of `M ↾ G`. -/
@[simp]
lemma iicOrderIso_mk_self (G : M.Flat) : iicOrderIso G ⟨G, mem_Iic.2 le_rfl⟩ = ⊤ :=
  (iicOrderIso G).map_top

/-- The top flat of `M ↾ G` corresponds to the flat `G`. -/
lemma coe_iicOrderIso_symm_top (G : M.Flat) : ((iicOrderIso G).symm ⊤ : M.Flat) = G :=
  congrArg Subtype.val (iicOrderIso G).symm.map_top

/-- The restriction of a matroid with finitely many flats to a flat has finitely many flats, as
these are the flats of the matroid contained in it. -/
instance instFiniteFlatRestrict [Finite M.Flat] (G : M.Flat) : Finite (M ↾ (G : Set α)).Flat :=
  .of_equiv _ (iicOrderIso G).toEquiv

/-- The flats of `M` containing a flat `F` are identified with the flats of the contraction
`M ／ F`, by `H ↦ H \ F`, with inverse `X ↦ X ∪ F`. -/
def iciOrderIso (F : M.Flat) : Ici F ≃o (M ／ (F : Set α)).Flat where
  toFun H := ⟨((H : M.Flat) : Set α) \ F, by
    rw [isFlat_contract_iff F.coe_subset_ground, sdiff_union_of_subset H.property]
    exact ⟨H.val.isFlat, disjoint_sdiff_left⟩⟩
  invFun X := ⟨⟨X ∪ F, ((isFlat_contract_iff F.coe_subset_ground).1 X.isFlat).1⟩,
    mem_Ici.2 <| SetLike.coe_subset_coe.1 subset_union_right⟩
  left_inv H := Subtype.ext <| SetLike.coe_injective <| sdiff_union_of_subset H.property
  right_inv X := SetLike.coe_injective <| union_sdiff_right.trans
    ((isFlat_contract_iff F.coe_subset_ground).1 X.isFlat).2.sdiff_eq_left
  map_rel_iff' {H H'} := by
    simp only [Equiv.coe_fn_mk, ← SetLike.coe_subset_coe, coe_mk]
    rw [sdiff_subset_iff, union_sdiff_cancel H'.property]
    exact SetLike.coe_subset_coe

@[simp] lemma coe_iciOrderIso (F : M.Flat) (H : Ici F) :
    (iciOrderIso F H : Set α) = ((H : M.Flat) : Set α) \ F := (rfl)

@[simp] lemma coe_iciOrderIso_symm (F : M.Flat) (X : (M ／ (F : Set α)).Flat) :
    (((iciOrderIso F).symm X : M.Flat) : Set α) = (X : Set α) ∪ F := (rfl)

@[simp] lemma mem_iciOrderIso {H : Ici F} {e : α} :
    e ∈ iciOrderIso F H ↔ e ∈ (H : M.Flat) ∧ e ∉ F := by
  rw [← SetLike.mem_coe, coe_iciOrderIso, mem_sdiff, SetLike.mem_coe, SetLike.mem_coe]

@[simp] lemma mem_iciOrderIso_symm {X : (M ／ (F : Set α)).Flat} {e : α} :
    e ∈ ((iciOrderIso F).symm X : M.Flat) ↔ e ∈ X ∨ e ∈ F := by
  rw [← SetLike.mem_coe, coe_iciOrderIso_symm, mem_union, SetLike.mem_coe, SetLike.mem_coe]

/-- The rank of `H \ F` in the contraction `M ／ F` plus the rank of `F` is the rank of `H`. -/
lemma eRk_iciOrderIso_add_eRk (F : M.Flat) (H : Ici F) :
    (M ／ (F : Set α)).eRk (iciOrderIso F H) + M.eRk F = M.eRk (H : M.Flat) := by
  rw [coe_iciOrderIso, eRk_contract_add_eRk, sdiff_union_of_subset H.property]

/-- The contraction by a flat has rank zero only when the flat is the whole ground set. -/
@[simp]
lemma eRank_contract_eq_zero_iff (F : M.Flat) : (M ／ (F : Set α)).eRank = 0 ↔ F = ⊤ := by
  have := F.isFlat.contract_loopless
  rw [eRank_eq_zero_iff_eq_emptyOn, ← ground_eq_empty_iff, contract_ground, sdiff_eq_empty,
    ← coe_top, SetLike.coe_subset_coe, top_le_iff]

/-- In a matroid of finite rank, the contraction by a flat has natural-number rank zero only when
the flat is the whole ground set. -/
lemma toNat_eRank_contract_eq_zero_iff [M.RankFinite] (F : M.Flat) :
    (M ／ (F : Set α)).eRank.toNat = 0 ↔ F = ⊤ := by
  rw [ENat.toNat_eq_zero, or_iff_left ((eRank_ne_top_iff _).2 inferInstance),
    eRank_contract_eq_zero_iff]

/-- The top flat `E` of `M`, viewed as a flat above `F`, corresponds to the top flat of
`M ／ F`. -/
lemma iciOrderIso_mk_top : iciOrderIso F ⟨⊤, mem_Ici.2 le_top⟩ = ⊤ := by
  simp

/-- The flat `F`, viewed as a flat above itself, corresponds to the flat of loops of `M ／ F`. -/
@[simp]
lemma iciOrderIso_mk_self : iciOrderIso F ⟨F, mem_Ici.2 le_rfl⟩ = ⊥ :=
  (iciOrderIso F).map_bot

/-- The top flat of `M ／ F` corresponds to the top flat of `M`. -/
lemma coe_iciOrderIso_symm_top : ((iciOrderIso F).symm ⊤ : M.Flat) = ⊤ := by
  simp

/-- The flat of loops of `M ／ F` corresponds to the flat `F`. -/
lemma coe_iciOrderIso_symm_bot (F : M.Flat) : ((iciOrderIso F).symm ⊥ : M.Flat) = F :=
  congrArg Subtype.val (iciOrderIso F).symm.map_bot

/-- A contraction of a matroid with finitely many flats by a flat has finitely many flats, as
these are the flats of the matroid containing it. -/
instance instFiniteContract [Finite M.Flat] : Finite (M ／ (F : Set α)).Flat :=
  .of_equiv _ (iciOrderIso F).toEquiv

/-! ### Reindexing sums over flats -/

/-- A sum over a set `S`, of a family vanishing on the elements of `S` outside the range of an
injective map `g`, is the sum over the preimage of `S` under `g`. -/
private lemma finsum_mem_eq_finsum_mem_preimage {β γ N : Type*} [AddCommMonoid N] {g : β → γ}
    (hg : Function.Injective g) (S : Set γ) (f : γ → N) (hf : ∀ c ∈ S, c ∉ range g → f c = 0) :
    ∑ᶠ c ∈ S, f c = ∑ᶠ b ∈ g ⁻¹' S, f (g b) := by
  rw [← finsum_mem_image hg.injOn]
  refine finsum_mem_inter_support_eq' _ _ _ fun c hc ↦ ⟨fun hcS ↦ ?_, ?_⟩
  · obtain ⟨b, rfl⟩ : c ∈ range g := by_contra fun h ↦ hc (hf c hcS h)
    exact ⟨b, hcS, rfl⟩
  · rintro ⟨b, hb, rfl⟩
    exact hb

/-- A sum over a set `S` of flats of `M`, of a family vanishing on the flats of `S` not below `G`,
is the sum over the corresponding flats of `M ↾ G`. -/
lemma finsum_mem_eq_finsum_mem_restrict {N : Type*} [AddCommMonoid N] (G : M.Flat)
    (S : Set M.Flat) (f : M.Flat → N) (hf : ∀ H ∈ S, ¬H ≤ G → f H = 0) :
    ∑ᶠ H ∈ S, f H = ∑ᶠ X ∈ {X : (M ↾ (G : Set α)).Flat | ((iicOrderIso G).symm X : M.Flat) ∈ S},
      f ((iicOrderIso G).symm X) :=
  finsum_mem_eq_finsum_mem_preimage (g := fun X ↦ ((iicOrderIso G).symm X : M.Flat))
    (fun _ _ h ↦ (iicOrderIso G).symm.injective (Subtype.ext h)) S f fun H hHS hH ↦
      hf H hHS fun hHG ↦ hH ⟨iicOrderIso G ⟨H, hHG⟩, by simp⟩

/-- A sum over a set `S` of flats of `M`, of a family vanishing on the flats of `S` not above `F`,
is the sum over the corresponding flats of `M ／ F`. -/
lemma finsum_mem_eq_finsum_mem_contract {N : Type*} [AddCommMonoid N] (F : M.Flat)
    (S : Set M.Flat) (f : M.Flat → N) (hf : ∀ H ∈ S, ¬F ≤ H → f H = 0) :
    ∑ᶠ H ∈ S, f H = ∑ᶠ X ∈ {X : (M ／ (F : Set α)).Flat | ((iciOrderIso F).symm X : M.Flat) ∈ S},
      f ((iciOrderIso F).symm X) :=
  finsum_mem_eq_finsum_mem_preimage (g := fun X ↦ ((iciOrderIso F).symm X : M.Flat))
    (fun _ _ h ↦ (iciOrderIso F).symm.injective (Subtype.ext h)) S f fun H hHS hH ↦
      hf H hHS fun hFH ↦ hH ⟨iciOrderIso F ⟨H, hFH⟩, by simp⟩

/-- The interval `[F, G]` of the lattice of flats of `M` is isomorphic to the lattice of flats of
the interval minor `(M ↾ G) ／ F`, by `H ↦ H \ F`, with inverse `X ↦ X ∪ F`. It is obtained by
restricting to `G` and then contracting `F`. -/
def iccOrderIso (hFG : F ≤ G) : Icc F G ≃o ((M ↾ (G : Set α)) ／ (F : Set α)).Flat :=
  let e : Icc F G ≃o Ici (iicOrderIso G ⟨F, hFG⟩) :=
    { toFun H := ⟨iicOrderIso G ⟨H, H.property.2⟩, H.property.1⟩
      invFun X := ⟨(iicOrderIso G).symm X, X.property, ((iicOrderIso G).symm X).property⟩
      left_inv _ := rfl
      right_inv _ := rfl
      map_rel_iff' := Iff.rfl }
  e.trans (iciOrderIso (iicOrderIso G ⟨F, hFG⟩))

@[simp] lemma coe_iccOrderIso (hFG : F ≤ G) (H : Icc F G) :
    (iccOrderIso hFG H : Set α) = (H : Set α) \ F := (rfl)

@[simp] lemma coe_iccOrderIso_symm (hFG : F ≤ G)
    (X : ((M ↾ (G : Set α)) ／ (F : Set α)).Flat) :
    (((iccOrderIso hFG).symm X : M.Flat) : Set α) = (X : Set α) ∪ F := (rfl)

/-- Contracting a flat other than the flat of loops makes a finite ground set smaller. -/
lemma ncard_ground_contract_lt [M.Finite] (hF : ⊥ < F) :
    (M ／ (F : Set α)).E.ncard < M.E.ncard := by
  refine ncard_lt_ncard ?_ M.ground_finite
  rw [contract_ground]
  exact F.coe_subset_ground.sdiff_ssubset_of_nonempty
    (nonempty_of_ssubset' (SetLike.coe_ssubset_coe.2 hF))

/-- The rank of `H \ F` in the interval minor `(M ↾ G) ／ F` plus the rank of `F` is the rank
of `H`. -/
lemma eRk_iccOrderIso_add_eRk (hFG : F ≤ G) (H : Icc F G) :
    ((M ↾ (G : Set α)) ／ (F : Set α)).eRk (iccOrderIso hFG H) + M.eRk F = M.eRk (H : M.Flat) := by
  have hFH : (F : Set α) ⊆ (H : M.Flat) := H.property.1
  rw [coe_iccOrderIso, ← restrict_eRk_eq M (SetLike.coe_subset_coe.2 hFG), eRk_contract_add_eRk,
    sdiff_union_of_subset hFH, restrict_eRk_eq M (SetLike.coe_subset_coe.2 H.property.2)]

/-- The rank of the interval minor `(M ↾ G) ／ F` plus the rank of `F` is the rank of `G`. -/
lemma eRank_restrict_contract_add_eRk (hFG : F ≤ G) :
    ((M ↾ (G : Set α)) ／ (F : Set α)).eRank + M.eRk F = M.eRk G := by
  rw [← restrict_eRk_eq M (SetLike.coe_subset_coe.2 hFG), eRank_contract_add_eRk, eRank_restrict]

/-- The minor `(M ↾ G) ／ F` of a pair of flats `F` and `G` has no loops. If `F ≤ G`, it is the
interval minor. -/
lemma restrict_contract_loopless (F G : M.Flat) :
    ((M ↾ (G : Set α)) ／ (F : Set α)).Loopless := by
  rw [← contract_inter_ground_eq, restrict_ground_eq]
  exact (G.isFlat.isFlat_restrict_iff.2
    ⟨F.isFlat.inter G.isFlat, inter_subset_right⟩).contract_loopless

/-- In a matroid of finite rank, the rank of the interval minor `(M ↾ G) ／ F` is the difference of
the ranks of `G` and `F`. -/
lemma toNat_eRank_restrict_contract [M.RankFinite] (hFG : F ≤ G) :
    ((M ↾ (G : Set α)) ／ (F : Set α)).eRank.toNat = (M.eRk G).toNat - (M.eRk F).toNat := by
  have h := eRank_restrict_contract_add_eRk hFG
  have hG : M.eRk G ≠ ⊤ := eRk_ne_top_iff.2 (M.isRkFinite_set _)
  obtain ⟨h₁, h₂⟩ := WithTop.add_ne_top.1 (h ▸ hG)
  rw [← h, ENat.toNat_add h₁ h₂, Nat.add_sub_cancel]

/-- For a matroid of finite rank, the isomorphism `iccOrderIso` lowers the rank grading by the rank
of `F`. -/
lemma grade_iccOrderIso [M.RankFinite] (hFG : F ≤ G) (H : Icc F G) :
    grade ℕ (iccOrderIso hFG H) = grade ℕ (H : M.Flat) - grade ℕ F := by
  have h := eRk_iccOrderIso_add_eRk hFG H
  simp only [grade_eq_toNat_eRk]
  rw [← h, ENat.toNat_add (eRk_ne_top_iff.2 (isRkFinite_set _ _))
    (eRk_ne_top_iff.2 (M.isRkFinite_set _)), Nat.add_sub_cancel]

/-! ### Rank as height -/

/-- The rank of a flat is its height in the lattice of flats. Both may be infinite. -/
lemma eRk_eq_height (F : M.Flat) : M.eRk F = Order.height F := by
  -- For a flat `G` of finite rank, this is the grading of the lattice of flats of `M ↾ G`.
  have key {G : M.Flat} (hG : M.IsRkFinite G) : M.eRk G = Order.height G := by
    have : (M ↾ (G : Set α)).RankFinite := hG
    rw [← WithBot.coe_inj, Order.height_eq_krullDim_Iic,
      Order.krullDim_eq_of_orderIso (iicOrderIso G), ← Order.height_top_eq_krullDim,
      ← TauCeti.grade_eq_height, ← eRank_eq_grade_top, eRank_restrict]
  by_cases hF : M.IsRkFinite F
  · exact key hF
  · -- A flat of infinite rank contains the closures of arbitrarily large finite independent sets.
    refine le_antisymm (ENat.forall_natCast_le_iff_le.1 fun n hn ↦ ?_)
      (le_top.trans_eq (eRk_eq_top_iff.2 hF).symm)
    obtain ⟨I, hIF, hI, hIn⟩ := le_eRk_iff.1 hn
    have hr : M.eRk (Flat.closure M I) = n := by
      rw [coe_closure, eRk_closure_eq, hI.eRk_eq_encard, hIn]
    rw [← hr, key (eRk_ne_top_iff.1 (hr ▸ ENat.natCast_ne_top n))]
    exact Order.height_mono (closure_le_of_subset hIF)

/-- An order isomorphism between the lattices of flats of two matroids preserves the rank of every
flat. -/
lemma eRk_orderIso_apply {β : Type*} {N : Matroid β} (e : M.Flat ≃o N.Flat) (F : M.Flat) :
    N.eRk (e F) = M.eRk F := by
  rw [eRk_eq_height, eRk_eq_height, Order.height_orderIso]

/-- Matroids with isomorphic lattices of flats have the same rank. -/
lemma eRank_eq_of_orderIso {β : Type*} {N : Matroid β} (e : M.Flat ≃o N.Flat) :
    M.eRank = N.eRank := by
  rw [← eRk_ground, ← eRk_ground, ← coe_top, ← coe_top, ← eRk_orderIso_apply e, map_top]

end Flat

end Matroid
