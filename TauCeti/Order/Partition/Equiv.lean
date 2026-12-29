/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Partition.Equipartition
public import TauCeti.Order.Partition.Finpartition

/-!
# Transporting finite partitions along equivalences

Pulling a partition back along an equivalence identifies its cells with the inverse images
of the original cells. This identification preserves cell sizes and hence equitability.
The cell bijection is useful when transporting quantitative comparisons between partitions.

A bijection between two finsets `s` and `t` relabels the partitions of `s` as partitions of `t`.
This is an isomorphism for the refinement order and preserves the sizes of the parts, so the lattice
of partitions of a finset depends, up to isomorphism, only on the number of its elements. The
bijection need not extend to the ambient types, which is what allows the partitions of a subset, of
a set of parts, or of `Fin n` to be compared with one another.

## Main declarations

* `Finpartition.isEquipartition_comap_equiv_iff`, `Finpartition.partsComapEquiv`: pulling a
  partition of a finite type back along an equivalence preserves equitability, and matches the
  cells.
* `Finpartition.comapOrderIso`: pulling back along a map that is injective on `s` and has image `t`,
  as an order isomorphism `Finpartition t ≃o Finpartition s`.
* `Finpartition.congr`: relabeling along `e : s ≃ t`, as an order isomorphism
  `Finpartition s ≃o Finpartition t`. Its value is described by its parts
  (`Finpartition.parts_congr`) and by when two points share a part
  (`Finpartition.mem_part_congr`); it preserves the multiset of sizes of the parts
  (`Finpartition.map_card_parts_congr`).
* `Finpartition.parts_congr_of_forall_eq`, `Finpartition.part_congr_of_forall_eq`: when `e` is
  given by a map of the ambient types, the parts of the relabeled partition are the images of the
  original parts; `Finpartition.parts_congr_subtypeEquiv` and `Finpartition.part_congr_subtypeEquiv`
  are the case of an equivalence of the ambient types, for which relabeling is the pullback along
  the inverse equivalence (`Finpartition.congr_subtypeEquiv_apply`).
* `Finset.sum_finpartition_eq_of_card_eq`, `Finset.prod_finpartition_eq_of_card_eq`: a sum or
  product over the partitions of a finset of a function of the sizes of the parts depends only on
  the size of the finset. For finsets with equally many elements, `Finpartition.congr` applied to
  `Finset.equivOfCardEq` is an isomorphism of their partition lattices.
* `Finset.sum_finpartition_mul_prod_eq_sum_fin`,
  `Finset.sum_finpartition_card_parts_eq_prod_eq_sum_fin`: the sum over the partitions of `s` of
  `g #P.parts * ∏ B ∈ P.parts, c #B`, and the sum over the partitions of `s` into `k` parts of
  `∏ B ∈ P.parts, c #B`, are the same sums for `Fin #s`.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 1, 2nd edition, Cambridge University Press,
  2012, Example 3.10.4, and Volume 2, Cambridge University Press, 1999, Section 5.1, for the
  partition lattices `Πₙ`.
* The relabeling isomorphism and the description of its parts by a map of the ambient types follow
  `EnumerativeCombinatorics.Finpartition.relabelOrderIso` and
  `EnumerativeCombinatorics.Finpartition.relabelFinset_eq_image` of
  `EnumerativeCombinatorics/ExponentialFormula/ExponentialStructure.lean`, by Colin Defant, in the
  formalization of Stanley's book by Axiom Math (Apache-2.0),
  <https://github.com/AxiomMath/EnumerativeCombinatorics>, commit
  `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`. Here the isomorphism is built from
  `Finpartition.comap` and `Finpartition.pushforward`.
-/

public section

open Finset

namespace Finpartition

section Relabel

variable {α β γ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
  {s : Finset α} {t : Finset β} {u : Finset γ}

/-- Pulling back along a map `f` that is injective on `s` and has image `t` is an isomorphism, for
the refinement order, from the partitions of `t` onto those of `s`. Its inverse is
`Finpartition.pushforward`. -/
def comapOrderIso (f : α → β) (hf : Set.InjOn f s) (ht : s.image f = t) :
    Finpartition t ≃o Finpartition s where
  toFun P := (P.copy ht.symm).comap f
  invFun Q := (Q.pushforward f ((comap_bot_eq_bot_iff.2 hf).trans_le bot_le)).copy ht
  left_inv P := Finpartition.ext (by rw [copy_parts, pushforward_comap, copy_parts])
  right_inv Q := by subst ht; dsimp only; rw [copy_rfl, copy_rfl, comap_pushforward]
  -- The order only depends on the parts, which `copy` does not change.
  map_rel_iff' := comap_le_comap_iff

/-- The isomorphism `Finpartition.comapOrderIso` is the pullback `Finpartition.comap`. -/
@[simp]
theorem comapOrderIso_apply (f : α → β) (hf : Set.InjOn f s) (ht : s.image f = t)
    (P : Finpartition t) : comapOrderIso f hf ht P = (P.copy ht.symm).comap f :=
  (rfl)

/-- The inverse of the isomorphism `Finpartition.comapOrderIso` is the pushforward
`Finpartition.pushforward`. -/
@[simp]
theorem comapOrderIso_symm_apply (f : α → β) (hf : Set.InjOn f s) (ht : s.image f = t)
    (Q : Finpartition s) :
    (comapOrderIso f hf ht).symm Q =
      (Q.pushforward f ((comap_bot_eq_bot_iff.2 hf).trans_le bot_le)).copy ht :=
  (rfl)

/-- The parts of the partition pulled back along `f` are the preimages in `s` of the parts. -/
theorem parts_comapOrderIso (f : α → β) (hf : Set.InjOn f s) (ht : s.image f = t)
    (P : Finpartition t) :
    (comapOrderIso f hf ht P).parts = P.parts.image fun C => {x ∈ s | f x ∈ C} := by
  rw [comapOrderIso_apply, parts_comap, copy_parts]

/-- The parts of the partition whose pullback along `f` is `Q` are the images of the parts of
`Q`. -/
theorem parts_comapOrderIso_symm (f : α → β) (hf : Set.InjOn f s) (ht : s.image f = t)
    (Q : Finpartition s) :
    ((comapOrderIso f hf ht).symm Q).parts = Q.parts.image (image f) := by
  rw [comapOrderIso_symm_apply, copy_parts, parts_pushforward]

/-- Two points of `s` share a part of the partition pulled back along `f` exactly when their images
share a part of the original partition. -/
theorem mem_part_comapOrderIso (f : α → β) (hf : Set.InjOn f s) (ht : s.image f = t)
    (P : Finpartition t) {x y : α} (hx : x ∈ s) :
    y ∈ (comapOrderIso f hf ht P).part x ↔ y ∈ s ∧ f y ∈ P.part (f x) := by
  subst ht
  rw [comapOrderIso_apply, mem_part_comap hx, copy_rfl]

/-- Pulling back along a map injective on `s` preserves the multiset of sizes of the parts. -/
theorem map_card_parts_comapOrderIso (f : α → β) (hf : Set.InjOn f s) (ht : s.image f = t)
    (P : Finpartition t) :
    (comapOrderIso f hf ht P).parts.val.map card = P.parts.val.map card := by
  rw [comapOrderIso_apply, map_card_parts_comap hf, copy_parts]

/-- The partition whose pullback along `f` is `Q` has the same multiset of sizes of parts as `Q`. -/
theorem map_card_parts_comapOrderIso_symm (f : α → β) (hf : Set.InjOn f s) (ht : s.image f = t)
    (Q : Finpartition s) :
    ((comapOrderIso f hf ht).symm Q).parts.val.map card = Q.parts.val.map card := by
  rw [← map_card_parts_comapOrderIso f hf ht, OrderIso.apply_symm_apply]

/-- **The relabeling isomorphism.** A bijection `e` between finsets `s` and `t` carries the
partitions of `s` onto the partitions of `t`, as an isomorphism for the refinement order. -/
protected def congr (e : s ≃ t) : Finpartition s ≃o Finpartition t :=
  (comapOrderIso Subtype.val (s := univ) Subtype.val_injective.injOn
    (by rw [univ_eq_attach, attach_image_val])).trans
  (comapOrderIso (Subtype.val ∘ e) (Subtype.val_injective.comp e.injective).injOn
    (by rw [← image_image, image_univ_equiv, univ_eq_attach, attach_image_val])).symm

/-- The parts of the partition relabeled along `e` are the images under `e` of the parts. -/
theorem parts_congr (e : s ≃ t) (P : Finpartition s) :
    (Finpartition.congr e P).parts =
      P.parts.image fun B => ({x | (x : α) ∈ B} : Finset s).image fun x => (e x : β) := by
  simp only [Finpartition.congr, OrderIso.trans_apply, parts_comapOrderIso_symm,
    parts_comapOrderIso, image_image, Function.comp_def]

/-- The partition relabeled along `e` is the only partition of `t` in which the images of two
points of `s` share a part exactly when the two points do. -/
theorem congr_apply_eq_iff {e : s ≃ t} {P : Finpartition s} {Q : Finpartition t} :
    Finpartition.congr e P = Q ↔ ∀ x y : s, (e y : β) ∈ Q.part (e x) ↔ (y : α) ∈ P.part x := by
  rw [Finpartition.congr, OrderIso.trans_apply, OrderIso.symm_apply_eq, ← part_injective.eq_iff]
  simp only [funext_iff, Finset.ext_iff, mem_part_comapOrderIso _ _ _ _ (mem_univ _), mem_univ,
    true_and, Function.comp_apply]
  exact forall₂_congr fun x y => Iff.comm

/-- The images of two points under `e` share a part of the partition relabeled along `e` exactly
when the two points share a part. -/
@[simp]
theorem mem_part_congr (e : s ≃ t) (P : Finpartition s) (x y : s) :
    (e y : β) ∈ (Finpartition.congr e P).part (e x) ↔ (y : α) ∈ P.part x :=
  congr_apply_eq_iff.1 rfl x y

/-- Relabeling along the identity changes nothing. -/
@[simp]
theorem congr_refl : Finpartition.congr (Equiv.refl s) = OrderIso.refl (Finpartition s) :=
  OrderIso.ext <| funext fun _ => congr_apply_eq_iff.2 fun _ _ => Iff.rfl

/-- Relabeling along `e` and then along `e'` is relabeling along the composite. -/
@[simp]
theorem congr_trans (e : s ≃ t) (e' : t ≃ u) :
    (Finpartition.congr e).trans (Finpartition.congr e') = Finpartition.congr (e.trans e') :=
  OrderIso.ext <| funext fun P => Eq.symm <| congr_apply_eq_iff.2 fun x y => by
    simp only [OrderIso.trans_apply, Equiv.trans_apply, mem_part_congr]

/-- Relabeling along `e` undoes relabeling along the inverse of `e`. -/
@[simp]
theorem congr_congr_symm (e : s ≃ t) (Q : Finpartition t) :
    Finpartition.congr e (Finpartition.congr e.symm Q) = Q := by
  rw [← OrderIso.trans_apply, congr_trans, Equiv.symm_trans_self, congr_refl, OrderIso.refl_apply]

/-- Relabeling along the inverse of `e` undoes relabeling along `e`. -/
@[simp]
theorem congr_symm_congr (e : s ≃ t) (P : Finpartition s) :
    Finpartition.congr e.symm (Finpartition.congr e P) = P :=
  congr_congr_symm e.symm P

/-- The inverse of relabeling along `e` is relabeling along the inverse of `e`. -/
@[simp]
theorem congr_symm (e : s ≃ t) : (Finpartition.congr e).symm = Finpartition.congr e.symm :=
  OrderIso.ext <| funext fun Q => (OrderIso.symm_apply_eq _).2 (congr_congr_symm e Q).symm

/-- Relabeling preserves the multiset of sizes of the parts. -/
@[simp]
theorem map_card_parts_congr (e : s ≃ t) (P : Finpartition s) :
    (Finpartition.congr e P).parts.val.map card = P.parts.val.map card := by
  rw [Finpartition.congr, OrderIso.trans_apply, map_card_parts_comapOrderIso_symm,
    map_card_parts_comapOrderIso]

/-- Relabeling preserves the number of parts. -/
@[simp]
theorem card_parts_congr (e : s ≃ t) (P : Finpartition s) :
    #(Finpartition.congr e P).parts = #P.parts := by
  simpa only [Multiset.card_map, card_val] using congrArg Multiset.card (map_card_parts_congr e P)

/-- If `e` is given on `s` by a map `f` of the ambient types, then relabeling along `e` is the
inverse of pulling back along `f`. -/
theorem congr_eq_comapOrderIso_symm {e : s ≃ t} {f : α → β} (hf : Set.InjOn f s)
    (ht : s.image f = t) (h : ∀ x : s, (e x : β) = f x) :
    Finpartition.congr e = (comapOrderIso f hf ht).symm :=
  OrderIso.ext <| funext fun P => congr_apply_eq_iff.2 fun x y => by
    have hxy := mem_part_comapOrderIso f hf ht ((comapOrderIso f hf ht).symm P) (y := y) x.property
    rw [OrderIso.apply_symm_apply, and_iff_right y.property] at hxy
    rw [h, h, hxy]

/-- If `e` is given on `s` by a map `f` of the ambient types, then the parts of the partition
relabeled along `e` are the images under `f` of the parts. -/
theorem parts_congr_of_forall_eq {e : s ≃ t} {f : α → β} (h : ∀ x : s, (e x : β) = f x)
    (P : Finpartition s) : (Finpartition.congr e P).parts = P.parts.image (image f) := by
  rw [parts_congr]
  refine image_congr fun B hB => ?_
  ext y
  simp only [h, mem_image, mem_filter_univ, Subtype.exists, exists_and_left, exists_prop]
  exact exists_congr fun x => and_congr_right fun hx => and_iff_right (P.le hB hx)

/-- If `e` is given on `s` by a map `f` of the ambient types, then the part of the partition
relabeled along `e` through the image of a point of `s` is the image of the part through the
point. -/
theorem part_congr_of_forall_eq {e : s ≃ t} {f : α → β} (h : ∀ x : s, (e x : β) = f x)
    (P : Finpartition s) {x : α} (hx : x ∈ s) :
    (Finpartition.congr e P).part (f x) = (P.part x).image f := by
  refine part_eq_of_mem _ ?_ (mem_image_of_mem f (P.mem_part hx))
  rw [parts_congr_of_forall_eq h]
  exact mem_image_of_mem _ (P.part_mem.2 hx)

/-- Relabeling along the restriction of an equivalence `e` of the ambient types is pulling back
along `e.symm`. For `s = univ` and `t = univ` this is the pullback of
`Finpartition.parts_comap_copy_equiv` and `Finpartition.part_comap_copy_equiv`. -/
theorem congr_subtypeEquiv_apply (e : α ≃ β) (h : ∀ x, x ∈ s ↔ e x ∈ t) (P : Finpartition s) :
    Finpartition.congr (e.subtypeEquiv h) P =
      (P.copy (by
        ext x
        rw [h, ← e.symm.injective.mem_finset_image, e.symm_apply_apply] :
          s = t.image e.symm)).comap e.symm :=
  congr_apply_eq_iff.2 fun x y => by
    simp only [Equiv.subtypeEquiv_apply, part_comap_copy_equiv, mem_map_equiv, Equiv.symm_symm,
      Equiv.symm_apply_apply]

/-- Relabeling along the restriction of an equivalence `e` of the ambient types transports each
part along `e`. This applies to `t = s.map e.toEmbedding`, and to `s = univ` and `t = univ`. -/
theorem parts_congr_subtypeEquiv (e : α ≃ β) (h : ∀ x, x ∈ s ↔ e x ∈ t) (P : Finpartition s) :
    (Finpartition.congr (e.subtypeEquiv h) P).parts =
      P.parts.image fun B => B.map e.toEmbedding := by
  rw [congr_subtypeEquiv_apply, parts_comap_copy_equiv, Equiv.symm_symm]

/-- Relabeling along the restriction of an equivalence `e` of the ambient types transports the part
through each point along `e`. -/
@[simp]
theorem part_congr_subtypeEquiv (e : α ≃ β) (h : ∀ x, x ∈ s ↔ e x ∈ t) (P : Finpartition s)
    (x : α) :
    (Finpartition.congr (e.subtypeEquiv h) P).part (e x) = (P.part x).map e.toEmbedding := by
  rw [congr_subtypeEquiv_apply, part_comap_copy_equiv, Equiv.symm_apply_apply, Equiv.symm_symm]

/-- A product over the finite partitions of `s` of a function of the multiset of part sizes depends
only on `#s`. -/
@[to_additive /-- A sum over the finite partitions of `s` of a function of the multiset of part
sizes depends only on `#s`. -/]
theorem _root_.Finset.prod_finpartition_eq_of_card_eq {M : Type*} [CommMonoid M]
    (h : #s = #t) (φ : Multiset ℕ → M) :
    ∏ P : Finpartition s, φ (P.parts.val.map card) =
      ∏ P : Finpartition t, φ (P.parts.val.map card) :=
  Fintype.prod_equiv (Finpartition.congr (equivOfCardEq h)).toEquiv _ _ fun P =>
    congrArg φ (map_card_parts_congr _ P).symm

/-- **Relabelling a weighted sum over partitions.** For every finite set `s`, the sum over the
partitions `P` of `s` of `g #P.parts * ∏ B ∈ P.parts, c #B` is the same sum over the partitions of
`Fin #s`. -/
theorem _root_.Finset.sum_finpartition_mul_prod_eq_sum_fin {R : Type*} [CommSemiring R]
    (s : Finset α) (g c : ℕ → R) :
    ∑ P : Finpartition s, g #P.parts * ∏ B ∈ P.parts, c #B =
      ∑ P : Finpartition (univ : Finset (Fin #s)), g #P.parts * ∏ B ∈ P.parts, c #B := by
  -- Both sides are sums of one function of the multiset of sizes of the parts.
  simpa only [Multiset.card_map, card_val, Multiset.map_map, Function.comp_def,
    ← prod_eq_multiset_prod] using sum_finpartition_eq_of_card_eq (s := s) (card_fin _).symm
      fun m => g (Multiset.card m) * (m.map c).prod

/-- **Relabelling the partitions into `k` parts.** For every finite set `s`, the sum over the
partitions `P` of `s` into exactly `k` parts of `∏ B ∈ P.parts, c #B` is the same sum over the
partitions of `Fin #s`. -/
theorem _root_.Finset.sum_finpartition_card_parts_eq_prod_eq_sum_fin {R : Type*}
    [CommSemiring R] (s : Finset α) (c : ℕ → R) (k : ℕ) :
    ∑ P : Finpartition s with #P.parts = k, ∏ B ∈ P.parts, c #B =
      ∑ P : Finpartition (univ : Finset (Fin #s)) with #P.parts = k, ∏ B ∈ P.parts, c #B := by
  simpa only [ite_mul, one_mul, zero_mul, ← sum_filter] using
    s.sum_finpartition_mul_prod_eq_sum_fin (fun j => if j = k then 1 else 0) c

end Relabel

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

/-- Pulling a partition back by an equivalence preserves and reflects equitability. -/
@[simp]
theorem isEquipartition_comap_equiv_iff (P : Finpartition (univ : Finset W))
    (σ : V ≃ W) :
    ((P.copy (image_univ_equiv σ).symm).comap σ).IsEquipartition ↔ P.IsEquipartition := by
  constructor
  · intro h A B hA hB
    have hA' : A.map σ.symm.toEmbedding ∈
        ((P.copy (image_univ_equiv σ).symm).comap σ).parts := by
      rw [parts_comap_copy_equiv]
      exact mem_image_of_mem _ hA
    have hB' : B.map σ.symm.toEmbedding ∈
        ((P.copy (image_univ_equiv σ).symm).comap σ).parts := by
      rw [parts_comap_copy_equiv]
      exact mem_image_of_mem _ hB
    simpa using h hA' hB'
  · intro h A B hA hB
    rw [parts_comap_copy_equiv] at hA hB
    obtain ⟨A₀, hA₀, rfl⟩ := mem_image.1 hA
    obtain ⟨B₀, hB₀, rfl⟩ := mem_image.1 hB
    simpa using h hA₀ hB₀

/-- The cells of a partition pulled back by an equivalence are canonically in bijection with
the original cells, by taking inverse images. -/
noncomputable def partsComapEquiv (P : Finpartition (univ : Finset W)) (σ : V ≃ W) :
    P.parts ≃ ((P.copy (image_univ_equiv σ).symm).comap σ).parts :=
  (Equiv.finsetCongr σ.symm).subtypeEquiv (fun A ↦ by
    rw [parts_comap_copy_equiv]
    simp only [Equiv.finsetCongr_apply, mem_image, map_inj]
    exact ⟨fun hA ↦ ⟨A, hA, rfl⟩, fun ⟨_, hB, hBA⟩ ↦ hBA ▸ hB⟩)

@[simp]
theorem partsComapEquiv_apply_coe (P : Finpartition (univ : Finset W)) (σ : V ≃ W)
    (A : P.parts) : (P.partsComapEquiv σ A).val = A.val.map σ.symm.toEmbedding := (rfl)

@[simp]
theorem partsComapEquiv_symm_apply_coe (P : Finpartition (univ : Finset W)) (σ : V ≃ W)
    (B : ((P.copy (image_univ_equiv σ).symm).comap σ).parts) :
    ((P.partsComapEquiv σ).symm B).val = B.val.map σ.toEmbedding := by
  have h := congrArg (fun A ↦ A.val.map σ.toEmbedding)
    ((P.partsComapEquiv σ).apply_symm_apply B)
  rw [partsComapEquiv_apply_coe, map_map] at h
  simpa using h

end Finpartition
