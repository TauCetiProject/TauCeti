/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Action.End
public import Mathlib.Algebra.Group.Subgroup.Actions
public import Mathlib.Data.Sym.Basic
public import Mathlib.GroupTheory.GroupAction.DomAct.Basic
public import Mathlib.GroupTheory.GroupAction.SubMulAction
public import TauCeti.Order.Partition.Finpartition
import TauCeti.Data.Fintype.Fiber.Basic

/-!
# Permutations acting on finite partitions

The permutations of a finite type `α` act on the finite partitions of `α`, moving every part along
the permutation (`Finpartition.parts_perm_smul`). This file describes when two partitions lie in
one orbit, compatibly with colourings of the points.

A colouring `κ : α → C` gives every part `B` of a partition `P` the multiset of the colours of its
points, and `P` the multiset of these multisets, its *colour pattern*. If the colour pattern of `P`
under `κ` is that of `Q` under `κ'`, then some permutation `σ` moves `P` onto `Q` and carries `κ`
to `κ'`, in the sense that `κ' ∘ σ = κ` (`Finpartition.exists_perm_smul_eq_of_map_map_eq`): match
the parts with the same colour multisets, and inside matched parts the points of the same colour.

Two consequences:

* the partitions of `α` all of whose parts have `m` elements form a single orbit if there are any
  (`Finpartition.partCardSubMulAction`, with its `MulAction.IsPretransitive` instance), as with
  constant colourings all such partitions have the same colour pattern;
* for such a partition `P`, two colourings `c c' : α → C` lie in one orbit of the stabilizer of `P`,
  acting on colourings by precomposition through `DomMulAct`, exactly when they give `P` the same
  colour pattern; every multiset of `#P.parts` multisets of `m` colours is a colour pattern. So the
  orbits of the stabilizer on the colourings are the multisets of `#P.parts` multisets of `m`
  colours (`Finpartition.orbitRelQuotientEquivSym`).

The second is the orbit count behind the cycle index of the stabilizer of a partition into blocks
of equal size, an imprimitive wreath product of symmetric groups.

## Main definitions

* `Finpartition.instMulActionPerm`: the action of `Equiv.Perm α` on `Finpartition univ`.
* `Finpartition.partCardSubMulAction α m`: the partitions of `α` into parts of `m` elements.
* `Finpartition.orbitRelQuotientEquivSym`: the orbits of the stabilizer of a partition into parts
  of `m` elements on the colourings are the multisets of `#P.parts` multisets of `m` colours.

## Main results

* `Finpartition.parts_perm_smul`, `Finpartition.part_perm_smul`: the parts of `σ • P`.
* `Finpartition.exists_perm_smul_eq_of_map_map_eq`: partitions with the same colour pattern are
  moved onto each other by a colour-preserving permutation.
* `Finpartition.orbitRel_domMulAct_stabilizer_iff`: two colourings lie in one orbit of the
  stabilizer of a partition exactly when they give it the same colour pattern.
-/

public section

open Finset MulAction

namespace Finpartition

variable {α : Type*} [Fintype α] [DecidableEq α]

/-! ### The action -/

/-- The permutations of `α` act on the finite partitions of `α`, moving every part along the
permutation. -/
instance instMulActionPerm : MulAction (Equiv.Perm α) (Finpartition (univ : Finset α)) where
  smul σ P := (P.copy (image_univ_equiv σ.symm).symm).comap σ.symm
  one_smul P := Finpartition.ext <| (parts_comap_copy_equiv P (1 : Equiv.Perm α).symm).trans <| by
    simp [Equiv.Perm.one_def]
  mul_smul σ τ P := Finpartition.ext <| (parts_comap_copy_equiv P (σ * τ).symm).trans <|
    Eq.trans (by
      rw [parts_comap_copy_equiv, image_image]
      refine image_congr fun B _ => ?_
      simp [map_map, Equiv.Perm.mul_def, Equiv.trans_toEmbedding])
      (parts_comap_copy_equiv ((P.copy (image_univ_equiv τ.symm).symm).comap τ.symm) σ.symm).symm

/-- **The parts of `σ • P`** are the images of the parts of `P` under `σ`. -/
theorem parts_perm_smul (σ : Equiv.Perm α) (P : Finpartition (univ : Finset α)) :
    (σ • P).parts = P.parts.image fun B => B.map σ.toEmbedding :=
  (parts_comap_copy_equiv P σ.symm).trans <| by rw [Equiv.symm_symm]

/-- The multiset of parts of `σ • P` is the multiset of the images of the parts of `P`. -/
theorem parts_val_perm_smul (σ : Equiv.Perm α) (P : Finpartition (univ : Finset α)) :
    (σ • P).parts.val = P.parts.val.map fun B => B.map σ.toEmbedding := by
  rw [parts_perm_smul, image_val_of_injOn fun _ _ _ _ h => map_injective σ.toEmbedding h]

/-- **The part of `σ • P` through `σ x`** is the image under `σ` of the part of `P` through `x`. -/
@[simp]
theorem part_perm_smul (σ : Equiv.Perm α) (P : Finpartition (univ : Finset α)) (x : α) :
    (σ • P).part (σ x) = (P.part x).map σ.toEmbedding :=
  (part_comap_copy_equiv P σ.symm (σ x)).trans <| by
    rw [Equiv.symm_apply_apply, Equiv.symm_symm]

/-! ### Colour patterns -/

/-- Labelling the points of a part `B` of `P` by a function of their part and by their colour
labels the colours of `B` by the value at `B`. -/
private theorem map_val_partOf_prod_eq {β C : Type*} {P : Finpartition (univ : Finset α)}
    (g : P.parts → β) (κ : α → C) (B : P.parts) :
    B.val.val.map (fun x => (g (P.partOf (mem_univ x)), κ x)) =
      (B.val.val.map κ).map fun k => (g B, k) := by
  rw [Multiset.map_map]
  exact Multiset.map_congr rfl fun x hx => by
    simp only [Function.comp_apply, (P.partOf_eq_iff (mem_univ x)).2 hx]

/-- **Partitions with the same colour pattern are conjugate by a colour-preserving permutation.**
Let `κ κ' : α → C` be colourings. If the multiset of the colour multisets of the parts of `P` under
`κ` is that of `Q` under `κ'`, then some permutation `σ` moves `P` onto `Q` and carries `κ` to
`κ'`: `κ' ∘ σ = κ`. -/
theorem exists_perm_smul_eq_of_map_map_eq {C : Type*} {P Q : Finpartition (univ : Finset α)}
    {κ κ' : α → C}
    (h : P.parts.val.map (fun B => B.val.map κ) = Q.parts.val.map fun B => B.val.map κ') :
    ∃ σ : Equiv.Perm α, σ • P = Q ∧ κ' ∘ σ = κ := by
  -- Match the parts of `P` with parts of `Q` carrying the same colour multisets.
  obtain ⟨τ, hτ⟩ := Function.exists_equiv_of_map_univ_eq
    (u := fun B : P.parts => B.val.val.map κ) (v := fun B : Q.parts => B.val.val.map κ')
    ((Multiset.attach_map_val' P.parts.val fun B => B.val.map κ).trans
      (h.trans (Multiset.attach_map_val' Q.parts.val fun B => B.val.map κ').symm))
  -- Label each point by its part, read in `Q` along `τ`, and its colour; the two labellings take
  -- the same multiset of values, part by part.
  have hlabel : univ.val.map (fun x => (τ (P.partOf (mem_univ x)), κ x)) =
      univ.val.map fun y => (Q.partOf (mem_univ y), κ' y) := by
    rw [P.map_val_eq_sum_parts, Q.map_val_eq_sum_parts, ← sum_coe_sort P.parts,
      ← sum_coe_sort Q.parts, ← τ.sum_comp]
    refine sum_congr rfl fun B _ => ?_
    have hτB : (τ B).val.val.map κ' = B.val.val.map κ := congrFun hτ B
    rw [map_val_partOf_prod_eq τ κ B, ← hτB]
    exact (map_val_partOf_prod_eq id κ' (τ B)).symm
  obtain ⟨σ, hσ⟩ := Function.exists_equiv_of_map_univ_eq hlabel
  have hpart (x : α) : Q.partOf (mem_univ (σ x)) = τ (P.partOf (mem_univ x)) :=
    congrArg Prod.fst (congrFun hσ x)
  refine ⟨σ, Finpartition.ext ?_, funext fun x => congrArg Prod.snd (congrFun hσ x)⟩
  -- `σ` moves each part `B` of `P` onto the matched part `τ B` of `Q`.
  have hmap (B : P.parts) : B.val.map σ.toEmbedding = (τ B).val := by
    ext y
    rw [mem_map_equiv, ← partOf_eq_iff (mem_univ _), ← partOf_eq_iff (mem_univ _),
      ← τ.injective.eq_iff, ← hpart,
      Equiv.apply_symm_apply]
  ext B
  rw [parts_perm_smul, mem_image]
  refine ⟨?_, fun hB => ⟨(τ.symm ⟨B, hB⟩).val, (τ.symm ⟨B, hB⟩).property, ?_⟩⟩
  · rintro ⟨A, hA, rfl⟩
    exact (hmap ⟨A, hA⟩).symm ▸ (τ ⟨A, hA⟩).property
  · rw [hmap, Equiv.apply_symm_apply]

/-! ### Partitions into parts of equal size -/

variable {m : ℕ}

variable (α m) in
/-- The finite partitions of `α` all of whose parts have `m` elements, a set stable under the
permutations of `α`. -/
def partCardSubMulAction : SubMulAction (Equiv.Perm α) (Finpartition (univ : Finset α)) where
  carrier := {P | ∀ B ∈ P.parts, #B = m}
  smul_mem' σ P hP B hB := by
    rw [parts_perm_smul, mem_image] at hB
    obtain ⟨B, hB, rfl⟩ := hB
    rw [card_map, hP B hB]

@[simp]
theorem mem_partCardSubMulAction {P : Finpartition (univ : Finset α)} :
    P ∈ partCardSubMulAction α m ↔ ∀ B ∈ P.parts, #B = m :=
  Iff.rfl

/-- **Any two partitions of `α` into parts of `m` elements lie in one orbit.** There is no such
partition unless `m` divides the cardinality of `α`. -/
instance : IsPretransitive (Equiv.Perm α) (partCardSubMulAction α m) where
  exists_smul_eq P Q := by
    -- For constant colourings both colour patterns consist of `Fintype.card α / m` copies of the
    -- multiset of `m` equal colours.
    have hpattern (R : partCardSubMulAction α m) :
        R.val.parts.val.map (fun B => B.val.map fun _ => ()) =
          Multiset.replicate (Fintype.card α / m) (Multiset.replicate m ()) := by
      rw [Multiset.map_congr rfl fun B hB => by
          rw [Multiset.map_const', card_val, mem_partCardSubMulAction.1 R.property B hB],
        Multiset.map_const', card_val, card_parts_eq_card_div R.property, card_univ]
    obtain ⟨σ, hσ, -⟩ := exists_perm_smul_eq_of_map_map_eq ((hpattern P).trans (hpattern Q).symm)
    exact ⟨σ, Subtype.ext hσ⟩

/-! ### Colourings modulo the stabilizer of a partition -/

variable {C : Type*}

/-- **Two colourings lie in one orbit of the stabilizer of a partition** `P`, acting on colourings
by precomposition, exactly when they give `P` the same colour pattern. -/
theorem orbitRel_domMulAct_stabilizer_iff {P : Finpartition (univ : Finset α)} {c c' : α → C} :
    orbitRel (stabilizer (Equiv.Perm α) P)ᵈᵐᵃ (α → C) c c' ↔
      P.parts.val.map (fun B => B.val.map c) = P.parts.val.map fun B => B.val.map c' := by
  rw [orbitRel_apply, mem_orbit_iff]
  constructor
  · rintro ⟨g, rfl⟩
    -- Precomposing with `σ ∈ stabilizer P` moves the colours of each part to its image, and `σ`
    -- permutes the parts of `P`.
    have hgc : (g • c' : α → C) =
        c' ∘ ((DomMulAct.mk.symm g : stabilizer (Equiv.Perm α) P) : Equiv.Perm α) :=
      funext fun x => DomMulAct.smul_apply g c' x
    rw [hgc]
    conv_rhs => rw [← (DomMulAct.mk.symm g).property, parts_val_perm_smul, Multiset.map_map]
    refine Multiset.map_congr rfl fun B _ => ?_
    simp [map_val, Multiset.map_map]
  · intro h
    obtain ⟨σ, hσP, hσc⟩ := exists_perm_smul_eq_of_map_map_eq h
    -- `DomMulAct.mk ⟨σ, hσP⟩` acts on `c'` by precomposition with `σ`.
    exact ⟨DomMulAct.mk ⟨σ, hσP⟩, funext fun x =>
      (DomMulAct.smul_apply _ c' x).trans (congrFun hσc x)⟩

/-- **Every multiset of `#P.parts` multisets of `m` colours is a colour pattern** of a partition
`P` into parts of `m` elements. -/
theorem exists_map_map_eq {P : Finpartition (univ : Finset α)} (hP : ∀ B ∈ P.parts, #B = m)
    {t : Multiset (Multiset C)} (ht : Multiset.card t = #P.parts)
    (hts : ∀ s ∈ t, Multiset.card s = m) :
    ∃ c : α → C, P.parts.val.map (fun B => B.val.map c) = t := by
  -- Distribute the multisets in `t` over the parts, and the colours of each over its points.
  obtain ⟨T, hT⟩ := Multiset.exists_map_univ_eq (X := P.parts) t
    (ht.trans (Fintype.card_coe P.parts).symm)
  have hTB (B : P.parts) : ∃ cB : B.val → C, univ.val.map cB = T B :=
    Multiset.exists_map_univ_eq _ <| by
      rw [hts _ (hT ▸ Multiset.mem_map_of_mem T (mem_univ_val B)), Fintype.card_coe,
        hP B.val B.property]
  choose cB hcB using hTB
  -- A point is coloured by the colouring of its own part.
  have hc (B : P.parts) (x : α) (hx : x ∈ B.val) :
      cB (P.partOf (mem_univ x)) ⟨x, P.mem_partOf (mem_univ x)⟩ = cB B ⟨x, hx⟩ := by
    obtain rfl := (P.partOf_eq_iff (mem_univ x)).2 hx
    rfl
  refine ⟨fun x => cB (P.partOf (mem_univ x)) ⟨x, P.mem_partOf (mem_univ x)⟩, ?_⟩
  rw [← hT, ← Multiset.attach_map_val' P.parts.val fun B => B.val.map _, ← attach_val,
    ← univ_eq_attach]
  refine Multiset.map_congr rfl fun B _ => ?_
  rw [← hcB, ← Multiset.attach_map_val' B.val.val, ← attach_val, ← univ_eq_attach]
  exact Multiset.map_congr rfl fun x _ => hc B x.val x.property

/-- The colour pattern of a partition `P` into parts of `m` elements under a colouring, as a
multiset of `#P.parts` multisets of `m` colours. -/
private def colourPattern {P : Finpartition (univ : Finset α)} (hP : ∀ B ∈ P.parts, #B = m)
    (c : α → C) : Sym (Sym C m) #P.parts :=
  Sym.mk (P.parts.attach.val.map fun B =>
      Sym.mk (B.val.val.map c) (by rw [Multiset.card_map, card_val, hP _ B.property]))
    (by rw [Multiset.card_map, card_val, card_attach])

private theorem map_coe_colourPattern {P : Finpartition (univ : Finset α)}
    (hP : ∀ B ∈ P.parts, #B = m) (c : α → C) :
    (colourPattern hP c : Multiset (Sym C m)).map (fun s : Sym C m => (s : Multiset C)) =
      P.parts.val.map fun B => B.val.map c := by
  rw [colourPattern, Sym.coe_mk, Multiset.map_map, attach_val]
  exact Multiset.attach_map_val' _ fun B : Finset α => B.val.map c

private theorem colourPattern_eq_iff {P : Finpartition (univ : Finset α)}
    (hP : ∀ B ∈ P.parts, #B = m) {c c' : α → C} :
    colourPattern hP c = colourPattern hP c' ↔
      P.parts.val.map (fun B => B.val.map c) = P.parts.val.map fun B => B.val.map c' := by
  rw [← map_coe_colourPattern hP, ← map_coe_colourPattern hP,
    (Multiset.map_injective Sym.coe_injective).eq_iff, Sym.coe_inj]

/-- **The orbits of the stabilizer of a partition on the colourings**: for a partition `P` of `α`
into parts of `m` elements, the orbits of its stabilizer on the colourings `α → C`, acting by
precomposition, correspond to the multisets of `#P.parts` multisets of `m` colours, by taking the
colour multisets of the parts. -/
noncomputable def orbitRelQuotientEquivSym {P : Finpartition (univ : Finset α)}
    (hP : ∀ B ∈ P.parts, #B = m) :
    orbitRel.Quotient (stabilizer (Equiv.Perm α) P)ᵈᵐᵃ (α → C) ≃ Sym (Sym C m) #P.parts :=
  Equiv.ofBijective
    (Quotient.lift (colourPattern hP) fun _ _ h =>
      (colourPattern_eq_iff hP).2 (orbitRel_domMulAct_stabilizer_iff.1 h))
    ⟨fun ω ω' => Quotient.inductionOn₂ ω ω' fun _ _ h =>
        Quotient.sound (orbitRel_domMulAct_stabilizer_iff.2 ((colourPattern_eq_iff hP).1 h)),
      fun u => by
        obtain ⟨c, hc⟩ := exists_map_map_eq hP
          (t := (u : Multiset (Sym C m)).map ((↑) : Sym C m → Multiset C))
          (by rw [Multiset.card_map, Sym.card_coe (s := u)]) (fun s hs => by
            obtain ⟨s, -, rfl⟩ := Multiset.mem_map.1 hs
            exact Sym.card_coe (s := s))
        refine ⟨Quotient.mk'' c, ?_⟩
        rw [← map_coe_colourPattern hP] at hc
        exact Sym.coe_inj.1 (Multiset.map_injective Sym.coe_injective hc)⟩

/-- The orbit of a colouring `c` corresponds to the colour pattern of `P` under `c`. -/
theorem map_coe_orbitRelQuotientEquivSym_mk {P : Finpartition (univ : Finset α)}
    (hP : ∀ B ∈ P.parts, #B = m) (c : α → C) :
    (orbitRelQuotientEquivSym hP (Quotient.mk'' c) : Multiset (Sym C m)).map
        (fun s : Sym C m => (s : Multiset C)) =
      P.parts.val.map fun B => B.val.map c :=
  map_coe_colourPattern hP c

end Finpartition
