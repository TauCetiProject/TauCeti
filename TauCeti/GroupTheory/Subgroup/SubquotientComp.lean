/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Index
import TauCeti.GroupTheory.Index.Comap

/-!
# Composing subquotients of a group

A subgroup `Q` of a group `G` with a homomorphism `f : Q →* M` presents `M`, when `f` is
surjective, as a subquotient of `G`. If moreover `S` is a subgroup of `M` with a homomorphism
`g : S →* L`, then `L` is a subquotient of `G` too, through the subgroup

`P = {q ∈ Q | f q ∈ S}`  and the homomorphism  `h : P →* L`, `h q = g (f q)`.

The motivating case is that of parabolic subgroups. Let `Q = M ⋉ V` be a parabolic subgroup of a
reductive group `G` with its projection `f` onto a Levi factor `M`, and let `S = L ⋉ W` be a
parabolic subgroup of `M` with its projection `g` onto a Levi factor `L`. Then `P = S ⋉ V` is the
parabolic subgroup of `G` contained in `Q` that corresponds to `S`, and `h` is its projection onto
the Levi factor `L`, with kernel `W ⋉ V`.

The relation between `h`, `f` and `g` is stated as a predicate `MonoidHom.IsSubquotientComp`, so
that it applies to a subgroup `P` that is given in some other way, for example as the group of
points of a parabolic subgroup. The composite itself is `MonoidHom.subquotientComp`.

## Main definitions

* `MonoidHom.IsSubquotientComp h f g`: `h : P →* L` is the composite of `f : Q →* M` and
  `g : S →* L`.
* `MonoidHom.IsSubquotientComp.toIntermediate`: the restriction `P →* S` of `f`, through which `h`
  factors.
* `MonoidHom.subquotientComp f g`: the composite, on the subgroup `(S.comap f).map Q.subtype`.

## Main statements

* `MonoidHom.IsSubquotientComp.surjective`: a composite of surjective homomorphisms is surjective.
* `MonoidHom.IsSubquotientComp.index_eq`: `[G : P] = [M : S] * [G : Q]`.
* `MonoidHom.IsSubquotientComp.natCard_ker`: `#ker h = #ker f * #ker g`.
-/

public section

namespace MonoidHom

variable {G M L : Type*} [Group G] [Group M] [Group L] {P Q : Subgroup G} {S : Subgroup M}

/-- For subgroups `P` and `Q` of `G` and `S` of `M`, the homomorphism `h : P →* L` is the
**composite of the subquotients** `f : Q →* M` of `G` and `g : S →* L` of `M` if `P` is the subgroup
`{q ∈ Q | f q ∈ S}` of `G` and `h q = g (f q)` on it. -/
structure IsSubquotientComp (h : P →* L) (f : Q →* M) (g : S →* L) : Prop where
  /-- The source of the composite is the preimage of `S` in `Q`. -/
  eq_map_comap : P = (S.comap f).map Q.subtype
  /-- The composite is computed by applying `f` and then `g`. -/
  apply_mk (q : Q) (hP : (q : G) ∈ P) (hS : f q ∈ S) : h ⟨q, hP⟩ = g ⟨f q, hS⟩

namespace IsSubquotientComp

variable {h : P →* L} {f : Q →* M} {g : S →* L}

/-- An element `q` of `Q` lies in the source of the composite exactly when `f q` lies in `S`. -/
theorem coe_mem_iff (H : h.IsSubquotientComp f g) (q : Q) : (q : G) ∈ P ↔ f q ∈ S := by
  simp [H.eq_map_comap]

/-- The source of the composite is contained in the source of the first homomorphism. -/
theorem le (H : h.IsSubquotientComp f g) : P ≤ Q :=
  H.eq_map_comap.trans_le (Subgroup.map_subtype_le _)

/-- The composite of `f` with a surjective homomorphism `g` is surjective if `f` is. -/
theorem surjective (H : h.IsSubquotientComp f g) (hf : Function.Surjective f)
    (hg : Function.Surjective g) : Function.Surjective h := fun l => by
  obtain ⟨⟨m, hm⟩, rfl⟩ := hg l
  obtain ⟨q, rfl⟩ := hf m
  exact ⟨⟨q, (H.coe_mem_iff q).2 hm⟩, H.apply_mk q _ hm⟩

/-- An element `q` of `Q` lies in the kernel of the composite exactly when `f q` lies in the kernel
of `g`. -/
theorem coe_mem_map_ker_iff (H : h.IsSubquotientComp f g) (q : Q) :
    (q : G) ∈ h.ker.map P.subtype ↔ f q ∈ g.ker.map S.subtype := by
  simp only [Subgroup.mem_map, mem_ker, Subgroup.subtype_apply, Subtype.exists,
    exists_and_right, exists_eq_right]
  constructor
  · rintro ⟨hP, hq⟩
    exact ⟨(H.coe_mem_iff q).1 hP, by rwa [← H.apply_mk q hP]⟩
  · rintro ⟨hS, hq⟩
    exact ⟨(H.coe_mem_iff q).2 hS, by rwa [H.apply_mk q _ hS]⟩

/-- The kernel of the composite is the preimage in `Q` of the kernel of `g`. For a parabolic
subgroup of a Levi factor this is the decomposition `W ⋉ V` of the unipotent radical. -/
theorem map_ker_eq (H : h.IsSubquotientComp f g) :
    h.ker.map P.subtype = ((g.ker.map S.subtype).comap f).map Q.subtype := by
  ext x
  constructor
  · intro hx
    have hxQ : x ∈ Q := H.le (Subgroup.map_subtype_le _ hx)
    exact ⟨⟨x, hxQ⟩, (H.coe_mem_map_ker_iff ⟨x, hxQ⟩).1 hx, rfl⟩
  · rintro ⟨q, hq, rfl⟩
    exact (H.coe_mem_map_ker_iff q).2 hq

/-- The index of the source of a composite is the product of the two indices. -/
theorem index_eq (H : h.IsSubquotientComp f g) (hf : Function.Surjective f) :
    P.index = S.index * Q.index := by
  rw [H.eq_map_comap, Subgroup.index_map_subtype, Subgroup.index_comap_of_surjective S hf]

/-- The source of a composite has finite index if the sources of both homomorphisms do. -/
theorem finiteIndex (H : h.IsSubquotientComp f g) [S.FiniteIndex] [Q.FiniteIndex] :
    P.FiniteIndex :=
  ⟨by
    rw [H.eq_map_comap, Subgroup.index_map_subtype]
    exact mul_ne_zero Subgroup.FiniteIndex.index_ne_zero Subgroup.FiniteIndex.index_ne_zero⟩

/-- The order of the kernel of a composite is the product of the orders of the two kernels. -/
theorem natCard_ker (H : h.IsSubquotientComp f g) (hf : Function.Surjective f) :
    Nat.card h.ker = Nat.card f.ker * Nat.card g.ker := by
  rw [← Subgroup.card_map_of_injective P.subtype_injective, H.map_ker_eq,
    Subgroup.card_map_of_injective Q.subtype_injective, Subgroup.natCard_comap,
    f.range_eq_top_of_surjective hf, top_inf_eq,
    Subgroup.card_map_of_injective S.subtype_injective]

/-- The kernel of a composite is finite if both kernels are. -/
theorem finite_ker (H : h.IsSubquotientComp f g) [Finite f.ker] [Finite g.ker] :
    Finite h.ker := by
  refine Nat.finite_of_card_ne_zero ?_
  rw [← Subgroup.card_map_of_injective P.subtype_injective, H.map_ker_eq,
    Subgroup.card_map_of_injective Q.subtype_injective, Subgroup.natCard_comap]
  have : Finite (g.ker.map S.subtype) := Finite.of_surjective _ (S.subtype.subgroupMap_surjective _)
  have : Finite (f.range ⊓ g.ker.map S.subtype :) :=
    Finite.of_injective _ (Subgroup.inclusion_injective inf_le_right)
  exact mul_ne_zero Nat.card_pos.ne' Nat.card_pos.ne'

/-- For a composite `h : P →* L` of the subquotients `f : Q →* M` and `g : S →* L`, the restriction
of `f` to a homomorphism `P →* S`. Its composite with `g` is `h`. -/
def toIntermediate (H : h.IsSubquotientComp f g) : P →* S :=
  (f.comp (Subgroup.inclusion H.le)).codRestrict S fun p =>
    (H.coe_mem_iff (Subgroup.inclusion H.le p)).1 p.property

/-- The homomorphism `P →* S` acts as `f` on the elements of `P`. -/
@[simp]
theorem coe_toIntermediate_apply (H : h.IsSubquotientComp f g) (p : P) :
    (H.toIntermediate p : M) = f (Subgroup.inclusion H.le p) :=
  (rfl)

/-- A composite of the subquotients `f` and `g` is the restriction of `f` followed by `g`. -/
@[simp]
theorem comp_toIntermediate (H : h.IsSubquotientComp f g) : g.comp H.toIntermediate = h := by
  ext p
  exact (H.apply_mk (Subgroup.inclusion H.le p) p.property _).symm

/-- The restriction `P →* S` of `f` is the composite of `f` with the identity of `S`. -/
theorem toIntermediate_isSubquotientComp (H : h.IsSubquotientComp f g) :
    H.toIntermediate.IsSubquotientComp f (MonoidHom.id S) where
  eq_map_comap := H.eq_map_comap
  apply_mk _ _ _ := Subtype.ext (H.coe_toIntermediate_apply _)

end IsSubquotientComp

/-- The composite of the subquotients `f : Q →* M` of `G` and `g : S →* L` of `M`, sending an
element `q` of `Q` with `f q ∈ S` to `g (f q)`. -/
noncomputable def subquotientComp (f : Q →* M) (g : S →* L) : (S.comap f).map Q.subtype →* L :=
  (g.comp (f.subgroupComap S)).comp
    ((S.comap f).equivMapOfInjective Q.subtype Q.subtype_injective).symm.toMonoidHom

/-- The homomorphism `f.subquotientComp g` is the composite of the subquotients `f` and `g`. -/
theorem isSubquotientComp_subquotientComp (f : Q →* M) (g : S →* L) :
    (f.subquotientComp g).IsSubquotientComp f g where
  eq_map_comap := rfl
  apply_mk q hP hS := by
    have : ((S.comap f).equivMapOfInjective Q.subtype Q.subtype_injective).symm ⟨q, hP⟩ =
        ⟨q, hS⟩ := by
      rw [MulEquiv.symm_apply_eq]
      exact Subtype.ext rfl
    exact congrArg (fun x => g (f.subgroupComap S x)) this

end MonoidHom
