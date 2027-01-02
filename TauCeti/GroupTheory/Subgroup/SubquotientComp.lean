/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Index
import TauCeti.GroupTheory.Coset.Fiber
import TauCeti.GroupTheory.Index.Basic
import TauCeti.GroupTheory.Index.Comap
import TauCeti.GroupTheory.Index.Map

/-!
# Composing subquotients of a group

A subgroup `Q` of a group `G` with a homomorphism `f : Q →* M` presents `M`, when `f` is
surjective, as a subquotient of `G`. Let moreover `S` be a subgroup of `M` with a homomorphism
`g : S →* L`. The composite of `f` and `g` consists of the subgroup

`P = {q ∈ Q | f q ∈ S}`  and the homomorphism  `h : P →* L`, `h q = g (f q)`.

When both `f` and `g` are surjective, so is `h`, and the composite presents `L` as a subquotient of
`G`.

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
  `MonoidHom.IsSubquotientComp.surjective_of_le_range` asks only for `S ≤ f.range` instead of the
  surjectivity of `f`.
* `MonoidHom.IsSubquotientComp.index_eq`: `[G : P] = [M : S] * [G : Q]` if `f` is surjective.
* `MonoidHom.IsSubquotientComp.natCard_ker`: `#ker h = #ker f * #ker g` if `f` is surjective.
  `MonoidHom.IsSubquotientComp.natCard_ker_of_le_range` asks only that the range of `f` contain
  `ker g`.
* `MonoidHom.isSubquotientComp_subquotientComp`: `MonoidHom.subquotientComp f g` is the composite of
  `f` and `g`.
-/

public section

namespace MonoidHom

variable {G M L : Type*} [Group G] [Group M] [MulOneClass L] {P Q : Subgroup G} {S : Subgroup M}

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

/-- The composite of `f` with a surjective homomorphism `g : S →* L` is surjective if the range of
`f` contains `S`. -/
theorem surjective_of_le_range (H : h.IsSubquotientComp f g) (hf : S ≤ f.range)
    (hg : Function.Surjective g) : Function.Surjective h := fun l => by
  obtain ⟨⟨m, hm⟩, rfl⟩ := hg l
  obtain ⟨q, rfl⟩ := hf hm
  exact ⟨⟨q, (H.coe_mem_iff q).2 hm⟩, H.apply_mk q _ hm⟩

/-- The composite of `f` with a surjective homomorphism `g` is surjective if `f` is. -/
theorem surjective (H : h.IsSubquotientComp f g) (hf : Function.Surjective f)
    (hg : Function.Surjective g) : Function.Surjective h :=
  H.surjective_of_le_range (le_top.trans_eq (f.range_eq_top_of_surjective hf).symm) hg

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
theorem isSubquotientComp_toIntermediate (H : h.IsSubquotientComp f g) :
    H.toIntermediate.IsSubquotientComp f (MonoidHom.id S) where
  eq_map_comap := H.eq_map_comap
  apply_mk _ _ _ := Subtype.ext (H.coe_toIntermediate_apply _)

/-- The kernel of the composite is the preimage in `Q` of the kernel of `g`. For a parabolic
subgroup of a Levi factor this is the decomposition `W ⋉ V` of the unipotent radical. -/
theorem map_ker_eq (H : h.IsSubquotientComp f g) :
    h.ker.map P.subtype = ((g.ker.map S.subtype).comap f).map Q.subtype := by
  have hS : S.subtype.comp H.toIntermediate = f.comp (Subgroup.inclusion H.le) :=
    MonoidHom.ext H.coe_toIntermediate_apply
  have hker : h.ker = ((g.ker.map S.subtype).comap f).comap (Subgroup.inclusion H.le) := by
    rw [Subgroup.comap_comap, ← hS, ← Subgroup.comap_comap,
      Subgroup.comap_map_eq_self_of_injective S.subtype_injective, MonoidHom.comap_ker,
      H.comp_toIntermediate]
  have hrange : (g.ker.map S.subtype).comap f ≤ (Subgroup.inclusion H.le).range := by
    rw [Subgroup.inclusion_range]
    exact fun q hq => (H.coe_mem_iff q).2 (Subgroup.map_subtype_le _ hq)
  rw [hker, ← Subgroup.subtype_comp_inclusion H.le, ← Subgroup.map_map,
    Subgroup.map_comap_eq_self hrange]

/-- If `f` is surjective, the index of the source of a composite is the product of the two
indices. -/
theorem index_eq (H : h.IsSubquotientComp f g) (hf : Function.Surjective f) :
    P.index = S.index * Q.index := by
  rw [H.eq_map_comap, Subgroup.index_map_subtype, Subgroup.index_comap_of_surjective S hf]

/-- The source of a composite has finite index if the sources of both homomorphisms do. -/
theorem finiteIndex (H : h.IsSubquotientComp f g) [S.FiniteIndex] [Q.FiniteIndex] :
    P.FiniteIndex := by
  rw [H.eq_map_comap]
  exact Subgroup.finiteIndex_map Q.subtype (S.comap f)

/-- If the range of `f` contains the kernel of `g`, the order of the kernel of a composite is the
product of the orders of the two kernels. -/
theorem natCard_ker_of_le_range (H : h.IsSubquotientComp f g)
    (hf : g.ker.map S.subtype ≤ f.range) :
    Nat.card h.ker = Nat.card f.ker * Nat.card g.ker := by
  rw [← Subgroup.card_subtype P, H.map_ker_eq, Subgroup.card_subtype,
    Subgroup.natCard_comap_of_le_range _ _ hf, Subgroup.card_subtype]

/-- If `f` is surjective, the order of the kernel of a composite is the product of the orders of the
two kernels. -/
theorem natCard_ker (H : h.IsSubquotientComp f g) (hf : Function.Surjective f) :
    Nat.card h.ker = Nat.card f.ker * Nat.card g.ker :=
  H.natCard_ker_of_le_range (le_top.trans_eq (f.range_eq_top_of_surjective hf).symm)

/-- The kernel of a composite is finite if both kernels are. -/
theorem finite_ker (H : h.IsSubquotientComp f g) [Finite f.ker] [Finite g.ker] :
    Finite h.ker := by
  have hker : H.toIntermediate.ker = f.ker.comap (Subgroup.inclusion H.le) := by
    rw [toIntermediate, MonoidHom.ker_codRestrict, MonoidHom.comap_ker]
  have : Finite H.toIntermediate.ker := by
    rw [hker]
    exact Finite.of_injective _ ((Subgroup.inclusion H.le).subgroupComap_injective f.ker
      (Subgroup.inclusion_injective H.le))
  rw [← H.comp_toIntermediate]
  exact (finite_ker_comp g H.toIntermediate (Set.toFinite _) (Set.toFinite _)).to_subtype

end IsSubquotientComp

/-- The composite of the subquotients `f : Q →* M` of `G` and `g : S →* L` of `M`, sending an
element `q` of `Q` with `f q ∈ S` to `g (f q)`. -/
noncomputable def subquotientComp (f : Q →* M) (g : S →* L) : (S.comap f).map Q.subtype →* L :=
  (g.comp (f.subgroupComap S)).comp
    ((S.comap f).equivMapOfInjective Q.subtype Q.subtype_injective).symm.toMonoidHom

/-- The composite of the subquotients `f` and `g` sends an element `q` of `Q` with `f q ∈ S` to
`g (f q)`. -/
@[simp]
theorem subquotientComp_apply_mk (f : Q →* M) (g : S →* L) (q : Q)
    (hP : (q : G) ∈ (S.comap f).map Q.subtype) :
    f.subquotientComp g ⟨q, hP⟩ = g ⟨f q, (Subgroup.mem_map_iff_mem Q.subtype_injective).1 hP⟩ := by
  have hS : q ∈ S.comap f := (Subgroup.mem_map_iff_mem Q.subtype_injective).1 hP
  have hq : ((S.comap f).equivMapOfInjective Q.subtype Q.subtype_injective).symm ⟨q, hP⟩ =
      ⟨q, hS⟩ := by
    rw [MulEquiv.symm_apply_eq]
    exact Subtype.ext (Subgroup.coe_equivMapOfInjective_apply _ _ Q.subtype_injective ⟨q, hS⟩).symm
  rw [subquotientComp, MonoidHom.comp_apply, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    hq]
  exact congrArg g (Subtype.ext (f.subgroupComap_apply_coe S ⟨q, hS⟩))

/-- The homomorphism `f.subquotientComp g` is the composite of the subquotients `f` and `g`. -/
@[simp]
theorem isSubquotientComp_subquotientComp (f : Q →* M) (g : S →* L) :
    (f.subquotientComp g).IsSubquotientComp f g where
  eq_map_comap := rfl
  apply_mk q hP _ := f.subquotientComp_apply_mk g q hP

end MonoidHom
