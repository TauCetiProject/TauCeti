/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.QuotientGroup.Basic
import TauCeti.Algebra.Group.Subgroup.Map

/-!
# Subquotients along homomorphisms, subgroup inclusions, and boundary cases

This file develops canonical multiplicative and additive isomorphisms for group subquotients of
the form `H ⧸ K.subgroupOf H`:

* **Pullback along a surjective homomorphism**: for `f : G →* Q` surjective and `K, H ≤ Q` with
  `K.subgroupOf H` normal, `MonoidHom.comapSubquotientEquivOfSurjective` identifies
  `(H.comap f) ⧸ (K.comap f).subgroupOf (H.comap f)` with `H ⧸ K.subgroupOf H`.
* **Pushforward along a subgroup inclusion**: for `K, H ≤ M ≤ G` with `K.subgroupOf H` normal,
  `Subgroup.mapSubtypeSubquotientEquiv` identifies `H ⧸ K.subgroupOf H` with
  `(H.map M.subtype) ⧸ (K.map M.subtype).subgroupOf (H.map M.subtype)`.
* **Pushforward of coset spaces along a homomorphism**: for `f : G →* Q` and `K, H ≤ G` (not
  necessarily normal), `MonoidHom.mapSubquotientEquiv` gives a bijection between
  `H ⧸ (K ⊔ f.ker).subgroupOf H` and `H.map f ⧸ (K.map f).subgroupOf (H.map f)`.
* **Boundary case `H = ⊤, K = ⊥`**: `Subgroup.subquotientEquivOfEqTopOfEqBot` identifies
  `H ⧸ K.subgroupOf H` with `G`.

It also records how a subquotient is generated: when `H = K ⊔ closure S` for a set `S` of elements
of `H`, with `K.subgroupOf H` normal, the classes of the elements of `S` generate
`H ⧸ K.subgroupOf H` (`Subgroup.closure_image_mk_eq_top_of_eq_sup_closure`).

## Main definitions

* `MonoidHom.comapSubquotientEquivOfSurjective`: subquotient isomorphism for preimages under a
  surjective homomorphism.
* `MonoidHom.mapSubquotientEquiv`: coset-space bijection for images under a group homomorphism.
* `Subgroup.mapSubtypeSubquotientEquiv`: subquotient isomorphism for images under a subgroup
  inclusion.
* `Subgroup.subquotientEquivOfEqTopOfEqBot`: subquotient isomorphism when `H = ⊤` and `K = ⊥`.

## Main results

* `Subgroup.closure_image_mk_eq_top_of_eq_sup_closure`: if `K = N ⊔ closure S` with
  `N.subgroupOf K` normal, the classes of the elements of `S` generate `K ⧸ N.subgroupOf K`.
* `QuotientGroup.quotientMapSubgroupOfOfLe_injective`,
  `QuotientGroup.quotientMapSubgroupOfOfLe_surjective` and
  `QuotientGroup.index_range_quotientMapSubgroupOfOfLe`: for Mathlib's map
  `A ⧸ A'.subgroupOf A →* B ⧸ B'.subgroupOf B` induced by `A ≤ B` and `A' ≤ B'`, injectivity when
  `B' ⊓ A ≤ A'`, surjectivity when `A = B`, and the index `|B : A|` of its range when `B' ≤ A`.
* `QuotientGroup.quotientInfEquivProdNormalQuotient_mk`: Noether's second isomorphism
  `H ⧸ N.subgroupOf H ≃* (H ⊔ N) ⧸ N.subgroupOf (H ⊔ N)` sends the class of `h` to the class of `h`.
-/

public section

namespace Subgroup

variable {G Q : Type*} [Group G] [Group Q]

/-- Pulling back two subgroups along `f : G →* Q` and restricting one to the other agrees with
pulling back `K.subgroupOf H` along `f.subgroupComap H`. -/
@[to_additive /-- Pulling back two additive subgroups along `f : G →+ Q` and restricting one to
the other agrees with pulling back `K.addSubgroupOf H` along `f.addSubgroupComap H`. -/]
theorem comap_subgroupOf (f : G →* Q) (K H : Subgroup Q) :
    (K.comap f).subgroupOf (H.comap f) = (K.subgroupOf H).comap (f.subgroupComap H) :=
  rfl

/-- Normality of `K.subgroupOf H` pulls back along any group homomorphism `f : G →* Q`. -/
@[to_additive /-- Normality of `K.addSubgroupOf H` pulls back along any additive group
homomorphism `f : G →+ Q`. -/]
instance normal_comap_subgroupOf (f : G →* Q) (K H : Subgroup Q)
    [hN : (K.subgroupOf H).Normal] :
    ((K.comap f).subgroupOf (H.comap f)).Normal := by
  rw [comap_subgroupOf]; exact hN.comap _

/-- The kernel of `x ↦ f x mod (K.subgroupOf H)` on `H.comap f` is
`(K.comap f).subgroupOf (H.comap f)`. -/
@[to_additive /-- The kernel of `x ↦ f x mod (K.addSubgroupOf H)` on `H.comap f` is
`(K.comap f).addSubgroupOf (H.comap f)`. -/]
theorem _root_.MonoidHom.ker_mk'_comp_subgroupComap (f : G →* Q) (K H : Subgroup Q)
    [(K.subgroupOf H).Normal] :
    ((QuotientGroup.mk' (K.subgroupOf H)).comp (f.subgroupComap H)).ker =
      (K.comap f).subgroupOf (H.comap f) := by
  rw [← MonoidHom.comap_ker, QuotientGroup.ker_mk', ← comap_subgroupOf]

/-- **A surjective group homomorphism identifies subquotients.** Given `f : G →* Q` surjective and
subgroups `K, H` of `Q` with `K.subgroupOf H` normal, the subquotient of their preimages is
canonically isomorphic to `H ⧸ K.subgroupOf H`. -/
@[to_additive /-- **A surjective additive group homomorphism identifies subquotients.** Given
`f : G →+ Q` surjective and additive subgroups `K, H` of `Q` with `K.addSubgroupOf H` normal, the
subquotient of their preimages `(H.comap f) ⧸ (K.comap f).addSubgroupOf (H.comap f)` is
canonically isomorphic to `H ⧸ K.addSubgroupOf H`. -/]
noncomputable def _root_.MonoidHom.comapSubquotientEquivOfSurjective (f : G →* Q)
    (hf : Function.Surjective f) (K H : Subgroup Q) [(K.subgroupOf H).Normal] :
    ((H.comap f) ⧸ (K.comap f).subgroupOf (H.comap f)) ≃* (H ⧸ K.subgroupOf H) :=
  QuotientGroup.liftEquiv ((K.comap f).subgroupOf (H.comap f))
    ((QuotientGroup.mk'_surjective _).comp (f.subgroupComap_surjective H hf))
    (f.ker_mk'_comp_subgroupComap K H).symm

/-- Evaluation of `MonoidHom.comapSubquotientEquivOfSurjective` on coset representatives. -/
@[to_additive (attr := simp) /-- Evaluation of
`AddMonoidHom.comapSubquotientEquivOfSurjective` on coset representatives. -/]
theorem _root_.MonoidHom.comapSubquotientEquivOfSurjective_mk (f : G →* Q)
    (hf : Function.Surjective f) (K H : Subgroup Q) [(K.subgroupOf H).Normal]
    (x : H.comap f) :
    f.comapSubquotientEquivOfSurjective hf K H (QuotientGroup.mk x) =
      QuotientGroup.mk (f.subgroupComap H x) :=
  QuotientGroup.liftEquiv_mk _ _ _ x

/-- **Pushing a coset space forward along a group homomorphism.** For `f : G →* Q` and subgroups
`K, H` of `G`, the homomorphism `f` induces a bijection between the left coset spaces
`H ⧸ (K ⊔ f.ker).subgroupOf H` and `H.map f ⧸ (K.map f).subgroupOf (H.map f)`. Neither subgroup
need be normal. -/
@[to_additive
  /-- **Pushing a coset space forward along an additive group homomorphism.** For `f : G →+ Q`
  and additive subgroups `K, H` of `G`, the homomorphism `f` induces a bijection between the left
  coset spaces `H ⧸ (K ⊔ f.ker).addSubgroupOf H` and
  `H.map f ⧸ (K.map f).addSubgroupOf (H.map f)`. Neither subgroup need be normal. -/]
noncomputable def _root_.MonoidHom.mapSubquotientEquiv (f : G →* Q) (K H : Subgroup G) :
    (H ⧸ (K ⊔ f.ker).subgroupOf H) ≃ (H.map f ⧸ (K.map f).subgroupOf (H.map f)) :=
  have hcomap : (K ⊔ f.ker).subgroupOf H =
      ((K.map f).subgroupOf (H.map f)).comap (f.subgroupMap H) := by
    rw [← Subgroup.comap_map_eq]
    ext x
    simp only [Subgroup.mem_subgroupOf, Subgroup.mem_comap, MonoidHom.subgroupMap_apply_coe]
  (Subgroup.quotientEquivOfEq hcomap).trans
    (TauCeti.QuotientGroup.congrComapOfSurjectiveMk (f.subgroupMap H)
      ((K.map f).subgroupOf (H.map f))
      (QuotientGroup.mk_surjective.comp (f.subgroupMap_surjective H)))

/-- Evaluation of `MonoidHom.mapSubquotientEquiv` on coset representatives. -/
@[to_additive (attr := simp)
  /-- Evaluation of `AddMonoidHom.mapSubquotientEquiv` on coset representatives. -/]
theorem _root_.MonoidHom.mapSubquotientEquiv_mk (f : G →* Q) (K H : Subgroup G) (x : H) :
    f.mapSubquotientEquiv K H (QuotientGroup.mk x) = QuotientGroup.mk (f.subgroupMap H x) := by
  rw [MonoidHom.mapSubquotientEquiv, Equiv.trans_apply]
  -- `exact` unfolds `Subgroup.quotientEquivOfEq` on `mk x` by defeq; Mathlib's
  -- `Subgroup.quotientEquivOfEq_mk` lacks `@[to_additive]`, so the rewrite is not used here.
  exact TauCeti.QuotientGroup.congrComapOfSurjectiveMk_mk _ _ _ x

/-- Pushing forward `K.subgroupOf H` along `H.equivMapOfInjective M.subtype M.subtype_injective`
yields `(K.map M.subtype).subgroupOf (H.map M.subtype)`. -/
@[to_additive /-- Pushing forward `K.addSubgroupOf H` along
`H.equivMapOfInjective M.subtype M.subtype_injective` yields
`(K.map M.subtype).addSubgroupOf (H.map M.subtype)`. -/]
theorem map_equivMapOfInjective_subgroupOf {M : Subgroup G} (K H : Subgroup M) :
    (K.subgroupOf H).map (H.equivMapOfInjective M.subtype M.subtype_injective).toMonoidHom =
      (K.map M.subtype).subgroupOf (H.map M.subtype) := by
  let e := H.equivMapOfInjective M.subtype M.subtype_injective
  have hcomap : ((K.map M.subtype).subgroupOf (H.map M.subtype)).comap e.toMonoidHom =
      K.subgroupOf H := by
    rw [Subgroup.subgroupOf, Subgroup.comap_comap]
    have hcomp : (H.map M.subtype).subtype.comp e.toMonoidHom = M.subtype.comp H.subtype := rfl
    rw [hcomp, ← Subgroup.comap_comap,
      Subgroup.comap_map_eq_self_of_injective M.subtype_injective, Subgroup.comap_subtype]
  rw [← hcomap, Subgroup.map_comap_eq_self_of_surjective e.surjective]

/-- Mapping two subgroups of `M ≤ G` into `G` via `M.subtype` preserves normality of their
relative subgroup. -/
@[to_additive /-- Mapping two additive subgroups of `M ≤ G` into `G` via `M.subtype` preserves
normality of their relative additive subgroup. -/]
instance normal_map_subtype_subgroupOf {M : Subgroup G} (K H : Subgroup M)
    [hN : (K.subgroupOf H).Normal] :
    ((K.map M.subtype).subgroupOf (H.map M.subtype)).Normal := by
  let e := H.equivMapOfInjective M.subtype M.subtype_injective
  exact map_equivMapOfInjective_subgroupOf K H ▸ hN.map e.toMonoidHom e.surjective

/-- Mapping subgroups `K, H ≤ M` to `G` along `M.subtype` identifies their subquotient in `G` with
`H ⧸ K.subgroupOf H`. -/
@[to_additive /-- Mapping additive subgroups `K, H ≤ M` to `G` along `M.subtype` identifies their
subquotient in `G` with `H ⧸ K.addSubgroupOf H`. -/]
noncomputable def mapSubtypeSubquotientEquiv {M : Subgroup G} (K H : Subgroup M)
    [(K.subgroupOf H).Normal] :
    (H ⧸ K.subgroupOf H) ≃*
      ((H.map M.subtype) ⧸ (K.map M.subtype).subgroupOf (H.map M.subtype)) :=
  QuotientGroup.congr (K.subgroupOf H) ((K.map M.subtype).subgroupOf (H.map M.subtype))
    (H.equivMapOfInjective M.subtype M.subtype_injective)
    (map_equivMapOfInjective_subgroupOf K H)

/-- Evaluation of `AddSubgroup.mapSubtypeSubquotientEquiv` on coset representatives. -/
@[simp]
theorem _root_.AddSubgroup.mapSubtypeSubquotientEquiv_mk {A : Type*} [AddGroup A]
    {M : AddSubgroup A} (K H : AddSubgroup M) [(K.addSubgroupOf H).Normal] (x : H) :
    AddSubgroup.mapSubtypeSubquotientEquiv K H (QuotientAddGroup.mk x) =
      QuotientAddGroup.mk (H.equivMapOfInjective M.subtype M.subtype_injective x) := by
  -- Mathlib's `QuotientGroup.congr_mk` is `rfl` and lacks `@[to_additive]`; `rw` unfolds our
  -- unexposed `mapSubtypeSubquotientEquiv` wrapper so `rfl` closes `QuotientAddGroup.congr`.
  rw [AddSubgroup.mapSubtypeSubquotientEquiv]
  rfl

/-- Evaluation of `Subgroup.mapSubtypeSubquotientEquiv` on coset representatives. -/
@[to_additive existing (attr := simp)]
theorem mapSubtypeSubquotientEquiv_mk {M : Subgroup G} (K H : Subgroup M)
    [(K.subgroupOf H).Normal] (x : H) :
    mapSubtypeSubquotientEquiv K H (QuotientGroup.mk x) =
      QuotientGroup.mk (H.equivMapOfInjective M.subtype M.subtype_injective x) :=
  QuotientGroup.congr_mk _ _ _ _ x

/-- For `H = ⊤` and `K = ⊥`, the subquotient `H ⧸ K.subgroupOf H` is canonically isomorphic to
`G`. -/
@[to_additive /-- For `H = ⊤` and `K = ⊥`, the additive subquotient `H ⧸ K.addSubgroupOf H` is
canonically isomorphic to `G`. -/]
noncomputable def subquotientEquivOfEqTopOfEqBot {H K : Subgroup G} [(K.subgroupOf H).Normal]
    (hH : H = ⊤) (hK : K = ⊥) : (H ⧸ K.subgroupOf H) ≃* G := by
  subst hH hK
  exact (QuotientGroup.quotientMulEquivOfEq (Subgroup.bot_subgroupOf (⊤ : Subgroup G))).trans
    ((QuotientGroup.quotientBot (G := ↥(⊤ : Subgroup G))).trans Subgroup.topEquiv)

/-- Evaluation of `Subgroup.subquotientEquivOfEqTopOfEqBot` on coset representatives. -/
@[to_additive (attr := simp) /-- Evaluation of `AddSubgroup.subquotientEquivOfEqTopOfEqBot` on
coset representatives. -/]
theorem subquotientEquivOfEqTopOfEqBot_mk {H K : Subgroup G} [(K.subgroupOf H).Normal]
    (hH : H = ⊤) (hK : K = ⊥) (x : H) :
    subquotientEquivOfEqTopOfEqBot hH hK (QuotientGroup.mk x) = (x : G) := by
  subst hH hK
  simp only [subquotientEquivOfEqTopOfEqBot, MulEquiv.trans_apply,
    QuotientGroup.quotientMulEquivOfEq_mk, Subgroup.topEquiv_apply,
    ← QuotientGroup.quotientBot_symm_apply, MulEquiv.apply_symm_apply]

/-- If `K = N ⊔ closure S` with `N` normal in `K`, then the classes of the elements of `S` generate
the quotient `K ⧸ N.subgroupOf K`. -/
@[to_additive
  /-- If `K = N ⊔ closure S` with `N` normal in `K`, then the classes of the elements of `S`
  generate the quotient `K ⧸ N.addSubgroupOf K`. -/]
theorem closure_image_mk_eq_top_of_eq_sup_closure (K : Subgroup G) {N : Subgroup G}
    [(N.subgroupOf K).Normal] {S : Set K} (hgen : K = N ⊔ closure (Subtype.val '' S)) :
    closure (QuotientGroup.mk '' S : Set (K ⧸ N.subgroupOf K)) = ⊤ := by
  have htop : N.subgroupOf K ⊔ closure S = ⊤ := by
    apply map_injective K.subtype_injective
    rw [map_sup, MonoidHom.map_closure, coe_subtype,
      map_subgroupOf_eq_of_le (le_sup_left.trans_eq hgen.symm), ← MonoidHom.range_eq_map,
      range_subtype]
    exact hgen.symm
  rw [← QuotientGroup.coe_mk', ← MonoidHom.map_closure]
  exact QuotientGroup.map_mk'_eq_top.mpr htop

end Subgroup

namespace QuotientGroup

variable {G : Type*} [Group G] {A' A B' B : Subgroup G} [(A'.subgroupOf A).Normal]
  [(B'.subgroupOf B).Normal]

/-- The map `A ⧸ A' → B ⧸ B'` induced by `A ≤ B` and `A' ≤ B'` is injective when
`B' ⊓ A ≤ A'`. -/
@[to_additive /-- The map `A ⧸ A' → B ⧸ B'` induced by `A ≤ B` and `A' ≤ B'` is injective when
`B' ⊓ A ≤ A'`. -/]
theorem quotientMapSubgroupOfOfLe_injective (h' : A' ≤ B') (h : A ≤ B) (hle : B' ⊓ A ≤ A') :
    Function.Injective (quotientMapSubgroupOfOfLe h' h) :=
  (map_injective_iff _ _ _ _).2 fun a ha ↦ hle ⟨ha, a.property⟩

omit [(A'.subgroupOf A).Normal] in
/-- The map `B ⧸ A' → B ⧸ B'` induced by `A' ≤ B'` is surjective. -/
@[to_additive /-- The map `B ⧸ A' → B ⧸ B'` induced by `A' ≤ B'` is surjective. -/]
theorem quotientMapSubgroupOfOfLe_surjective [(A'.subgroupOf B).Normal] (h' : A' ≤ B') :
    Function.Surjective (quotientMapSubgroupOfOfLe h' (le_refl B)) :=
  QuotientGroup.map_surjective_of_surjective _ _ _
    (QuotientGroup.mk_surjective.comp fun b ↦ ⟨b, rfl⟩) _

/-- The range of the map `A ⧸ A' → B ⧸ B'` induced by `A ≤ B` and `A' ≤ B'` has index `|B : A|`
when `B' ≤ A`. -/
@[to_additive /-- The range of the map `A ⧸ A' → B ⧸ B'` induced by `A ≤ B` and `A' ≤ B'` has
index `|B : A|` when `B' ≤ A`. -/]
theorem index_range_quotientMapSubgroupOfOfLe (h' : A' ≤ B') (h : A ≤ B) (hB' : B' ≤ A) :
    (quotientMapSubgroupOfOfLe h' h).range.index = A.relIndex B := by
  have hrange : (quotientMapSubgroupOfOfLe h' h).range =
      (A.subgroupOf B).map (QuotientGroup.mk' (B'.subgroupOf B)) := by
    ext q
    constructor
    · rintro ⟨a, rfl⟩
      induction a using QuotientGroup.induction_on with
      | H a => exact ⟨Subgroup.inclusion h a, by simp [Subgroup.mem_subgroupOf], rfl⟩
    · rintro ⟨b, hb, rfl⟩
      exact ⟨((⟨b, hb⟩ : A) : A ⧸ A'.subgroupOf A), rfl⟩
  rw [hrange, Subgroup.index_map_eq _ (QuotientGroup.mk'_surjective _)
    (by rw [QuotientGroup.ker_mk']; exact fun _ hb ↦ hB' hb), Subgroup.relIndex]

/-- Noether's second isomorphism theorem `H ⧸ (H ⊓ N) ≃* (H ⊔ N) ⧸ N` sends the class of `h` to the
class of `h`. -/
@[to_additive (attr := simp) /-- Noether's second isomorphism theorem
`H ⧸ (H ⊓ N) ≃+ (H ⊔ N) ⧸ N` sends the class of `h` to the class of `h`. -/]
theorem quotientInfEquivProdNormalQuotient_mk (H N : Subgroup G) [N.Normal] (h : H) :
    quotientInfEquivProdNormalQuotient H N h = mk (Subgroup.inclusion le_sup_left h) :=
  (rfl)

end QuotientGroup
