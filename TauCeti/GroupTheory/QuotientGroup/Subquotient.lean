/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.QuotientGroup.Basic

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
* **Boundary case `H = ⊤, K = ⊥`**: `Subgroup.subquotientEquivOfEqTopOfEqBot` identifies
  `H ⧸ K.subgroupOf H` with `G`.
* **Equal pairs of subgroups**: for `H = H'` and `K = K'`, `Subgroup.subquotientEquivOfEq`
  identifies `K ⧸ H.subgroupOf K` with `K' ⧸ H'.subgroupOf K'`.

## Main definitions

* `MonoidHom.comapSubquotientEquivOfSurjective`: subquotient isomorphism for preimages under a
  surjective homomorphism.
* `Subgroup.mapSubtypeSubquotientEquiv`: subquotient isomorphism for images under a subgroup
  inclusion.
* `Subgroup.subquotientEquivOfEqTopOfEqBot`: subquotient isomorphism when `H = ⊤` and `K = ⊥`.
* `Subgroup.subquotientEquivOfEq`: subquotient isomorphism between equal pairs of subgroups.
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

/-- Equal pairs of subgroups have canonically isomorphic subquotients: for `H = H'` and `K = K'`,
`K ⧸ H.subgroupOf K` is identified with `K' ⧸ H'.subgroupOf K'`. -/
@[to_additive /-- Equal pairs of additive subgroups have canonically isomorphic subquotients: for
`H = H'` and `K = K'`, `K ⧸ H.addSubgroupOf K` is identified with `K' ⧸ H'.addSubgroupOf K'`. -/]
noncomputable def subquotientEquivOfEq {H K H' K' : Subgroup G} [(H.subgroupOf K).Normal]
    [(H'.subgroupOf K').Normal] (hH : H = H') (hK : K = K') :
    (K ⧸ H.subgroupOf K) ≃* (K' ⧸ H'.subgroupOf K') := by
  subst hH hK
  exact MulEquiv.refl _

/-- Evaluation of `Subgroup.subquotientEquivOfEq` on coset representatives. -/
@[to_additive (attr := simp) /-- Evaluation of `AddSubgroup.subquotientEquivOfEq` on coset
representatives. -/]
theorem subquotientEquivOfEq_mk {H K H' K' : Subgroup G} [(H.subgroupOf K).Normal]
    [(H'.subgroupOf K').Normal] (hH : H = H') (hK : K = K') (x : K) :
    subquotientEquivOfEq hH hK (QuotientGroup.mk x) =
      QuotientGroup.mk (⟨x, hK ▸ x.property⟩ : K') := by
  subst hH hK
  rfl

end Subgroup
