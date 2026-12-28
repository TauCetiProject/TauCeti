/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.FixedPointFree
public import Mathlib.GroupTheory.Index
public import TauCeti.GroupTheory.FixedSubgroup
public import TauCeti.GroupTheory.GroupAction.Quotient.Hom
import Mathlib.Tactic.Group

/-!
# Cosets fixed by an endomorphism

Let `σ` be an endomorphism of a group `H` and `J` a subgroup of `H`, not necessarily normal. The
*left Lang map* of `σ` is `x ↦ x⁻¹ * σ x`. A left coset `hJ` contains a `σ`-fixed element exactly
when the Lang value `h⁻¹ * σ h` of its representative is the Lang value of an element of `J`
(`MonoidHom.exists_mem_map_mul_eq_self_iff`): the element `h * j` is fixed exactly when
`h⁻¹ * σ h` is the Lang value of `j⁻¹`.

Suppose that `σ` maps `J` into itself. Then `σ` acts on the left cosets by `hJ ↦ σ(h)J`
(`MonoidHom.cosetMap`), and the coset `hJ` is fixed, that is `σ(h) ∈ hJ`, exactly when
`h⁻¹ * σ h ∈ J` (`MonoidHom.mk_mem_fixedPoints_cosetMap_iff`). Write `H^σ` for the subgroup of
fixed elements and `J^σ = J ∩ H^σ`. A coset of `J^σ` in `H^σ` spans a fixed coset of `J`, and
distinct cosets of `J^σ` span distinct cosets of `J`, so there is an injective map

```text
H^σ / J^σ → (H / J)^σ
```

(`MonoidHom.fixedSubgroupQuotientToFixedPoints`). Its image consists of the fixed cosets that
contain a fixed element. It is therefore surjective exactly when every fixed coset contains a
fixed element (`MonoidHom.fixedSubgroupQuotientToFixedPoints_surjective_iff`), which holds as soon
as the Lang map of `σ` maps `J` onto `J`. In that case the map is a bijection
(`MonoidHom.fixedSubgroupQuotientEquivFixedPoints`), and the number of fixed cosets is the index of
`J^σ` in `H^σ` (`MonoidHom.natCard_fixedPoints_cosetMap`).

The hypothesis on `J` cannot be dropped: if the Lang map of `σ` is surjective on `H`, or only
takes every value in `J`, the map `H^σ / J^σ → (H / J)^σ` is surjective *only* when the Lang map
sends `J` onto `J` (`MonoidHom.fixedSubgroupQuotientToFixedPoints_surjective_iff_surjOn`). For
instance, let `H` be the multiplicative group of an algebraic closure of a finite field with `q`
elements, `q` odd, `σ` the `q`-th power map and `J = {1, -1}`. The Lang map `x ↦ x ^ (q - 1)` is
surjective on `H` and trivial on `J`, and for `a` with `a ^ (q - 1) = -1` the coset `{a, -a}` is
fixed by `σ` but contains no fixed element.

The intended application has `H` the group of points of a connected algebraic group over an
algebraic closure of a finite field, `σ` its Frobenius endomorphism and `J` the points of a
Frobenius-stable closed connected subgroup, where the hypothesis is Lang's theorem for `J`: the
rational points of the quotient variety are then the quotient of the groups of rational points.

Surjectivity of the Lang map is usually available in Mathlib's convention `t ↦ t / f t`
(`MonoidHom.commutatorMap`), for an endomorphism `f` of a group parametrizing `J`;
`MonoidHom.surjOn_inv_mul_map_range` converts it. The right-coset statement in that convention,
for a parametrized subgroup, is `MonoidHom.exists_fixed_inv_mul_of_surjective_commutatorMap`.

## Main declarations

* `MonoidHom.exists_mem_map_mul_eq_self_iff`: the coset `hJ` contains a fixed element exactly
  when `h⁻¹ * σ h` is the Lang value of an element of `J`.
* `MonoidHom.cosetMap`: the map `hJ ↦ σ(h)J` on left cosets of a subgroup that `σ` maps into
  itself. It is the function underlying `Subgroup.quotientMapₑ`
  (`MonoidHom.coe_quotientMapₑ_eq_cosetMap`).
* `MonoidHom.fixedSubgroupQuotientToFixedPoints`: the injective map `H^σ / J^σ → (H / J)^σ`.
* `MonoidHom.fixedSubgroupQuotientEquivFixedPoints`: it is a bijection when the Lang map sends `J`
  onto `J`.
* `MonoidHom.natCard_fixedPoints_cosetMap`: the number of fixed cosets is then the index of `J^σ`
  in `H^σ`.
* `MonoidHom.fixedSubgroupQuotientToFixedPoints_surjective_iff_surjOn`: when the Lang map on `H`
  takes every value in `J`, the map is surjective exactly when the Lang map sends `J` onto `J`.

## References

* O. Dudas and J. Michel, *Lectures on finite reductive groups and their representations*
  (2015), Lemma 7.6(i), p. 25, of which the bijection here is the form for abstract groups.
-/

public section

namespace MonoidHom

open TauCeti Function

variable {H : Type*} [Group H] (σ : H →* H) {J : Subgroup H}

/-! ### Fixed elements in a coset -/

/-- The left coset `hJ` contains an element fixed by the endomorphism `σ` exactly when the Lang
value `h⁻¹ * σ h` of `h` is the Lang value of an element of `J`. Neither `σ(J) ⊆ J` nor
`σ(h) ∈ hJ` is assumed. -/
theorem exists_mem_map_mul_eq_self_iff (J : Subgroup H) (h : H) :
    (∃ j ∈ J, σ (h * j) = h * j) ↔ ∃ x ∈ J, x⁻¹ * σ x = h⁻¹ * σ h := by
  constructor
  · rintro ⟨j, hj, hfix⟩
    have hσ : σ h = h * j * (σ j)⁻¹ := by rw [eq_mul_inv_iff_mul_eq, ← map_mul, hfix]
    exact ⟨j⁻¹, J.inv_mem hj, by rw [map_inv, hσ]; group⟩
  · rintro ⟨x, hx, hLang⟩
    have hσ : σ h = h * (x⁻¹ * σ x) := by rw [hLang]; group
    exact ⟨x⁻¹, J.inv_mem hx, by rw [map_mul, map_inv, hσ]; group⟩

/-- If the Lang map `x ↦ x⁻¹ * σ x` sends `J` onto `J`, every left coset `hJ` with
`h⁻¹ * σ h ∈ J` contains an element fixed by `σ`. -/
theorem exists_mem_map_mul_eq_self_of_surjOn
    (hLang : Set.SurjOn (fun x ↦ x⁻¹ * σ x) (J : Set H) J) {h : H} (hh : h⁻¹ * σ h ∈ J) :
    ∃ j ∈ J, σ (h * j) = h * j :=
  (σ.exists_mem_map_mul_eq_self_iff J h).mpr (hLang hh)

/-- Surjectivity of the Lang map in Mathlib's convention `t ↦ t / f t`, for an endomorphism `f`
of a group `T` and a homomorphism `ι : T →* H` intertwining `f` with `σ`, makes the left Lang
map `x ↦ x⁻¹ * σ x` send the range of `ι` onto itself. -/
theorem surjOn_inv_mul_map_range {T : Type*} [Group T] (ι : T →* H) (f : T →* T)
    (hι : ∀ t, σ (ι t) = ι (f t)) (hf : Surjective (commutatorMap f)) :
    Set.SurjOn (fun x ↦ x⁻¹ * σ x) (ι.range : Set H) ι.range := by
  rintro _ ⟨d, rfl⟩
  obtain ⟨t, rfl⟩ := hf d
  exact ⟨(ι t)⁻¹, ι.range.inv_mem ⟨t, rfl⟩, by simp [hι, div_eq_mul_inv]⟩

/-! ### The action on cosets -/

/-- The map `hJ ↦ σ(h)J` induced by an endomorphism `σ` on the left cosets of a subgroup `J`
that it maps into itself. The subgroup need not be normal. -/
def cosetMap (hJ : J ≤ J.comap σ) : H ⧸ J → H ⧸ J :=
  J.quotientMapₑ σ hJ

/-- The equivariant map `Subgroup.quotientMapₑ` of an endomorphism `σ`, with the same subgroup on
both sides, is `MonoidHom.cosetMap` as a function. -/
@[simp]
theorem coe_quotientMapₑ_eq_cosetMap (hJ : J ≤ J.comap σ) :
    ⇑(J.quotientMapₑ σ hJ) = σ.cosetMap hJ :=
  (rfl)

/-- The map induced by `σ` on left cosets sends the coset of `h` to the coset of `σ h`. -/
@[simp]
theorem cosetMap_mk (hJ : J ≤ J.comap σ) (h : H) :
    σ.cosetMap hJ (h : H ⧸ J) = (σ h : H ⧸ J) :=
  Subgroup.quotientMapₑ_mk σ hJ h

/-- The map induced by `σ` on left cosets intertwines left translation by `g` with left
translation by `σ g`. -/
@[simp]
theorem cosetMap_smul (hJ : J ≤ J.comap σ) (g : H) (q : H ⧸ J) :
    σ.cosetMap hJ (g • q) = σ g • σ.cosetMap hJ q :=
  map_smulₛₗ (J.quotientMapₑ σ hJ) g q

variable {σ} in
/-- An involutive endomorphism `σ` induces an involution on the left cosets of a subgroup that it
maps into itself. -/
theorem cosetMap_involutive (hσ : Involutive σ) (hJ : J ≤ J.comap σ) :
    Involutive (σ.cosetMap hJ) := fun q ↦ by
  induction q using QuotientGroup.induction_on with
  | H h => rw [cosetMap_mk, cosetMap_mk, hσ h]

/-- The left coset `hJ` is fixed by the map induced by `σ`, that is `σ(h) ∈ hJ`, exactly when
the Lang value `h⁻¹ * σ h` lies in `J`. -/
theorem mk_mem_fixedPoints_cosetMap_iff (hJ : J ≤ J.comap σ) {h : H} :
    (h : H ⧸ J) ∈ fixedPoints (σ.cosetMap hJ) ↔ h⁻¹ * σ h ∈ J := by
  rw [mem_fixedPoints_iff, cosetMap_mk, eq_comm, QuotientGroup.eq]

/-! ### Fixed cosets and cosets of fixed elements -/

/-- The left coset of `J` spanned by a coset of `J^σ` in `H^σ` is fixed by the map induced by
`σ`. -/
private theorem mapComap_subtype_fixedSubgroup_mem_fixedPoints (hJ : J ≤ J.comap σ)
    (q : fixedSubgroup σ ⧸ J.subgroupOf (fixedSubgroup σ)) :
    TauCeti.QuotientGroup.mapComap (fixedSubgroup σ).subtype J
      (Subgroup.quotientEquivOfEq (J.comap_subtype (fixedSubgroup σ)).symm q) ∈
        fixedPoints (σ.cosetMap hJ) := by
  induction q using QuotientGroup.induction_on with
  | H x =>
    rw [Subgroup.quotientEquivOfEq_mk, TauCeti.QuotientGroup.mapComap_mk,
      mk_mem_fixedPoints_cosetMap_iff, Subgroup.coe_subtype, mem_fixedSubgroup.mp x.property,
      inv_mul_cancel]
    exact J.one_mem

/-- The map `H^σ / J^σ → (H / J)^σ` from the left cosets of the fixed elements of `J` in the
fixed elements of `H` to the left cosets of `J` fixed by `σ`, sending the coset of a fixed
element `x` to the coset `xJ`. -/
def fixedSubgroupQuotientToFixedPoints (hJ : J ≤ J.comap σ) :
    fixedSubgroup σ ⧸ J.subgroupOf (fixedSubgroup σ) → fixedPoints (σ.cosetMap hJ) :=
  fun q ↦ ⟨TauCeti.QuotientGroup.mapComap (fixedSubgroup σ).subtype J
      (Subgroup.quotientEquivOfEq (J.comap_subtype (fixedSubgroup σ)).symm q),
    σ.mapComap_subtype_fixedSubgroup_mem_fixedPoints hJ q⟩

/-- The map `H^σ / J^σ → (H / J)^σ` sends the coset of a fixed element `x` to the coset `xJ`. -/
@[simp]
theorem coe_fixedSubgroupQuotientToFixedPoints_mk (hJ : J ≤ J.comap σ) (x : fixedSubgroup σ) :
    (σ.fixedSubgroupQuotientToFixedPoints hJ
      (x : fixedSubgroup σ ⧸ J.subgroupOf (fixedSubgroup σ)) : H ⧸ J) = ((x : H) : H ⧸ J) := by
  simp only [fixedSubgroupQuotientToFixedPoints, Subgroup.quotientEquivOfEq_mk,
    TauCeti.QuotientGroup.mapComap_mk, Subgroup.coe_subtype]

/-- The map `H^σ / J^σ → (H / J)^σ` is injective: two fixed elements in one coset of `J` differ
by a fixed element of `J`. -/
theorem fixedSubgroupQuotientToFixedPoints_injective (hJ : J ≤ J.comap σ) :
    Injective (σ.fixedSubgroupQuotientToFixedPoints hJ) := fun _ _ h ↦
  (Subgroup.quotientEquivOfEq (J.comap_subtype (fixedSubgroup σ)).symm).injective
    (TauCeti.QuotientGroup.injective_mapComap (fixedSubgroup σ).subtype J
      (congrArg Subtype.val h))

/-- A fixed coset `hJ` is in the image of `H^σ / J^σ → (H / J)^σ` exactly when it contains an
element fixed by `σ`. -/
theorem mk_mem_range_fixedSubgroupQuotientToFixedPoints_iff (hJ : J ≤ J.comap σ) {h : H}
    (hh : (h : H ⧸ J) ∈ fixedPoints (σ.cosetMap hJ)) :
    ⟨(h : H ⧸ J), hh⟩ ∈ Set.range (σ.fixedSubgroupQuotientToFixedPoints hJ) ↔
      ∃ j ∈ J, σ (h * j) = h * j := by
  constructor
  · rintro ⟨q, hq⟩
    induction q using QuotientGroup.induction_on with
    | H x =>
      have hx : (h : H ⧸ J) = ((x : H) : H ⧸ J) := by
        rw [← coe_fixedSubgroupQuotientToFixedPoints_mk σ hJ x, hq]
      refine ⟨h⁻¹ * x, QuotientGroup.eq.mp hx, ?_⟩
      rw [mul_inv_cancel_left]
      exact mem_fixedSubgroup.mp x.property
  · rintro ⟨j, hj, hfix⟩
    refine ⟨((⟨h * j, mem_fixedSubgroup.mpr hfix⟩ : fixedSubgroup σ) :
      fixedSubgroup σ ⧸ J.subgroupOf (fixedSubgroup σ)), Subtype.ext ?_⟩
    rw [coe_fixedSubgroupQuotientToFixedPoints_mk]
    exact QuotientGroup.mk_mul_of_mem h hj

/-- The map `H^σ / J^σ → (H / J)^σ` is surjective exactly when every left coset `hJ` fixed by
`σ`, that is with `h⁻¹ * σ h ∈ J`, contains an element fixed by `σ`. -/
theorem fixedSubgroupQuotientToFixedPoints_surjective_iff (hJ : J ≤ J.comap σ) :
    Surjective (σ.fixedSubgroupQuotientToFixedPoints hJ) ↔
      ∀ h : H, h⁻¹ * σ h ∈ J → ∃ j ∈ J, σ (h * j) = h * j := by
  constructor
  · intro hsurj h hh
    have hh' := (σ.mk_mem_fixedPoints_cosetMap_iff hJ).mpr hh
    exact (σ.mk_mem_range_fixedSubgroupQuotientToFixedPoints_iff hJ hh').mp (hsurj ⟨h, hh'⟩)
  · rintro hfix ⟨q, hq⟩
    induction q using QuotientGroup.induction_on with
    | H h =>
      exact (σ.mk_mem_range_fixedSubgroupQuotientToFixedPoints_iff hJ hq).mpr
        (hfix h ((σ.mk_mem_fixedPoints_cosetMap_iff hJ).mp hq))

/-- If the Lang map `x ↦ x⁻¹ * σ x` sends `J` onto `J`, the map `H^σ / J^σ → (H / J)^σ` is
surjective: every fixed coset of `J` contains a fixed element. -/
theorem fixedSubgroupQuotientToFixedPoints_surjective (hJ : J ≤ J.comap σ)
    (hLang : Set.SurjOn (fun x ↦ x⁻¹ * σ x) (J : Set H) J) :
    Surjective (σ.fixedSubgroupQuotientToFixedPoints hJ) :=
  (σ.fixedSubgroupQuotientToFixedPoints_surjective_iff hJ).mpr fun _ hh ↦
    σ.exists_mem_map_mul_eq_self_of_surjOn hLang hh

/-- If every element of `J` is a value of the Lang map `x ↦ x⁻¹ * σ x` on `H`, for instance if
the Lang map is surjective on `H`, the map `H^σ / J^σ → (H / J)^σ` is surjective exactly when
the Lang map sends `J` onto `J`. So the hypothesis of
`MonoidHom.fixedSubgroupQuotientEquivFixedPoints` on `J` is necessary in that case. -/
theorem fixedSubgroupQuotientToFixedPoints_surjective_iff_surjOn (hJ : J ≤ J.comap σ)
    (hH : (J : Set H) ⊆ Set.range fun x : H ↦ x⁻¹ * σ x) :
    Surjective (σ.fixedSubgroupQuotientToFixedPoints hJ) ↔
      Set.SurjOn (fun x ↦ x⁻¹ * σ x) (J : Set H) J := by
  refine ⟨fun hsurj j hj ↦ ?_, σ.fixedSubgroupQuotientToFixedPoints_surjective hJ⟩
  obtain ⟨h, rfl⟩ := hH hj
  exact (σ.exists_mem_map_mul_eq_self_iff J h).mp
    ((σ.fixedSubgroupQuotientToFixedPoints_surjective_iff hJ).mp hsurj h hj)

/-- **Fixed cosets are cosets of fixed elements.** Let `σ` be an endomorphism of a group `H` and
`J` a subgroup, not necessarily normal, with `σ(J) ⊆ J` and such that the Lang map
`x ↦ x⁻¹ * σ x` sends `J` onto `J`. Then `H^σ / J^σ → (H / J)^σ` is a bijection from the left
cosets of the fixed elements of `J` in the fixed elements of `H` to the left cosets of `J` fixed
by `σ`. -/
noncomputable def fixedSubgroupQuotientEquivFixedPoints (hJ : J ≤ J.comap σ)
    (hLang : Set.SurjOn (fun x ↦ x⁻¹ * σ x) (J : Set H) J) :
    fixedSubgroup σ ⧸ J.subgroupOf (fixedSubgroup σ) ≃ fixedPoints (σ.cosetMap hJ) :=
  Equiv.ofBijective (σ.fixedSubgroupQuotientToFixedPoints hJ)
    ⟨σ.fixedSubgroupQuotientToFixedPoints_injective hJ,
      σ.fixedSubgroupQuotientToFixedPoints_surjective hJ hLang⟩

/-- The bijection `H^σ / J^σ ≃ (H / J)^σ` is the map sending the coset of a fixed element `x`
to the coset `xJ`. -/
@[simp]
theorem coe_fixedSubgroupQuotientEquivFixedPoints (hJ : J ≤ J.comap σ)
    (hLang : Set.SurjOn (fun x ↦ x⁻¹ * σ x) (J : Set H) J) :
    ⇑(σ.fixedSubgroupQuotientEquivFixedPoints hJ hLang) =
      σ.fixedSubgroupQuotientToFixedPoints hJ :=
  (rfl)

/-- If the Lang map `x ↦ x⁻¹ * σ x` sends `J` onto `J`, the number of left cosets of `J` fixed
by `σ` is the index of the fixed elements of `J` in the fixed elements of `H`. Both sides are
zero when there are infinitely many. -/
theorem natCard_fixedPoints_cosetMap (hJ : J ≤ J.comap σ)
    (hLang : Set.SurjOn (fun x ↦ x⁻¹ * σ x) (J : Set H) J) :
    Nat.card (fixedPoints (σ.cosetMap hJ)) = J.relIndex (fixedSubgroup σ) :=
  (Nat.card_congr (σ.fixedSubgroupQuotientEquivFixedPoints hJ hLang)).symm

end MonoidHom
