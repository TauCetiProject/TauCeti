/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.Equiv.Semiconj
public import TauCeti.Algebra.Group.Subgroup.Map
public import Mathlib.Dynamics.FixedPoints.Defs

/-!
# The fixed points of an endomorphism

Let `F` be an endomorphism of a group `G`. This file studies the subgroup

```text
fixedSubgroup F = F.eqLocus (MonoidHom.id G)
```

of points of `G` fixed by `F`: when it is everything, how it grows along the powers of `F`, and how
it transports along homomorphisms of the ambient group.

An isomorphism `ψ : G ≃* G'` *intertwines* `F` with an endomorphism `F'` of `G'` when
`ψ ∘ F = F' ∘ ψ`. Such a `ψ` carries `fixedSubgroup F` onto `fixedSubgroup F'`, so the pair
`(G, F)` determines its fixed subgroup up to isomorphism and not merely up to inclusion. The
one-sided statement for a homomorphism is `TauCeti.map_fixedSubgroup_le`. For an injective
homomorphism, `MonoidHom.map_fixedSubgroup_of_injective` identifies the image with the intersection
of its range and the target fixed subgroup, and `MonoidHom.fixedSubgroupCongrOfInjective` is the
isomorphism of fixed subgroups it induces when that range contains the target fixed points. The
isomorphism statements are
`TauCeti.map_fixedSubgroup_eq` and `TauCeti.fixedSubgroupCongr`.

## Main definitions and results

* `TauCeti.fixedSubgroup`: the subgroup of points fixed by an endomorphism.
* `TauCeti.fixedSubgroup_eq_top_iff`: only the identity fixes every point.
* `TauCeti.fixedSubgroup_le_fixedSubgroup_pow`: a point fixed by an endomorphism is fixed by each of
  its powers.
* `Monoid.End.fixedSubgroupPowEnd`: the endomorphism induced by `F` on the fixed subgroup of `F^n`.
* `TauCeti.fixedSubgroup_inf_fixedSubgroup_le_fixedSubgroup_comp`: a point fixed by each of two
  endomorphisms is fixed by their composite.
* `TauCeti.map_fixedSubgroup_le`: a homomorphism intertwining two endomorphisms carries the points
  fixed by the one to the points fixed by the other.
* `MonoidHom.map_fixedSubgroup_of_injective`: an injective intertwiner reflects fixedness, so its
  image on fixed points is its range intersected with the target fixed subgroup.
* `MonoidHom.map_fixedSubgroup_eq_of_injective` and `MonoidHom.fixedSubgroupCongrOfInjective`: an
  injective intertwiner whose range contains the target fixed points restricts to an isomorphism
  of fixed subgroups.
* `MonoidHom.fixedSubgroupMap`: the restriction of an intertwining homomorphism to fixed subgroups,
  with its kernel `MonoidHom.ker_fixedSubgroupMap` and, for an injective homomorphism, its range
  `MonoidHom.range_fixedSubgroupMap_of_injective`.
* `TauCeti.map_subtype_fixedSubgroup_of_coe_eq`: the fixed points of an endomorphism of a subgroup,
  read in the ambient group.
* `TauCeti.map_fixedSubgroup_eq`: an isomorphism intertwining them carries the one *onto* the other.
* `TauCeti.fixedSubgroupCongr`: the resulting isomorphism of fixed subgroups.

## References

The fixed subgroup of a Steinberg endomorphism of a connected reductive group is a finite group of
Lie type; see R. W. Carter, *Simple Groups of Lie Type*.
-/

public section

namespace TauCeti

variable {G : Type*} [Group G]

/-- The subgroup of points fixed by an endomorphism of a group, `F.eqLocus (MonoidHom.id G)`. -/
abbrev fixedSubgroup (F : G →* G) : Subgroup G := F.eqLocus (MonoidHom.id G)

/-- A point lies in the fixed subgroup of `F` exactly when `F` fixes it. -/
@[simp↓]
theorem mem_fixedSubgroup {F : G →* G} {x : G} : x ∈ fixedSubgroup F ↔ F x = x := Iff.rfl

/-- Only the identity fixes every point. -/
theorem fixedSubgroup_eq_top_iff {F : G →* G} : fixedSubgroup F = ⊤ ↔ F = MonoidHom.id G := by
  simp [Subgroup.eq_top_iff', MonoidHom.ext_iff]

/-- A point fixed by an endomorphism is fixed by each of its powers.

In particular, when some power of a Steinberg endomorphism is a Frobenius map (its square, for the
Suzuki and Ree groups), the fixed group of the Steinberg endomorphism lies inside the fixed group of
that Frobenius map. -/
theorem fixedSubgroup_le_fixedSubgroup_pow (F : Monoid.End G) (n : ℕ) :
    fixedSubgroup (F : G →* G) ≤ fixedSubgroup ((F ^ n : Monoid.End G) : G →* G) := fun x hx =>
  mem_fixedSubgroup.mpr <| (congrFun (Monoid.End.coe_pow _ F n) x).trans
    (Function.iterate_fixed (mem_fixedSubgroup.mp hx) n)

/-- A point fixed by each of two endomorphisms is fixed by their composite.

The converse fails in general: a Steinberg endomorphism is a composite of a Frobenius with a
diagram automorphism, and its fixed points are not in general fixed by either factor.

This is the subgroup-packaged form of `Function.inter_subset_fixedPoints_comp`. -/
theorem fixedSubgroup_inf_fixedSubgroup_le_fixedSubgroup_comp (F F' : G →* G) :
    fixedSubgroup F ⊓ fixedSubgroup F' ≤ fixedSubgroup (F'.comp F) := fun x hx => by
  obtain ⟨hF, hF'⟩ := Subgroup.mem_inf.mp hx
  rw [mem_fixedSubgroup] at hF hF' ⊢
  rw [MonoidHom.coe_comp]
  exact Function.inter_subset_fixedPoints_comp ⟨hF', hF⟩

variable {G' : Type*} [Group G']

/-- A homomorphism intertwining two endomorphisms carries the points fixed by the one to the points
fixed by the other. -/
theorem map_fixedSubgroup_le {F : G →* G} {F' : G' →* G'} (ψ : G →* G')
    (hψ : ψ.comp F = F'.comp ψ) : (fixedSubgroup F).map ψ ≤ fixedSubgroup F' := by
  rintro _ ⟨x, hx, rfl⟩
  rw [mem_fixedSubgroup, ← MonoidHom.comp_apply, ← hψ, MonoidHom.comp_apply,
    mem_fixedSubgroup.mp hx]

end TauCeti

namespace Monoid.End

open TauCeti

variable {G : Type*} [Group G] (F : Monoid.End G) (n : ℕ)

/-- The endomorphism of the `F^n`-fixed subgroup induced by `F`. -/
def fixedSubgroupPowEnd : Monoid.End (fixedSubgroup (F ^ n)) :=
  let H := fixedSubgroup (F ^ n)
  (F : G →* G).restrict (M' := H.toSubmonoid) (N' := H.toSubmonoid) fun _ hx ↦
    map_fixedSubgroup_le F (Commute.self_pow F n).eq (Subgroup.mem_map_of_mem F hx)

/-- The restricted endomorphism acts by `F` in the ambient group. -/
@[simp] theorem coe_fixedSubgroupPowEnd_apply (a : fixedSubgroup (F ^ n)) :
    (F.fixedSubgroupPowEnd n a : G) = F a := (rfl)

/-- The `n`-th power of the restriction of `F` to the `F^n`-fixed subgroup is the identity. -/
@[simp] theorem fixedSubgroupPowEnd_pow : (F.fixedSubgroupPowEnd n) ^ n = 1 := by
  have h (k : ℕ) (a : fixedSubgroup (F ^ n)) :
      (((F.fixedSubgroupPowEnd n) ^ k) a : G) = (F ^ k) (a : G) := by
    induction k with
    | zero => simp
    | succ k ih =>
      simp only [pow_succ', coe_mul, Function.comp_apply, coe_fixedSubgroupPowEnd_apply, ih]
  ext a
  exact (h n a).trans a.property

end Monoid.End

namespace MonoidHom

open TauCeti

variable {G G' : Type*} [Group G] [Group G']

/-- An injective homomorphism intertwining two endomorphisms carries the fixed subgroup onto
its range intersected with the target fixed subgroup. -/
theorem map_fixedSubgroup_of_injective (ψ : G →* G') {F : G →* G} {F' : G' →* G'}
    (hψ : ψ.comp F = F'.comp ψ) (hinj : Function.Injective ψ) :
    (fixedSubgroup F).map ψ = ψ.range ⊓ fixedSubgroup F' := by
  refine le_antisymm (le_inf (Subgroup.map_le_range _ _) (map_fixedSubgroup_le ψ hψ)) ?_
  rintro y ⟨⟨x, rfl⟩, hx⟩
  exact ⟨x, hinj ((DFunLike.congr_fun hψ x).trans hx), rfl⟩

/-- An injective homomorphism intertwining two endomorphisms carries the fixed subgroup *onto*
the target fixed subgroup, when every fixed point of the target lies in its range. -/
theorem map_fixedSubgroup_eq_of_injective (ψ : G →* G') {F : G →* G} {F' : G' →* G'}
    (hψ : ψ.comp F = F'.comp ψ) (hinj : Function.Injective ψ)
    (hle : fixedSubgroup F' ≤ ψ.range) : (fixedSubgroup F).map ψ = fixedSubgroup F' :=
  (ψ.map_fixedSubgroup_of_injective hψ hinj).trans (inf_eq_right.mpr hle)

/-- Restriction of an injective equivariant homomorphism to fixed subgroups, when every fixed
point of the target lies in its range. This is how the fixed points of an endomorphism of a large
group are computed inside a subgroup that the endomorphism preserves. -/
noncomputable def fixedSubgroupCongrOfInjective (ψ : G →* G') {F : G →* G} {F' : G' →* G'}
    (hψ : ψ.comp F = F'.comp ψ) (hinj : Function.Injective ψ)
    (hle : fixedSubgroup F' ≤ ψ.range) : ↥(fixedSubgroup F) ≃* ↥(fixedSubgroup F') :=
  ((fixedSubgroup F).equivMapOfInjective ψ hinj).trans
    (MulEquiv.subgroupCongr (ψ.map_fixedSubgroup_eq_of_injective hψ hinj hle))

@[simp]
theorem coe_fixedSubgroupCongrOfInjective_apply (ψ : G →* G') {F : G →* G} {F' : G' →* G'}
    (hψ : ψ.comp F = F'.comp ψ) (hinj : Function.Injective ψ)
    (hle : fixedSubgroup F' ≤ ψ.range) (x : ↥(fixedSubgroup F)) :
    (ψ.fixedSubgroupCongrOfInjective hψ hinj hle x : G') = ψ (x : G) := by
  rw [fixedSubgroupCongrOfInjective, MulEquiv.trans_apply, MulEquiv.subgroupCongr_apply,
    Subgroup.coe_equivMapOfInjective_apply]

@[simp]
theorem map_fixedSubgroupCongrOfInjective_symm_apply (ψ : G →* G') {F : G →* G}
    {F' : G' →* G'} (hψ : ψ.comp F = F'.comp ψ) (hinj : Function.Injective ψ)
    (hle : fixedSubgroup F' ≤ ψ.range) (y : ↥(fixedSubgroup F')) :
    ψ ((ψ.fixedSubgroupCongrOfInjective hψ hinj hle).symm y : G) = (y : G') :=
  congrArg Subtype.val ((ψ.fixedSubgroupCongrOfInjective hψ hinj hle).apply_symm_apply y)

/-! ### Restriction of an intertwining homomorphism to fixed points -/

variable {G'' : Type*} [Group G'']

/-- The restriction of a homomorphism intertwining two endomorphisms to their fixed subgroups. -/
def fixedSubgroupMap (ψ : G →* G') {F : G →* G} {F' : G' →* G'}
    (hψ : ψ.comp F = F'.comp ψ) : ↥(fixedSubgroup F) →* ↥(fixedSubgroup F') :=
  (ψ.domRestrict (fixedSubgroup F)).codRestrict (fixedSubgroup F') fun x ↦
    map_fixedSubgroup_le ψ hψ (Subgroup.mem_map_of_mem ψ x.property)

@[simp]
theorem coe_fixedSubgroupMap_apply (ψ : G →* G') {F : G →* G} {F' : G' →* G'}
    (hψ : ψ.comp F = F'.comp ψ) (x : ↥(fixedSubgroup F)) :
    (ψ.fixedSubgroupMap hψ x : G') = ψ (x : G) :=
  (rfl)

@[simp]
theorem fixedSubgroupMap_id {F : G →* G} (h : (MonoidHom.id G).comp F = F.comp (MonoidHom.id G)) :
    (MonoidHom.id G).fixedSubgroupMap h = MonoidHom.id ↥(fixedSubgroup F) :=
  MonoidHom.ext fun _ ↦ Subtype.ext (rfl)

/-- Restriction to fixed subgroups is compatible with composition. -/
theorem fixedSubgroupMap_comp (χ : G' →* G'') (ψ : G →* G') {F : G →* G} {F' : G' →* G'}
    {F'' : G'' →* G''} (hχ : χ.comp F' = F''.comp χ) (hψ : ψ.comp F = F'.comp ψ)
    (hχψ : (χ.comp ψ).comp F = F''.comp (χ.comp ψ)) :
    (χ.fixedSubgroupMap hχ).comp (ψ.fixedSubgroupMap hψ) = (χ.comp ψ).fixedSubgroupMap hχψ :=
  MonoidHom.ext fun _ ↦ Subtype.ext (rfl)

/-- An injective intertwining homomorphism restricts to an injective map of fixed subgroups. -/
theorem fixedSubgroupMap_injective (ψ : G →* G') {F : G →* G} {F' : G' →* G'}
    (hψ : ψ.comp F = F'.comp ψ) (hinj : Function.Injective ψ) :
    Function.Injective (ψ.fixedSubgroupMap hψ) :=
  fun _ _ h ↦ Subtype.ext (hinj (congrArg Subtype.val h))

/-- The kernel of the restriction to fixed subgroups consists of the fixed points of the
kernel. -/
theorem ker_fixedSubgroupMap (ψ : G →* G') {F : G →* G} {F' : G' →* G'}
    (hψ : ψ.comp F = F'.comp ψ) :
    (ψ.fixedSubgroupMap hψ).ker = ψ.ker.subgroupOf (fixedSubgroup F) := by
  rw [fixedSubgroupMap, ker_codRestrict, ker_domRestrict]

/-- The image of the restriction of an injective intertwining homomorphism to fixed subgroups
consists of the fixed points in its range. -/
theorem range_fixedSubgroupMap_of_injective (ψ : G →* G') {F : G →* G} {F' : G' →* G'}
    (hψ : ψ.comp F = F'.comp ψ) (hinj : Function.Injective ψ) :
    (ψ.fixedSubgroupMap hψ).range = ψ.range.subgroupOf (fixedSubgroup F') := by
  ext y
  have h : (y : G') ∈ (fixedSubgroup F).map ψ ↔ (y : G') ∈ ψ.range := by
    rw [ψ.map_fixedSubgroup_of_injective hψ hinj, Subgroup.mem_inf, and_iff_left y.property]
  rw [Subgroup.mem_subgroupOf, ← h]
  exact ⟨fun ⟨x, hx⟩ ↦ ⟨x, x.property, congrArg Subtype.val hx⟩,
    fun ⟨x, hx, hxy⟩ ↦ ⟨⟨x, hx⟩, Subtype.ext hxy⟩⟩

end MonoidHom

namespace TauCeti

variable {G G' : Type*} [Group G] [Group G']

/-- **Fixed points of an endomorphism of a subgroup, read in the ambient group.** If an
endomorphism `F` of `S ≤ G` is the restriction of an endomorphism `f` of `G`, then the image of
its fixed subgroup in `G` is `S ⊓ fixedSubgroup f`. -/
theorem map_subtype_fixedSubgroup_of_coe_eq {S : Subgroup G} (F : S →* S) (f : G →* G)
    (hF : ∀ g : S, (F g : G) = f g) :
    (fixedSubgroup F).map S.subtype = S ⊓ fixedSubgroup f := by
  simpa only [Subgroup.range_subtype] using
    S.subtype.map_fixedSubgroup_of_injective (MonoidHom.ext hF) Subtype.val_injective

/-! ### Transport along an isomorphism of the ambient group -/

variable {F : G →* G} {F' : G' →* G'} {G'' : Type*} [Group G''] {F'' : G'' →* G''}

/-- An isomorphism intertwining two endomorphisms carries the points fixed by the one *onto* the
points fixed by the other. -/
theorem map_fixedSubgroup_eq (ψ : G ≃* G')
    (hψ : (ψ : G →* G').comp F = F'.comp (ψ : G →* G')) :
    (fixedSubgroup F).map (ψ : G →* G') = fixedSubgroup F' := by
  simpa only [MulEquiv.range_eq_top, top_inf_eq] using
    (ψ : G →* G').map_fixedSubgroup_of_injective hψ ψ.injective

/-- The isomorphism of fixed subgroups induced by an isomorphism intertwining the two
endomorphisms. -/
def fixedSubgroupCongr (ψ : G ≃* G')
    (hψ : (ψ : G →* G').comp F = F'.comp (ψ : G →* G')) :
    ↥(fixedSubgroup F) ≃* ↥(fixedSubgroup F') :=
  Subgroup.congrOfMapEq ψ (map_fixedSubgroup_eq ψ hψ)

@[simp]
theorem coe_fixedSubgroupCongr_apply (ψ : G ≃* G')
    (hψ : (ψ : G →* G').comp F = F'.comp (ψ : G →* G')) (x : ↥(fixedSubgroup F)) :
    (fixedSubgroupCongr ψ hψ x : G') = ψ (x : G) :=
  Subgroup.coe_congrOfMapEq_apply ψ _ x

@[simp]
theorem coe_fixedSubgroupCongr_symm_apply (ψ : G ≃* G')
    (hψ : (ψ : G →* G').comp F = F'.comp (ψ : G →* G')) (y : ↥(fixedSubgroup F')) :
    ((fixedSubgroupCongr ψ hψ).symm y : G) = ψ.symm (y : G') :=
  Subgroup.coe_congrOfMapEq_symm_apply ψ _ y

@[simp]
theorem fixedSubgroupCongr_refl
    (hψ : (MulEquiv.refl G : G →* G).comp F = F.comp (MulEquiv.refl G : G →* G)) :
    fixedSubgroupCongr (MulEquiv.refl G) hψ = MulEquiv.refl ↥(fixedSubgroup F) :=
  Subgroup.congrOfMapEq_refl

@[simp]
theorem fixedSubgroupCongr_trans (ψ : G ≃* G')
    (hψ : (ψ : G →* G').comp F = F'.comp (ψ : G →* G')) (χ : G' ≃* G'')
    (hχ : (χ : G' →* G'').comp F' = F''.comp (χ : G' →* G'')) :
    (fixedSubgroupCongr ψ hψ).trans (fixedSubgroupCongr χ hχ) =
      fixedSubgroupCongr (ψ.trans χ) (trans_comp_eq_comp_trans_of_comp_eq_comp hψ hχ) :=
  Subgroup.congrOfMapEq_trans _ _ _ _

-- Not `@[simp]`, for the reason given at `TauCeti.Subgroup.congrOfMapEq_symm`.
theorem fixedSubgroupCongr_symm (ψ : G ≃* G')
    (hψ : (ψ : G →* G').comp F = F'.comp (ψ : G →* G')) :
    (fixedSubgroupCongr ψ hψ).symm =
      fixedSubgroupCongr ψ.symm (ψ.symm_comp_eq_comp_symm_iff.2 hψ) :=
  Subgroup.congrOfMapEq_symm _ _

/-- Let `ψ : G ≃* G'` intertwine `F` and `F'`, and let `Φ` identify a group `P` with the fixed
points of `F'`. If `Φ` carries the subgroup `U` of `P` onto the fixed points in `V`, then the
induced identification of `P` with the fixed points of `F` carries `U` onto the fixed points in the
preimage of `V`. -/
theorem map_trans_fixedSubgroupCongr_symm_eq {P : Type*} [Group P] (ψ : G ≃* G')
    (hψ : (ψ : G →* G').comp F = F'.comp (ψ : G →* G')) (Φ : P ≃* fixedSubgroup F')
    {U : Subgroup P} {V : Subgroup G'}
    (hU : U.map ((fixedSubgroup F').subtype.comp Φ.toMonoidHom) = fixedSubgroup F' ⊓ V) :
    U.map ((fixedSubgroup F).subtype.comp (Φ.trans (fixedSubgroupCongr ψ hψ).symm).toMonoidHom) =
      fixedSubgroup F ⊓ V.comap (ψ : G →* G') := by
  refine Subgroup.map_injective (f := (ψ : G →* G')) ψ.injective ?_
  have h : (ψ : G →* G').comp ((fixedSubgroup F).subtype.comp
      (Φ.trans (fixedSubgroupCongr ψ hψ).symm).toMonoidHom) =
        (fixedSubgroup F').subtype.comp Φ.toMonoidHom := MonoidHom.ext fun x ↦
    (congrArg ψ (coe_fixedSubgroupCongr_symm_apply ψ hψ (Φ x))).trans (ψ.apply_symm_apply _)
  rw [Subgroup.map_map, h, hU, Subgroup.map_inf _ _ _ ψ.injective, map_fixedSubgroup_eq ψ hψ,
    Subgroup.map_comap_eq_self_of_surjective ψ.surjective]

end TauCeti
