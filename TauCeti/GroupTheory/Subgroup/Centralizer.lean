/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Actions
public import Mathlib.Algebra.Group.Subgroup.Pointwise
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Order.Minimal
import TauCeti.Algebra.Group.Center
import TauCeti.Algebra.Group.Subgroup.Prod

/-!
# Centralizers under group homomorphisms

A homomorphism `f : G →* G'` maps the centralizer `C_G(s)` of a subset `s` into the centralizer
`C_{G'}(f(s))`, hence into `C_{G'}(t)` for every `t ⊆ f(s)`. This file records the restriction of
`f` as a homomorphism `C_G(s) →* C_{G'}(t)`; the case `s = {u}`, `t = {f u}` gives a homomorphism
`C_G(u) →* C_{G'}(f u)`. An injective `f` pulls `C_{G'}(f(s))` back to `C_G(s)`, and an
isomorphism `e : G ≃* G'` maps `C_G(s)` onto `C_{G'}(e(s))`, so restricts to an isomorphism
`C_G(s) ≃* C_{G'}(e(s))`; for an inner automorphism this identifies the centralizers of conjugate
elements, `C_G(g⁻¹ x g) = g⁻¹ C_G(x) g`. In pointwise form, an automorphism `e` of `G` gives
`C_G(e • s) = e • C_G(s)`, so conjugate subsets have conjugate centralizers,
`C_G(gsg⁻¹) = g C_G(s) g⁻¹`. The centralizer of a generating set of `G` is the centre of `G`.
Consequently, conjugation on surjective homomorphisms into a centre-free group is free.

The file also records a minimality statement for centralizers in a finite subgroup: among the
subsets `s` of a set `E` whose centralizer `N ⊓ C_G(s)` in a nontrivial finite subgroup `N` is
nontrivial, one with the smallest centralizer has the property that every element of `E` either
centralizes `N ⊓ C_G(s)` or centralizes none of its nontrivial elements.

## Main definitions

* `MonoidHom.centralizerMap`: the restriction `C_G(s) →* C_{G'}(t)` of `f : G →* G'`, for
  `t ⊆ f(s)`.
* `MulEquiv.centralizerMap`: the restriction `C_G(s) ≃* C_{G'}(t)` of `e : G ≃* G'`, for
  `t = e(s)`.
* `Subgroup.centralizerBotEquiv`: the isomorphism `G ≃* C_G(1)`.
* `Subgroup.centerEquivOfMapSubtypeEq`: an isomorphism identifying `S ≤ G` with `Subgroup.center H`
  when `(Subgroup.center H).map H.subtype = S`.

## Main results

* `MonoidHom.inf_centralizer_range_le_center`: if `π ∘ ψ` is surjective, an element that commutes
  with the kernel of `π` and with the values of `ψ` is central.
* `Subgroup.centralizer_eq_center_of_closure_eq_top`: the centralizer of a generating set is the
  centre.
* `Subgroup.comap_centralizer_image_of_injective`: `f⁻¹(C_{G'}(f(s))) = C_G(s)` for injective `f`.
* `Subgroup.map_centralizer_inf_eq_of_disjoint`: if `ker f` is disjoint from `[N, M]` and `s ⊆ M`,
  then `f(C_N(s)) = C_{f(N)}(f(s))`.
* `Subgroup.map_mem_center_iff_of_disjoint`: if `f` is surjective and `ker f` is disjoint from
  `[N, G]`, then an element of `N` is central exactly when its image is.
* `Subgroup.map_center_subtype`: the centre of a subgroup `H ≤ G` embeds into `G` as
  `H ⊓ C_G(H)`.
* `Subgroup.centralizer_subgroupOf_of_le`: for `K ≤ H`, the centralizer of `K` in `H` is
  `C_G(K) ∩ H`.
* `Subgroup.centralizer_subgroupOf_eq_bot`: for `K ≤ H`, a trivial centralizer of `K` in `G`
  stays trivial in `H`.
* `Subgroup.centralizer_inf_ker_snd`: the elements of `G × 1` that centralize a subset of `G × G'`
  are those whose first component centralizes the first projection of the subset.
* `MulEquiv.map_centralizer`: a group isomorphism carries the centralizer of a set onto the
  centralizer of its image.
* `MulEquiv.centralizer_image_eq_map`: a description `C_G(f(s)) = f(C_K(s))` of a centralizer is
  carried along an isomorphism and a homomorphism intertwining `f` with another homomorphism.
* `Subgroup.centralizer_pointwise_smul`: `C_G(e • s) = e • C_G(s)` for an automorphism `e` of `G`.
* `Subgroup.exists_subset_forall_disjoint_inf_centralizer`: for a nontrivial finite subgroup `N`,
  some subset `s` of a given set `E` has a nontrivial centralizer `N ⊓ C_G(s)` such that every
  element of `E` centralizes all of it or no nontrivial element of it.
-/

public section

open Subgroup

namespace MonoidHom

variable {G G' : Type*} [Group G] [Group G']

/-- Conjugation by an element of a centre-free group fixes a surjective homomorphism only
for the identity element. -/
theorem conj_eq_self_iff_of_surjective {Γ : Type*} [MulOne Γ]
    (φ : Γ →* G') (hφ : Function.Surjective φ) (hZ : center G' = ⊥) (a : G') :
    (∀ γ, a * φ γ * a⁻¹ = φ γ) ↔ a = 1 := by
  constructor
  · intro h
    have ha : a ∈ center G' := by
      rw [mem_center_iff]
      intro g
      obtain ⟨γ, rfl⟩ := hφ g
      exact (mul_inv_eq_iff_eq_mul.mp (h γ)).symm
    simpa only [hZ, mem_bot] using ha
  · rintro rfl
    simp

/-- The restriction of `f : G →* G'` to a homomorphism `C_G(s) →* C_{G'}(t)` of centralizers, for
any subset `t` of the image `f(s)`. -/
@[to_additive /-- The restriction of `f : G →+ G'` to a homomorphism of centralizers
`C_G(s) →+ C_{G'}(t)`, for any subset `t` of the image `f(s)`. -/]
def centralizerMap (f : G →* G') {s : Set G} {t : Set G'} (h : t ⊆ f '' s) :
    centralizer s →* centralizer t :=
  (f.comp (centralizer s).subtype).codRestrict _ fun c =>
    centralizer_le h (map_centralizer_le_centralizer_image s f (mem_map_of_mem f c.property))

@[to_additive (attr := simp)]
theorem centralizerMap_apply_coe (f : G →* G') {s : Set G} {t : Set G'} (h : t ⊆ f '' s)
    (c : centralizer s) : (f.centralizerMap h c : G') = f c :=
  (rfl)

@[to_additive]
theorem centralizerMap_injective {f : G →* G'} (hf : Function.Injective f) {s : Set G}
    {t : Set G'} (h : t ⊆ f '' s) : Function.Injective (f.centralizerMap h) :=
  fun _ _ hc => Subtype.ext (hf (congrArg Subtype.val hc))

/-- If the composite of `ψ` with `π` is surjective, an element that commutes with the kernel of `π`
and with the values of `ψ` is central. -/
@[to_additive /-- If the composite of `ψ` with `π` is surjective, an element that commutes with the
kernel of `π` and with the values of `ψ` is central. -/]
theorem inf_centralizer_range_le_center {D L W : Type*} [MulOne D] [Group L]
    [MulOneClass W] (ψ : D →* L) (π : L →* W) {A : Subgroup L} (hA : A ≤ centralizer π.ker)
    (hπψ : Function.Surjective (π.comp ψ)) :
    A ⊓ centralizer (Set.range ψ) ≤ center L := by
  rintro a ⟨haA, haψ⟩
  refine mem_center_iff.mpr fun l ↦ ?_
  obtain ⟨d, hd⟩ := hπψ (π l)
  have hl : (ψ d)⁻¹ * l ∈ π.ker := by
    rw [mem_ker, map_mul, ← hd, coe_comp, Function.comp_apply, ← map_mul, inv_mul_cancel, map_one]
  have h := mem_centralizer_iff.mp (hA haA) _ hl
  rw [← mul_inv_cancel_left (ψ d) l, mul_assoc, h, ← mul_assoc,
    mem_centralizer_iff.mp haψ _ ⟨d, rfl⟩, mul_assoc]

end MonoidHom

namespace Subgroup

variable {G G' : Type*} [Group G] [Group G']

/-- The centralizer of a generating set is the centre. -/
@[to_additive /-- The centralizer of a generating set is the centre. -/]
theorem centralizer_eq_center_of_closure_eq_top {s : Set G} (hs : closure s = ⊤) :
    centralizer s = center G := by
  rw [← centralizer_closure, hs, coe_top, centralizer_univ]

/-- The isomorphism `G ≃* C_G(1)`: every element centralizes the trivial subgroup. -/
@[to_additive /-- The isomorphism `G ≃+ C_G(0)`: every element centralizes the trivial additive
subgroup. -/]
def centralizerBotEquiv : G ≃* centralizer ((⊥ : Subgroup G) : Set G) :=
  topEquiv.symm.trans (MulEquiv.subgroupCongr (by ext; simp [mem_centralizer_iff]))

-- `simp` rewrites `((⊥ : Subgroup G) : Set G)` to `{1}` in the type of `centralizerBotEquiv`.
-- So the left-hand sides of the next two lemmas are not in simp normal form, and they are not
-- marked `@[simp]`.
@[to_additive]
theorem coe_centralizerBotEquiv (g : G) : (centralizerBotEquiv g : G) = g :=
  (rfl)

@[to_additive]
theorem centralizerBotEquiv_symm_apply (c : centralizer ((⊥ : Subgroup G) : Set G)) :
    centralizerBotEquiv.symm c = c :=
  (rfl)

/-- An injective homomorphism `f : G →* G'` pulls the centralizer `C_{G'}(f(s))` back to
`C_G(s)`. -/
@[to_additive /-- An injective homomorphism `f : G →+ G'` pulls the centralizer `C_{G'}(f(s))`
back to `C_G(s)`. -/]
theorem comap_centralizer_image_of_injective {f : G →* G'} (hf : Function.Injective f)
    (s : Set G) : (centralizer (f '' s)).comap f = centralizer s := by
  ext g
  simp [mem_centralizer_iff, ← map_mul, hf.eq_iff]

section Map

open scoped commutatorElement

variable {f : G →* G'} {N M : Subgroup G}

/-- If the kernel of `f` is disjoint from `[N, M]`, then an element of `N` commutes with an element
of `M` exactly when their images commute. -/
theorem commute_map_iff_of_disjoint (h : Disjoint f.ker ⁅N, M⁆) {n m : G} (hn : n ∈ N)
    (hm : m ∈ M) : Commute (f n) (f m) ↔ Commute n m := by
  refine ⟨fun hnm ↦ ?_, fun hnm ↦ hnm.map f⟩
  rw [← commutatorElement_eq_one_iff_commute] at hnm ⊢
  exact disjoint_def.mp h (by rw [f.mem_ker, map_commutatorElement, hnm])
    (commutator_mem_commutator hn hm)

/-- If the kernel of `f` is disjoint from `[N, M]` and `s` is a subset of `M`, then `f` maps the
centralizer of `s` in `N` onto the centralizer of `f(s)` in `f(N)`. -/
theorem map_centralizer_inf_eq_of_disjoint {s : Set G} (hs : s ⊆ M) (h : Disjoint f.ker ⁅N, M⁆) :
    (centralizer s ⊓ N).map f = centralizer (f '' s) ⊓ N.map f := by
  refine le_antisymm ((map_inf_le _ _ f).trans
    (inf_le_inf_right _ (map_centralizer_le_centralizer_image s f))) ?_
  rintro _ ⟨hz, z, hzN, rfl⟩
  exact mem_map_of_mem f ⟨fun g hg ↦ ((commute_map_iff_of_disjoint h hzN (hs hg)).mp
    (hz _ (Set.mem_image_of_mem f hg)).symm).eq.symm, hzN⟩

/-- `Subgroup.map_centralizer_inf_eq_of_disjoint` for the centralizer of a subgroup `H` of `M`. -/
theorem map_centralizer_coe_inf_eq_of_disjoint {H : Subgroup G} (hH : H ≤ M)
    (h : Disjoint f.ker ⁅N, M⁆) :
    (centralizer (H : Set G) ⊓ N).map f = centralizer (H.map f : Set G') ⊓ N.map f := by
  rw [coe_map, map_centralizer_inf_eq_of_disjoint hH h]

/-- If `f` is surjective with kernel disjoint from `[N, G]`, then an element of `N` is central
exactly when its image is. -/
theorem map_mem_center_iff_of_disjoint (hf : Function.Surjective f) (h : Disjoint f.ker ⁅N, ⊤⁆)
    {z : G} (hz : z ∈ N) : f z ∈ center G' ↔ z ∈ center G := by
  rw [mem_center_iff, mem_center_iff, hf.forall]
  exact forall_congr' fun g ↦
    eq_comm.trans ((commute_map_iff_of_disjoint h hz (mem_top g)).trans eq_comm)

end Map

/-- The image of the centre of a subgroup `H ≤ G` under `H.subtype` is
`H ⊓ Subgroup.centralizer H`. -/
@[to_additive /-- The image of the centre of an additive subgroup `H ≤ G` under `H.subtype` is
`H ⊓ AddSubgroup.centralizer H`. -/]
theorem map_center_subtype (H : Subgroup G) :
    (Subgroup.center H).map H.subtype = H ⊓ centralizer (H : Set G) := by
  have him : H.subtype '' Set.univ = (H : Set G) := by
    rw [Set.image_univ, ← MonoidHom.coe_range, range_subtype]
  rw [← centralizer_univ, ← comap_centralizer_image_of_injective H.subtype_injective Set.univ, him,
    map_comap_eq, range_subtype]

/-- For `K ≤ H`, the centralizer of `K` inside `H` is the centralizer of `K` in `G`, viewed as a
subgroup of `H`. -/
@[to_additive /-- For `K ≤ H`, the centralizer of `K` inside `H` is the centralizer of `K` in `G`,
viewed as an additive subgroup of `H`. -/]
theorem centralizer_subgroupOf_of_le {K H : Subgroup G} (hK : K ≤ H) :
    centralizer (K.subgroupOf H : Set H) = (centralizer (K : Set G)).subgroupOf H := by
  rw [← comap_centralizer_image_of_injective H.subtype_injective, ← coe_map,
    map_subgroupOf_eq_of_le hK, comap_subtype]

/-- For `K ≤ H`, if `K` has trivial centralizer in `G`, then it has trivial centralizer in `H`. -/
@[to_additive /-- For `K ≤ H`, if `K` has trivial centralizer in `G`, then it has trivial
centralizer in `H`. -/]
theorem centralizer_subgroupOf_eq_bot {K H : Subgroup G} (hK : K ≤ H)
    (hC : centralizer (K : Set G) = ⊥) : centralizer (K.subgroupOf H : Set H) = ⊥ := by
  rw [centralizer_subgroupOf_of_le hK, hC, bot_subgroupOf]

/-- An element of the kernel `G × 1` of the second projection centralizes a subset `s` of `G × G'`
exactly when its first component centralizes the first projection of `s`. -/
@[to_additive /-- An element of the kernel `G × 0` of the second projection centralizes a subset `s`
of `G × G'` exactly when its first component centralizes the first projection of `s`. -/]
theorem centralizer_inf_ker_snd (s : Set (G × G')) :
    centralizer s ⊓ (MonoidHom.snd G G').ker = (centralizer (Prod.fst '' s)).prod ⊥ := by
  have h : centralizer s = (centralizer (Prod.fst '' s)).prod (centralizer (Prod.snd '' s)) :=
    SetLike.coe_injective (Set.centralizer_eq_prod_centralizer_image s)
  rw [h, MonoidHom.ker_snd, prod_inf_prod, inf_top_eq, inf_bot_eq]

/-- An isomorphism identifying a subgroup `S ≤ G` with `Subgroup.center H` when
`(Subgroup.center H).map H.subtype = S`. -/
@[to_additive /-- An isomorphism identifying an additive subgroup `S ≤ G` with
`AddSubgroup.center H` when `(AddSubgroup.center H).map H.subtype = S`. -/]
noncomputable def centerEquivOfMapSubtypeEq {H S : Subgroup G}
    (h : (Subgroup.center H).map H.subtype = S) : S ≃* Subgroup.center H :=
  (MulEquiv.subgroupCongr h.symm).trans
    ((Subgroup.center H).equivMapOfInjective H.subtype H.subtype_injective).symm

/-- Coercing `centerEquivOfMapSubtypeEq h x` from `Subgroup.center H` via `H` to `G` recovers
`(x : G)`. -/
@[to_additive (attr := simp) /-- Coercing `centerEquivOfMapSubtypeEq h x` from
`AddSubgroup.center H` via `H` to `G` recovers `(x : G)`. -/]
theorem coe_centerEquivOfMapSubtypeEq {H S : Subgroup G}
    (h : (Subgroup.center H).map H.subtype = S) (x : S) :
    ((centerEquivOfMapSubtypeEq h x : H) : G) = x := by
  rw [centerEquivOfMapSubtypeEq, MulEquiv.trans_apply, ← coe_subtype,
    ← (Subgroup.center H).coe_equivMapOfInjective_apply H.subtype H.subtype_injective,
    MulEquiv.apply_symm_apply, MulEquiv.subgroupCongr_apply]

/-- Coercing `(centerEquivOfMapSubtypeEq h).symm x` to `G` recovers `((x : H) : G)`. -/
@[to_additive (attr := simp) /-- Coercing `(centerEquivOfMapSubtypeEq h).symm x` to `G` recovers
`((x : H) : G)`. -/]
theorem coe_centerEquivOfMapSubtypeEq_symm {H S : Subgroup G}
    (h : (Subgroup.center H).map H.subtype = S) (x : Subgroup.center H) :
    ((centerEquivOfMapSubtypeEq h).symm x : G) = (x : H) := by
  simp [centerEquivOfMapSubtypeEq]

/-- Applying `(centerEquivOfMapSubtypeEq h).symm` to an explicit central element of `H` gives the
corresponding element of `S`. -/
@[to_additive (attr := simp) /-- Applying `(centerEquivOfMapSubtypeEq h).symm` to an explicit
central element of `H` gives the corresponding element of `S`. -/]
theorem centerEquivOfMapSubtypeEq_symm_mk {H S : Subgroup G}
    (h : (Subgroup.center H).map H.subtype = S) {a : G} (ha : a ∈ H)
    (hc : (⟨a, ha⟩ : H) ∈ Subgroup.center H) :
    (centerEquivOfMapSubtypeEq h).symm ⟨⟨a, ha⟩, hc⟩ =
      ⟨a, h ▸ mem_map_of_mem H.subtype hc⟩ :=
  Subtype.ext (by simp)

end Subgroup

namespace MulEquiv

variable {G G' : Type*} [Group G] [Group G']

/-- A group isomorphism carries the centralizer of a set onto the centralizer of its image. -/
@[to_additive /-- An additive group isomorphism carries the centralizer of a set onto the
centralizer of its image. -/]
theorem map_centralizer (e : G ≃* G') (s : Set G) :
    (centralizer s).map (e : G →* G') = centralizer (e '' s) := by
  ext y
  rw [← toMonoidHom_eq_coe, mem_map_equiv, mem_centralizer_iff, mem_centralizer_iff,
    Set.forall_mem_image]
  exact forall₂_congr fun x _ ↦ by rw [← e.injective.eq_iff, map_mul, map_mul, apply_symm_apply]

/-- The restriction of `e : G ≃* G'` to an isomorphism `C_G(s) ≃* C_{G'}(t)` of centralizers, for
`t` the image `e(s)`. -/
@[to_additive /-- The restriction of `e : G ≃+ G'` to an isomorphism of centralizers
`C_G(s) ≃+ C_{G'}(t)`, for `t` the image `e(s)`. -/]
def centralizerMap (e : G ≃* G') {s : Set G} {t : Set G'} (h : e '' s = t) :
    centralizer s ≃* centralizer t :=
  (e.subgroupMap _).trans (.subgroupCongr (h ▸ e.map_centralizer s))

@[to_additive (attr := simp)]
theorem centralizerMap_apply_coe (e : G ≃* G') {s : Set G} {t : Set G'} (h : e '' s = t)
    (c : centralizer s) : (e.centralizerMap h c : G') = e c :=
  (rfl)

@[to_additive (attr := simp)]
theorem centralizerMap_symm_apply_coe (e : G ≃* G') {s : Set G} {t : Set G'} (h : e '' s = t)
    (c : centralizer t) : ((e.centralizerMap h).symm c : G) = e.symm c :=
  (rfl)

/-- Let `f : K →* G` and `f' : K' →* G'` be intertwined by an isomorphism `e : G ≃* G'` and a
homomorphism `e₁ : K →* K'`, that is `e ∘ f = f' ∘ e₁`. If the centralizer of the image `f(s)` of a
set `s` is the image under `f` of the centralizer of `s`, then the centralizer of `f'(e₁(s))` is the
image under `f'` of the centralizer of `e₁(s)`. -/
@[to_additive /-- Let `f : K →+ G` and `f' : K' →+ G'` be intertwined by an isomorphism
`e : G ≃+ G'` and a homomorphism `e₁ : K →+ K'`, that is `e ∘ f = f' ∘ e₁`. If the centralizer of
the image `f(s)` of a set `s` is the image under `f` of the centralizer of `s`, then the centralizer
of `f'(e₁(s))` is the image under `f'` of the centralizer of `e₁(s)`. -/]
theorem centralizer_image_eq_map {K K' : Type*} [Group K] [Group K'] (e : G ≃* G')
    (e₁ : K →* K') {f : K →* G} {f' : K' →* G'} (hf : ∀ k, e (f k) = f' (e₁ k)) {s : Set K}
    (h : centralizer (f '' s) = (centralizer s).map f) :
    centralizer (f' '' (e₁ '' s)) = (centralizer (e₁ '' s)).map f' := by
  have hs : f' '' (e₁ '' s) = e '' (f '' s) := by simp only [Set.image_image, hf]
  have hf' : (e : G →* G').comp f = f'.comp e₁ := MonoidHom.ext hf
  refine le_antisymm ?_ (map_centralizer_le_centralizer_image _ f')
  rw [hs, ← e.map_centralizer, h, map_map, hf', ← map_map]
  exact map_mono (map_centralizer_le_centralizer_image s e₁)

end MulEquiv

namespace Subgroup

open scoped Pointwise

variable {G : Type*} [Group G]

/-- An automorphism `e` of `G` carries the centralizer of `s` onto the centralizer of `e • s`,
`C_G(e • s) = e • C_G(s)`; for `e = MulAut.conj g` this is `C_G(gsg⁻¹) = g C_G(s) g⁻¹`. -/
theorem centralizer_pointwise_smul (e : MulAut G) (s : Set G) :
    centralizer (e • s) = e • centralizer s := by
  rw [← Set.image_smul]
  exact (e.map_centralizer s).symm

/-- Let `N` be a nontrivial finite subgroup of a group and `E` a set of elements of the group.
Some subset `s` of `E` has a nontrivial centralizer `N ⊓ centralizer s` in `N` such that every
element of `E` either centralizes `N ⊓ centralizer s` or centralizes none of its nontrivial
elements. Any `s` for which `N ⊓ centralizer s` is nontrivial with as few elements as possible
has this property. -/
@[to_additive /-- Let `N` be a nontrivial finite additive subgroup of an additive group and `E` a
set of elements of the group. Some subset `s` of `E` has a nontrivial centralizer
`N ⊓ centralizer s` in `N` such that every element of `E` either centralizes `N ⊓ centralizer s`
or centralizes none of its nontrivial elements. Any `s` for which `N ⊓ centralizer s` is
nontrivial with as few elements as possible has this property. -/]
theorem exists_subset_forall_disjoint_inf_centralizer {N : Subgroup G} [Finite N] (E : Set G)
    (hN : N ≠ ⊥) :
    ∃ s ⊆ E, ¬Disjoint N (centralizer s) ∧ ∀ c ∈ E,
      c ∉ centralizer ((N ⊓ centralizer s : Subgroup G) : Set G) →
        Disjoint (N ⊓ centralizer s) (centralizer {c}) := by
  obtain ⟨s, hs⟩ := exists_minimalFor_of_wellFoundedLT
    (fun s : Set G ↦ s ⊆ E ∧ ¬Disjoint N (centralizer s))
    (fun s ↦ Nat.card ↥(N ⊓ centralizer s)) ⟨∅, Set.empty_subset _, by
      rwa [centralizer_eq_top_iff_subset.mpr (Set.empty_subset _), disjoint_top]⟩
  refine ⟨s, hs.prop.1, hs.prop.2, fun c hc hcC ↦ ?_⟩
  have : Finite ↥(N ⊓ centralizer s) :=
    Finite.of_injective _ (inclusion_injective (inf_le_left : N ⊓ centralizer s ≤ N))
  -- Otherwise the centralizer of `insert c s` in `N` is nontrivial, hence all of `N ⊓ C(s)`.
  by_contra hdis
  have hdis' : ¬Disjoint N (centralizer (insert c s)) := fun h ↦
    hdis (disjoint_def.mpr fun hn hnc ↦ disjoint_def.mp h hn.1 (mem_centralizer_iff.mpr
      (Set.forall_mem_insert.mpr ⟨mem_centralizer_iff.mp hnc c rfl,
        mem_centralizer_iff.mp hn.2⟩)))
  have heq := eq_of_le_of_card_ge
    (inf_le_inf_left N (centralizer_le (Set.subset_insert c s)))
    (hs.le ⟨Set.insert_subset hc hs.prop.1, hdis'⟩)
  refine hcC (mem_centralizer_iff.mpr fun y hy ↦ ?_)
  have hy' : y ∈ N ⊓ centralizer (insert c s) := heq ▸ hy
  exact (mem_centralizer_iff.mp hy'.2 c (Set.mem_insert c s)).symm

variable {γ : G}

/-- An element centralizes `γ` exactly when conjugation by it fixes `γ`. -/
theorem mem_centralizer_singleton_iff_mul_mul_inv_eq {g : G} :
    g ∈ centralizer {γ} ↔ g * γ * g⁻¹ = γ := by
  rw [mem_centralizer_singleton_iff, commute_iff_eq, mul_inv_eq_iff_eq_mul]

/-- Conjugating a subgroup centralizing `γ` gives a subgroup centralizing the conjugate of `γ`. -/
theorem map_conj_le_centralizer {H : Subgroup G} (hH : H ≤ centralizer {γ}) (y : G) :
    H.map (MulAut.conj y).toMonoidHom ≤ centralizer {y * γ * y⁻¹} := by
  refine (map_mono hH).trans ?_
  simpa using map_centralizer_le_centralizer_image {γ} (MulAut.conj y).toMonoidHom

/-- Left translation by a member of a subgroup centralizing `γ` preserves `x⁻¹ γ x`. -/
theorem conj_smul_eq_of_le_centralizer {H : Subgroup G} (hH : H ≤ centralizer {γ})
    (h : H) (x : G) : (h • x)⁻¹ * γ * (h • x) = x⁻¹ * γ * x := by
  calc
    _ = x⁻¹ * ((h : G)⁻¹ * γ * h) * x := by simp [Subgroup.smul_def, mul_assoc]
    _ = _ := by rw [(mem_centralizer_singleton_iff.mp (hH h.property)).inv_mul_cancel]

/-- The product `x * y` centralizes `γ` exactly when conjugation by `x⁻¹` and `y` agree on `γ`. -/
theorem mul_mem_centralizer_singleton_iff {x y : G} :
    x * y ∈ centralizer {γ} ↔ x⁻¹ * γ * x = y * γ * y⁻¹ := by
  rw [mem_centralizer_singleton_iff, commute_iff_eq, eq_mul_inv_iff_mul_eq]
  simp only [mul_assoc, inv_mul_eq_iff_eq_mul]
  exact eq_comm

end Subgroup
