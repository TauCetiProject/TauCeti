/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.Tactic.Group

/-!
# Maps of subgroups

Lemmas on how homomorphisms act on subgroups: the centre and kernels of surjections, the
derived subgroup transported along isomorphisms, conjugation and images of subgroups, coset
spaces and quotient maps, subgroup closure, and the action of a subgroup through a scalar
action of `G`.

An isomorphism carrying a subgroup `A` onto a subgroup `B` restricts to an isomorphism `↥A ≃* ↥B`,
and carries the coset space `G ⧸ A` bijectively onto `H ⧸ B`.
That restriction is `TauCeti.Subgroup.congrOfMapEq`, and every subgroup a construction transports
along an isomorphism — here the derived subgroup, elsewhere the fixed subgroup of an endomorphism —
uses it rather than repeating the composition of `MulEquiv.subgroupMap` with
`MulEquiv.subgroupCongr`.

## Main definitions

* `TauCeti.Subgroup.congrOfMapEq`: the isomorphism of subgroups restricted from an isomorphism of
  groups carrying the one onto the other.
* `MulEquiv.kerEquivOfComp`, `AddEquiv.kerEquivOfComp`: the corresponding kernel equivalences
  for the vertical maps of a commuting square.
* `MulEquiv.commutatorCongr`: its instance for the derived subgroup.
* `MonoidHom.subgroupCongr`: a homomorphism of subgroups transported along equalities of its
  domain and codomain, for reading a construction through two presentations of the subgroups it
  connects.
* `TauCeti.QuotientGroup.congrOfMapEq`: its coset-space companion — an isomorphism carrying `A`
  onto `B` gives a bijection `G ⧸ A ≃ H ⧸ B`. Neither subgroup need be normal, which is what
  distinguishes it from Mathlib's `QuotientGroup.congr`.
* `TauCeti.QuotientGroup.mapComap`, `TauCeti.QuotientAddGroup.mapComap`: the coset-space map
  `G ⧸ ψ⁻¹(B) → H ⧸ B`, `[g] ↦ [ψ g]`, along a homomorphism `ψ`; neither subgroup need be normal.
* `TauCeti.QuotientGroup.congrComapOfSurjectiveMk`,
  `TauCeti.QuotientAddGroup.congrComapOfSurjectiveMk`: a homomorphism `ψ` meeting every coset of
  `B` gives a bijection `G ⧸ ψ⁻¹(B) ≃ H ⧸ B`, namely `mapComap`.
* `TauCeti.QuotientGroup.congrOfSurjectiveOfKerLe`: coset spaces transport along a surjection
  whose kernel lies in the subgroup.
* `MonoidHom.subgroupOrderEmbedding`: the order embedding of subgroup lattices induced by an
  injective group homomorphism.
* `MonoidHom.subgroupComapOrderIsoOfSurjective`: the correspondence theorem, the order isomorphism
  from the subgroups of the codomain of a surjective group homomorphism to the subgroups of its
  domain containing the kernel.

## Main results

* `MonoidHom.center_le_ker`: the centre lies in the kernel of a surjection onto a
  centreless group.
* `Subgroup.map_inf_comap`, `AddSubgroup.map_inf_comap`: the image of `H ⊓ f⁻¹(K)` is
  `f(H) ⊓ K`.
* `Subgroup.subgroupOf_map_subgroupMap_of_ker_le`,
  `AddSubgroup.addSubgroupOf_map_addSubgroupMap_of_ker_le`: for `ker f ≤ A`, the image of
  `B ∩ A` in `f(A)` is `f(B) ∩ f(A)`.
* `Subgroup.mem_normalCore_iff`, `AddSubgroup.mem_normalCore_iff`: an element lies in the normal
  core of `H` if and only if all its conjugates lie in `H`.
* `Subgroup.center_inf_le_normalCore`: the central elements of `H` lie in its normal core.
* `Subgroup.sup_map_eq_of_comap_sup_eq`, `AddSubgroup.sup_map_eq_of_comap_sup_eq`: subgroups with
  the same join with `f⁻¹(V)` have images with the same join with `V`.
* `Subgroup.map_equiv_eq_of_forall_mem_iff`, `AddSubgroup.map_equiv_eq_of_forall_mem_iff`: an
  isomorphism `e` with `e x ∈ B ↔ x ∈ A` carries `A` onto `B`.
* `Subgroup.eq_bot_iff_eq_bot_of_forall_mem_iff`, `AddSubgroup.eq_bot_iff_eq_bot_of_forall_mem_iff`:
  an isomorphism `↥A ≃* ↥B` that matches `L ≤ A` with `L' ≤ B` matches their triviality.
* `Subgroup.normalCore_comap_of_forall_exists_mul_eq`: the normal core of `f⁻¹(B)` is the preimage
  of the normal core of `B` when every element is `f x * b` with `b` in the normalizer of `B`.
* `Subgroup.normalCore_inf_eq_bot_of_disjoint_map_conj`,
  `AddSubgroup.normalCore_inf_eq_bot_of_disjoint_map_addConj`: if `U` is disjoint from a
  `w`-conjugate of `B`, then the normal core of `B` meets `U` trivially.
* `Subgroup.exists_inclusion_eq_and_inclusion_eq`,
  `AddSubgroup.exists_inclusion_eq_and_inclusion_eq`: elements of `K` and `H` with the same image
  in `G` come from one element of `H ⊓ K`.
* `Subgroup.mul_mul_injective_of_disjoint`: the coordinates `u n b` are unique when `U`
  meets `n B n⁻¹` trivially.
* `Subgroup.map_conj_map_conj`: successive conjugations of a subgroup compose to one
  conjugation.
* `Subgroup.le_map_conj_of_forall_coe_eq`: `V` lies in `gUg⁻¹` when a map `V → U` sends each `v`
  to `g⁻¹ v g`.
* `Subgroup.map_map_conj`: the image of a conjugate subgroup is the conjugate of the image.
* `Subgroup.comap_map_conj`: the preimage of a conjugate subgroup is the conjugate of the
  preimage.
* `Subgroup.mem_normalizer_iff_comap_conj_eq`: `g` normalizes `R` if and only if the preimage of
  `R` under conjugation by `g` is `R`.
* `Subgroup.normal_subgroupOf_map_range`, `AddSubgroup.normal_addSubgroupOf_map_range`: the image
  of a normal subgroup is normal in the range of the homomorphism.
* `Subgroup.map_quotientGroupMap_map_mk'`: taking images in quotients commutes with the maps
  induced on quotients.
* `QuotientGroup.map_mk'_eq_top`, `QuotientAddGroup.map_mk'_eq_top`: the image of `K` in `G ⧸ N`
  is everything exactly when `N ⊔ K = ⊤`.
* `TauCeti.QuotientGroup.injective_mapComap`, `TauCeti.QuotientAddGroup.injective_mapComap`,
  `TauCeti.QuotientGroup.surjective_mapComap_iff`,
  `TauCeti.QuotientAddGroup.surjective_mapComap_iff`: the coset-space map is injective, and
  surjective exactly when `ψ` meets every coset of `B`.
* `MonoidHom.subgroupCongr_injective`: transport along equalities of the domain and codomain
  preserves injectivity.
* `Subgroup.subtype_comp_subgroupOfEquivOfLe`, `TauCeti.Subgroup.subtype_comp_congrOfMapEq`: the
  isomorphisms `subgroupOfEquivOfLe` and `congrOfMapEq` commute with the inclusions of subgroups.
* `Subgroup.inf_subgroupOf`, `AddSubgroup.inf_addSubgroupOf`: taking the preimage in `L` commutes
  with intersections.
* `Subgroup.subgroupOf_smul_eq`: the actions of `V` and of `V.subgroupOf U` through a scalar
  action of `G` agree on elements with the same image in `G`.
* `MonoidHom.subgroupMap_smul`: the image in `H.map f` of an element `h` of `H` acts as `f h`.
* `MonoidHom.closure_preimage_eq_of_injective`, `AddMonoidHom.closure_preimage_eq_of_injective`:
  taking subgroup closure commutes with preimage under an injective homomorphism when the
  generating set lies in its range.
* `MonoidHom.map_eq_of_map_le_of_map_le_map_pow` and
  `AddMonoidHom.map_eq_of_map_le_of_map_le_map_nsmul`: homomorphisms inverse up to `n` identify
  subgroup images when the target subgroup has no nontrivial `n`-torsion.
-/

public section

namespace TauCeti

/-- If transition homomorphisms commute with the projections and carry each subgroup into
the subgroup at every lower index, the pullbacks along the projections form an antitone family. -/
theorem antitone_comap_of_map_le {ι G : Type*} [Preorder ι] [Group G] {Gᵢ : ι → Type*}
    [∀ i, Group (Gᵢ i)] (p : ∀ i, G →* Gᵢ i) (r : ∀ ⦃i j⦄, i ≤ j → Gᵢ j →* Gᵢ i)
    (H : ∀ i, Subgroup (Gᵢ i))
    (hcomp : ∀ ⦃i j⦄ (hij : i ≤ j), (r hij).comp (p j) = p i)
    (hH : ∀ ⦃i j⦄ (hij : i ≤ j), (H j).map (r hij) ≤ H i) :
    Antitone (fun i ↦ (H i).comap (p i)) := by
  intro i j hij
  dsimp only
  rw [← hcomp hij, ← Subgroup.comap_comap]
  exact Subgroup.comap_mono (Subgroup.map_le_iff_le_comap.mp (hH hij))

variable {G H : Type*} [Group G] [Group H]

/-- An injective group homomorphism embeds the subgroup lattice of its domain into that of its
codomain by taking images. -/
def _root_.MonoidHom.subgroupOrderEmbedding (f : G →* H) (hf : Function.Injective f) :
    Subgroup G ↪o Subgroup H :=
  OrderEmbedding.ofMapLEIff (Subgroup.map f)
    (fun _ _ ↦ Subgroup.map_le_map_iff_of_injective hf)

/-- The subgroup order embedding induced by an injective homomorphism takes subgroup images. -/
@[simp]
theorem _root_.MonoidHom.subgroupOrderEmbedding_apply (f : G →* H)
    (hf : Function.Injective f) (K : Subgroup G) :
    f.subgroupOrderEmbedding hf K = K.map f := by
  rfl

/-- The correspondence theorem for a surjective group homomorphism `f : G →* H`: taking preimages
identifies the subgroups of `H` with the subgroups of `G` containing the kernel of `f`. The inverse
takes images. Mathlib's `QuotientGroup.comapMk'OrderIso` is the case of a quotient map. -/
def _root_.MonoidHom.subgroupComapOrderIsoOfSurjective (f : G →* H)
    (hf : Function.Surjective f) : Subgroup H ≃o Set.Ici f.ker where
  toFun K := ⟨K.comap f, f.ker_le_comap K⟩
  invFun L := L.val.map f
  left_inv := Subgroup.map_comap_eq_self_of_surjective hf
  right_inv L := Subtype.ext (Subgroup.comap_map_eq_self L.property)
  map_rel_iff' := Subgroup.comap_le_comap_of_surjective hf

/-- The correspondence along a surjective homomorphism takes preimages. -/
@[simp]
theorem _root_.MonoidHom.coe_subgroupComapOrderIsoOfSurjective_apply (f : G →* H)
    (hf : Function.Surjective f) (K : Subgroup H) :
    (f.subgroupComapOrderIsoOfSurjective hf K : Subgroup G) = K.comap f :=
  (rfl)

/-- The inverse of the correspondence along a surjective homomorphism takes images. -/
@[simp]
theorem _root_.MonoidHom.subgroupComapOrderIsoOfSurjective_symm_apply (f : G →* H)
    (hf : Function.Surjective f) (L : Set.Ici f.ker) :
    (f.subgroupComapOrderIsoOfSurjective hf).symm L = L.val.map f :=
  (rfl)

/-- The descending chain condition on subgroups passes along an injective homomorphism from its
codomain to its domain. -/
theorem _root_.MonoidHom.wellFoundedLT_subgroup [WellFoundedLT (Subgroup H)] (f : G →* H)
    (hf : Function.Injective f) : WellFoundedLT (Subgroup G) :=
  (f.subgroupOrderEmbedding hf).wellFoundedLT

/-- The ascending chain condition on subgroups passes along an injective homomorphism from its
codomain to its domain. -/
theorem _root_.MonoidHom.wellFoundedGT_subgroup [WellFoundedGT (Subgroup H)] (f : G →* H)
    (hf : Function.Injective f) : WellFoundedGT (Subgroup G) :=
  (f.subgroupOrderEmbedding hf).wellFoundedGT

/-- The centre of a group lies in the kernel of every surjection onto a centreless group.

Mathlib's `Subgroup.map_center_le_center` bounds the image of the centre under any surjection by
`Subgroup.center H`; this lemma is the special case where that bound is `⊥`. -/
theorem _root_.MonoidHom.center_le_ker (f : G →* H) (hf : Function.Surjective f)
    (hH : Subgroup.center H = ⊥) : Subgroup.center G ≤ f.ker :=
  (Subgroup.map_eq_bot_iff _).mp <| le_bot_iff.mp <| hH ▸ Subgroup.map_center_le_center hf

/-- Along `A ≤ B`, the identification `Subgroup.subgroupOfEquivOfLe` of `A.subgroupOf B` with `A`
commutes with the inclusions into `G`. This is the homomorphism form of Mathlib's pointwise
`Subgroup.subgroupOfEquivOfLe_apply_coe`. -/
@[simp]
theorem _root_.Subgroup.subtype_comp_subgroupOfEquivOfLe {A B : Subgroup G} (h : A ≤ B) :
    A.subtype.comp (Subgroup.subgroupOfEquivOfLe h : A.subgroupOf B →* A) =
      B.subtype.comp (A.subgroupOf B).subtype :=
  MonoidHom.ext <| Subgroup.subgroupOfEquivOfLe_apply_coe h

/-- Taking the preimage in `L` commutes with intersections: `(H ⊓ K).subgroupOf L` is
`H.subgroupOf L ⊓ K.subgroupOf L`. -/
@[to_additive /-- Taking the preimage in `L` commutes with intersections:
`(H ⊓ K).addSubgroupOf L` is `H.addSubgroupOf L ⊓ K.addSubgroupOf L`. -/]
theorem _root_.Subgroup.inf_subgroupOf (H K L : Subgroup G) :
    (H ⊓ K).subgroupOf L = H.subgroupOf L ⊓ K.subgroupOf L := by
  ext
  simp [Subgroup.mem_subgroupOf]

/-- The actions of a subgroup `V` of `G` and of the subgroup `V.subgroupOf U` of `U` (the preimage
of `V` in `U`) on a type with a scalar action of `G` agree on elements with the same image in `G`:
both are restrictions of the action of `G`. When `V ≤ U`, so that `V.subgroupOf U` is a copy of
`V`, this is the compatibility of actions under which `TauCeti.DiscreteCoind.transIso` identifies
`Coind_U^G (Coind_{V ⊓ U}^U M)` with `Coind_V^G M`. The lemma itself holds for all `U` and `V`. -/
theorem _root_.Subgroup.subgroupOf_smul_eq (U V : Subgroup G)
    (M : Type*) [SMul G M] (v : V.subgroupOf U) (w : V) (a : M)
    (h : ((v : U) : G) = (w : G)) : w • a = v • a := by
  -- The two subgroup actions are restrictions of the ambient `G`-action; expose their values.
  change (w : G) • a = ((v : U) : G) • a
  exact congrArg (· • a) h.symm

/-- Taking subgroup closure commutes with preimage under an injective homomorphism when the
generating set lies in its range. In particular, this applies to the inclusion of a subgroup
containing the generating set. Mathlib's `MonoidHom.closure_preimage_le` is the inequality that
holds for every homomorphism and every set. -/
@[to_additive /-- Taking additive subgroup closure commutes with preimage under an injective
homomorphism when the generating set lies in its range. In particular, this applies to the
inclusion of an additive subgroup containing the generating set. Mathlib's
`AddMonoidHom.closure_preimage_le` is the inequality that holds for every homomorphism and every
set. -/]
theorem _root_.MonoidHom.closure_preimage_eq_of_injective (f : G →* H)
    (hf : Function.Injective f) {s : Set H} (hs : s ⊆ Set.range f) :
    Subgroup.closure (f ⁻¹' s) = (Subgroup.closure s).comap f := by
  rw [← Subgroup.comap_map_eq_self_of_injective hf (Subgroup.closure _),
    MonoidHom.map_closure, Set.image_preimage_eq_of_subset hs]

/-! ## Restricting an isomorphism to a subgroup -/

variable {K : Type*} [Group K]

/-- An isomorphism `e` carries `A` onto `B` when `e x ∈ B ↔ x ∈ A` for every `x`: `A` is then the
preimage of `B` under `e`. -/
@[to_additive /-- An additive isomorphism `e` carries `A` onto `B` when `e x ∈ B ↔ x ∈ A` for
every `x`: `A` is then the preimage of `B` under `e`. -/]
theorem _root_.Subgroup.map_equiv_eq_of_forall_mem_iff (e : G ≃* H) {A : Subgroup G}
    {B : Subgroup H} (h : ∀ x, e x ∈ B ↔ x ∈ A) : A.map (e : G →* H) = B := by
  ext y
  exact Subgroup.mem_map_equiv.trans (by rw [← h, e.apply_symm_apply])

/-- Let `e : ↥A ≃* ↥B` be an isomorphism of subgroups, and let `L ≤ A` and `L' ≤ B` be subgroups
with `e x ∈ L' ↔ x ∈ L` for every `x`. Then `L` is trivial exactly when `L'` is trivial. -/
@[to_additive /-- Let `e : ↥A ≃+ ↥B` be an isomorphism of additive subgroups, and let `L ≤ A` and
`L' ≤ B` be additive subgroups with `e x ∈ L' ↔ x ∈ L` for every `x`. Then `L` is trivial exactly
when `L'` is trivial. -/]
theorem _root_.Subgroup.eq_bot_iff_eq_bot_of_forall_mem_iff {A : Subgroup G} {B : Subgroup H}
    (e : A ≃* B) {L : Subgroup G} {L' : Subgroup H} (hL : L ≤ A) (hL' : L' ≤ B)
    (h : ∀ x : A, (e x : H) ∈ L' ↔ (x : G) ∈ L) : L = ⊥ ↔ L' = ⊥ := by
  have hmap : (L.subgroupOf A).map (e : A →* B) = L'.subgroupOf B :=
    Subgroup.map_equiv_eq_of_forall_mem_iff e fun x ↦ by
      rw [Subgroup.mem_subgroupOf, Subgroup.mem_subgroupOf]
      exact h x
  have hbot := Subgroup.map_eq_bot_iff_of_injective (L.subgroupOf A) (f := (e : A →* B))
    e.injective
  rw [hmap] at hbot
  simpa [Subgroup.subgroupOf_eq_bot, disjoint_iff, inf_eq_left.2 hL, inf_eq_left.2 hL'] using
    hbot.symm

/-- The isomorphism of subgroups restricted from an isomorphism of groups carrying the one onto the
other. -/
@[to_additive AddSubgroup.congrOfMapEq
  /-- Restrict an isomorphism of additive groups to subgroups it carries onto each other. -/]
def Subgroup.congrOfMapEq (e : G ≃* H) {A : Subgroup G} {B : Subgroup H}
    (h : A.map (e : G →* H) = B) : ↥A ≃* ↥B :=
  (e.subgroupMap A).trans (MulEquiv.subgroupCongr h)

@[to_additive (attr := simp) AddSubgroup.coe_congrOfMapEq_apply]
theorem Subgroup.coe_congrOfMapEq_apply (e : G ≃* H) {A : Subgroup G} {B : Subgroup H}
    (h : A.map (e : G →* H) = B) (x : ↥A) : (Subgroup.congrOfMapEq e h x : H) = e (x : G) := by
  simp only [Subgroup.congrOfMapEq, MulEquiv.trans_apply, MulEquiv.subgroupCongr_apply,
    MulEquiv.coe_subgroupMap_apply]

@[to_additive (attr := simp) AddSubgroup.coe_congrOfMapEq_symm_apply]
theorem Subgroup.coe_congrOfMapEq_symm_apply (e : G ≃* H) {A : Subgroup G} {B : Subgroup H}
    (h : A.map (e : G →* H) = B) (y : ↥B) :
    ((Subgroup.congrOfMapEq e h).symm y : G) = e.symm (y : H) := by
  simp only [Subgroup.congrOfMapEq, MulEquiv.symm_trans_apply, MulEquiv.subgroupCongr_symm_apply,
    MulEquiv.subgroupMap_symm_apply]

/-- The identity isomorphism restricts to the identity of a subgroup. The map equality is always
true, so it is supplied by `Subgroup.map_id` rather than taken as an argument. -/
@[to_additive (attr := simp) AddSubgroup.congrOfMapEq_refl]
theorem Subgroup.congrOfMapEq_refl {A : Subgroup G} :
    Subgroup.congrOfMapEq (MulEquiv.refl G) (_root_.Subgroup.map_id A) = MulEquiv.refl ↥A :=
  MulEquiv.ext fun x =>
    Subtype.ext (Subgroup.coe_congrOfMapEq_apply (MulEquiv.refl G) _ x)

@[to_additive (attr := simp) AddSubgroup.congrOfMapEq_trans]
theorem Subgroup.congrOfMapEq_trans (e : G ≃* H) {A : Subgroup G} {B : Subgroup H}
    (h : A.map (e : G →* H) = B) (f : H ≃* K) {C : Subgroup K}
    (h' : B.map (f : H →* K) = C) :
    (Subgroup.congrOfMapEq e h).trans (Subgroup.congrOfMapEq f h') =
      Subgroup.congrOfMapEq (e.trans f)
        (by rw [MulEquiv.toMonoidHom_trans, ← _root_.Subgroup.map_map, h, h']) :=
  MulEquiv.ext fun _ => Subtype.ext (by simp)

/-- Restricting an isomorphism to subgroups commutes with the inclusions of the subgroups. This is
the homomorphism form of the pointwise `Subgroup.coe_congrOfMapEq_apply`. -/
@[to_additive (attr := simp) AddSubgroup.subtype_comp_congrOfMapEq]
theorem Subgroup.subtype_comp_congrOfMapEq (e : G ≃* H) {A : Subgroup G} {B : Subgroup H}
    (h : A.map (e : G →* H) = B) :
    B.subtype.comp (Subgroup.congrOfMapEq e h : A →* B) = (e : G →* H).comp A.subtype :=
  MonoidHom.ext <| Subgroup.coe_congrOfMapEq_apply e h

-- Not `@[simp]`: with this in the simp set, `Subgroup.coe_congrOfMapEq_symm_apply` above is
-- provable by `simp`, which the `simpNF` linter rejects.
@[to_additive AddSubgroup.congrOfMapEq_symm]
theorem Subgroup.congrOfMapEq_symm (e : G ≃* H) {A : Subgroup G} {B : Subgroup H}
    (h : A.map (e : G →* H) = B) :
    (Subgroup.congrOfMapEq e h).symm =
      Subgroup.congrOfMapEq e.symm ((_root_.Subgroup.map_symm_eq_iff_map_eq A).mpr h) :=
  MulEquiv.ext fun _ => Subtype.ext (by simp)

section KernelEquiv

variable {A A' B B' : Type*} [Group A] [Group A'] [MulOneClass B] [MulOneClass B']

/-- A commuting square of group homomorphisms with horizontal equivalences induces
an equivalence between the kernels of the vertical maps. -/
@[nospecialize, to_additive
  /-- A commuting square of additive group homomorphisms with horizontal equivalences induces
  an equivalence between the kernels of the vertical maps. -/]
def _root_.MulEquiv.kerEquivOfComp (e : A ≃* A') (e' : B ≃* B')
    {φ : A →* B} {ψ : A' →* B'} (h : ∀ a, ψ (e a) = e' (φ a)) : φ.ker ≃* ψ.ker :=
  Subgroup.congrOfMapEq e (_root_.Subgroup.map_equiv_eq_of_forall_mem_iff e fun a ↦ by
    rw [MonoidHom.mem_ker, MonoidHom.mem_ker, h, e'.map_eq_one_iff])

/-- The kernel equivalence acts by the forward map of the domain equivalence. -/
@[to_additive (attr := simp)]
theorem _root_.MulEquiv.coe_kerEquivOfComp_apply (e : A ≃* A') (e' : B ≃* B')
    {φ : A →* B} {ψ : A' →* B'} (h : ∀ a, ψ (e a) = e' (φ a)) (a : φ.ker) :
    (e.kerEquivOfComp e' h a : A') = e a :=
  Subgroup.coe_congrOfMapEq_apply e _ a

/-- The inverse kernel equivalence acts by the inverse map of the domain equivalence. -/
@[to_additive (attr := simp)]
theorem _root_.MulEquiv.coe_kerEquivOfComp_symm_apply (e : A ≃* A') (e' : B ≃* B')
    {φ : A →* B} {ψ : A' →* B'} (h : ∀ a, ψ (e a) = e' (φ a)) (b : ψ.ker) :
    ((e.kerEquivOfComp e' h).symm b : A) = e.symm b :=
  Subgroup.coe_congrOfMapEq_symm_apply e _ b

end KernelEquiv

/-- The homomorphism of subgroups obtained from a homomorphism between two other subgroups by
transporting along equalities of the domain and of the codomain. -/
def _root_.MonoidHom.subgroupCongr {A A' : Subgroup G} {B B' : Subgroup H}
    (hA : A' = A) (hB : B' = B) (f : A →* B) : A' →* B' :=
  ((MulEquiv.subgroupCongr hB).symm.toMonoidHom).comp
    (f.comp (MulEquiv.subgroupCongr hA).toMonoidHom)

/-- The transported homomorphism takes the same value in the ambient group as the original does
at the corresponding element.

The equation is stated after coercion to `H` because its two sides land in the different subtypes
`↥B'` and `↥B`. As a `simp` lemma it moves the transport off the homomorphism and onto its
argument; `MonoidHom.subgroupCongr_id` and `MonoidHom.subgroupCongr_comp` rewrite the transported
homomorphism itself instead. -/
@[simp]
theorem _root_.MonoidHom.coe_subgroupCongr_apply {A A' : Subgroup G} {B B' : Subgroup H}
    (hA : A' = A) (hB : B' = B) (f : A →* B) (x : A') :
    (f.subgroupCongr hA hB x : H) = f ⟨x, hA ▸ x.property⟩ := by
  simp only [MonoidHom.subgroupCongr, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    MulEquiv.subgroupCongr_symm_apply]
  exact congrArg (fun y ↦ (f y : H)) (Subtype.ext (MulEquiv.subgroupCongr_apply hA x))

/-- Transporting the identity homomorphism along one equality of subgroups, on both sides, gives the
identity.

`MonoidHom.subgroupCongr` takes one equality at each end; they coincide here because the transported
map is an endomorphism. Both subgroups are pinned by the left-hand side, which is what makes this a
`simp` lemma where the composition companion `MonoidHom.subgroupCongr_comp` is not. -/
@[simp]
theorem _root_.MonoidHom.subgroupCongr_id {A A' : Subgroup G} (hA : A' = A) :
    (MonoidHom.id A).subgroupCongr hA hA = MonoidHom.id A' :=
  MonoidHom.ext (MulEquiv.subgroupCongr hA).symm_apply_apply

/-- Transport commutes with composition: transporting `g.comp f` along the outer two equalities
agrees with transporting `f` and `g` separately through a common middle subgroup.

Not a `simp` lemma: the middle subgroup `B'` and its presentation `hB` occur only on the
right-hand side, so `simp` would have to invent them and would rewrite into an unrelated
instantiation. `MonoidHom.subgroupCongr_id` is the identity companion. -/
theorem _root_.MonoidHom.subgroupCongr_comp {A A' : Subgroup G} {B B' : Subgroup H}
    {C C' : Subgroup K} (hA : A' = A) (hB : B' = B) (hC : C' = C) (f : A →* B) (g : B →* C) :
    (g.comp f).subgroupCongr hA hC = (g.subgroupCongr hB hC).comp (f.subgroupCongr hA hB) :=
  MonoidHom.ext fun _ ↦ Subtype.ext <| by simp

/-- Transport along equalities of the domain and codomain preserves injectivity.

The transport composes `f` with two isomorphisms, so it is injective exactly when `f` is; only the
direction a use site needs is the one recorded. -/
theorem _root_.MonoidHom.subgroupCongr_injective {A A' : Subgroup G} {B B' : Subgroup H}
    (hA : A' = A) (hB : B' = B) {f : A →* B} (hf : Function.Injective f) :
    Function.Injective (f.subgroupCongr hA hB) :=
  (MulEquiv.subgroupCongr hB).symm.injective.comp <| hf.comp (MulEquiv.subgroupCongr hA).injective

/-! ## Transporting the derived subgroup -/

/-- The isomorphism of derived subgroups restricted from an isomorphism of groups.

This is `Subgroup.congrOfMapEq` for the derived subgroup: the map equality is supplied internally,
so a use site names only `e`, and the target is `commutator H` itself rather than the image
`(commutator G).map e` that `MulEquiv.subgroupMap` would land in. It acts as `e` on elements, and
its inverse as `e.symm`. -/
def _root_.MulEquiv.commutatorCongr (e : G ≃* H) : ↥(commutator G) ≃* ↥(commutator H) :=
  Subgroup.congrOfMapEq e <| map_commutator_of_surjective e.surjective

/-- The restriction `MulEquiv.commutatorCongr e` to the derived subgroups agrees with `e` on
underlying elements.

The equation is stated in the ambient group `H` because its two sides have the different types
`↥(commutator H)` and `H`. It is the derived-subgroup instance of `Subgroup.coe_congrOfMapEq_apply`,
which `simp` cannot apply on its own because it cannot see through `MulEquiv.commutatorCongr`;
`MulEquiv.coe_commutatorCongr_symm_apply` is the companion for the inverse, and Mathlib's
`MulEquiv.coe_subgroupMap_apply` says the same for the literal image `(commutator G).map e`. -/
@[simp]
theorem _root_.MulEquiv.coe_commutatorCongr_apply (e : G ≃* H) (x : ↥(commutator G)) :
    (MulEquiv.commutatorCongr e x : H) = e (x : G) :=
  Subgroup.coe_congrOfMapEq_apply e _ x

/-- The inverse of the restriction `MulEquiv.commutatorCongr e` to the derived subgroups agrees with
`e.symm` on underlying elements.

The equation is stated in the ambient group `G` because its two sides have the different types
`↥(commutator G)` and `G`. It is the derived-subgroup instance of
`Subgroup.coe_congrOfMapEq_symm_apply`, which `simp` cannot apply on its own because it cannot see
through `MulEquiv.commutatorCongr`; `MulEquiv.coe_commutatorCongr_apply` is the companion for the
forward direction, `MulEquiv.commutatorCongr_symm` rewrites the whole inverse rather than a single
value, and Mathlib's `MulEquiv.subgroupMap_symm_apply` says the same for the literal image
`(commutator G).map e` but returns the subtype `⟨e.symm ↑y, _⟩` rather than its coercion. -/
@[simp]
theorem _root_.MulEquiv.coe_commutatorCongr_symm_apply (e : G ≃* H) (y : ↥(commutator H)) :
    ((MulEquiv.commutatorCongr e).symm y : G) = e.symm (y : H) :=
  Subgroup.coe_congrOfMapEq_symm_apply e _ y

/-- Restricting the identity isomorphism of `G` to the derived subgroup gives the identity of
`↥(commutator G)`.

The derived-subgroup instance of `Subgroup.congrOfMapEq_refl`, and a `simp` lemma in its own
right: `MulEquiv.commutatorCongr` does not unfold, so that general lemma never fires on this
left-hand side. `MulEquiv.commutatorCongr_trans` and `MulEquiv.commutatorCongr_symm` are the
companion composition and inverse statements; Mathlib's `Group.abelianizationCongr_refl` is the same
coherence for the abelianization. -/
@[simp]
theorem _root_.MulEquiv.commutatorCongr_refl :
    MulEquiv.commutatorCongr (MulEquiv.refl G) = MulEquiv.refl ↥(commutator G) :=
  Subgroup.congrOfMapEq_refl

/-- Restricting to derived subgroups is functorial: the restriction of `e.trans f` is the composite
of the restrictions of `e` and of `f`.

The derived-subgroup instance of `Subgroup.congrOfMapEq_trans`, and a `simp` lemma in its own
right: `MulEquiv.commutatorCongr` does not unfold, so that general lemma never fires on this
left-hand side. Both map equalities are supplied internally, so a use site names only `e` and
`f`. `MulEquiv.commutatorCongr_refl` and `MulEquiv.commutatorCongr_symm` are the companion
identity and inverse statements; Mathlib's `Group.abelianizationCongr_trans` is the same
coherence for the abelianization. -/
@[simp]
theorem _root_.MulEquiv.commutatorCongr_trans (e : G ≃* H) (f : H ≃* K) :
    (MulEquiv.commutatorCongr e).trans (MulEquiv.commutatorCongr f) =
      MulEquiv.commutatorCongr (e.trans f) :=
  Subgroup.congrOfMapEq_trans e _ f _

-- Not `@[simp]`, for the reason given at `Subgroup.congrOfMapEq_symm`.
/-- Inverting the restriction of `e` to the derived subgroups gives the restriction of `e.symm`.

The derived-subgroup instance of `Subgroup.congrOfMapEq_symm`, whose map-equality hypothesis is
supplied internally, so a use site names only `e`. This is the whole-isomorphism form, for when the
inverse occurs as a map rather than applied to a point; `MulEquiv.coe_commutatorCongr_symm_apply`
is the pointwise companion, and `MulEquiv.commutatorCongr_refl` and `MulEquiv.commutatorCongr_trans`
are the identity and composition ones. Mathlib's `Group.abelianizationCongr_symm` says the same
for the abelianization. -/
theorem _root_.MulEquiv.commutatorCongr_symm (e : G ≃* H) :
    (MulEquiv.commutatorCongr e).symm = MulEquiv.commutatorCongr e.symm :=
  Subgroup.congrOfMapEq_symm e _

/-- The image of `H ⊓ f⁻¹(K)` under `f` is the part of `K` inside `f(H)`. -/
@[to_additive /-- The image of `H ⊓ f⁻¹(K)` under an additive homomorphism `f` is the part of `K`
inside `f(H)`. -/]
theorem _root_.Subgroup.map_inf_comap {N : Type*} [Group N]
    (H : Subgroup G) (K : Subgroup N) (f : G →* N) :
    (H ⊓ K.comap f).map f = H.map f ⊓ K := by
  apply SetLike.coe_injective
  simp only [Subgroup.coe_map, Subgroup.coe_inf, Subgroup.coe_comap]
  exact Set.image_inter_preimage f H K

/-- If the kernel of `f` lies in `A`, then the image under `f` of the part of `B` inside `A` is the
part of `f(B)` inside `f(A)`, both read as subgroups of `A` and `f(A)`. Without the kernel
condition only `≤` holds: an element of `A` can have the same image as an element of `B` outside
`A`. -/
@[to_additive /-- If the kernel of `f` lies in `A`, then the image under `f` of the part of `B`
inside `A` is the part of `f(B)` inside `f(A)`, both read as additive subgroups of `A` and
`f(A)`. -/]
theorem _root_.Subgroup.subgroupOf_map_subgroupMap_of_ker_le (f : G →* H) {A : Subgroup G}
    (B : Subgroup G) (hf : f.ker ≤ A) :
    (B.subgroupOf A).map (f.subgroupMap A) = (B.map f).subgroupOf (A.map f) := by
  ext ⟨_, a, ha, rfl⟩
  refine ⟨fun ⟨b, hb, hba⟩ ↦ ⟨b, hb, congrArg Subtype.val hba⟩, fun ⟨b, hb, hba⟩ ↦ ?_⟩
  -- `b = a * (a⁻¹ * b)` lies in `A`, because `a⁻¹ * b` lies in the kernel of `f`.
  have hbA : b ∈ A := by
    have hk : a⁻¹ * b ∈ f.ker := by simp [MonoidHom.mem_ker, hba]
    simpa using A.mul_mem ha (hf hk)
  exact ⟨⟨b, hbA⟩, hb, Subtype.ext hba⟩

/-- An element lies in the normal core of a subgroup `H` if and only if all its conjugates lie in
`H`. -/
@[to_additive /-- An element lies in the normal core of an additive subgroup `H` if and only if all
its conjugates lie in `H`. -/]
theorem _root_.Subgroup.mem_normalCore_iff {H : Subgroup G} {g : G} :
    g ∈ H.normalCore ↔ ∀ k : G, k * g * k⁻¹ ∈ H :=
  -- This is the definition of the carrier of `Subgroup.normalCore`.
  Iff.rfl

/-- The central elements of `H` lie in its normal core: they generate a normal subgroup of `G`
contained in `H`. -/
@[to_additive /-- The central elements of an additive subgroup `H` lie in its normal core: they
generate a normal additive subgroup of `G` contained in `H`. -/]
theorem _root_.Subgroup.center_inf_le_normalCore (H : Subgroup G) :
    Subgroup.center G ⊓ H ≤ H.normalCore :=
  have := Subgroup.normal_of_le_center (inf_le_left : Subgroup.center G ⊓ H ≤ Subgroup.center G)
  Subgroup.normal_le_normalCore.2 inf_le_right

/-- Two subgroups with the same join with the preimage of a subgroup `V` have images with the same
join with `V`. -/
@[to_additive /-- Two additive subgroups with the same join with the preimage of an additive
subgroup `V` have images with the same join with `V`. -/]
theorem _root_.Subgroup.sup_map_eq_of_comap_sup_eq {N : Type*} [Group N] (f : G →* N)
    {V : Subgroup N} {S T : Subgroup G} (h : V.comap f ⊔ S = V.comap f ⊔ T) :
    V ⊔ S.map f = V ⊔ T.map f := by
  have key {S T : Subgroup G} (h : V.comap f ⊔ S = V.comap f ⊔ T) : V ⊔ S.map f ≤ V ⊔ T.map f :=
    sup_le le_sup_left <| (Subgroup.map_mono (le_sup_right.trans h.le)).trans <| by
      rw [Subgroup.map_sup]
      exact sup_le_sup_right (Subgroup.map_comap_le f V) _
  exact le_antisymm (key h) (key h.symm)

/-- The normal core of `f⁻¹(B)` is the preimage of the normal core of `B` as soon as every element
of the target is `f x * b` with `b` in the normalizer of `B`. -/
theorem _root_.Subgroup.normalCore_comap_of_forall_exists_mul_eq (f : G →* H) {B : Subgroup H}
    (hf : ∀ g, ∃ x, ∃ b ∈ Subgroup.normalizer (B : Set H), f x * b = g) :
    (B.comap f).normalCore = B.normalCore.comap f := by
  refine le_antisymm (fun x hx g ↦ ?_) fun x hx y ↦ by simpa using hx (f y)
  -- Write `g⁻¹ = f y * b`, so that `g (f x) g⁻¹ = b⁻¹ f (y⁻¹ x y) b`.
  obtain ⟨y, b, hb, hyb⟩ := hf g⁻¹
  have hconj : g * f x * g⁻¹ = b⁻¹ * f (y⁻¹ * x * y⁻¹⁻¹) * b⁻¹⁻¹ := by
    rw [← inv_inv g, ← hyb]
    simp only [map_mul, map_inv]
    group
  rw [hconj]
  exact (Subgroup.mem_normalizer_iff.mp (inv_mem hb) _).mp (hx y⁻¹)

/-- If `U` is disjoint from the `w`-conjugate of `B`, then the normal core of `B` meets `U`
trivially. -/
@[to_additive /-- If `U` is disjoint from the `w`-conjugate of `B`, then the normal core of `B`
meets `U` trivially. -/]
theorem _root_.Subgroup.normalCore_inf_eq_bot_of_disjoint_map_conj {B U : Subgroup G} (w : G)
    (h : Disjoint U (B.map (MulAut.conj w).toMonoidHom)) : B.normalCore ⊓ U = ⊥ :=
  disjoint_iff.mp <| (h.mono_right <| B.normalCore_eq_iInf_map_conj ▸ iInf_le _ w).symm

/-- The coordinates `u n b` are unique if `U` meets `n B n⁻¹` trivially. -/
theorem _root_.Subgroup.mul_mul_injective_of_disjoint (U B : Subgroup G) {n : G}
    (h : Disjoint U (B.map (MulAut.conj n).toMonoidHom)) :
    Function.Injective (fun p : U × B => (p.1 : G) * n * p.2) := by
  -- `u n b = u (n b n⁻¹) n`: conjugate the second factor into `n B n⁻¹`, multiply in
  -- `U × n B n⁻¹` (injective by disjointness), then multiply on the right by `n`.
  convert (mul_left_injective n).comp ((_root_.Subgroup.mul_injective_of_disjoint h).comp
    (Function.injective_id.prodMap ((MulAut.conj n).subgroupMap B).injective)) using 1
  funext p
  simp [mul_assoc]

/-- The image of a conjugate subgroup `gRg⁻¹` under a homomorphism `f` is the conjugate of `f(R)`
by `f g`.

Stated with `Subgroup.map (MulAut.conj _).toMonoidHom`, not the pointwise `MulAut.conj _ • _`:
the two are definitionally equal (`Subgroup.pointwise_smul_def` is `rfl`) and Mathlib supplies no
rewrite between them, so a use site in either spelling can apply this. It is `Subgroup.map_map`
specialized to an inner conjugation, while `Subgroup.Normal.map_conj_eq` is the degenerate case
in which conjugation fixes the subgroup instead of moving it. -/
theorem _root_.Subgroup.map_map_conj (R : Subgroup G) (f : G →* H) (g : G) :
    (R.map (MulAut.conj g).toMonoidHom).map f = (R.map f).map (MulAut.conj (f g)).toMonoidHom := by
  rw [Subgroup.map_map, Subgroup.map_map]
  -- conjugation is natural: `f ∘ conj g` and `conj (f g) ∘ f` agree pointwise
  exact congrArg (Subgroup.map · R) (MonoidHom.ext fun x ↦ by simp)

/-- Conjugating a subgroup first by `g` and then by `h` is conjugation by `h * g`. -/
theorem _root_.Subgroup.map_conj_map_conj (R : Subgroup G) (g h : G) :
    (R.map (MulAut.conj g).toMonoidHom).map (MulAut.conj h).toMonoidHom =
      R.map (MulAut.conj (h * g)).toMonoidHom := by
  simp only [Subgroup.map_map, MulEquiv.toMonoidHom_eq_coe,
    ← MulEquiv.toMonoidHom_trans, ← MulAut.mul_def, ← map_mul]

/-- A subgroup `V` lies in the conjugate `gUg⁻¹` of `U` as soon as some map `κ : V → U` sends
each `v` to `g⁻¹ v g`.

The map `κ` only witnesses `g⁻¹ v g ∈ U` for each `v ∈ V`; it need not be a homomorphism or
continuous. -/
theorem _root_.Subgroup.le_map_conj_of_forall_coe_eq (V U : Subgroup G) (g : G) (κ : V → U)
    (hκ : ∀ v : V, (κ v : G) = g⁻¹ * v * g) : V ≤ U.map (MulAut.conj g).toMonoidHom :=
  fun v hv ↦ Subgroup.mem_map.2 ⟨κ ⟨v, hv⟩, (κ ⟨v, hv⟩).property, by simp [hκ, mul_assoc]⟩

/-- The preimage under a homomorphism `f` of the conjugate of `R` by `f g` is the conjugate by `g`
of the preimage of `R`. -/
theorem _root_.Subgroup.comap_map_conj (R : Subgroup H) (f : G →* H) (g : G) :
    (R.map (MulAut.conj (f g)).toMonoidHom).comap f =
      (R.comap f).map (MulAut.conj g).toMonoidHom := by
  ext x
  rw [Subgroup.mem_comap, Subgroup.mem_map_equiv, Subgroup.mem_map_equiv, Subgroup.mem_comap,
    MulAut.conj_symm_apply, MulAut.conj_symm_apply, map_mul, map_mul, map_inv]

/-- An element `g` normalizes a subgroup `R` if and only if the preimage of `R` under conjugation
by `g` is `R`. This is the preimage form of Mathlib's `Subgroup.mem_normalizer_iff_map_conj_eq`. -/
theorem _root_.Subgroup.mem_normalizer_iff_comap_conj_eq {R : Subgroup G} {g : G} :
    g ∈ Subgroup.normalizer (R : Set G) ↔ R.comap (MulAut.conj g).toMonoidHom = R := by
  rw [← inv_mem_iff, Subgroup.mem_normalizer_iff_map_conj_eq, map_inv, MulAut.inv_def,
    MulEquiv.toMonoidHom_eq_coe, Subgroup.comap_equiv_eq_map_symm]

/-- The image of a normal subgroup is normal in the range of the homomorphism: the range is the
image of the whole group, which normalizes the image. -/
@[to_additive /-- The image of a normal additive subgroup is normal in the range of the additive
homomorphism: the range is the image of the whole group, which normalizes the image. -/]
instance _root_.Subgroup.normal_subgroupOf_map_range (N : Subgroup G) [N.Normal] (f : G →* H) :
    ((N.map f).subgroupOf f.range).Normal :=
  Subgroup.normal_subgroupOf_of_le_normalizer <| by
    rw [MonoidHom.range_eq_map, ← Subgroup.normalizer_eq_top (H := N)]
    exact Subgroup.le_normalizer_map f

/-- The image of a subgroup in `G ⧸ N`, pushed forward along the map `G ⧸ N →* H ⧸ M` induced by
`f`, is the image in `H ⧸ M` of the image of the subgroup under `f`.

The subgroup-image form of Mathlib's pointwise `QuotientGroup.map_mk'`. `R` need not be related to
`N` or `M`. As a `simp` lemma it fires left to right, so the normal form of an image taken in a
quotient is "push down along `f` first, project afterwards", and `QuotientGroup.map` disappears.
`Subgroup.map_map_conj` above is the same commuting square for conjugation. -/
@[simp]
theorem _root_.Subgroup.map_quotientGroupMap_map_mk' (R : Subgroup G) {N : Subgroup G}
    {M : Subgroup H} [N.Normal] [M.Normal] (f : G →* H) (h : N ≤ M.comap f) :
    (R.map (QuotientGroup.mk' N)).map (QuotientGroup.map N M f h) =
      (R.map f).map (QuotientGroup.mk' M) := by
  have hf : (QuotientGroup.map N M f h).comp (QuotientGroup.mk' N) =
      (QuotientGroup.mk' M).comp f :=
    MonoidHom.ext fun x ↦ QuotientGroup.map_mk' N M f h x
  rw [Subgroup.map_map, Subgroup.map_map, hf]

/-- The image of `K` in `G ⧸ N` is everything exactly when `N` and `K` together generate `G`.
The group analogue of Mathlib's `Submodule.map_mkQ_eq_top`. -/
@[to_additive /-- The image of `K` in `G ⧸ N` is everything exactly when `N` and `K` together
generate `G`. The additive-group analogue of Mathlib's `Submodule.map_mkQ_eq_top`. -/]
theorem _root_.QuotientGroup.map_mk'_eq_top {N : Subgroup G} [N.Normal] {K : Subgroup G} :
    K.map (QuotientGroup.mk' N) = ⊤ ↔ N ⊔ K = ⊤ := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [sup_comm, ← QuotientGroup.ker_mk' N, ← Subgroup.comap_map_eq, h, Subgroup.comap_top]
  · rw [← bot_sup_eq (K.map _), ← QuotientGroup.map_mk'_self N, ← Subgroup.map_sup, h,
      Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective N)]

/-! ## Transporting a coset space along an isomorphism -/

/-- **Coset spaces transport along an isomorphism.** If `e : G ≃* H` carries `A` onto `B`, then
`G ⧸ A ≃ H ⧸ B`, by `e` on representatives.

Neither subgroup is assumed normal, so this is an equivalence of coset *spaces*.
`QuotientGroup.congr` is the normal case, where the same data upgrades to a `MulEquiv`; it does
not apply to a subgroup like `Γ₁ ∩ gΓ₂g⁻¹`, which is where this is needed. It is the coset-space
companion of `Subgroup.congrOfMapEq` above.

Both subgroups are implicit and pinned by `h`, so neither is named at a use site, unlike
`QuotientGroup.congr`. `QuotientGroup.congrOfMapEq_mk` is the `@[simp]` lemma that computes it on
representatives, and `QuotientGroup.congrOfSurjectiveOfKerLe` below is the version for a map that
is only surjective. -/
def QuotientGroup.congrOfMapEq (e : G ≃* H) {A : Subgroup G} {B : Subgroup H}
    (h : A.map (e : G →* H) = B) : G ⧸ A ≃ H ⧸ B :=
  Quotient.congr e.toEquiv fun a b ↦ by
    simp [← h, QuotientGroup.leftRel_apply, ← map_inv, ← map_mul]

/-- **`QuotientGroup.congrOfMapEq` acts by `e` on representatives**: the transported coset of `a`
is the coset of `e a`.

Downstream this lemma is not optional: `congrOfMapEq` is not `@[expose]`d, so outside this module
the two sides are not definitionally equal and neither `rfl` nor the underlying `Quotient.congr_mk`
closes the goal. `QuotientGroup.congr_mk` is Mathlib's version for *normal* subgroups, where the
equivalence upgrades to a `MulEquiv`. -/
@[simp]
theorem QuotientGroup.congrOfMapEq_mk (e : G ≃* H) {A : Subgroup G} {B : Subgroup H}
    (h : A.map (e : G →* H) = B) (a : G) :
    QuotientGroup.congrOfMapEq e h (QuotientGroup.mk a) = QuotientGroup.mk (e a) := by rfl

/-- **The coset-space map along a homomorphism.** For `ψ : G →* H` and a subgroup `B ≤ H`, the
map `G ⧸ ψ⁻¹(B) → H ⧸ B`, `[g] ↦ [ψ g]`. Neither subgroup need be normal, which is what
distinguishes it from Mathlib's `QuotientGroup.map`. It is injective
(`TauCeti.QuotientGroup.injective_mapComap`), and when `ψ` meets every coset of `B` it is the
bijection `TauCeti.QuotientGroup.congrComapOfSurjectiveMk`
(`TauCeti.QuotientGroup.coe_congrComapOfSurjectiveMk`). -/
@[to_additive QuotientAddGroup.mapComap
  /-- **The coset-space map along an additive homomorphism.** For `ψ : G →+ H` and an additive
  subgroup `B ≤ H`, the map `G ⧸ ψ⁻¹(B) → H ⧸ B`, `[g] ↦ [ψ g]`. Neither subgroup need be normal,
  which is what distinguishes it from Mathlib's `QuotientAddGroup.map`. It is injective
  (`TauCeti.QuotientAddGroup.injective_mapComap`), and when `ψ` meets every coset of `B` it is the
  bijection `TauCeti.QuotientAddGroup.congrComapOfSurjectiveMk`
  (`TauCeti.QuotientAddGroup.coe_congrComapOfSurjectiveMk`). -/]
def QuotientGroup.mapComap (ψ : G →* H) (B : Subgroup H) : G ⧸ B.comap ψ → H ⧸ B :=
  Quotient.map' ψ fun a b h ↦ by
    rwa [QuotientGroup.leftRel_apply, Subgroup.mem_comap, map_mul, map_inv,
      ← QuotientGroup.leftRel_apply] at h

/-- `TauCeti.QuotientGroup.mapComap` sends the coset of `g` to the coset of `ψ g`. -/
@[to_additive (attr := simp) QuotientAddGroup.mapComap_mk
  /-- `TauCeti.QuotientAddGroup.mapComap` sends the coset of `g` to the coset of `ψ g`. -/]
theorem QuotientGroup.mapComap_mk (ψ : G →* H) (B : Subgroup H) (g : G) :
    QuotientGroup.mapComap ψ B (g : G ⧸ B.comap ψ) = (ψ g : H ⧸ B) :=
  (rfl)

/-- `TauCeti.QuotientGroup.mapComap` composed with the projection of `G` is the projection of `H`
composed with `ψ`. -/
@[to_additive QuotientAddGroup.mapComap_comp_mk
  /-- `TauCeti.QuotientAddGroup.mapComap` composed with the projection of `G` is the projection
  of `H` composed with `ψ`. -/]
theorem QuotientGroup.mapComap_comp_mk (ψ : G →* H) (B : Subgroup H) :
    QuotientGroup.mapComap ψ B ∘ (QuotientGroup.mk : G → G ⧸ B.comap ψ) =
      (QuotientGroup.mk : H → H ⧸ B) ∘ ψ :=
  funext (QuotientGroup.mapComap_mk ψ B)

/-- `TauCeti.QuotientGroup.mapComap` is injective, since `ψ⁻¹(B)` is the full preimage of `B`. -/
@[to_additive QuotientAddGroup.injective_mapComap
  /-- `TauCeti.QuotientAddGroup.mapComap` is injective, since `ψ⁻¹(B)` is the full preimage of
  `B`. -/]
theorem QuotientGroup.injective_mapComap (ψ : G →* H) (B : Subgroup H) :
    Function.Injective (QuotientGroup.mapComap ψ B) := by
  intro x y hxy
  induction x using QuotientGroup.induction_on with | H a =>
  induction y using QuotientGroup.induction_on with | H b =>
  simpa only [QuotientGroup.mapComap_mk, QuotientGroup.eq, Subgroup.mem_comap, map_mul,
    map_inv] using hxy

/-- `TauCeti.QuotientGroup.mapComap` is surjective exactly when `ψ` meets every coset of `B`. -/
@[to_additive QuotientAddGroup.surjective_mapComap_iff
  /-- `TauCeti.QuotientAddGroup.mapComap` is surjective exactly when `ψ` meets every coset of
  `B`. -/]
theorem QuotientGroup.surjective_mapComap_iff (ψ : G →* H) (B : Subgroup H) :
    Function.Surjective (QuotientGroup.mapComap ψ B) ↔
      Function.Surjective ((QuotientGroup.mk : H → H ⧸ B) ∘ ψ) := by
  rw [← QuotientGroup.mapComap_comp_mk]
  exact ⟨fun h ↦ h.comp QuotientGroup.mk_surjective, Function.Surjective.of_comp⟩

/-- **Coset spaces transport to a preimage.** If `ψ : G →* H` meets every left coset of `B`, that
is, `G` acts transitively on `H ⧸ B` through `ψ`, then the map `G ⧸ ψ⁻¹(B) → H ⧸ B` induced by
`ψ` on representatives is a bijection.

Injectivity holds for every `ψ`, because the denominator is the full preimage of `B`; the
hypothesis supplies surjectivity. When `ψ` is the inclusion of a subgroup `K`, it says `KB = H`.
Unlike `QuotientGroup.congrOfSurjectiveOfKerLe`, `ψ` itself need not be surjective, and neither
subgroup need be normal. -/
@[to_additive QuotientAddGroup.congrComapOfSurjectiveMk
  /-- **Coset spaces transport to a preimage.** If `ψ : G →+ H` meets every left coset of `B`,
  that is, `G` acts transitively on `H ⧸ B` through `ψ`, then the map `G ⧸ ψ⁻¹(B) → H ⧸ B`
  induced by `ψ` on representatives is a bijection.

  Injectivity holds for every `ψ`, because the denominator is the full preimage of `B`; the
  hypothesis supplies surjectivity. When `ψ` is the inclusion of an additive subgroup `K`, it says
  `K + B = H`. Neither subgroup need be normal. -/]
noncomputable def QuotientGroup.congrComapOfSurjectiveMk (ψ : G →* H) (B : Subgroup H)
    (hψ : Function.Surjective fun g : G ↦ (ψ g : H ⧸ B)) : G ⧸ B.comap ψ ≃ H ⧸ B :=
  Equiv.ofBijective (QuotientGroup.mapComap ψ B)
    ⟨QuotientGroup.injective_mapComap ψ B, (QuotientGroup.surjective_mapComap_iff ψ B).2 hψ⟩

/-- `QuotientGroup.congrComapOfSurjectiveMk` sends the coset of `a` to the coset of `ψ a`. -/
@[to_additive (attr := simp) QuotientAddGroup.congrComapOfSurjectiveMk_mk
  /-- `TauCeti.QuotientAddGroup.congrComapOfSurjectiveMk` sends the coset of `a` to the coset of
  `ψ a`. -/]
theorem QuotientGroup.congrComapOfSurjectiveMk_mk (ψ : G →* H) (B : Subgroup H)
    (hψ : Function.Surjective fun g : G ↦ (ψ g : H ⧸ B)) (a : G) :
    QuotientGroup.congrComapOfSurjectiveMk ψ B hψ (QuotientGroup.mk a) =
      QuotientGroup.mk (ψ a) :=
  (rfl)

/-- When `ψ` meets every coset of `B`, the bijection
`TauCeti.QuotientGroup.congrComapOfSurjectiveMk` is `TauCeti.QuotientGroup.mapComap`. -/
@[to_additive QuotientAddGroup.coe_congrComapOfSurjectiveMk
  /-- When `ψ` meets every coset of `B`, the bijection
  `TauCeti.QuotientAddGroup.congrComapOfSurjectiveMk` is `TauCeti.QuotientAddGroup.mapComap`. -/]
theorem QuotientGroup.coe_congrComapOfSurjectiveMk (ψ : G →* H) (B : Subgroup H)
    (hψ : Function.Surjective fun g : G ↦ (ψ g : H ⧸ B)) :
    ⇑(QuotientGroup.congrComapOfSurjectiveMk ψ B hψ) = QuotientGroup.mapComap ψ B :=
  (rfl)

/-- **Coset spaces transport along a surjection whose kernel lies in the subgroup.** For `ψ`
surjective with `ker ψ ≤ A` and `A.map ψ = B`, the map `G ⧸ A → H ⧸ B` induced by `ψ` on
representatives is a bijection.

Injectivity of `ψ` is not needed: `ker ψ ≤ A` makes the denominator absorb the kernel, so the
index is unchanged. That is what lets a Hecke decomposition be carried into a group acting
faithfully on the upper half-plane, where the collapsing of `±1` is the point rather than a
defect. As with `QuotientGroup.congrOfMapEq`, neither subgroup need be normal.

This is the special case of `QuotientGroup.congrComapOfSurjectiveMk` where `ψ` is surjective:
`ker ψ ≤ A` is exactly what makes `A` the full preimage of `B`. -/
noncomputable def QuotientGroup.congrOfSurjectiveOfKerLe (ψ : G →* H)
    (hsurj : Function.Surjective ψ) {A : Subgroup G} {B : Subgroup H}
    (hker : ψ.ker ≤ A) (hmap : A.map ψ = B) : G ⧸ A ≃ H ⧸ B :=
  (Subgroup.quotientEquivOfEq (hmap ▸ Subgroup.comap_map_eq_self hker).symm).trans
    (QuotientGroup.congrComapOfSurjectiveMk ψ B (QuotientGroup.mk_surjective.comp hsurj))

@[simp]
theorem QuotientGroup.congrOfSurjectiveOfKerLe_mk (ψ : G →* H)
    (hsurj : Function.Surjective ψ) {A : Subgroup G} {B : Subgroup H}
    (hker : ψ.ker ≤ A) (hmap : A.map ψ = B) (a : G) :
    QuotientGroup.congrOfSurjectiveOfKerLe ψ hsurj hker hmap (QuotientGroup.mk a) =
      QuotientGroup.mk (ψ a) := by
  -- This lemma IS the abstraction barrier: `congrOfSurjectiveOfKerLe` is a
  -- `Subgroup.quotientEquivOfEq` followed by `congrComapOfSurjectiveMk`, so on a class `⟦a⟧` it
  -- evaluates to `⟦ψ a⟧`.
  -- Downstream code rewrites with this lemma and never sees either wrapper, which is what
  -- keeps the implementation free to move.
  rw [QuotientGroup.congrOfSurjectiveOfKerLe, Equiv.trans_apply, Subgroup.quotientEquivOfEq_mk,
    QuotientGroup.congrComapOfSurjectiveMk_mk]

end TauCeti

namespace MonoidHom

/-- The image `f.subgroupMap H h` in `H.map f` of an element `h` of a subgroup `H` acts as
`f h`. -/
@[simp]
theorem subgroupMap_smul {G G' X : Type*} [Group G] [Group G'] [SMul G' X]
    (f : G →* G') (H : Subgroup G) (h : H) (x : X) : f.subgroupMap H h • x = f (h : G) • x :=
  (rfl)

variable {A B : Type*} [CommGroup A] [Group B]

/-- **The image of a subgroup under a homomorphism invertible up to `n`**: let `f : A →* B` and
`g : B →* A` satisfy `g ∘ f = (·) ^ n` and `f ∘ g = (·) ^ n`, and let `U ≤ A` and `V ≤ B` be
subgroups with `f(U) ≤ V` and `g(V) ≤ Uⁿ`. If `V` has no nontrivial `n`-torsion, then
`f(U) = V`. -/
@[to_additive
  /-- **The image of a subgroup under a homomorphism invertible up to `n`**: let `f : A →+ B` and
  `g : B →+ A` satisfy `g ∘ f = n` and `f ∘ g = n`, and let `U ≤ A` and `V ≤ B` be subgroups with
  `f(U) ≤ V` and `g(V) ≤ n U`. If `V` has no nonzero `n`-torsion, then `f(U) = V`. -/]
theorem map_eq_of_map_le_of_map_le_map_pow (f : A →* B) (g : B →* A) {n : ℕ}
    (hgf : ∀ a, g (f a) = a ^ n) (hfg : ∀ b, f (g b) = b ^ n) {U : Subgroup A}
    {V : Subgroup B} (hUV : U.map f ≤ V) (hVU : V.map g ≤ U.map (powMonoidHom n))
    (hV : Function.Injective (fun x : V ↦ x ^ n)) : U.map f = V := by
  refine le_antisymm hUV fun b hb ↦ ?_
  -- `g b = a ^ n = g (f a)` for some `a ∈ U`, so `b (f a)⁻¹ ∈ V` is killed by `g`, hence by `n`
  obtain ⟨a, ha, hab⟩ := hVU ⟨b, hb, rfl⟩
  have hg : g (b * (f a)⁻¹) = 1 := by
    rw [map_mul, map_inv, hgf, ← hab, powMonoidHom_apply, mul_inv_cancel]
  have hd : (⟨b * (f a)⁻¹, mul_mem hb (inv_mem (hUV ⟨a, ha, rfl⟩))⟩ : V) = 1 :=
    hV (Subtype.ext (by simp only [Subgroup.coe_pow, OneMemClass.coe_one, one_pow,
      ← hfg, hg, map_one]))
  exact ⟨a, ha, (mul_inv_eq_one.mp (congrArg Subtype.val hd)).symm⟩

end MonoidHom

namespace Subgroup

/-- An element of `K` and an element of `H` with the same image in `G` come from one element of
`H ⊓ K`. -/
@[to_additive /-- An element of `K` and an element of `H` with the same image in `G` come from one
element of `H ⊓ K`. -/]
theorem exists_inclusion_eq_and_inclusion_eq {G : Type*} [Group G] {H K : Subgroup G} (k : K)
    (h : H)
    (hkh : (k : G) = h) :
    ∃ x : ↥(H ⊓ K), inclusion inf_le_right x = k ∧ inclusion inf_le_left x = h :=
  ⟨⟨k, hkh ▸ h.property, k.property⟩, rfl, Subtype.ext hkh⟩

end Subgroup
