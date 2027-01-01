/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Filter.Defs
public import Mathlib.RepresentationTheory.Coinvariants
import TauCeti.RepresentationTheory.Coinvariants
import TauCeti.RepresentationTheory.Intertwining.Conj

/-!
# Coinvariants and restriction of the acting monoid

Let `ρ` be a representation of a monoid `G` on `V` and `ψ : G' →* G` a homomorphism. Fewer elements
are killed in the coinvariants of the restricted representation `ρ.comp ψ` than in those of `ρ`, so
the identity of `V` induces a surjection `V_{G'} → V_G`. This is corestriction in degree zero of
group homology. It compares invariants of `V` which take values in coinvariants, such as the
integral Hodge invariant of a cocharacter, when the acting group changes.

The map `Representation.Coinvariants.compMap` takes a proof that `ρ'` is the restriction of `ρ`,
rather than having `Coinvariants (ρ.comp ψ)` as its source. It therefore applies to a representation
which is a restriction by a theorem and not by definition, and its identity and composition laws are
equalities between maps with the same source.

For a normal subgroup `S` of a group `G`, the group `G` acts on `V_S`, and `V_S → V_G` identifies
`V_G` with the coinvariants of this action. The action is Mathlib's `Representation.toCoinvariants`;
`Representation.toCoinvariantsOfEq` is the same action for a representation of `S` which is the
restriction of `ρ` by a theorem.

## Main definitions

* `Representation.Coinvariants.compMap ρ ψ h`: the map `V_{G'} → V_G` for `h : ρ' = ρ.comp ψ`.
* `Representation.toCoinvariantsOfEq ρ S h`: the action of `G` on `V_S`, for a normal subgroup `S`
  and `h : ρ' = ρ.comp S.subtype`.

## Main results

* `Representation.Coinvariants.compMap_bijective`: the map `V_{G'} → V_G` is bijective if `ρ'` and
  `ρ` have the same operators, for instance if `ψ` is surjective.
* `Representation.Coinvariants.compMap_comp_map`: the maps `V_{G'} → V_G` commute with those induced
  by intertwining maps.
* `Representation.Coinvariants.ker_compMap_subtype`: the kernel of `V_S → V_G` is the coinvariant
  kernel of the action of `G` on `V_S`.
* `Representation.Coinvariants.exists_finite_forall_mem_ker_comp`: a vector of the coinvariant
  kernel of `ρ` is in that of `ρ.comp ψ` as soon as the range of `ψ` contains a certain finite set.
* `Representation.coinvariantsKer_eq_range_of_forall_map_mem_zpowers`: if `G'` acts through the
  powers of the image of `g`, the coinvariant kernel is the range of `ρ' g - 1`.
* `Representation.IntertwiningMap.coinvariantsMap_comp_toCoinvariantsOfEq`: the map `V_S → W_S`
  induced by an intertwining map commutes with the action of `G`.
* `Representation.coinvariantsKer_comp_comp_subtype`: the coinvariant kernel of a subgroup `N` for
  the restriction of `ρ` along `ψ` is that of the image of `N` for `ρ`.
* `Representation.coinvariantsKer_comp_subtype_subgroupOf`: for `N ≤ P`, the coinvariant kernel of
  `N` is the same for `ρ` and for the restriction of `ρ` to `P`.
* `Representation.Coinvariants.mk_comp_subtype_subgroupOf_eq_iff`: so two vectors have the same
  class in the coinvariants of `N` for `ρ` and for the restriction of `ρ` to `P`.
* `Representation.mem_coinvariantsKer_comp_subtype_iff_of_directed`: for a directed union `N` of
  subgroups `K i`, the coinvariant kernel of `N` is the union of those of the `K i`.
* `Representation.map_coinvariantsKer_comp_subtype`: the operator of `g` carries the coinvariant
  kernel of a subgroup `N` onto that of `g N g⁻¹`.
* `Representation.map_apply_eq_of_coinvariantsKer_comp_le`: a linear map that vanishes on the
  coinvariant kernel of a restriction `ρ ∘ ψ` along `ψ : H → G` is constant on the orbits of `H`.
* `Representation.coinvariantsMk_map_mul_apply`: for `φ : H →* G`, the class of `ρ(g) v` in the
  coinvariants of `H` does not change when `g` is multiplied on the left by some `φ h`.
* `Representation.eventually_apply_mem_coinvariantsKer`: elements that contract `N` into `K` carry
  each vector of the coinvariant kernel of `N` into that of `K`.
* `Representation.IntertwiningMap.apply_apply_mem_coinvariantsKer`: for an `H`-map `f` from a
  representation of a subgroup `H` to one of `G`, the operator of `g` carries the image under `f` of
  the coinvariant kernel of `H ∩ g⁻¹ N g` into that of `N`.

## References

`Representation.eventually_apply_mem_coinvariantsKer` is generalized from the `GL_m` proof adapted
from `src/Lib/LocalGL/Iwahori/` in grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0,
Copyright 2026 Anthropic, PBC).
-/

public section

namespace Representation.Coinvariants

variable {k G G' G'' V : Type*} [CommRing k] [Monoid G] [Monoid G'] [Monoid G''] [AddCommGroup V]
  [Module k V] (ρ : Representation k G V) {ρ' : Representation k G' V} (ψ : G' →* G)
  (h : ρ' = ρ.comp ψ)

/-- **Restriction of the acting monoid on coinvariants**: if `ρ'` is the restriction of `ρ` along
`ψ : G' →* G`, the map from the coinvariants of `ρ'` to those of `ρ` induced by the identity. -/
def compMap : Coinvariants ρ' →ₗ[k] Coinvariants ρ :=
  lift ρ' (mk ρ) fun g ↦ LinearMap.ext fun v ↦ by
    rw [h, LinearMap.comp_apply, MonoidHom.comp_apply, mk_self_apply]

/-- The map from the coinvariants of a restriction sends the class of `v` to the class of `v`. -/
@[simp]
theorem compMap_mk (v : V) : compMap ρ ψ h (mk ρ' v) = mk ρ v := by
  rw [compMap, lift_mk]

/-- The map from the coinvariants of a restriction is induced by the identity. -/
@[simp]
theorem compMap_comp_mk : compMap ρ ψ h ∘ₗ mk ρ' = mk ρ :=
  LinearMap.ext (compMap_mk ρ ψ h)

/-- The map from the coinvariants of a restriction is surjective. -/
theorem compMap_surjective : Function.Surjective (compMap ρ ψ h) :=
  .of_comp (g := mk ρ') <| by simpa [Function.comp_def] using mk_surjective ρ

/-- If every operator `ρ g` is one of the operators `ρ' g'`, the map from the coinvariants of the
restriction is bijective. This holds in particular if `ψ` is surjective. -/
theorem compMap_bijective (hψ : ∀ g, ∃ g', ρ' g' = ρ g) :
    Function.Bijective (compMap ρ ψ h) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun x ↦ ?_, compMap_surjective ρ ψ h⟩
  induction x using induction_on with | _ v => ?_
  rw [compMap_mk, mk_eq_zero, mk_eq_zero]
  refine fun hv ↦ Submodule.span_le.2 ?_ hv
  rintro _ ⟨⟨g, w⟩, rfl⟩
  obtain ⟨g', hg'⟩ := hψ g
  exact mem_ker_of_eq g' w _ (by rw [hg'])

/-- Restriction along the identity induces the identity on coinvariants. -/
@[simp]
theorem compMap_id :
    compMap ρ (MonoidHom.id G) (MonoidHom.comp_id ρ).symm = LinearMap.id :=
  hom_ext <| by rw [compMap_comp_mk, LinearMap.id_comp]

/-- Restricting in two steps induces the composite map on coinvariants. -/
@[simp]
theorem compMap_comp {ρ'' : Representation k G'' V} (φ : G'' →* G') (h' : ρ'' = ρ'.comp φ) :
    compMap ρ ψ h ∘ₗ compMap ρ' φ h' =
      compMap ρ (ψ.comp φ) (by rw [h', h, MonoidHom.comp_assoc]) :=
  hom_ext <| by simp only [LinearMap.comp_assoc, compMap_comp_mk]

/-- **The maps `V_{G'} → V_G` are natural in `V`**: let `f : V → W` be an intertwining map for `G`
and let `f'` be the same map as an intertwining map for the restrictions to `G'`. The maps which
`f'` and `f` induce on coinvariants commute with `V_{G'} → V_G` and `W_{G'} → W_G`. -/
theorem compMap_comp_map {W : Type*} [AddCommGroup W] [Module k W] {σ : Representation k G W}
    (f : ρ.IntertwiningMap σ) {σ' : Representation k G' W} (h' : σ' = σ.comp ψ)
    {f' : ρ'.IntertwiningMap σ'} (hf : ∀ v, f' v = f v) :
    compMap σ ψ h' ∘ₗ map ρ' σ' f' = map ρ σ f ∘ₗ compMap ρ ψ h :=
  hom_ext <| LinearMap.ext fun v ↦ by simp [hf]

/-- The kernel of `V_{G'} → V_G` is the image of the coinvariant kernel of `ρ`. -/
theorem ker_compMap : LinearMap.ker (compMap ρ ψ h) = (ker ρ).map (mk ρ') := by
  rw [← Submodule.map_comap_eq_of_surjective (mk_surjective ρ') (LinearMap.ker (compMap ρ ψ h)),
    ← LinearMap.ker_comp, compMap_comp_mk, ker_mk]

variable {ρ} in
/-- **Only finitely many elements of `G` are involved** in the vanishing of the class of `v` in the
coinvariants of `ρ`: there is a finite set `s` such that `v` is in the coinvariant kernel of
`ρ.comp ψ` for every homomorphism `ψ` whose range contains `s`, for instance for the inclusion of a
subgroup containing `s`. -/
theorem exists_finite_forall_mem_ker_comp {v : V} (hv : v ∈ ker ρ) :
    ∃ s : Set G, s.Finite ∧ ∀ {K : Type*} [Monoid K] (ψ : K →* G), s ⊆ Set.range ψ →
      v ∈ ker (ρ.comp ψ) := by
  -- `v` is a finite linear combination of vectors `ρ g w - w`; take `s` to consist of these `g`
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hv
  refine ⟨Prod.fst '' (c.support : Set (G × V)), c.support.finite_toSet.image _, fun ψ hψ ↦
    Submodule.sum_mem _ fun i hi ↦ Submodule.smul_mem _ _ ?_⟩
  obtain ⟨k, hk⟩ := hψ ⟨i, hi, rfl⟩
  exact mem_ker_of_eq k i.2 _ (by rw [MonoidHom.comp_apply, hk])

end Representation.Coinvariants

namespace Representation

/-- **Coinvariants for an action through a cyclic group.** Let `ρ'` be the restriction of a
representation `ρ` of a group `G` along `ψ : G' →* G`. If every `ψ x` is a power of `ψ g`, the
coinvariant kernel of `ρ'` is the range of `ρ' g - 1`. The case `ψ = id` is
`Representation.coinvariantsKer_eq_range_of_forall_mem_zpowers`. -/
theorem coinvariantsKer_eq_range_of_forall_map_mem_zpowers {k G G' V : Type*} [CommRing k] [Group G]
    [Monoid G'] [AddCommGroup V] [Module k V] (ρ : Representation k G V)
    {ρ' : Representation k G' V} (ψ : G' →* G) (h : ρ' = ρ.comp ψ) {g : G'}
    (hg : ∀ x, ψ x ∈ Subgroup.zpowers (ψ g)) :
    Coinvariants.ker ρ' = LinearMap.range (ρ' g - LinearMap.id) := by
  subst h
  refine le_antisymm ?_ fun _ ⟨v, hv⟩ ↦ Coinvariants.mem_ker_of_eq g v _ hv
  have hψ : (Subgroup.zpowers (ψ g)).subtype.comp (ψ.codRestrict _ hg) = ψ :=
    MonoidHom.ext fun x ↦ by simp
  have hle := coinvariantsKer_comp_le (ρ.comp (Subgroup.zpowers (ψ g)).subtype)
    (ψ.codRestrict _ hg)
  rwa [coinvariantsKer_eq_range_of_forall_mem_zpowers _ ⟨ψ g, Subgroup.mem_zpowers _⟩
    fun ⟨_, n, hn⟩ ↦ ⟨n, Subtype.ext hn⟩, MonoidHom.comp_assoc, hψ] at hle

section Normal

variable {k G V : Type*} [CommRing k] [Group G] [AddCommGroup V] [Module k V]
  (ρ : Representation k G V) (S : Subgroup G) [S.Normal] {ρ' : Representation k S V}
  (h : ρ' = ρ.comp S.subtype)

/-- **The action of `G` on the coinvariants of a normal subgroup `S`**, for a representation `ρ'` of
`S` which is the restriction of `ρ`. It is Mathlib's `Representation.toCoinvariants` when `ρ'` is
the restriction by definition (`Representation.toCoinvariantsOfEq_rfl`). -/
noncomputable def toCoinvariantsOfEq : Representation k G (Coinvariants ρ') :=
  h ▸ ρ.toCoinvariants S

/-- For the restriction itself, the action is Mathlib's `Representation.toCoinvariants`. -/
@[simp]
theorem toCoinvariantsOfEq_rfl : ρ.toCoinvariantsOfEq S rfl = ρ.toCoinvariants S :=
  (rfl)

/-- An element of `G` acts on a coinvariant class through any representative. -/
@[simp]
theorem toCoinvariantsOfEq_mk (g : G) (v : V) :
    ρ.toCoinvariantsOfEq S h g (Coinvariants.mk ρ' v) = Coinvariants.mk ρ' (ρ g v) := by
  subst h
  rw [toCoinvariantsOfEq_rfl, toCoinvariants_mk]

namespace Coinvariants

/-- The map `V_S → V_G` is invariant under the action of `G` on `V_S`. -/
@[simp]
theorem compMap_toCoinvariantsOfEq (g : G) (c : Coinvariants ρ') :
    compMap ρ S.subtype h (ρ.toCoinvariantsOfEq S h g c) = compMap ρ S.subtype h c := by
  obtain ⟨v, rfl⟩ := mk_surjective ρ' c
  rw [toCoinvariantsOfEq_mk, compMap_mk, compMap_mk, mk_self_apply]

/-- **Coinvariants in stages**: for a normal subgroup `S`, the kernel of `V_S → V_G` is the
coinvariant kernel of the action of `G` on `V_S`. -/
theorem ker_compMap_subtype :
    LinearMap.ker (compMap ρ S.subtype h) = ker (ρ.toCoinvariantsOfEq S h) := by
  subst h
  rw [ker_compMap, toCoinvariantsOfEq_rfl,
    ← (ρ.toCoinvariantsMkQ S).map_coinvariantsKer_of_surjective (mk_surjective _)]

end Coinvariants

variable {ρ} in
/-- **Functoriality of the action on coinvariants.** Let `f : V → W` be an intertwining map for `G`
and let `f'` be the same map as an intertwining map for the restrictions to `S`. The map
`V_S → W_S` which `f'` induces commutes with the actions of `G`. -/
theorem IntertwiningMap.coinvariantsMap_comp_toCoinvariantsOfEq {W : Type*} [AddCommGroup W]
    [Module k W] {σ : Representation k G W} (f : ρ.IntertwiningMap σ) {σ' : Representation k S W}
    (h' : σ' = σ.comp S.subtype) {f' : ρ'.IntertwiningMap σ'} (hf : ∀ v, f' v = f v) (g : G) :
    Coinvariants.map ρ' σ' f' ∘ₗ ρ.toCoinvariantsOfEq S h g =
      σ.toCoinvariantsOfEq S h' g ∘ₗ Coinvariants.map ρ' σ' f' :=
  Coinvariants.hom_ext <| LinearMap.ext fun v ↦ by simp [hf, f.isIntertwining]

end Normal

/-- For the restriction of `ρ` along a group homomorphism `ψ`, the coinvariant kernel under a
subgroup `N` is the coinvariant kernel of `ρ` under the image of `N`. -/
theorem coinvariantsKer_comp_comp_subtype {k G G' V : Type*} [CommRing k] [Group G] [Group G']
    [AddCommGroup V] [Module k V] (ρ : Representation k G V) (ψ : G' →* G) (N : Subgroup G') :
    Coinvariants.ker ((ρ.comp ψ).comp N.subtype) =
      Coinvariants.ker (ρ.comp (N.map ψ).subtype) := by
  rw [MonoidHom.comp_assoc, ← coinvariantsKer_comp_subtype_range, MonoidHom.range_comp,
    Subgroup.range_subtype]

/-- For subgroups `N ≤ P`, the coinvariant kernel of the restriction `ρ|_P` under `N`, viewed as the
subgroup `N.subgroupOf P` of `P`, is the coinvariant kernel of `ρ|_N`. -/
theorem coinvariantsKer_comp_subtype_subgroupOf {k G V : Type*} [CommRing k] [Group G]
    [AddCommGroup V] [Module k V] (ρ : Representation k G V) {N P : Subgroup G} (h : N ≤ P) :
    Coinvariants.ker ((ρ.comp P.subtype).comp (N.subgroupOf P).subtype) =
      Coinvariants.ker (ρ.comp N.subtype) := by
  rw [coinvariantsKer_comp_comp_subtype, Subgroup.map_subgroupOf_eq_of_le h]

/-- For subgroups `N ≤ P`, two vectors have the same class in the coinvariants of `N`, viewed as the
subgroup `N.subgroupOf P` of `P`, exactly if they have the same class in the coinvariants of the
subgroup `N` of `G`. -/
theorem Coinvariants.mk_comp_subtype_subgroupOf_eq_iff {k G V : Type*} [CommRing k] [Group G]
    [AddCommGroup V] [Module k V] (ρ : Representation k G V) {N P : Subgroup G} (h : N ≤ P)
    {v v' : V} :
    mk ((ρ.comp P.subtype).comp (N.subgroupOf P).subtype) v =
        mk ((ρ.comp P.subtype).comp (N.subgroupOf P).subtype) v' ↔
      mk (ρ.comp N.subtype) v = mk (ρ.comp N.subtype) v' := by
  rw [mk_eq_iff, mk_eq_iff, coinvariantsKer_comp_subtype_subgroupOf ρ h]

/-- Let `ψ : H →* G` be a homomorphism of monoids. A linear map that vanishes on the coinvariant
kernel of the restriction of `ρ` along `ψ` is constant on the orbits of `H`. For the inclusion of a
subgroup `N`, this kernel is the span `V(N)` of the vectors `n v - v` with `n ∈ N`. -/
theorem map_apply_eq_of_coinvariantsKer_comp_le {k G H V P : Type*} [CommRing k] [Monoid G]
    [Monoid H] [AddCommGroup V] [Module k V] [AddCommMonoid P] [Module k P]
    (ρ : Representation k G V) {ψ : H →* G} {f : V →ₗ[k] P}
    (hf : Coinvariants.ker (ρ.comp ψ) ≤ LinearMap.ker f) (h : H) (v : V) :
    f (ρ (ψ h) v) = f v := by
  have h0 : f (ρ (ψ h) v - v) = 0 :=
    LinearMap.mem_ker.1 (hf (Coinvariants.mem_ker_of_eq h v _ rfl))
  rw [← sub_add_cancel (ρ (ψ h) v) v, map_add, h0, zero_add]

/-- **Coinvariants of a directed union.** If the subgroup `N` is the union of a nonempty directed
family of subgroups `K i`, a vector lies in the coinvariant kernel of `N` if and only if it lies in
that of some `K i`. -/
theorem mem_coinvariantsKer_comp_subtype_iff_of_directed {k G V ι : Type*} [CommRing k] [Group G]
    [AddCommGroup V] [Module k V] [Nonempty ι] (ρ : Representation k G V) {N : Subgroup G}
    {K : ι → Subgroup G} (hK : Directed (· ≤ ·) K) (hN : N = ⨆ i, K i) {v : V} :
    v ∈ Coinvariants.ker (ρ.comp N.subtype) ↔ ∃ i, v ∈ Coinvariants.ker (ρ.comp (K i).subtype) := by
  have hdir : Directed (· ≤ ·) fun i ↦ Coinvariants.ker (ρ.comp (K i).subtype) :=
    hK.mono_comp (· ≤ ·) (g := fun H : Subgroup G ↦ Coinvariants.ker (ρ.comp H.subtype))
      fun _ _ h ↦ coinvariantsKer_comp_le (ρ.comp (Subgroup.subtype _)) (Subgroup.inclusion h)
  rw [ρ.coinvariantsKer_comp_subtype_eq_iSup hN, Submodule.mem_iSup_of_directed _ hdir]

open scoped Pointwise in
/-- **Coinvariants of a conjugate subgroup.** The operator `ρ g` carries the augmentation submodule
`V(N)`, spanned by the vectors `n v - v` with `n ∈ N`, onto `V(g N g⁻¹)`. -/
theorem map_coinvariantsKer_comp_subtype {k G V : Type*} [CommRing k] [Group G] [AddCommGroup V]
    [Module k V] (ρ : Representation k G V) (g : G) (N : Subgroup G) :
    (Coinvariants.ker (ρ.comp N.subtype)).map (ρ g) =
      Coinvariants.ker (ρ.comp (MulAut.conj g • N).subtype) := by
  let e := ρ.compConjEquiv N.subtype g
  have he : e.toIntertwiningMap.toLinearMap = ρ g :=
    LinearMap.ext (ρ.compConjEquiv_apply N.subtype g)
  rw [← he, e.toIntertwiningMap.map_coinvariantsKer_of_surjective e.surjective,
    ← coinvariantsKer_comp_subtype_range, MonoidHom.range_comp, Subgroup.range_subtype,
    Subgroup.pointwise_smul_def]
  -- `MulDistribMulAction.toMonoidEnd` sends an automorphism to its underlying homomorphism.
  rfl

/-- For a homomorphism `φ : H →* G`, for instance the inclusion of a subgroup, and a vector `v`, the
function `g ↦ [ρ(g) v]` with values in the coinvariants of `H` is invariant under left
multiplication by the elements `φ h`. -/
theorem coinvariantsMk_map_mul_apply {k G H V : Type*} [CommRing k] [Monoid G] [Monoid H]
    [AddCommGroup V] [Module k V] (ρ : Representation k G V) (φ : H →* G) (h : H) (g : G) (v : V) :
    Coinvariants.mk (ρ.comp φ) (ρ (φ h * g) v) = Coinvariants.mk (ρ.comp φ) (ρ g v) := by
  simpa using Coinvariants.mk_self_apply (ρ.comp φ) h (ρ g v)

/-- **Contraction eventually carries `V(N)` into `V(K)`.** Let `N` and `K` be subgroups of `G`, and
let `g x` be a family of elements of `G` such that, along a filter, conjugation by `g x` eventually
carries each element of `N` into `K`. If `v` lies in the span of the vectors `n w - w` with `n ∈ N`,
then `ρ (g x) v` eventually lies in the span of the vectors `k w - w` with `k ∈ K`. -/
theorem eventually_apply_mem_coinvariantsKer {k G V α : Type*} [CommRing k] [Group G]
    [AddCommGroup V] [Module k V] {ρ : Representation k G V} {l : Filter α} {g : α → G}
    {N K : Subgroup G} (hg : ∀ n ∈ N, ∀ᶠ x in l, g x * n * (g x)⁻¹ ∈ K) {v : V}
    (hv : v ∈ Coinvariants.ker (ρ.comp N.subtype)) :
    ∀ᶠ x in l, ρ (g x) v ∈ Coinvariants.ker (ρ.comp K.subtype) := by
  rw [← augmentationSpan_top] at hv
  refine augmentationSpan_induction hv (fun n w _ ↦ ?_) fun v w hv hw ↦ ?_
  · filter_upwards [hg n n.property] with x hx
    have h := Coinvariants.sub_mem_ker (ρ := ρ.comp K.subtype) ⟨_, hx⟩ (ρ (g x) w)
    simpa [← mul_apply_eq_comp, ← map_mul] using h
  · filter_upwards [hv, hw] with x h₁ h₂
    rw [map_add]
    exact add_mem h₁ h₂

/-- Let `f` be an `H`-map from a representation `τ` of a subgroup `H` to a representation `π` of
`G`, and let `N` be a subgroup of `G`. If `w` lies in the coinvariant kernel of `τ` under
`{h ∈ H | g h g⁻¹ ∈ N}`, then `π g (f w)` lies in the coinvariant kernel of `π` under `N`. -/
theorem IntertwiningMap.apply_apply_mem_coinvariantsKer {k G W U : Type*} [CommRing k] [Group G]
    [AddCommGroup W] [Module k W] [AddCommGroup U] [Module k U] {H N : Subgroup G}
    {τ : Representation k H W} {π : Representation k G U}
    (f : IntertwiningMap τ (π.comp H.subtype)) {g : G} {w : W}
    (hw : w ∈ Coinvariants.ker
      (τ.comp ((N.comap (MulAut.conj g).toMonoidHom).subgroupOf H).subtype)) :
    π g (f w) ∈ Coinvariants.ker (π.comp N.subtype) := by
  refine coinvariantsKer_map_le (k := k) (K := k) _
    (fun x ↦ ⟨g * x.val * g⁻¹, by simpa [Subgroup.mem_subgroupOf] using x.property⟩)
    (π g ∘ₗ f.toLinearMap) (fun x v ↦ ?_) (Submodule.mem_map_of_mem hw)
  simp only [LinearMap.comp_apply, IntertwiningMap.toLinearMap_apply, MonoidHom.comp_apply,
    Subgroup.subtype_apply, f.isIntertwining]
  simp [← mul_apply_eq_comp, ← map_mul]

end Representation
