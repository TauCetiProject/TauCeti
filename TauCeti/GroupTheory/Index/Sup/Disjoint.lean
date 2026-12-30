/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Index
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import TauCeti.Algebra.Group.Subgroup.Pi
import TauCeti.GroupTheory.Index.Pi

/-!
# Index after adjoining a subgroup that meets a kernel trivially

Let `f : G →* M` be a homomorphism and `Ξ` a normal subgroup of `G` meeting `ker f` trivially, so
that `f` is injective on `Ξ`. For a subgroup `V ≤ ker f`, the index of `V ⊔ Ξ` splits into the
index of `V` in the kernel and the index of the image `f(Ξ)` in the image of `f`:

`[G : V ⊔ Ξ] = [ker f : V] · [f(G) : f(Ξ)]`.

The typical instance is a degree map on an idele class group: `V` is a group of units, which has
degree zero, and `Ξ` is a lattice on which the degree is injective. The formula then says that the
quotient by `V ⊔ Ξ` is finite as soon as `V` has finite index in the degree-zero part and the
degrees of `Ξ` have finite index among all degrees.

The first factor comes from a general fact: adjoining a normal subgroup `N` that meets `K`
trivially does not change the index of a subgroup `V ≤ K` in `K`. The second is the identification
of `ker f ⊔ Ξ` with the preimage of `f(Ξ)`.

A subgroup `Ξ` meeting `ker f` trivially whose image `f(Ξ)` has finite index in `f(G)` is called a
*lattice for `f`*. For the degree map of an idele class group these are the central lattices, and
the formula above shows that `G / (V ⊔ Ξ)` is finite whenever `V` has finite index in a subgroup
of finite index of `ker f`.

## Main definitions

* `Subgroup.IsLatticeFor`: subgroups on which `f` is injective, with image of finite index in the
  image of `f`.

## Main results

* `Subgroup.relIndex_sup_sup_of_disjoint`: `[K ⊔ N : V ⊔ N] = [K : V]` for `V ≤ K`, `N` normal
  and `K ⊓ N = 1`.
* `Subgroup.index_sup_ker`: `[G : Ξ ⊔ ker f] = [f(G) : f(Ξ)]`.
* `Subgroup.index_sup_of_disjoint_ker`: the displayed formula.
* `Subgroup.IsLatticeFor.of_le`: finite-index subgroups of lattices for `f` are lattices for `f`.
* `Subgroup.IsLatticeFor.index_sup`, `Subgroup.IsLatticeFor.finiteIndex_sup`: the index formula
  `[G : V ⊔ Ξ] = [U : V] · [ker f : U] · [f(G) : f(Ξ)]` for `V ≤ U ≤ ker f` and the resulting
  finiteness of `G / (V ⊔ Ξ)`.
* `Subgroup.isLatticeFor_pi_iff`: a product of subgroups is a lattice for a product of
  homomorphisms over a finite index type exactly when each factor is a lattice.
-/

public section

namespace Subgroup

variable {G M : Type*} [Group G] [Group M]

/-- **Adjoining a normal subgroup that meets `K` trivially preserves indices in `K`**: for
`V ≤ K` and a normal subgroup `N` with `K ⊓ N = 1`, `[K ⊔ N : V ⊔ N] = [K : V]`. -/
@[to_additive /-- **Adjoining a normal additive subgroup that meets `K` trivially preserves
indices in `K`**: for `V ≤ K` and a normal additive subgroup `N` with `K ⊓ N = 0`,
`[K ⊔ N : V ⊔ N] = [K : V]`. -/]
theorem relIndex_sup_sup_of_disjoint {V K N : Subgroup G} [N.Normal] (hVK : V ≤ K)
    (hKN : Disjoint K N) : (V ⊔ N).relIndex (K ⊔ N) = V.relIndex K := by
  -- Pass to `G ⧸ N`, on which `K` embeds because it meets `N` trivially.
  set q := QuotientGroup.mk' N
  have hinj : Function.Injective (q.comp K.subtype) := by
    refine (injective_iff_map_eq_one _).2 fun x hx ↦ ?_
    have hxN : (x : G) ∈ N := (QuotientGroup.eq_one_iff (x : G)).1 hx
    exact Subtype.ext (hKN.le_bot ⟨x.property, hxN⟩)
  have hV : (V.subgroupOf K).map (q.comp K.subtype) = V.map q := by
    rw [← map_map, subgroupOf_map_subtype, inf_of_le_left hVK]
  have hK : (⊤ : Subgroup K).map (q.comp K.subtype) = K.map q := by
    rw [← map_map, ← MonoidHom.range_eq_map, range_subtype]
  have h := relIndex_map_map_of_injective (V.subgroupOf K) ⊤ hinj
  rw [hV, hK, relIndex_top_right, relIndex_map_map, QuotientGroup.ker_mk'] at h
  exact h

/-- **The preimage of the image of a subgroup**: `ker f ⊔ Ξ` has index `[f(G) : f(Ξ)]` in `G`. -/
@[to_additive /-- **The preimage of the image of an additive subgroup**: `ker f ⊔ Ξ` has index
`[f(G) : f(Ξ)]` in `G`. -/]
theorem index_sup_ker (f : G →* M) (Ξ : Subgroup G) :
    (Ξ ⊔ f.ker).index = (Ξ.map f).relIndex f.range := by
  rw [← comap_map_eq, index_comap]

/-- **Index of `V ⊔ Ξ` for a subgroup `Ξ` meeting a kernel trivially**: if `Ξ` is normal and meets
`ker f` trivially and `V ≤ ker f`, then `[G : V ⊔ Ξ] = [ker f : V] · [f(G) : f(Ξ)]`. -/
@[to_additive /-- **Index of `V ⊔ Ξ` for an additive subgroup `Ξ` meeting a kernel trivially**:
if `Ξ` is normal and meets `ker f` trivially and `V ≤ ker f`, then
`[G : V ⊔ Ξ] = [ker f : V] · [f(G) : f(Ξ)]`. -/]
theorem index_sup_of_disjoint_ker (f : G →* M) {V Ξ : Subgroup G} [Ξ.Normal] (hV : V ≤ f.ker)
    (hΞ : Disjoint Ξ f.ker) :
    (V ⊔ Ξ).index = V.relIndex f.ker * (Ξ.map f).relIndex f.range := by
  rw [← relIndex_mul_index (sup_le_sup_right hV Ξ), relIndex_sup_sup_of_disjoint hV hΞ.symm,
    sup_comm f.ker, index_sup_ker]

/-- **A lattice for an additive homomorphism** `f : G →+ M`: an additive subgroup `Ξ` on which `f`
is injective, that is, which meets `ker f` trivially, and whose image `f(Ξ)` has finite index in
the image of `f`. -/
structure _root_.AddSubgroup.IsLatticeFor {G M : Type*} [AddGroup G] [AddGroup M] (f : G →+ M)
    (Ξ : AddSubgroup G) : Prop where
  /-- Only zero of `Ξ` lies in the kernel. -/
  disjoint_ker : Disjoint Ξ f.ker
  /-- The image of `Ξ` has finite index in the image of `f`. -/
  relIndex_map_ne_zero : (Ξ.map f).relIndex f.range ≠ 0

/-- **A lattice for a homomorphism** `f : G →* M`: a subgroup `Ξ` on which `f` is injective, that
is, which meets `ker f` trivially, and whose image `f(Ξ)` has finite index in the image of `f`. For
the degree map of an idele class group these are the central lattices. -/
@[to_additive]
structure IsLatticeFor (f : G →* M) (Ξ : Subgroup G) : Prop where
  /-- Only the identity of `Ξ` lies in the kernel. -/
  disjoint_ker : Disjoint Ξ f.ker
  /-- The image of `Ξ` has finite index in the image of `f`. -/
  relIndex_map_ne_zero : (Ξ.map f).relIndex f.range ≠ 0

namespace IsLatticeFor

variable {f : G →* M} {Ξ : Subgroup G}

/-- **The kernel detects the identity in a lattice.** -/
@[to_additive /-- **The kernel detects zero in a lattice.** -/]
theorem eq_one_of_map_eq_one (h : IsLatticeFor f Ξ) {ξ : G} (hξ : ξ ∈ Ξ) (hf : f ξ = 1) :
    ξ = 1 :=
  h.disjoint_ker.le_bot ⟨hξ, f.mem_ker.2 hf⟩

/-- A homomorphism is injective on a lattice for it. -/
@[to_additive /-- An additive homomorphism is injective on a lattice for it. -/]
theorem injOn (h : IsLatticeFor f Ξ) : Set.InjOn f Ξ :=
  fun x hx y hy hxy ↦ div_eq_one.1 <| h.eq_one_of_map_eq_one (div_mem hx hy) <| by
    rw [map_div, hxy, div_self']

/-- **The quotient by the kernel and a lattice is finite.** -/
@[to_additive /-- **The quotient by the kernel and a lattice is finite.** -/]
theorem finiteIndex_sup_ker (h : IsLatticeFor f Ξ) : (Ξ ⊔ f.ker).FiniteIndex :=
  ⟨by rw [index_sup_ker]; exact h.relIndex_map_ne_zero⟩

/-- **A finite-index subgroup of a lattice is a lattice.** -/
@[to_additive /-- **A finite-index additive subgroup of a lattice is a lattice.** -/]
theorem of_le (h : IsLatticeFor f Ξ) {Ξ' : Subgroup G} (hle : Ξ' ≤ Ξ) (hfin : Ξ'.relIndex Ξ ≠ 0) :
    IsLatticeFor f Ξ' where
  disjoint_ker := h.disjoint_ker.mono_left hle
  relIndex_map_ne_zero := by
    have hmap : (Ξ'.map f).relIndex (Ξ.map f) = Ξ'.relIndex Ξ := by
      rw [relIndex_map_map, relIndex_sup_sup_of_disjoint hle h.disjoint_ker]
    rw [← relIndex_mul_relIndex _ _ _ (map_mono hle) (map_le_range f Ξ), hmap]
    exact mul_ne_zero hfin h.relIndex_map_ne_zero

/-- **The index formula for a normal lattice**: for subgroups `V ≤ U ≤ ker f`,
`[G : V ⊔ Ξ] = [U : V] · [ker f : U] · [f(G) : f(Ξ)]`. Indices are `0` when infinite. -/
@[to_additive /-- **The index formula for a normal additive lattice**: for additive subgroups
`V ≤ U ≤ ker f`, `[G : V ⊔ Ξ] = [U : V] · [ker f : U] · [f(G) : f(Ξ)]`. Indices are `0` when
infinite. -/]
theorem index_sup [Ξ.Normal] (h : IsLatticeFor f Ξ) {U V : Subgroup G} (hVU : V ≤ U)
    (hU : U ≤ f.ker) :
    (V ⊔ Ξ).index = V.relIndex U * U.relIndex f.ker * (Ξ.map f).relIndex f.range := by
  rw [index_sup_of_disjoint_ker f (hVU.trans hU) h.disjoint_ker,
    ← relIndex_mul_relIndex _ _ _ hVU hU]

/-- **Finiteness modulo a normal lattice**: if `U ≤ ker f` has finite index in `ker f`, then
`V ⊔ Ξ` has finite index in `G` for every subgroup `V` meeting `U` in a subgroup of finite index. -/
@[to_additive /-- **Finiteness modulo a normal additive lattice**: if `U ≤ ker f` has finite index
in `ker f`, then `V ⊔ Ξ` has finite index in `G` for every additive subgroup `V` meeting `U` in an
additive subgroup of finite index. -/]
theorem finiteIndex_sup [Ξ.Normal] (h : IsLatticeFor f Ξ) {U V : Subgroup G} (hU : U ≤ f.ker)
    (hUker : U.relIndex f.ker ≠ 0) (hV : V.relIndex U ≠ 0) : (V ⊔ Ξ).FiniteIndex := by
  -- Apply the index formula to `V ⊓ U`, which has the same relative index in `U`.
  have : (V ⊓ U ⊔ Ξ).FiniteIndex := ⟨by
    rw [h.index_sup inf_le_right hU, inf_relIndex_right]
    exact mul_ne_zero (mul_ne_zero hV hUker) h.relIndex_map_ne_zero⟩
  exact finiteIndex_of_le (sup_le_sup_right (inf_le_left (b := U)) Ξ)

end IsLatticeFor

section Pi

variable {η : Type*} {f g : η → Type*} [∀ i, Group (f i)] [∀ i, Group (g i)]

/-- **Lattices for a product of homomorphisms**: over a finite index type, a product of subgroups
is a lattice for `MonoidHom.piMap φ` exactly when each factor `Ξ i` is a lattice for `φ i`. -/
@[to_additive /-- **Lattices for a product of additive homomorphisms**: over a finite index type,
a product of additive subgroups is a lattice for `AddMonoidHom.piMap φ` exactly when each factor
`Ξ i` is a lattice for `φ i`. -/]
theorem isLatticeFor_pi_iff [Finite η] {φ : ∀ i, f i →* g i} {Ξ : ∀ i, Subgroup (f i)} :
    (pi Set.univ Ξ).IsLatticeFor (MonoidHom.piMap φ) ↔ ∀ i, (Ξ i).IsLatticeFor (φ i) := by
  have := Fintype.ofFinite η
  have hdisj : Disjoint (pi Set.univ Ξ) (MonoidHom.piMap φ).ker ↔
      ∀ i, Disjoint (Ξ i) (φ i).ker := by
    simp_rw [MonoidHom.ker_piMap, disjoint_iff, ← pi_inf, pi_eq_bot_iff]
  have hidx : ((pi Set.univ Ξ).map (MonoidHom.piMap φ)).relIndex (MonoidHom.piMap φ).range =
      ∏ i, ((Ξ i).map (φ i)).relIndex (φ i).range := by
    rw [map_piMap_pi, MonoidHom.range_piMap, TauCeti.subgroup_relIndex_pi_univ]
  constructor
  · intro h i
    exact ⟨hdisj.1 h.disjoint_ker i,
      (Finset.prod_ne_zero_iff.1 (hidx ▸ h.relIndex_map_ne_zero)) i (Finset.mem_univ i)⟩
  · intro h
    exact ⟨hdisj.2 fun i ↦ (h i).disjoint_ker,
      hidx ▸ Finset.prod_ne_zero_iff.2 fun i _ ↦ (h i).relIndex_map_ne_zero⟩

end Pi

end Subgroup
