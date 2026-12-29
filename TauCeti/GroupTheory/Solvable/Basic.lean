/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.IsPerfect
public import Mathlib.GroupTheory.Solvable
public import Mathlib.Order.SupClosed
public import TauCeti.GroupTheory.Commutator.Basic
import Mathlib.Data.SetLike.Fintype
import Mathlib.GroupTheory.QuotientGroup.Simple
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Order.Atoms.Finite
import TauCeti.Algebra.Group.Subgroup.Finite
import TauCeti.Algebra.Group.Subgroup.Map
import TauCeti.GroupTheory.Subgroup.InvertingInvolution

/-!
# Derived words and solvable groups

The `n`th derived word evaluates a perfect binary argument tree of depth `n` by balanced
commutators: the zeroth word is one group element, and the successor word is the commutator of two
copies of the preceding word. This file proves that its values generate the `n`th derived subgroup.
Consequently, a group is solvable exactly when one derived word is identically one. It also records
that solvability is invariant under isomorphism, and the characterization of solvability for
direct products via the two surjective projections and the converse product instance, that a
nontrivial finite solvable group has a normal subgroup of prime index, and that in a perfect group
a normal subgroup supplemented by a solvable subgroup, or by a subgroup normalizing a solvable
subgroup whose conjugates generate the group, is the whole group; hence a proper normal subgroup of
a perfect group with a simple quotient by a solvable normal subgroup `N` lies in `N`. A group is
solvable when every element outside some proper subgroup squares to one. Finally, the image of a
homomorphism is solvable as soon as the image of a normal subgroup with solvable quotient is.

The identity formulation is useful when a group is represented by an affine scheme: an identity
between derived words can be checked on a schematically dense family of points, while the
subgroup-valued definition of the derived series cannot be compared pointwise in that way.

## Main declarations

* `MulEquiv.isSolvable_congr`: isomorphic groups are solvable together.
* `TauCeti.isSolvable_prod_iff`: `G × H` is solvable if and only if both `G` and `H` are.
* `Pi.isSolvable`: a product of finitely many solvable groups is solvable.
* `Group.IsSolvable.exists_normal_index_prime`: a nontrivial finite solvable group has a normal
  subgroup of prime index.
* `Group.IsSolvable.induction_normal_index_prime`: induction for finite solvable groups, from a
  normal subgroup of prime index to the whole group.
* `Subgroup.exists_normal_le_index_prime`: a proper normal subgroup with finite solvable
  quotient lies in a normal subgroup of prime index.
* `Subgroup.Normal.eq_top_of_self_sup_eq_top_of_isSolvable`: in a perfect group, a normal
  subgroup supplemented by a solvable subgroup is the whole group.
* `Subgroup.Normal.le_of_isSimpleGroup_quotient`: in a perfect group with a simple quotient by a
  solvable normal subgroup `N`, every proper normal subgroup lies in `N`.
* `Subgroup.Normal.eq_top_of_self_sup_eq_top_of_le_normalizer`: in a perfect group, a normal
  subgroup supplemented by a subgroup normalizing a solvable subgroup whose conjugates generate the
  group is the whole group.
* `Group.isSolvable_of_forall_notMem_mul_self_eq_one`: a group with a proper subgroup outside
  which every element squares to one is solvable.
* `MonoidHom.isSolvable_range_of_isSolvable_map`: a homomorphism whose image of a normal subgroup
  with solvable quotient is solvable has solvable image.
* `Subgroup.isSolvable_sup_of_le_normalizer`: two solvable subgroups generate a solvable subgroup
  when the first normalizes the second.
* `MonoidHom.isSolvable_comap`: the preimage of a solvable subgroup under a homomorphism with
  solvable kernel is solvable.
* `TauCeti.DerivedWordArgs`: the recursively paired arguments of a derived word.
* `TauCeti.derivedWord`: the balanced iterated commutator word.
* `TauCeti.map_derivedWord`: derived words commute with group homomorphisms.
* `TauCeti.derivedSeries_eq_closure_range_derivedWord`: the values of the `n`th derived word
  generate the `n`th derived subgroup.
* `TauCeti.derivedWord_mem_derivedSeries`: derived-word values lie in the corresponding derived
  subgroup.
* `TauCeti.derivedSeries_eq_bot_iff_derivedWord_eq_one`: a fixed derived subgroup vanishes exactly
  when its derived word is identically one.
* `TauCeti.isSolvable_iff_exists_derivedWord_eq_one`: solvability is equivalent to a derived-word
  identity.

This is a prerequisite for descending geometric solvability along schematically dense morphisms
from smooth affine groups, which is done in `TauCeti.Algebra.AlgebraicGroup.Solvable.Reduced`.
-/

public section

open scoped commutatorElement

universe u v

namespace TauCeti

/-- Isomorphic groups are solvable together. -/
theorem _root_.MulEquiv.isSolvable_congr {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    Group.IsSolvable G ↔ Group.IsSolvable H :=
  ⟨fun _ ↦ Group.isSolvable_of_surjective (f := e.toMonoidHom) e.surjective,
    fun _ ↦ Group.isSolvable_of_surjective (f := e.symm.toMonoidHom) e.symm.surjective⟩

/-- A direct product of groups is solvable exactly when both of its factors are. -/
@[simp]
theorem isSolvable_prod_iff {G H : Type*} [Group G] [Group H] :
    Group.IsSolvable (G × H) ↔ Group.IsSolvable G ∧ Group.IsSolvable H :=
  ⟨fun _ ↦ ⟨Group.isSolvable_of_surjective (f := MonoidHom.fst G H) fun x ↦ ⟨(x, 1), rfl⟩,
      Group.isSolvable_of_surjective (f := MonoidHom.snd G H) fun x ↦ ⟨(1, x), rfl⟩⟩,
    fun ⟨_, _⟩ ↦ inferInstance⟩

/-- A product of finitely many solvable groups is solvable: its derived series is bounded, in
each coordinate, by the derived series of the factor. -/
instance _root_.Pi.isSolvable {ι : Type*} [Finite ι] {G : ι → Type*} [∀ i, Group (G i)]
    [∀ i, Group.IsSolvable (G i)] : Group.IsSolvable (∀ i, G i) := by
  cases nonempty_fintype ι
  choose n hn using fun i ↦ (‹∀ i, Group.IsSolvable (G i)› i).solvable
  refine ⟨⟨Finset.univ.sup n, eq_bot_iff.mpr fun x hx ↦ Subgroup.mem_bot.mpr (funext fun i ↦ ?_)⟩⟩
  have hi := Subgroup.map_derivedSeries_le_derivedSeries (Pi.evalMonoidHom G i) (Finset.univ.sup n)
    (Subgroup.mem_map_of_mem _ hx)
  rw [Pi.one_apply, ← Subgroup.mem_bot, ← hn i]
  exact Subgroup.derivedSeries_antitone _ (Finset.le_sup (Finset.mem_univ i)) hi

/-- A nontrivial finite solvable group has a normal subgroup of prime index. It is the first step of
a composition series with cyclic factors of prime order, and is what an induction on the order of a
finite solvable group descends along. -/
theorem _root_.Group.IsSolvable.exists_normal_index_prime (G : Type*) [Group G] [Finite G]
    [Group.IsSolvable G] [Nontrivial G] : ∃ N : Subgroup G, N.Normal ∧ N.index.Prime := by
  -- A maximal subgroup `M` above the proper commutator subgroup is normal, and `G ⧸ M` is simple
  -- and commutative, hence of prime order.
  obtain h | ⟨M, hM, hle⟩ := IsCoatomic.eq_top_or_exists_le_coatom (commutator G)
  · exact absurd h (Group.IsSolvable.commutator_lt_top_of_nontrivial G).ne
  have : M.Normal := .of_commutator_le (G := G) hle
  have := Subgroup.Normal.quotient_commutative_iff_commutator_le.mpr hle
  exact ⟨M, inferInstance,
    M.index_eq_card ▸ Group.is_simple_iff_prime_card.mp (Group.isSimpleGroup_of_isCoatom hM)⟩

/-- **Induction for finite solvable groups along normal subgroups of prime index.** A property of
finite solvable groups holds for all of them if it holds for trivial groups and passes from a normal
subgroup `N` of prime index in `G` to `G`. -/
theorem _root_.Group.IsSolvable.induction_normal_index_prime
    {motive : ∀ (G : Type u) [Group G] [Finite G] [Group.IsSolvable G], Prop}
    (subsingleton : ∀ (G : Type u) [Group G] [Finite G] [Group.IsSolvable G] [Subsingleton G],
      motive G)
    (step : ∀ (G : Type u) [Group G] [Finite G] [Group.IsSolvable G] (N : Subgroup G) [N.Normal],
      N.index.Prime → motive N → motive G)
    (G : Type u) [Group G] [Finite G] [Group.IsSolvable G] : motive G := by
  induction hn : Nat.card G using Nat.strong_induction_on generalizing G with
  | ind n ih =>
    subst hn
    rcases subsingleton_or_nontrivial G with _ | _
    · exact subsingleton G
    obtain ⟨N, hN, hp⟩ := Group.IsSolvable.exists_normal_index_prime G
    have hlt := N.card_lt_card_of_ne_top fun h ↦ hp.ne_one (Subgroup.index_eq_one.2 h)
    exact step G N hp (ih _ hlt N rfl)

/-- A proper normal subgroup with finite solvable quotient lies in a normal subgroup of prime
index: the preimage of a normal subgroup of prime index of the quotient. -/
theorem _root_.Subgroup.exists_normal_le_index_prime {G : Type*} [Group G] (H : Subgroup G)
    [H.Normal] [Finite (G ⧸ H)] [Group.IsSolvable (G ⧸ H)] (hH : H ≠ ⊤) :
    ∃ N : Subgroup G, N.Normal ∧ H ≤ N ∧ N.index.Prime := by
  have : Nontrivial (G ⧸ H) := QuotientGroup.nontrivial_iff.mpr hH
  obtain ⟨N, hN, hp⟩ := Group.IsSolvable.exists_normal_index_prime (G ⧸ H)
  refine ⟨N.comap (QuotientGroup.mk' H), hN.comap _,
    (QuotientGroup.ker_mk' H).ge.trans (MonoidHom.ker_le_comap _ _), ?_⟩
  rwa [Subgroup.index_comap_of_surjective _ (QuotientGroup.mk'_surjective H)]

/-- In a perfect group, a normal subgroup `N` supplemented by a solvable subgroup `H`, in the sense
that `N ⊔ H = ⊤`, is the whole group: the quotient by `N` is both perfect and a solvable image of
`H`. This is the solvable analogue of
`Subgroup.Normal.commutator_le_of_self_sup_commutative_eq_top`. -/
theorem _root_.Subgroup.Normal.eq_top_of_self_sup_eq_top_of_isSolvable {G : Type*} [Group G]
    [Group.IsPerfect G] {N : Subgroup G} [N.Normal] {H : Subgroup G} (hNH : N ⊔ H = ⊤)
    [Group.IsSolvable H] : N = ⊤ := by
  by_contra hN
  have : Nontrivial (G ⧸ N) := QuotientGroup.nontrivial_iff.mpr hN
  have hrange : ((QuotientGroup.mk' N).comp H.subtype).range = ⊤ := by
    rw [MonoidHom.range_comp, Subgroup.range_subtype, QuotientGroup.map_mk'_eq_top]
    exact hNH
  exact Group.IsPerfect.not_isSolvable (G ⧸ N)
    (Group.isSolvable_of_surjective (MonoidHom.range_eq_top.mp hrange))

/-- In a perfect group `G` whose quotient by a solvable normal subgroup `N` is simple, every proper
normal subgroup `K` is contained in `N`: otherwise `K` maps onto the simple quotient, so `K ⊔ N = ⊤`
and `Subgroup.Normal.eq_top_of_self_sup_eq_top_of_isSolvable` forces `K = ⊤`. -/
theorem _root_.Subgroup.Normal.le_of_isSimpleGroup_quotient {G : Type*} [Group G]
    [Group.IsPerfect G] {K : Subgroup G} (hK : K.Normal) (hK' : K ≠ ⊤) {N : Subgroup G} [N.Normal]
    [Group.IsSolvable N] [IsSimpleGroup (G ⧸ N)] : K ≤ N := by
  let π := QuotientGroup.mk' N
  rcases (hK.map π (QuotientGroup.mk'_surjective _)).eq_bot_or_eq_top with hb | ht
  · rw [← QuotientGroup.ker_mk' N]
    exact (Subgroup.map_eq_bot_iff K).1 hb
  · have hsup := Subgroup.comap_map_eq π K
    rw [ht, Subgroup.comap_top, QuotientGroup.ker_mk'] at hsup
    have := hK
    exact absurd (Subgroup.Normal.eq_top_of_self_sup_eq_top_of_isSolvable hsup.symm) hK'

/-- In a perfect group, let `U` be a solvable subgroup whose conjugates generate the group, and let
`B` normalize `U`. Then a normal subgroup `H` supplemented by `B`, in the sense that `H ⊔ B = ⊤`, is
the whole group: modulo `H` the image of `B` is everything, so the image of `U` is normal and hence
everything, and `Subgroup.Normal.eq_top_of_self_sup_eq_top_of_isSolvable` applies to `U`. -/
theorem _root_.Subgroup.Normal.eq_top_of_self_sup_eq_top_of_le_normalizer {G : Type*} [Group G]
    [Group.IsPerfect G] {H : Subgroup G} [H.Normal] {B U : Subgroup G} [Group.IsSolvable U]
    (hBU : B ≤ Subgroup.normalizer (U : Set G)) (hU : Subgroup.normalClosure (U : Set G) = ⊤)
    (hHB : H ⊔ B = ⊤) : H = ⊤ := by
  have hπ := QuotientGroup.mk'_surjective H
  have : (U.map (QuotientGroup.mk' H)).Normal := by
    rw [← Subgroup.normalizer_eq_top_iff, eq_top_iff, ← QuotientGroup.map_mk'_eq_top.mpr hHB]
    exact (Subgroup.map_mono hBU).trans (Subgroup.le_normalizer_map _)
  refine Subgroup.Normal.eq_top_of_self_sup_eq_top_of_isSolvable (H := U)
    (QuotientGroup.map_mk'_eq_top.mp ?_)
  rw [eq_top_iff, ← Subgroup.map_top_of_surjective _ hπ, ← hU, Subgroup.map_normalClosure _ _ hπ]
  exact Subgroup.normalClosure_le_normal (Subgroup.coe_map _ U).ge

/-- A group with a proper subgroup `M` such that every element outside `M` squares to one is
solvable. Conjugation by any element outside `M` inverts `M`, so `M` is normal and commutative, and
every element of `G ⧸ M` squares to one, so the quotient is commutative as well. -/
theorem _root_.Group.isSolvable_of_forall_notMem_mul_self_eq_one {G : Type*} [Group G]
    {M : Subgroup G} (hM : M ≠ ⊤) (h : ∀ x ∉ M, x * x = 1) :
    Group.IsSolvable G := by
  have hinv : ∀ x ∉ M, ∀ m ∈ M, x * m * x⁻¹ = m⁻¹ := fun x hx m hm ↦ by
    have hxm : x * m ∉ M := fun hxm ↦ hx (by simpa using M.mul_mem hxm (M.inv_mem hm))
    rw [inv_eq_of_mul_eq_one_right (h x hx)]
    exact eq_inv_of_mul_eq_one_left (by simpa only [mul_assoc] using h _ hxm)
  have : M.Normal := ⟨fun m hm g ↦ by
    by_cases hg : g ∈ M
    · exact M.mul_mem (M.mul_mem hg hm) (M.inv_mem hg)
    · exact hinv g hg m hm ▸ M.inv_mem hm⟩
  obtain ⟨x, hx⟩ := SetLike.exists_notMem_of_ne_top M hM
  have hsq : ∀ q : G ⧸ M, q * q = 1 := fun q ↦ by
    induction q using QuotientGroup.induction_on with
    | H g =>
      by_cases hg : g ∈ M
      · rw [(QuotientGroup.eq_one_iff g).mpr hg, one_mul]
      · rw [← QuotientGroup.mk_mul, h g hg, QuotientGroup.mk_one]
  rw [Group.isSolvable_iff_subgroup_quotient M]
  have := Subgroup.isMulCommutative_of_conj_eq_inv (hinv x hx)
  exact ⟨inferInstance, Group.isSolvable_of_comm fun a b ↦ (Commute.of_orderOf_dvd_two
    (fun q ↦ orderOf_dvd_of_pow_eq_one ((sq q).trans (hsq q))) a b).eq⟩

/-- If a homomorphism `f` maps a normal subgroup `N` with solvable quotient onto a solvable
subgroup, then the whole image of `f` is solvable: the image of `N` is normal in the image of `f`,
with quotient a quotient of `G ⧸ N`. -/
theorem _root_.MonoidHom.isSolvable_range_of_isSolvable_map {G H : Type*} [Group G] [Group H]
    (f : G →* H) (N : Subgroup G) [N.Normal] [Group.IsSolvable (G ⧸ N)]
    [Group.IsSolvable (N.map f)] : Group.IsSolvable f.range := by
  let M : Subgroup f.range := N.map f.rangeRestrict
  have : M.Normal := Subgroup.Normal.map ‹_› _ f.rangeRestrict_surjective
  have hM : M.map f.range.subtype = N.map f := by
    rw [Subgroup.map_map, MonoidHom.subtype_comp_rangeRestrict]
  have : Group.IsSolvable M := ((M.equivMapOfInjective _ f.range.subtype_injective).trans
    (MulEquiv.subgroupCongr hM)).isSolvable_congr.mpr inferInstance
  have : Group.IsSolvable (f.range ⧸ M) := Group.isSolvable_of_surjective
    (QuotientGroup.map_surjective_of_surjective (N := N) M f.rangeRestrict
      (QuotientGroup.mk_surjective.comp f.rangeRestrict_surjective) (Subgroup.le_comap_map _ _))
  exact Group.isSolvable_of_subgroup_quotient M

/-- Two solvable subgroups generate a solvable subgroup when the first normalizes the second. -/
theorem _root_.Subgroup.isSolvable_sup_of_le_normalizer {G : Type*} [Group G]
    (H N : Subgroup G) [Group.IsSolvable H] [Group.IsSolvable N]
    (hHN : H ≤ Subgroup.normalizer N) : Group.IsSolvable (H ⊔ N : Subgroup G) := by
  let := Subgroup.normal_subgroupOf_of_le_normalizer hHN
  let := Subgroup.normal_subgroupOf_sup_of_le_normalizer hHN
  have hN : N ≤ H ⊔ N := le_sup_right
  let e := N.subgroupOfEquivOfLe hN
  have : Group.IsSolvable (N.subgroupOf (H ⊔ N)) :=
    e.isSolvable_congr.mpr inferInstance
  have : Group.IsSolvable ((H ⊔ N : Subgroup G) ⧸ N.subgroupOf (H ⊔ N)) :=
    (QuotientGroup.quotientInfEquivProdNormalizerQuotient H N hHN).isSolvable_congr.mp
      inferInstance
  exact Group.isSolvable_of_subgroup_quotient (N.subgroupOf (H ⊔ N))

/-- The preimage of a solvable subgroup under a homomorphism with solvable kernel is solvable. -/
theorem _root_.MonoidHom.isSolvable_comap {G K : Type*} [Group G] [Group K] (f : G →* K)
    [Group.IsSolvable f.ker] (N : Subgroup K) [Group.IsSolvable N] :
    Group.IsSolvable (N.comap f) := by
  let g := f.subgroupComap N
  have hg : N.subtype.comp g = f.domRestrict (N.comap f) := rfl
  have hgker : g.ker = f.ker.subgroupOf (N.comap f) := by
    rw [← MonoidHom.ker_comp_of_injective g N.subtype N.subtype_injective,
      hg, MonoidHom.ker_domRestrict]
  have : Group.IsSolvable g.ker := hgker.symm ▸
    (f.ker.subgroupOfEquivOfLe (f.ker_le_comap N)).isSolvable_congr.mpr inferInstance
  exact Group.isSolvable_of_ker_le_range g.ker.subtype g (by simp)

/-- Normal solvable subgroups are closed under binary joins. -/
theorem _root_.Subgroup.supClosed_normal_isSolvable {G : Type*} [Group G] :
    SupClosed {N : Subgroup G | N.Normal ∧ Group.IsSolvable N} := by
  rintro H ⟨hHn, hHs⟩ N ⟨hNn, hNs⟩
  let := hHn
  let := hHs
  let := hNn
  let := hNs
  exact ⟨inferInstance, Subgroup.isSolvable_sup_of_le_normalizer H N
    Subgroup.le_normalizer_of_normal⟩

/-- The argument trees for derived words. A tree at depth zero is one group element, and a tree at
successor depth consists of two argument trees of the preceding depth. -/
inductive DerivedWordArgs (G : Type u) : ℕ → Type u
  | leaf : G → DerivedWordArgs G 0
  | node : DerivedWordArgs G n → DerivedWordArgs G n → DerivedWordArgs G (n + 1)

namespace DerivedWordArgs

/-- Apply a function to every entry in the arguments of a derived word. -/
def map {G : Type u} {H : Type v} (f : G → H) :
    (n : ℕ) → DerivedWordArgs G n → DerivedWordArgs H n
  | 0, .leaf x => .leaf (f x)
  | _ + 1, .node x y => .node (map f _ x) (map f _ y)

@[simp]
theorem map_leaf {G : Type u} {H : Type v} (f : G → H) (x : G) :
    map f 0 (.leaf x) = .leaf (f x) :=
  (rfl)

@[simp]
theorem map_node {G : Type u} {H : Type v} (f : G → H) (n : ℕ)
    (x y : DerivedWordArgs G n) :
    map f (n + 1) (.node x y) = .node (map f n x) (map f n y) :=
  (rfl)

/-- Mapping the identity function leaves derived-word arguments unchanged. -/
@[simp]
theorem map_id {G : Type u} (n : ℕ) (x : DerivedWordArgs G n) :
    map id n x = x := by
  induction n with
  | zero =>
      obtain ⟨x⟩ := x
      rw [map_leaf, id_eq]
  | succ n ih =>
      obtain ⟨x, y⟩ := x
      rw [map_node, ih, ih]

/-- Successive maps of derived-word arguments compose pointwise. -/
theorem map_comp {G : Type u} {H : Type v} {K : Type*} (g : H → K) (f : G → H)
    (n : ℕ) (x : DerivedWordArgs G n) :
    map (g ∘ f) n x = map g n (map f n x) := by
  induction n with
  | zero =>
      obtain ⟨x⟩ := x
      rw [map_leaf, map_leaf, map_leaf, Function.comp_apply]
  | succ n ih =>
      obtain ⟨x, y⟩ := x
      rw [map_node, map_node, map_node, ih, ih]

end DerivedWordArgs

/-- Evaluate a depth-`n` argument tree by balanced commutators: a leaf evaluates to its element,
and a node to the commutator of the values of its two subtrees. Its values generate
`Subgroup.derivedSeries G n` (`derivedSeries_eq_closure_range_derivedWord`). -/
def derivedWord (G : Type u) [Group G] :
    (n : ℕ) → DerivedWordArgs G n → G
  | 0, .leaf x => x
  | _ + 1, .node x y => ⁅derivedWord G _ x, derivedWord G _ y⁆

@[simp]
theorem derivedWord_leaf (G : Type u) [Group G] (x : G) :
    derivedWord G 0 (.leaf x) = x :=
  (rfl)

@[simp]
theorem derivedWord_node (G : Type u) [Group G] (n : ℕ)
    (x y : DerivedWordArgs G n) :
    derivedWord G (n + 1) (.node x y) = ⁅derivedWord G n x, derivedWord G n y⁆ :=
  (rfl)

/-- Derived words commute with group homomorphisms. -/
@[simp]
theorem map_derivedWord {G : Type u} {H : Type v} {F : Type*} [Group G] [Group H]
    [FunLike F G H] [MonoidHomClass F G H] (f : F) (n : ℕ) (x : DerivedWordArgs G n) :
    f (derivedWord G n x) = derivedWord H n (DerivedWordArgs.map f n x) := by
  induction n with
  | zero =>
      obtain ⟨x⟩ := x
      rfl
  | succ n ih =>
      obtain ⟨x, y⟩ := x
      rw [DerivedWordArgs.map_node, derivedWord_node, derivedWord_node,
        map_commutatorElement, ih, ih]

/-- Conjugating a derived-word value amounts to conjugating each of its arguments. -/
private theorem conj_derivedWord (G : Type u) [Group G] (g : G) (n : ℕ)
    (x : DerivedWordArgs G n) :
    g * derivedWord G n x * g⁻¹ =
      derivedWord G n (DerivedWordArgs.map (MulAut.conj g) n x) := by
  simpa only [MulAut.conj_apply] using map_derivedWord (MulAut.conj g) n x

/-- The values of the `n`th derived word generate the `n`th derived subgroup. -/
theorem derivedSeries_eq_closure_range_derivedWord (G : Type u) [Group G] (n : ℕ) :
    Subgroup.derivedSeries G n = Subgroup.closure (Set.range (derivedWord G n)) := by
  induction n with
  | zero =>
      rw [Subgroup.derivedSeries_zero]
      apply le_antisymm
      · intro x _
        exact Subgroup.subset_closure ⟨.leaf x, rfl⟩
      · exact le_top
  | succ n ih =>
      rw [Subgroup.derivedSeries_succ, ih]
      apply le_antisymm
      · let N := Subgroup.closure (Set.range (derivedWord G (n + 1)))
        have hnorm : Subgroup.closure (Set.range (derivedWord G n)) ≤
            Subgroup.normalizer (N : Set G) := Subgroup.le_normalizer_closure_iff.mpr <| by
          rintro g _ _ ⟨x, rfl⟩
          rw [conj_derivedWord]
          exact Subgroup.subset_closure ⟨_, rfl⟩
        apply commutator_closure_closure_le
        · exact hnorm
        · exact hnorm
        · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
          exact Subgroup.subset_closure ⟨.node x y, rfl⟩
      · rw [Subgroup.closure_le]
        rintro _ ⟨z, rfl⟩
        cases z with
        | node x y =>
            exact Subgroup.commutator_mem_commutator
              (Subgroup.subset_closure ⟨x, rfl⟩)
              (Subgroup.subset_closure ⟨y, rfl⟩)

/-- Every value of the `n`th derived word belongs to the `n`th derived subgroup. -/
theorem derivedWord_mem_derivedSeries (G : Type u) [Group G] (n : ℕ)
    (x : DerivedWordArgs G n) :
    derivedWord G n x ∈ Subgroup.derivedSeries G n := by
  rw [derivedSeries_eq_closure_range_derivedWord]
  exact Subgroup.subset_closure ⟨x, rfl⟩

/-- The `n`th derived subgroup is trivial exactly when the `n`th derived word is identically
one. -/
theorem derivedSeries_eq_bot_iff_derivedWord_eq_one (G : Type u) [Group G] (n : ℕ) :
    Subgroup.derivedSeries G n = ⊥ ↔ ∀ x : DerivedWordArgs G n, derivedWord G n x = 1 := by
  constructor
  · intro hn x
    exact Subgroup.mem_bot.mp (hn ▸ derivedWord_mem_derivedSeries G n x)
  · intro hn
    rw [derivedSeries_eq_closure_range_derivedWord, Subgroup.closure_eq_bot_iff]
    rintro _ ⟨x, rfl⟩
    exact hn x

/-- A group is solvable exactly when some derived word is identically one. -/
theorem isSolvable_iff_exists_derivedWord_eq_one (G : Type u) [Group G] :
    Group.IsSolvable G ↔ ∃ n : ℕ, ∀ x : DerivedWordArgs G n, derivedWord G n x = 1 := by
  rw [Group.isSolvable_def]
  simp only [derivedSeries_eq_bot_iff_derivedWord_eq_one]

end TauCeti
