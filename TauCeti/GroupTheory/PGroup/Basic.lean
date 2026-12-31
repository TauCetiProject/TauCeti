/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.Group.Finsupp
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.GroupTheory.PGroup
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

import Mathlib.Data.Finsupp.SMulWithZero
import TauCeti.Algebra.Module.Torsion.Finite
import TauCeti.Algebra.Group.Units.PowEq
import TauCeti.Algebra.Ring.SubOnePow

/-!
# Results about `p`-groups

Mathlib's `IsPGroup.to_quotient` says that every quotient of a `p`-group is again a `p`-group.
This file records the complementary behaviour, in which the group is fixed and the normal
subgroup varies: how the property `IsPGroup p (G ⧸ N)` of *the quotient* behaves under
intersection of normal subgroups and under preimage along a group homomorphism. It also records
closure of `p`-groups under binary and finite products, under extensions and under directed
suprema of subgroups, and their disjointness from subgroups of order prime to `p`.

The two quotient statements are group-theoretic, with no topology. They are what makes the family of
normal subgroups with `p`-group quotient usable: `IsPGroup.quotient_inf` says the family is
closed under binary intersection, hence downward directed, and `IsPGroup.quotient_comap` says
it is contravariantly functorial. The profinite development uses the first to run a compactness
argument on the family of open normal subgroups with `p`-group quotient, and the second to see
that a homomorphism into a pro-`p` group kills their intersection.

## Main results

* `IsPGroup.exists_pow_pow_eq_one_map`: every element in the image of a `p`-group under a monoid
  homomorphism has `p`-power order.
* `IsPGroup.exists_pow_pow_notMem`, `IsAddPGroup.exists_nsmul_nsmul_notMem`: some `p`-power power of
  an element outside a subgroup `A` lies outside `A` and has its `p`-th power in `A`.
* `IsPGroup.natCard_eq_pow_padicValNat`, `IsAddPGroup.natCard_eq_pow_padicValNat`: for prime `p`,
  the cardinality of a finite (additive) `p`-group is `p ^ padicValNat p (Nat.card G)`.
* `IsPGroup.isUnit_natCard`, `IsPGroup.invertibleCard`: for prime `p`, the order of a finite
  `p`-group is a unit in every semiring in which `p` is a unit.
* `TauCeti.isAddPGroup_additive_iff`: `Additive G` is an additive `p`-group if and only if `G` is a
  `p`-group.
* `IsAddPGroup.exists_forall_pow_nsmul_eq_zero`, `IsPGroup.exists_forall_pow_pow_eq_one`: a
  finitely generated commutative (additive) `p`-group has a uniform `p`-power exponent.
* `IsPGroup.prod`, `IsAddPGroup.prod`: a product of two (additive) `p`-groups is a `p`-group.
* `IsAddPGroup.finsupp`: finitely supported functions into an additive `p`-group form an
  additive `p`-group.
* `IsAddPGroup.injective_of_eq_zero_of_nsmul_eq_zero_of_map_eq_zero`: injectivity out of a
  `p`-group is detected on its elements killed by `p`.
* `IsPGroup.pi`, `IsAddPGroup.pi`: a finite product of (additive) `p`-groups is a `p`-group.
* `IsPGroup.of_subgroup_of_quotient`: an extension of a `p`-group by a `p`-group is a
  `p`-group.
* `IsPGroup.sSup_of_directedOn`: the supremum of a directed family of `p`-subgroups is a
  `p`-subgroup.
* `IsPGroup.dvd_index_subgroupOf`, `IsPGroup.natCast_index_subgroupOf_eq_zero`: the index
  `|P : Q ∩ P|` for a `p`-subgroup `P` not contained in `Q` is divisible by `p`, so vanishes in
  characteristic `p`.
* `IsPGroup.coprime_relIndex_of_not_sq_dvd`: a nontrivial `p`-subgroup of a group whose order is
  not divisible by `p ^ 2` has index prime to `p`.
* `IsPGroup.of_isNilpotent_sub_one`: if `p` is nilpotent in a ring, a subgroup of its units
  consisting of unipotent elements is a `p`-group.
* `RingHom.isPGroup_ker_unitsMap`: if `p` is nilpotent in `A` and the kernel of `A → B` consists of
  nilpotent elements, the kernel of `Aˣ → Bˣ` is a `p`-group.
* `IsPGroup.exists_pow_map_eq_and_orderOf_eq`: along a homomorphism whose kernel is a `p`-group, an
  element whose image has order prime to `p` has a power with the same image and the order of that
  image.
* `IsPGroup.exists_pow_map_eq_and_coprime_orderOf`: for three such homomorphisms and elements, one
  common exponent gives powers with the same images and orders prime to `p`.
* `TauCeti.disjoint_of_not_dvd_natCard_of_isPGroup`: a `p`-group meets a subgroup of order prime
  to `p` trivially.
* `IsPGroup.subsingleton_of_coprime`, `IsAddPGroup.subsingleton_of_coprime`,
  `IsPGroup.subsingleton_of_ne`, `IsAddPGroup.subsingleton_of_ne`: a group that is a `p`-group
  and a `q`-group for coprime `p`, `q`, in particular for distinct primes, is trivial.
* `IsPGroup.smul_zmod_eq_self`: a `p`-group acts trivially on the additive group `ZMod p`.
* `MonoidHom.apply_eq_self_of_iterate_pow_eq_self`: an endomorphism of a group of order `p`
  with a `p`-power iterate equal to the identity is the identity.
* `IsPGroup.le_total_of_isCyclic`: the subgroups of a finite cyclic `p`-group form a chain.
* `IsPGroup.index_zpowers_pow_eq`: in a nontrivial cyclic `p`-group generated by `a`, the
  subgroup generated by `a ^ p` has index `p`.
* `IsPGroup.zpowers_eq_top_of_notMem_zpowers_pow`: in a cyclic `p`-group generated by `a`, every
  element outside the subgroup generated by `a ^ p` generates the group.
* `TauCeti.exists_isPGroup_quotient_notMem_of_pow_pow_eq_one`: in a finite commutative
  group, an element of `p`-power order survives in some `p`-group quotient.
* `IsPGroup.exists_mem_center_orderOf_eq_prime`: a nontrivial finite `p`-group has a central
  element of order `p`.
* `IsPGroup.exists_ne_one_le_centralizer`: a nontrivial finite `p`-subgroup lies in the
  centralizer of one of its nontrivial elements.
* `IsPGroup.quotient_inf`: if `G ⧸ M` and `G ⧸ N` are `p`-groups, so is `G ⧸ (M ⊓ N)`.
* `IsPGroup.quotient_comap`: if `H ⧸ N` is a `p`-group and `f : G →* H`, then `G ⧸ N.comap f`
  is a `p`-group.
-/

public section

namespace TauCeti

variable {p : ℕ} {G : Type*} [Group G] {H : Type*} [Group H]

/-- **Every element in the image of a `p`-group under a monoid homomorphism has `p`-power order.**
This supplies the power-order hypothesis for a representation of a `p`-group. -/
theorem _root_.IsPGroup.exists_pow_pow_eq_one_map {M : Type*} [Monoid M] (hG : IsPGroup p G)
    (f : G →* M) (g : G) : ∃ n : ℕ, f g ^ p ^ n = 1 :=
  (hG g).elim fun n hn => ⟨n, by rw [← map_pow, hn, map_one]⟩

/-- In a `p`-group, let `x` be an element outside a subgroup `A`. Then some power `x ^ p ^ j` lies
outside `A` and has its `p`-th power in `A`. -/
@[to_additive /-- In an additive `p`-group, let `x` be an element outside a subgroup `A`. Then some
multiple `p ^ j • x` lies outside `A` and has its `p`-th multiple in `A`. -/]
theorem _root_.IsPGroup.exists_pow_pow_notMem (hG : IsPGroup p G) {A : Subgroup G} {x : G}
    (hx : x ∉ A) : ∃ j, x ^ p ^ j ∉ A ∧ (x ^ p ^ j) ^ p ∈ A := by
  obtain ⟨j, hj, hj'⟩ := Nat.exists_not_and_succ_of_not_zero_of_exists
    (p := fun n ↦ x ^ p ^ n ∈ A) (by simpa using hx) ((hG x).imp fun n hn ↦ by
      rw [hn]
      exact one_mem A)
  exact ⟨j, hj, by rwa [← pow_mul, ← pow_succ]⟩

/-- For prime `p`, a finite `p`-group has order the power of `p` given by the `p`-adic valuation
of its order. -/
@[to_additive _root_.IsAddPGroup.natCard_eq_pow_padicValNat
  /-- For prime `p`, a finite additive `p`-group has order the power of `p` given by the `p`-adic
  valuation of its order. -/]
theorem _root_.IsPGroup.natCard_eq_pow_padicValNat [Fact p.Prime] [Finite G] (hG : IsPGroup p G) :
    Nat.card G = p ^ padicValNat p (Nat.card G) := by
  obtain ⟨n, hcard⟩ := hG.exists_card_eq
  rw [hcard, Nat.padicValNat_def, Nat.multiplicity_prime_pow]

/-- **The order of a finite `p`-group is a unit wherever `p` is.** For prime `p`, if the image of
`p` in a semiring `M` is a unit, so is the image of the order of every finite `p`-group. -/
theorem _root_.IsPGroup.isUnit_natCard [Fact p.Prime] [Finite G] (hG : IsPGroup p G)
    {M : Type*} [Semiring M] (hp : IsUnit (p : M)) : IsUnit (Nat.card G : M) := by
  obtain ⟨n, hn⟩ := hG.exists_card_eq
  rw [hn, Nat.cast_pow]
  exact hp.pow n

/-- For prime `p`, the order of a finite `p`-group is invertible in every semiring in which `p` is
a unit. This supplies the hypothesis `Invertible (Fintype.card G : M)` of averaging arguments
over a `p`-group. -/
@[instance_reducible]
noncomputable def _root_.IsPGroup.invertibleCard [Fact p.Prime] [Fintype G] (hG : IsPGroup p G)
    {M : Type*} [Semiring M] (hp : IsUnit (p : M)) : Invertible (Fintype.card G : M) :=
  IsUnit.invertible (Nat.card_eq_fintype_card (α := G) ▸ hG.isUnit_natCard hp)

/-- `Additive G` is an additive `p`-group if and only if `G` is a `p`-group. -/
@[simp]
theorem isAddPGroup_additive_iff : IsAddPGroup p (Additive G) ↔ IsPGroup p G := by
  simp [isAddPGroup_iff_pow_nsmul_eq_zero, isPGroup_iff_pow_pow_eq_one, ← ofMul_pow]

/-- A finitely generated abelian `p`-group has a uniform `p`-power exponent. -/
theorem _root_.IsAddPGroup.exists_forall_pow_nsmul_eq_zero {A : Type*} [AddCommGroup A]
    [AddGroup.FG A] (hA : IsAddPGroup p A) : ∃ k : ℕ, ∀ a : A, p ^ k • a = 0 := by
  have htor : Module.IsTorsion' A (Submonoid.powers (p : ℤ)) :=
    (Submodule.isTorsion'_powers_iff (p : ℤ)).mpr fun a ↦
      (hA a).imp fun k hk ↦ by rw [← Nat.cast_pow, natCast_zsmul, hk]
  obtain ⟨_, ⟨k, rfl⟩, hk⟩ := htor.exists_isTorsionBy_of_finite
  exact ⟨k, fun a ↦ by simpa only [← Nat.cast_pow, natCast_zsmul] using @hk a⟩

/-- A finitely generated commutative `p`-group has a uniform `p`-power exponent. -/
theorem _root_.IsPGroup.exists_forall_pow_pow_eq_one {A : Type*} [CommGroup A] [Group.FG A]
    (hA : IsPGroup p A) : ∃ k : ℕ, ∀ a : A, a ^ p ^ k = 1 :=
  let ⟨k, hk⟩ := (isAddPGroup_additive_iff.mpr hA).exists_forall_pow_nsmul_eq_zero
  ⟨k, fun a ↦ Additive.ofMul.injective (by simpa [← ofMul_pow] using hk (Additive.ofMul a))⟩

/-- A product of two `p`-groups is a `p`-group. -/
@[to_additive _root_.IsAddPGroup.prod
  /-- A product of two additive `p`-groups is an additive `p`-group. -/]
theorem _root_.IsPGroup.prod (hG : IsPGroup p G) (hH : IsPGroup p H) :
    IsPGroup p (G × H) := by
  rintro ⟨g, h⟩
  obtain ⟨m, hm⟩ := hG g
  obtain ⟨n, hn⟩ := hH h
  exact ⟨m + n, Prod.ext (by simp [pow_add, pow_mul, hm]) (by simp [pow_add, pow_mul', hn])⟩

/-- If the kernels of `f` and `g` are `p`-groups, so is the kernel of `f × g`. -/
theorem _root_.IsPGroup.ker_prodMap {G' H' : Type*} [Monoid G'] [Monoid H'] {f : G →* G'}
    {g : H →* H'} (hf : IsPGroup p f.ker) (hg : IsPGroup p g.ker) :
    IsPGroup p (f.prodMap g).ker := by
  have hker : (f.prodMap g).ker = f.ker.prod g.ker :=
    Subgroup.toSubmonoid_injective (MonoidHom.mker_prod_map f g)
  rw [hker]
  exact (hf.prod hg).of_equiv (Subgroup.prodEquiv _ _).symm

/-- **Lifting elements of order prime to `p`.** If the kernel of `f : G →* G'` is a `p`-group and
the image of `g` has order prime to `p`, then some power of `g` has the same image as `g` and the
same order as that image. -/
theorem _root_.IsPGroup.exists_pow_map_eq_and_orderOf_eq {G' : Type*} [Monoid G'] {f : G →* G'}
    (hf : IsPGroup p f.ker) {g : G} (hg : (orderOf (f g)).Coprime p) :
    ∃ k : ℕ, f (g ^ k) = f g ∧ orderOf (g ^ k) = orderOf (f g) := by
  obtain ⟨j, hj⟩ := hf.exists_pow_pow_eq_one_map f.ker.subtype
    ⟨g ^ orderOf (f g), by rw [MonoidHom.mem_ker, map_pow, pow_orderOf_eq_one]⟩
  rw [Subgroup.subtype_apply] at hj
  -- The power map by `p ^ j` is inverted on the powers of the image by the power map by some `c`.
  obtain ⟨c, hc⟩ := exists_pow_eq_self_of_coprime (hg.pow_right j).symm
  have hfk : f (g ^ (p ^ j * c)) = f g := by rw [map_pow, pow_mul, hc]
  refine ⟨p ^ j * c, hfk,
    Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one ?_) (hfk ▸ orderOf_map_dvd f _)⟩
  rw [pow_right_comm, pow_mul, hj, one_pow]

/-- **Lifting three elements of order prime to `p` by a common power.** Let `f₀`, `f₁` and `f₂` be
homomorphisms with `p`-group kernels, and let `x₀`, `x₁` and `x₂` have images of order prime to `p`.
Then for some `N` the powers `x₀ ^ N`, `x₁ ^ N` and `x₂ ^ N` have the same images as `x₀`, `x₁` and
`x₂`, and all three have order prime to `p`. -/
theorem _root_.IsPGroup.exists_pow_map_eq_and_coprime_orderOf {G₀ G₁ G₂ H₀ H₁ H₂ : Type*}
    [Group G₀] [Group G₁] [Group G₂] [Monoid H₀] [Monoid H₁] [Monoid H₂] {f₀ : G₀ →* H₀}
    {f₁ : G₁ →* H₁} {f₂ : G₂ →* H₂} (h₀ : IsPGroup p f₀.ker) (h₁ : IsPGroup p f₁.ker)
    (h₂ : IsPGroup p f₂.ker) {x₀ : G₀} {x₁ : G₁} {x₂ : G₂} (o₀ : (orderOf (f₀ x₀)).Coprime p)
    (o₁ : (orderOf (f₁ x₁)).Coprime p) (o₂ : (orderOf (f₂ x₂)).Coprime p) :
    ∃ N : ℕ, (f₀ (x₀ ^ N) = f₀ x₀ ∧ f₁ (x₁ ^ N) = f₁ x₁ ∧ f₂ (x₂ ^ N) = f₂ x₂) ∧
      (orderOf (x₀ ^ N)).Coprime p ∧ (orderOf (x₁ ^ N)).Coprime p ∧
        (orderOf (x₂ ^ N)).Coprime p := by
  have hlcm {a b : ℕ} (ha : a.Coprime p) (hb : b.Coprime p) : (a.lcm b).Coprime p :=
    .coprime_dvd_left (Nat.lcm_dvd_mul a b) (ha.mul_left hb)
  have ho : (orderOf (f₀.prodMap (f₁.prodMap f₂) (x₀, x₁, x₂))).Coprime p := by
    simpa only [MonoidHom.coe_prodMap, Prod.map_apply, Prod.orderOf_mk] using hlcm o₀ (hlcm o₁ o₂)
  obtain ⟨N, hN, hoN⟩ :=
    (h₀.ker_prodMap (h₁.ker_prodMap h₂)).exists_pow_map_eq_and_orderOf_eq ho
  rw [← hoN, Prod.pow_mk, Prod.pow_mk] at ho
  simp only [Prod.pow_mk, MonoidHom.coe_prodMap, Prod.map_apply, Prod.mk.injEq] at hN
  have ho' := ho.coprime_dvd_left orderOf_snd_dvd_orderOf
  exact ⟨N, hN, ho.coprime_dvd_left orderOf_fst_dvd_orderOf,
    ho'.coprime_dvd_left orderOf_fst_dvd_orderOf, ho'.coprime_dvd_left orderOf_snd_dvd_orderOf⟩

/-- Finitely supported functions into an additive `p`-group form an additive `p`-group. -/
theorem _root_.IsAddPGroup.finsupp {ι M : Type*} [AddGroup M] {p : ℕ}
    (hM : IsAddPGroup p M) : IsAddPGroup p (ι →₀ M) := by
  classical
  intro x
  choose n hn using fun i ↦ hM (x i)
  refine ⟨x.support.sup n, ?_⟩
  ext i
  by_cases hi : i ∈ x.support
  · obtain ⟨k, hk⟩ := pow_dvd_pow p (Finset.le_sup (f := n) hi)
    simp only [smul_apply, hk, mul_nsmul, hn,
      smul_zero, zero_apply]
  · simp [Finsupp.notMem_support_iff.mp hi]

/-- An additive homomorphism out of an additive `p`-group is injective if its kernel meets
the elements killed by `p` only in zero. -/
theorem _root_.IsAddPGroup.injective_of_eq_zero_of_nsmul_eq_zero_of_map_eq_zero {M N : Type*}
    [AddGroup M] [AddMonoid N] {p : ℕ} (hM : IsAddPGroup p M) (f : M →+ N)
    (hf : ∀ x : M, p • x = 0 → f x = 0 → x = 0) : Function.Injective f := by
  have killed_eq_zero (n : ℕ) : ∀ x : M, p ^ n • x = 0 → f x = 0 → x = 0 := by
    induction n with
    | zero =>
      intro x hx _
      simpa using hx
    | succ n ih =>
      intro x hx hfx
      apply hf x (ih (p • x) ?_ ?_) hfx
      · simpa only [pow_succ, mul_smul] using hx
      · simp [hfx]
  apply (injective_iff_map_eq_zero f).mpr
  intro x hx
  obtain ⟨n, hn⟩ := hM x
  exact killed_eq_zero n x hn hx

/-- A product of finitely many `p`-groups is a `p`-group. -/
@[to_additive /-- A product of finitely many additive `p`-groups is an additive `p`-group. -/]
theorem _root_.IsPGroup.pi {ι : Type*} [Finite ι] {G : ι → Type*} [∀ i, Group (G i)]
    (hG : ∀ i, IsPGroup p (G i)) : IsPGroup p (∀ i, G i) := by
  cases nonempty_fintype ι
  intro g
  choose n hn using fun i ↦ hG i (g i)
  refine ⟨∑ i, n i, funext fun i ↦ ?_⟩
  obtain ⟨k, hk⟩ := pow_dvd_pow p (Finset.single_le_sum (fun j _ ↦ Nat.zero_le (n j))
    (Finset.mem_univ i))
  rw [Pi.pow_apply, hk, pow_mul, hn, one_pow, Pi.one_apply]

/-- An extension of a `p`-group by a `p`-group is a `p`-group: if a normal subgroup `N` of `G`
and the quotient `G ⧸ N` are both `p`-groups, then so is `G`. This is the converse of
`IsPGroup.to_subgroup` and `IsPGroup.to_quotient` taken together. -/
theorem _root_.IsPGroup.of_subgroup_of_quotient {N : Subgroup G} [N.Normal]
    (hN : IsPGroup p N) (hQ : IsPGroup p (G ⧸ N)) : IsPGroup p G := by
  have := (hQ.to_subgroup ⊤).comap_of_ker_isPGroup (QuotientGroup.mk' N)
    (by rwa [QuotientGroup.ker_mk'])
  rw [Subgroup.comap_top] at this
  exact this.of_equiv Subgroup.topEquiv

/-- The supremum of a directed family of `p`-subgroups, for instance of a chain, is a
`p`-subgroup. -/
theorem _root_.IsPGroup.sSup_of_directedOn {K : Set (Subgroup G)} (hK : DirectedOn (· ≤ ·) K)
    (h : ∀ H ∈ K, IsPGroup p H) : IsPGroup p (sSup K : Subgroup G) := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · rw [sSup_empty]
    exact IsPGroup.of_bot
  intro g
  obtain ⟨H, hH, hg⟩ := (Subgroup.mem_sSup_of_directedOn hne hK).1 g.property
  obtain ⟨k, hk⟩ := h H hH ⟨g, hg⟩
  exact ⟨k, Subtype.ext (by simpa using congrArg Subtype.val hk)⟩

/-- For a `p`-subgroup `P` not contained in `Q`, the index `|P : Q ∩ P|` is divisible by `p`, being
a positive power of `p` (or `0`, when it is infinite). -/
theorem _root_.IsPGroup.dvd_index_subgroupOf [Fact p.Prime] {Q P : Subgroup G}
    (hP : IsPGroup p P) (hPQ : ¬ P ≤ Q) : p ∣ (Q.subgroupOf P).index := by
  rcases (Q.subgroupOf P).index.eq_zero_or_pos with h0 | h0
  · rw [h0]
    exact dvd_zero p
  have : (Q.subgroupOf P).FiniteIndex := ⟨h0.ne'⟩
  obtain ⟨n, hn⟩ := hP.index (Q.subgroupOf P)
  have hn0 : n ≠ 0 := by
    rintro rfl
    rw [pow_zero, Subgroup.index_eq_one, Subgroup.subgroupOf_eq_top] at hn
    exact hPQ hn
  rw [hn]
  exact dvd_pow_self p hn0

/-- In characteristic `p`, the index `|P : Q ∩ P|` vanishes for a `p`-subgroup `P` not contained
in `Q`. -/
theorem _root_.IsPGroup.natCast_index_subgroupOf_eq_zero [Fact p.Prime] {R : Type*}
    [AddMonoidWithOne R] [CharP R p] {Q P : Subgroup G}
    (hP : IsPGroup p P) (hPQ : ¬ P ≤ Q) : ((Q.subgroupOf P).index : R) = 0 :=
  (CharP.cast_eq_zero_iff R p _).2 (hP.dvd_index_subgroupOf hPQ)

/-- **A nontrivial `p`-subgroup has index prime to `p` when `p ^ 2` does not divide the order.**
If `H ≤ K` is a nontrivial `p`-subgroup and `p ^ 2` does not divide `|K|`, then `p` does not
divide the relative index `|K : H|`. -/
theorem _root_.IsPGroup.coprime_relIndex_of_not_sq_dvd [hp : Fact p.Prime] {H K : Subgroup G}
    (hH : IsPGroup p H) (hH1 : H ≠ ⊥) (hHK : H ≤ K) (hK : ¬ p ^ 2 ∣ Nat.card K) :
    (H.relIndex K).Coprime p := by
  have : Finite K := Nat.finite_of_card_ne_zero fun h ↦ hK (h ▸ dvd_zero _)
  have : Finite H := Finite.of_injective _ (Subgroup.inclusion_injective hHK)
  have hpH : p ∣ Nat.card H :=
    hH.card_eq_or_dvd.resolve_left fun h ↦ hH1 (Subgroup.card_eq_one.1 h)
  refine Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hp.out).2 fun hpi ↦ hK ?_)
  rw [← H.relIndex_mul_card K, inf_of_le_left hHK, pow_two]
  exact mul_dvd_mul hpi hpH

/-- **A subgroup of unipotent units is a `p`-group.** If `p` is nilpotent in a ring `A`, for
instance if `p = 0` in `A`, a subgroup of `Aˣ` all of whose elements `u` have `u - 1` nilpotent is a
`p`-group. -/
theorem _root_.IsPGroup.of_isNilpotent_sub_one {A : Type*} [Ring A] (hp : IsNilpotent (p : A))
    {U : Subgroup Aˣ} (hU : ∀ u ∈ U, IsNilpotent ((u : A) - 1)) : IsPGroup p U := by
  obtain ⟨a, ha⟩ := hp
  -- `p ^ a = 0` in `A`, so `U` is a `p ^ a`-group.
  refine IsPGroup.of_pow (n := a) ?_
  rintro ⟨u, hu⟩
  obtain ⟨n, hn⟩ := exists_one_add_pow_eq_one_of_natCast_eq_zero
    (by rw [Nat.cast_pow, ha] : ((p ^ a : ℕ) : A) = 0) (hU u hu)
  refine ⟨n, Subtype.ext (Units.val_pow_eq_one.1 ?_)⟩
  simpa using hn

/-- If `p` is nilpotent in `A` and the kernel of a ring homomorphism `f : A →+* B` consists of
nilpotent elements, then the kernel of `Aˣ → Bˣ` is a `p`-group. For instance, `A → B` may be the
reduction `ℤ/p³ → ℤ/p²`, or the reduction of an Artinian local ring to its residue field of
characteristic `p`. -/
theorem _root_.RingHom.isPGroup_ker_unitsMap {A B : Type*} [Ring A] [Ring B] (f : A →+* B)
    (hf : ∀ x, f x = 0 → IsNilpotent x) (hp : IsNilpotent (p : A)) :
    IsPGroup p (Units.map (f : A →* B)).ker := by
  refine IsPGroup.of_isNilpotent_sub_one hp fun u hu ↦ hf _ ?_
  have h : f u = 1 := by simpa [Units.ext_iff] using MonoidHom.mem_ker.1 hu
  rw [map_sub, h, map_one, sub_self]

/-- A `p`-group meets a subgroup of order prime to `p` trivially. -/
theorem disjoint_of_not_dvd_natCard_of_isPGroup [Fact p.Prime] {C Q : Subgroup G}
    (hC : ¬ p ∣ Nat.card C) (hQ : IsPGroup p Q) : Disjoint C Q :=
  (hQ.disjoint_of_coprime (IsPGroup.card (G := C))
    ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr hC)).symm

/-- A group that is a `p`-group and a `q`-group for coprime `p` and `q` is trivial. -/
@[to_additive
  /-- An additive group that is a `p`-group and a `q`-group for coprime `p` and `q` is trivial. -/]
theorem _root_.IsPGroup.subsingleton_of_coprime {q : ℕ} (hp : IsPGroup p G) (hq : IsPGroup q G)
    (hpq : p.Coprime q) : Subsingleton G :=
  Subgroup.subsingleton_iff.mp <| subsingleton_of_bot_eq_top
    (disjoint_self.mp ((hp.to_subgroup ⊤).disjoint_of_coprime (hq.to_subgroup ⊤) hpq)).symm

/-- **A group that is a `p`-group and a `q`-group for two distinct primes is trivial.** -/
@[to_additive
  /-- **An additive group that is a `p`-group and a `q`-group for two distinct primes is
  trivial.** -/]
theorem _root_.IsPGroup.subsingleton_of_ne {q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hp : IsPGroup p G) (hq : IsPGroup q G) (hpq : p ≠ q) : Subsingleton G :=
  hp.subsingleton_of_coprime hq ((Nat.coprime_primes Fact.out Fact.out).mpr hpq)

/-- A `p`-group acts trivially on the additive group `ZMod p`, for `p` prime. -/
theorem _root_.IsPGroup.smul_zmod_eq_self [Fact p.Prime] (hG : IsPGroup p G)
    [DistribMulAction G (ZMod p)] (g : G) (m : ZMod p) : g • m = m := by
  -- The action of `g` on `ZMod p` is multiplication by `g • 1`.
  have hlin : (g • · : ZMod p → ZMod p) = (g • (1 : ZMod p) * ·) := funext fun m ↦
    calc g • m = g • (m.val • (1 : ZMod p)) := by rw [nsmul_one, ZMod.natCast_zmod_val]
      _ = m.val • (g • (1 : ZMod p)) := smul_comm _ _ _
      _ = g • (1 : ZMod p) * m := by rw [nsmul_eq_mul, ZMod.natCast_zmod_val, mul_comm]
  obtain ⟨k, hk⟩ := hG g
  -- Iterating `g • ·` `p ^ k` times is the identity, and `(g • 1) ^ p ^ k = g • 1`.
  have hu := congrFun (smul_iterate g (p ^ k)) (1 : ZMod p)
  rw [hk, one_smul, hlin, mul_left_iterate_apply, ZMod.pow_card_pow, mul_one] at hu
  rw [congrFun hlin m, hu, one_mul]

/-- An endomorphism of a group of prime order `p` some `p`-power iterate of which is the identity
is itself the identity. This is the form in which a `p`-group acts trivially on a group of order
`p`. -/
theorem _root_.MonoidHom.apply_eq_self_of_iterate_pow_eq_self [Fact p.Prime] {A : Type*}
    [Group A] (f : A →* A) (hA : Nat.card A = p) {k : ℕ} (hf : ∀ a, f^[p ^ k] a = a) (a : A) :
    f a = a := by
  -- `f` is a power map `a ↦ a ^ m` of the cyclic group `A`, and `m ^ (p ^ k) ≡ m` modulo `p`.
  have : IsCyclic A := isCyclic_of_prime_card (p := p) hA
  obtain ⟨m, hm⟩ := f.map_cyclic
  have hiter (n : ℕ) (b : A) : f^[n] b = b ^ (m ^ n) := by
    induction n with
    | zero => simp
    | succ n ih => rw [Function.iterate_succ_apply', ih, hm, ← zpow_mul, pow_succ]
  have hmod : m ^ p ^ k ≡ m [ZMOD orderOf a] := by
    refine Int.ModEq.of_dvd (Int.natCast_dvd_natCast.2 (hA ▸ orderOf_dvd_natCard a)) ?_
    rw [← ZMod.intCast_eq_intCast_iff]
    push_cast
    exact ZMod.pow_card_pow (p := p) _
  calc f a = a ^ m := hm a
    _ = a ^ (m ^ p ^ k) := zpow_eq_zpow_iff_modEq.2 hmod.symm
    _ = a := (hiter _ a).symm.trans (hf a)

/-- The subgroups of a cyclic `p`-group are totally ordered by inclusion: such a group is finite,
in a cyclic group one subgroup contains another exactly when its order is divisible by the other's,
and here every order is a power of `p`. -/
theorem _root_.IsPGroup.le_total_of_isCyclic [Fact p.Prime] [IsCyclic G]
    (hG : IsPGroup p G) (H K : Subgroup G) : H ≤ K ∨ K ≤ H := by
  -- a generator has finite order, since it is killed by a power of `p`
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := G)
  have hfin : Finite (Subgroup.zpowers g) :=
    (hG.isOfFinOrder (Fact.out : p.Prime).ne_zero g).finite_zpowers
  have : Finite G := Finite.of_surjective (fun x : Subgroup.zpowers g ↦ (x : G))
    fun x ↦ ⟨⟨x, hg x⟩, rfl⟩
  obtain ⟨a, ha⟩ := IsPGroup.iff_card.1 (hG.to_subgroup H)
  obtain ⟨b, hb⟩ := IsPGroup.iff_card.1 (hG.to_subgroup K)
  simp only [IsCyclic.subgroup_le_iff_card_dvd, ha, hb]
  exact (le_total a b).imp (pow_dvd_pow p) (pow_dvd_pow p)

/-- In a nontrivial cyclic `p`-group generated by `a`, the subgroup generated by `a ^ p` has index
`p`: by `Subgroup.index_zpowers_zpow` the index is the gcd of `p` and the order of `a`, a positive
power of `p`. -/
theorem _root_.IsPGroup.index_zpowers_pow_eq [Fact p.Prime] (hG : IsPGroup p G) {a : G}
    (ha : Subgroup.zpowers a = ⊤) (hG1 : Nat.card G ≠ 1) :
    (Subgroup.zpowers (a ^ p)).index = p := by
  obtain ⟨e, he⟩ := IsPGroup.iff_orderOf.1 hG a
  have he0 : e ≠ 0 := by
    rintro rfl
    rw [pow_zero, orderOf_eq_one_iff] at he
    rw [he, Subgroup.zpowers_one_eq_bot] at ha
    exact hG1 (by rw [← Subgroup.card_top, ← ha, Subgroup.card_bot])
  rw [← zpow_natCast, Subgroup.index_zpowers_zpow ha, he, Int.gcd_natCast_natCast,
    Nat.gcd_eq_left (dvd_pow_self p he0)]

/-- In a cyclic `p`-group generated by `a`, every element outside the subgroup generated by `a ^ p`
generates the group: it is a power `a ^ j` with `p ∤ j`, and the index of the subgroup generated by
`a ^ j` is the gcd of `j` and the order of `a`, a power of `p`. -/
theorem _root_.IsPGroup.zpowers_eq_top_of_notMem_zpowers_pow [hp : Fact p.Prime]
    (hG : IsPGroup p G) {a : G} (ha : Subgroup.zpowers a = ⊤) {x : G}
    (hx : x ∉ Subgroup.zpowers (a ^ p)) : Subgroup.zpowers x = ⊤ := by
  obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.1 (ha ▸ Subgroup.mem_top x)
  obtain ⟨e, he⟩ := IsPGroup.iff_orderOf.1 hG a
  have hpj : ¬ (p : ℤ) ∣ j := fun ⟨i, hi⟩ =>
    hx (hi ▸ (zpow_mul a p i ▸ zpow_mem (by simp) i))
  rw [← Subgroup.index_eq_one, Subgroup.index_zpowers_zpow ha, he, Nat.cast_pow,
    ← Int.isCoprime_iff_gcd_eq_one]
  exact (((Nat.prime_iff_prime_int.1 hp.out).coprime_iff_not_dvd).2 hpj).symm.pow_right

open scoped IsMulCommutative in
/-- In a finite commutative group, a nontrivial element of `p`-power order survives in some
`p`-group quotient: there is a subgroup `N` with `A ⧸ N` a `p`-group and `a ∉ N`. The subgroup
is the kernel of raising to the power `ordCompl[p] (Nat.card A)`, the part of the group order
prime to `p`. -/
theorem exists_isPGroup_quotient_notMem_of_pow_pow_eq_one {A : Type*} [Group A]
    [IsMulCommutative A] [Finite A] [hp : Fact p.Prime] {a : A} {k : ℕ} (ha : a ^ p ^ k = 1)
    (ha1 : a ≠ 1) : ∃ N : Subgroup A, IsPGroup p (A ⧸ N) ∧ a ∉ N := by
  let f : A →* A := powMonoidHom (ordCompl[p] (Nat.card A))
  refine ⟨f.ker, ?_, fun h ↦ ha1 ?_⟩
  · -- The quotient by the kernel is the range, whose elements are killed by `ordProj[p]`.
    refine IsPGroup.of_equiv ?_ (QuotientGroup.quotientKerEquivRange f).symm
    rintro ⟨_, b, rfl⟩
    refine ⟨(Nat.card A).factorization p, ?_⟩
    rw [Subtype.ext_iff, Subgroup.coe_pow, OneMemClass.coe_one]
    simp only [f, powMonoidHom_apply]
    rw [← pow_mul, mul_comm, Nat.ordProj_mul_ordCompl_eq_self, pow_card_eq_one']
  · -- An element of `p`-power order killed by a power prime to `p` is trivial.
    rw [MonoidHom.mem_ker] at h
    simp only [f, powMonoidHom_apply] at h
    exact orderOf_eq_one_iff.mp <| Nat.eq_one_of_dvd_coprimes
      ((Nat.coprime_ordCompl hp.out Nat.card_pos.ne').pow_left k)
      (orderOf_dvd_of_pow_eq_one ha) (orderOf_dvd_of_pow_eq_one h)

/-- A nontrivial finite `p`-group has an element in its centre of order `p`. -/
theorem _root_.IsPGroup.exists_mem_center_orderOf_eq_prime [Fact p.Prime] [Finite G]
    [Nontrivial G] (hG : IsPGroup p G) : ∃ z ∈ Subgroup.center G, orderOf z = p := by
  have := hG.center_nontrivial
  obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' (G := Subgroup.center G) p
    ((hG.to_subgroup _).card_eq_or_dvd.resolve_left Finite.one_lt_card.ne')
  exact ⟨z, z.property, (Subgroup.orderOf_coe z).trans hz⟩

/-- A nontrivial finite `p`-subgroup `P` of `G` lies in the centralizer of one of its nontrivial
elements, namely of any nontrivial element of the centre of `P`. -/
theorem _root_.IsPGroup.exists_ne_one_le_centralizer [Fact p.Prime] {P : Subgroup G} [Finite P]
    (hP : IsPGroup p P) (hne : P ≠ ⊥) : ∃ g ∈ P, g ≠ 1 ∧ P ≤ Subgroup.centralizer {g} := by
  have : Nontrivial P := (Subgroup.nontrivial_iff_ne_bot P).2 hne
  obtain ⟨z, hz1⟩ := Subgroup.ne_bot_iff_exists_ne_one.1 hP.bot_lt_center.ne'
  refine ⟨z.val, z.val.property, fun h ↦ hz1 (Subtype.ext (Subtype.ext h)), fun y hy ↦ ?_⟩
  rw [Subgroup.mem_centralizer_singleton_iff]
  exact congrArg Subtype.val (Subgroup.mem_center_iff.1 z.property ⟨y, hy⟩)

/-- The normal subgroups of `G` with `p`-group quotient are closed under binary intersection. -/
theorem _root_.IsPGroup.quotient_inf {M N : Subgroup G} [M.Normal] [N.Normal]
    (hM : IsPGroup p (G ⧸ M)) (hN : IsPGroup p (G ⧸ N)) : IsPGroup p (G ⧸ M ⊓ N) := by
  -- `G ⧸ (M ⊓ N)` embeds in `(G ⧸ M) × (G ⧸ N)`.
  have hker : ((QuotientGroup.mk' M).prod (QuotientGroup.mk' N)).ker = M ⊓ N := by
    rw [MonoidHom.ker_prod, QuotientGroup.ker_mk', QuotientGroup.ker_mk']
  exact ((hM.prod hN).of_injective _ (QuotientGroup.kerLift_injective _)).of_equiv
    (QuotientGroup.quotientMulEquivOfEq hker)

/-- The preimage of a normal subgroup with `p`-group quotient also has `p`-group quotient. -/
theorem _root_.IsPGroup.quotient_comap {N : Subgroup H} [N.Normal] (hN : IsPGroup p (H ⧸ N))
    (f : G →* H) : IsPGroup p (G ⧸ N.comap f) := by
  -- `G ⧸ N.comap f` embeds in `H ⧸ N`.
  have hker : ((QuotientGroup.mk' N).comp f).ker = N.comap f := by
    simpa using (MonoidHom.comap_ker (QuotientGroup.mk' N) f).symm
  exact (hN.of_injective _ (QuotientGroup.kerLift_injective _)).of_equiv
    (QuotientGroup.quotientMulEquivOfEq hker)

end TauCeti
