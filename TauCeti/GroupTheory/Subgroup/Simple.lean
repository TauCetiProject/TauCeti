/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Subgroup.Simple
public import TauCeti.GroupTheory.Torsion.Basic
import TauCeti.GroupTheory.OrderOfElement.Basic

/-!
# Simple groups: normal generation and maximal subgroups

A group is simple when it is nontrivial and each of its nontrivial elements generates it as a
normal subgroup. In a torsion group, and in particular in a finite group, it suffices to check
this for elements of **prime order**: a nontrivial normal subgroup contains a nontrivial element,
some power of which has prime order, and the normal closure of that power lies in the normal
subgroup. For a finite group this is the usual argument through Cauchy's theorem.

Since a normal subgroup containing an element contains its whole conjugacy class, it is enough to
know one normal generator in each conjugacy class of elements of prime order. This turns the
simplicity of a concrete finite group into finitely many checkable facts: a list of
representatives covering the classes of elements of prime order, and, for each representative,
that its normal closure is the whole group. This is the shape of the simplicity certificates for
groups given by presentations or by permutation and matrix generators.

In the other direction, simplicity constrains the maximal subgroups. In any group a maximal
subgroup is either normal or its own normalizer, and in a nonabelian simple group no maximal
subgroup is normal, so each is its own normalizer. This is the starting point of the
local analysis of a simple group through the normalizers of its subgroups.

## Main results

* `IsSimpleGroup.normalClosure_singleton_eq_top`: in a simple group, every nontrivial element
  generates the whole group as a normal subgroup.
* `IsMulTorsion.isSimpleGroup_iff_normalClosure_singleton_eq_top`: a torsion group is simple if
  and only if it is nontrivial and each of its elements of prime order generates it as a normal
  subgroup.
* `IsMulTorsion.isSimpleGroup_of_isConj_of_normalClosure_eq_top`: the certificate form, where the
  elements of prime order are covered up to conjugacy by a set of normal generators.
* The general criterion:
`TauCeti.isSimpleGroup_of_normalClosure_eq_top_of_forall_prime_pow_dvd_natCard_of_forall_pow_eq_one`
  states that a normally generating set of elements of `p`-power order suffices when the prime
  power `p ^ k` divides the order of every nontrivial normal subgroup and `p ^ (k + 1)` does not
  divide the group order.
* `TauCeti.isSimpleGroup_of_normalClosure_eq_top_of_forall_prime_pow_dvd_natCard`: the case of a
  single normal generator `a` of `p`-power order.
* `TauCeti.isSimpleGroup_of_normalClosure_eq_top_of_forall_prime_dvd_natCard`: the case `k = 1`
  with a single normal generator `a` with `a ^ p = 1`.
* `IsCoatom.normalizer_eq_self_of_not_normal`: in any group, a maximal subgroup that is not normal
  is its own normalizer.
* `IsSimpleGroup.normalizer_eq_self_of_isCoatom`: in a nonabelian simple group, every maximal
  subgroup is its own normalizer.

A finite group is torsion by `isMulTorsion_of_finite`. The prime-order element of a nontrivial
normal subgroup comes from `IsMulTorsion.exists_prime_orderOf_mem` in
`TauCeti.GroupTheory.Torsion.Basic`.
-/

public section

open Subgroup

variable {G : Type*} [Group G]

/-- In a simple group, every nontrivial element generates the whole group as a normal
subgroup. -/
theorem IsSimpleGroup.normalClosure_singleton_eq_top [IsSimpleGroup G] {g : G} (hg : g ≠ 1) :
    normalClosure {g} = ⊤ :=
  (Normal.eq_bot_or_eq_top (normalClosure {g})).resolve_left fun h ↦
    hg (by simpa using normalClosure_eq_bot_iff.mp h)

/-- **Simplicity of a torsion group from its elements of prime order.** A torsion group, for
instance a finite group, is simple if and only if it is nontrivial and each of its elements of
prime order generates it as a normal subgroup. -/
theorem IsMulTorsion.isSimpleGroup_iff_normalClosure_singleton_eq_top (hG : IsMulTorsion G) :
    IsSimpleGroup G ↔
      Nontrivial G ∧ ∀ g : G, (orderOf g).Prime → normalClosure {g} = ⊤ := by
  refine ⟨fun _ ↦ ⟨inferInstance, fun g hg ↦
    IsSimpleGroup.normalClosure_singleton_eq_top fun h ↦ ?_⟩, fun ⟨_, h⟩ ↦ ⟨fun N _ ↦ ?_⟩⟩
  · exact hg.ne_one (by rw [h, orderOf_one])
  · -- A nontrivial normal subgroup contains an element of prime order, which normally generates.
    refine or_iff_not_imp_left.mpr fun hN ↦ ?_
    obtain ⟨g, hgN, hg⟩ := hG.exists_prime_orderOf_mem hN
    exact top_le_iff.mp (h g hg ▸ normalClosure_le_normal (Set.singleton_subset_iff.mpr hgN))

/-- **A simplicity certificate from conjugacy-class representatives.** Let `G` be a nontrivial
torsion group, for instance a nontrivial finite group, and let `s` be a set of elements each of
which generates `G` as a normal subgroup. If every element of prime order is conjugate to some
element of `s`, then `G` is simple.

For a concrete finite group, `s` is a list of representatives of the conjugacy classes of
elements of prime order, together with a proof that each representative normally generates the
group. -/
theorem IsMulTorsion.isSimpleGroup_of_isConj_of_normalClosure_eq_top (hG : IsMulTorsion G)
    [Nontrivial G] {s : Set G} (hs : ∀ x ∈ s, normalClosure {x} = ⊤)
    (hcover : ∀ g : G, (orderOf g).Prime → ∃ x ∈ s, IsConj x g) : IsSimpleGroup G := by
  refine hG.isSimpleGroup_iff_normalClosure_singleton_eq_top.mpr ⟨inferInstance, fun g hg ↦ ?_⟩
  obtain ⟨x, hxs, hxg⟩ := hcover g hg
  obtain ⟨c, rfl⟩ := isConj_iff.mp hxg
  -- The normal closure of a conjugate `c * x * c⁻¹` contains `x` itself.
  refine top_le_iff.mp (hs x hxs ▸ normalClosure_le_normal (Set.singleton_subset_iff.mpr ?_))
  simpa [mul_assoc] using
    (normalClosure_normal (s := {c * x * c⁻¹})).conj_mem _ (subset_normalClosure rfl) c⁻¹

/-- A maximal subgroup that is not normal is its own normalizer. -/
theorem IsCoatom.normalizer_eq_self_of_not_normal {M : Subgroup G} (hM : IsCoatom M)
    (hN : ¬ M.Normal) : normalizer (M : Set G) = M :=
  (hM.le_iff.mp le_normalizer).resolve_left fun h ↦ hN (normalizer_eq_top_iff.mp h)

/-- **Maximal subgroups of a nonabelian simple group are self-normalizing.** In a nonabelian
simple group, every maximal subgroup `M` is its own normalizer; equivalently, no maximal subgroup
is normal. -/
theorem IsSimpleGroup.normalizer_eq_self_of_isCoatom [IsSimpleGroup G] (hG : ¬ IsMulCommutative G)
    {M : Subgroup G} (hM : IsCoatom M) : normalizer (M : Set G) = M := by
  refine hM.normalizer_eq_self_of_not_normal fun _ ↦ hG ?_
  -- A normal maximal subgroup is `⊥`, and a group in which `⊥` is maximal is cyclic.
  obtain rfl := (Normal.eq_bot_or_eq_top M).resolve_right hM.1
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  have : IsCyclic G := isCyclic_iff_exists_zpowers_eq_top.mpr
    ⟨g, hM.2 _ (bot_lt_iff_ne_bot.mpr (zpowers_ne_bot.mpr hg))⟩
  infer_instance

namespace TauCeti

/-- **Simplicity from a normally generating set of prime-power order elements.** Let `G` be a
nontrivial group and `p` a prime such that `p ^ k` divides the order of every nontrivial normal
subgroup of `G`, while `p ^ (k + 1)` does not divide the order of `G`. If a set of elements whose
`p ^ n`-th power is `1` generates `G` as a normal subgroup, then `G` is simple. -/
theorem isSimpleGroup_of_normalClosure_eq_top_of_forall_prime_pow_dvd_natCard_of_forall_pow_eq_one
    [Nontrivial G] {p k n : ℕ} (hp : p.Prime) (hcard : ¬ p ^ (k + 1) ∣ Nat.card G)
    {s : Set G} (hgen : normalClosure s = ⊤)
    (hdvd : ∀ (N : Subgroup G) [N.Normal], N ≠ ⊥ → p ^ k ∣ Nat.card N)
    (hs : ∀ x ∈ s, x ^ p ^ n = 1) : IsSimpleGroup G := by
  refine ⟨fun N _ ↦ or_iff_not_imp_left.mpr fun hN ↦ ?_⟩
  -- The order of `N` is divisible by `p ^ k`, so its index is prime to `p`, and `N` contains `s`.
  have hindex : N.index.Coprime (p ^ n) := by
    refine Nat.Coprime.pow_right n (Nat.Coprime.symm (hp.coprime_iff_not_dvd.mpr fun hi ↦ hcard ?_))
    rw [← N.card_mul_index, pow_succ]
    exact Nat.mul_dvd_mul (hdvd N hN) hi
  exact top_unique (hgen ▸ normalClosure_le_normal fun x hx ↦
    mem_of_pow_mem_of_coprime_index hindex ((hs x hx) ▸ N.one_mem))

/-- **Simplicity from one normal generator of prime-power order.** Let `G` be a nontrivial group
and `p` a prime such that `p ^ k` divides the order of every nontrivial normal subgroup of `G`,
while `p ^ (k + 1)` does not divide the order of `G`. If an element `a` with `a ^ p ^ n = 1`
generates `G` as a normal subgroup, then `G` is simple. -/
theorem isSimpleGroup_of_normalClosure_eq_top_of_forall_prime_pow_dvd_natCard [Nontrivial G]
    {p k n : ℕ} (hp : p.Prime) (hcard : ¬ p ^ (k + 1) ∣ Nat.card G)
    (hdvd : ∀ (N : Subgroup G) [N.Normal], N ≠ ⊥ → p ^ k ∣ Nat.card N)
    (a : G) (ha : a ^ p ^ n = 1) (hgen : normalClosure ({a} : Set G) = ⊤) : IsSimpleGroup G :=
  isSimpleGroup_of_normalClosure_eq_top_of_forall_prime_pow_dvd_natCard_of_forall_pow_eq_one hp
    hcard hgen hdvd (Set.forall_mem_singleton.mpr ha)

/-- **Simplicity from one normal generator of prime order.** Let `G` be a nontrivial group and `p`
a prime whose square does not divide the order of `G`, and suppose that `p` divides the order of
every nontrivial normal subgroup of `G`. If an element `a` with `a ^ p = 1` generates `G` as a
normal subgroup, then `G` is simple. -/
theorem isSimpleGroup_of_normalClosure_eq_top_of_forall_prime_dvd_natCard [Nontrivial G]
    {p : ℕ} (hp : p.Prime) (hcard : ¬ p ^ 2 ∣ Nat.card G)
    (hdvd : ∀ (N : Subgroup G) [N.Normal], N ≠ ⊥ → p ∣ Nat.card N)
    (a : G) (ha : a ^ p = 1) (hgen : normalClosure ({a} : Set G) = ⊤) : IsSimpleGroup G :=
  isSimpleGroup_of_normalClosure_eq_top_of_forall_prime_pow_dvd_natCard (k := 1) (n := 1) hp hcard
    (fun N _ hN ↦ (pow_one p).symm ▸ hdvd N hN) a ((pow_one p).symm ▸ ha) hgen

end TauCeti
