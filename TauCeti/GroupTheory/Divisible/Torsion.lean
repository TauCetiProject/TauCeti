/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Divisible.Basic
public import TauCeti.Algebra.Group.Primary.Basic

import TauCeti.GroupTheory.Divisible.Prime
import TauCeti.GroupTheory.OrderOfElement.Basic

/-!
# Torsion subgroups of divisible abelian groups

The torsion subgroup of a divisible abelian group is divisible. For the `p`-primary component,
it suffices that multiplication by each prime divisor of `p` is surjective on the ambient
group. This allows all natural indices, including zero and composite indices. A homomorphism onto a
torsion group whose kernel is divisible and torsion-free splits off the torsion subgroup of its
source.

## Main results

* `TauCeti.AddCommGroup.isDivisible_torsion`: the torsion subgroup is divisible.
* `TauCeti.CommGroup.isRootable_primaryComponent_of_surjective_prime_pow`,
  `TauCeti.AddCommGroup.isDivisible_primaryComponent_of_surjective_prime_nsmul`: surjectivity
  at the prime divisors of `p` suffices for rootability (divisibility) of the `p`-primary
  component.
* `TauCeti.AddCommGroup.isDivisible_primaryComponent`: every primary component is divisible.
* `AddMonoidHom.isCompl_ker_torsion`, `AddMonoidHom.bijective_comp_subtype_torsion`: if
  `h : A →+ B` has divisible torsion-free kernel and `B` is a torsion group, then `A` is the direct
  sum of `ker h` and its torsion subgroup, which `h` maps isomorphically onto `B` when `h` is onto.
* `IsPGroup.isRootableBy_iff_surjective_pow`,
  `IsAddPGroup.isDivisibleBy_iff_surjective_nsmul`: if each element is killed by some power
  of a nonzero natural number `p`, surjectivity of raising to the power `p` (multiplication by
  `p`) characterizes rootability (divisibility).
-/

public section

namespace IsPGroup

/-- If each element is killed by some power of a nonzero natural number `p`, the group is
rootable exactly when raising to the power `p` is surjective. -/
@[to_additive /-- If each element is killed by some power of a nonzero natural number `p`, the
additive group is divisible exactly when multiplication by `p` is surjective. -/]
theorem isRootableBy_iff_surjective_pow {G : Type*} [Group G] {p : ℕ}
    (hG : IsPGroup p G) (hp : p ≠ 0) :
    IsRootableBy G ℕ ↔ Function.Surjective (fun x : G ↦ x ^ p) := by
  rw [isRootableBy_iff_pow_surjective]
  refine ⟨fun h ↦ h hp, fun h _ hn ↦ ?_⟩
  refine TauCeti.surjective_pow_of_forall_prime_dvd hn fun q hq _ x ↦ ?_
  by_cases hqp : q ∣ p
  · obtain ⟨a, rfl⟩ := hqp
    obtain ⟨y, rfl⟩ := h x
    exact ⟨y ^ a, by simp only [← pow_mul _ a q, mul_comm a q]⟩
  · exact (hG.powEquiv (hq.coprime_iff_not_dvd.mpr hqp).symm).surjective x

end IsPGroup

attribute [to_additive existing] CommGroup.primaryComponent.isPGroup

namespace TauCeti.CommGroup

/-- The `p`-primary component is rootable if raising to the power of every prime divisor of `p`
is surjective on the ambient group. -/
@[to_additive TauCeti.AddCommGroup.isDivisible_primaryComponent_of_surjective_prime_nsmul
/-- The `p`-primary component is divisible if multiplication by every prime divisor of `p` is
surjective on the ambient group. -/]
theorem isRootable_primaryComponent_of_surjective_prime_pow {G : Type*} [CommGroup G]
    (p : ℕ) (h : ∀ q : ℕ, q.Prime → q ∣ p → Function.Surjective (fun x : G ↦ x ^ q)) :
    (_root_.CommGroup.primaryComponent G p).IsRootable := by
  by_cases hp : p = 0
  · subst p
    refine Subgroup.isRootable_def.mpr fun _ hm ↦
      exists_mem_pow_eq_of_forall_prime (fun q hq x _ ↦ ?_) (Nat.pos_of_ne_zero hm)
    obtain ⟨y, hy⟩ := h q hq (dvd_zero q) x
    exact ⟨y, _root_.CommGroup.mem_primaryComponent.mpr ⟨1, by simp⟩, hy⟩
  rw [Subgroup.isRootable_iff_isRootableBy,
    IsPGroup.isRootableBy_iff_surjective_pow _root_.CommGroup.primaryComponent.isPGroup hp]
  rintro ⟨x, hx⟩
  obtain ⟨y, rfl⟩ := surjective_pow_of_forall_prime_dvd hp h x
  obtain ⟨k, hk⟩ := _root_.CommGroup.mem_primaryComponent.mp hx
  exact ⟨⟨y, _root_.CommGroup.mem_primaryComponent.mpr ⟨k + 1, by
    rw [pow_succ', pow_mul, hk]⟩⟩, rfl⟩

end TauCeti.CommGroup

namespace TauCeti.AddCommGroup

open AddSubgroup _root_.AddCommGroup

/-- The torsion subgroup of a divisible abelian group is divisible. -/
theorem isDivisible_torsion {A : Type*} [AddCommGroup A] [IsDivisibleBy A ℕ] :
    (torsion A).IsDivisible := by
  rw [isDivisible_def]
  intro n hn x hx
  obtain ⟨y, hy⟩ : ∃ y : A, n • y = x := IsDivisibleBy.surjective_smul A ℕ hn x
  refine ⟨y, (mem_torsion y).mpr ?_, hy⟩
  have hyfin : IsOfFinAddOrder (n • y) := by
    rw [hy]
    exact (mem_torsion x).mp hx
  exact hyfin.of_nsmul hn

/-- Every primary component of a divisible abelian group is divisible. -/
theorem isDivisible_primaryComponent {A : Type*} [AddCommGroup A] [IsDivisibleBy A ℕ]
    (p : ℕ) : (primaryComponent A p).IsDivisible :=
  isDivisible_primaryComponent_of_surjective_prime_nsmul p fun _ hq _ ↦
    IsDivisibleBy.surjective_smul A ℕ hq.ne_zero

end TauCeti.AddCommGroup

namespace AddMonoidHom

open AddSubgroup

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

/-- **The torsion complement of a uniquely divisible kernel.** If `B` is a torsion group and the
kernel of `h : A → B` is divisible and torsion-free, then `A` is the internal direct sum of `ker h`
and its torsion subgroup. -/
theorem isCompl_ker_torsion (h : A →+ B) (hB : IsAddTorsion B) (hker : h.ker.IsDivisible)
    [HasUniqueDiv h.ker] : IsCompl h.ker (AddCommGroup.torsion A) := by
  refine ⟨disjoint_def.2 fun {x} hx hxt ↦ ?_, codisjoint_iff_le_sup.2 fun x _ ↦ ?_⟩
  · obtain ⟨n, hn, hnx⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 hxt
    exact congrArg Subtype.val (nsmul_right_injective hn.ne'
      (a₁ := (⟨x, hx⟩ : h.ker)) (a₂ := 0) (Subtype.ext (by simpa using hnx)))
  · obtain ⟨n, hn, hnx⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 (hB (h x))
    obtain ⟨y, hy, hyx⟩ := isDivisible_def.1 hker n hn.ne' (n • x) (by
      rw [mem_ker, map_nsmul, hnx])
    refine mem_sup.2 ⟨y, hy, x - y, isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨n, hn, ?_⟩,
      add_sub_cancel y x⟩
    rw [smul_sub, hyx, sub_self]

/-- If `B` is a torsion group and `h : A → B` is onto with divisible torsion-free kernel, then `h`
maps the torsion subgroup of `A` isomorphically onto `B`. -/
theorem bijective_comp_subtype_torsion (h : A →+ B) (hh : Function.Surjective h)
    (hB : IsAddTorsion B) (hker : h.ker.IsDivisible) [HasUniqueDiv h.ker] :
    Function.Bijective (h.comp (AddCommGroup.torsion A).subtype) := by
  have hc := h.isCompl_ker_torsion hB hker
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx ↦
    Subtype.ext (disjoint_def.1 hc.disjoint hx x.property), fun b ↦ ?_⟩
  obtain ⟨x, rfl⟩ := hh b
  obtain ⟨y, hy, t, ht, rfl⟩ := mem_sup.1 (hc.sup_eq_top ▸ mem_top x)
  exact ⟨⟨t, ht⟩, by simp [mem_ker.1 hy]⟩

end AddMonoidHom
