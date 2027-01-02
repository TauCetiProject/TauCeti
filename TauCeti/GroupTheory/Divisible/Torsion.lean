/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Divisible.Basic
public import TauCeti.Algebra.Group.Primary.Basic

import TauCeti.GroupTheory.Divisible.Prime

/-!
# Torsion subgroups of rootable and divisible abelian groups

The torsion subgroup of a rootable (respectively, divisible) abelian group is rootable
(respectively, divisible). For the `p`-primary component, it suffices that raising to the power
(multiplication by) each prime divisor of `p` is surjective on the ambient group. This allows all
natural indices, including zero and composite indices. A homomorphism onto a torsion group whose
kernel is rootable (divisible) and torsion-free splits off the torsion subgroup of its source.

## Main results

* `TauCeti.CommGroup.isRootable_torsion`, `TauCeti.AddCommGroup.isDivisible_torsion`: the
  torsion subgroup is rootable (divisible).
* `TauCeti.CommGroup.isRootable_primaryComponent_of_surjective_prime_pow`,
  `TauCeti.AddCommGroup.isDivisible_primaryComponent_of_surjective_prime_nsmul`: surjectivity
  at the prime divisors of `p` suffices for rootability (divisibility) of the `p`-primary
  component.
* `TauCeti.CommGroup.isRootable_primaryComponent`,
  `TauCeti.AddCommGroup.isDivisible_primaryComponent`: every primary component is rootable
  (divisible).
* `MonoidHom.isCompl_ker_torsion`, `MonoidHom.bijective_comp_subtype_torsion` and their additive
  counterparts `AddMonoidHom.isCompl_ker_torsion`, `AddMonoidHom.bijective_comp_subtype_torsion`:
  if `h : G →* H` has rootable torsion-free kernel and `H` is a torsion group, then `G` is the
  internal direct product of `ker h` and its torsion subgroup, which `h` maps isomorphically onto
  `H` when `h` is surjective.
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

namespace TauCeti.CommGroup

open Subgroup _root_.CommGroup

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

/-- The torsion subgroup of a rootable abelian group is rootable. -/
@[to_additive TauCeti.AddCommGroup.isDivisible_torsion
/-- The torsion subgroup of a divisible abelian group is divisible. -/]
theorem isRootable_torsion {G : Type*} [CommGroup G] [IsRootableBy G ℕ] :
    (torsion G).IsRootable := by
  rw [isRootable_def]
  intro n hn x hx
  obtain ⟨y, hy⟩ : ∃ y : G, y ^ n = x := IsRootableBy.surjective_pow G ℕ hn x
  refine ⟨y, (mem_torsion y).mpr ?_, hy⟩
  have hyfin : IsOfFinOrder (y ^ n) := by
    rw [hy]
    exact (mem_torsion x).mp hx
  exact hyfin.of_pow hn

/-- Every primary component of a rootable abelian group is rootable. -/
@[to_additive TauCeti.AddCommGroup.isDivisible_primaryComponent
/-- Every primary component of a divisible abelian group is divisible. -/]
theorem isRootable_primaryComponent {G : Type*} [CommGroup G] [IsRootableBy G ℕ]
    (p : ℕ) : (primaryComponent G p).IsRootable :=
  isRootable_primaryComponent_of_surjective_prime_pow p fun _ hq _ ↦
    IsRootableBy.surjective_pow G ℕ hq.ne_zero

end TauCeti.CommGroup

namespace MonoidHom

open Subgroup

variable {G H : Type*} [CommGroup G] [CommGroup H]

/-- **The torsion complement of a uniquely rootable kernel.** If `H` is a torsion group and the
kernel of `h : G → H` is rootable and torsion-free, then `G` is the internal direct product of
`ker h` and its torsion subgroup. -/
@[to_additive /-- **The torsion complement of a uniquely divisible kernel.** If `B` is a torsion
group and the kernel of `h : A → B` is divisible and torsion-free, then `A` is the internal direct
sum of `ker h` and its torsion subgroup. -/]
theorem isCompl_ker_torsion (h : G →* H) (hH : IsMulTorsion H) (hker : h.ker.IsRootable)
    [HasUniqueRoots h.ker] : IsCompl h.ker (CommGroup.torsion G) := by
  refine ⟨disjoint_def.2 fun {x} hx hxt ↦ ?_, codisjoint_iff_le_sup.2 fun x _ ↦ ?_⟩
  · obtain ⟨n, hn, hnx⟩ := isOfFinOrder_iff_pow_eq_one.1 hxt
    exact congrArg Subtype.val (pow_left_injective hn.ne'
      (a₁ := (⟨x, hx⟩ : h.ker)) (a₂ := 1) (Subtype.ext (by simpa using hnx)))
  · obtain ⟨n, hn, hnx⟩ := isOfFinOrder_iff_pow_eq_one.1 (hH (h x))
    obtain ⟨y, hy, hyx⟩ := isRootable_def.1 hker n hn.ne' (x ^ n) (by
      rw [mem_ker, map_pow, hnx])
    refine mem_sup.2 ⟨y, hy, x / y, isOfFinOrder_iff_pow_eq_one.2 ⟨n, hn, ?_⟩,
      mul_div_cancel y x⟩
    rw [div_pow, hyx, div_self']

/-- If `H` is a torsion group and `h : G → H` is onto with rootable torsion-free kernel, then `h`
maps the torsion subgroup of `G` isomorphically onto `H`. -/
@[to_additive /-- If `B` is a torsion group and `h : A → B` is onto with divisible torsion-free
kernel, then `h` maps the torsion subgroup of `A` isomorphically onto `B`. -/]
theorem bijective_comp_subtype_torsion (h : G →* H) (hh : Function.Surjective h)
    (hH : IsMulTorsion H) (hker : h.ker.IsRootable) [HasUniqueRoots h.ker] :
    Function.Bijective (h.comp (CommGroup.torsion G).subtype) := by
  have hc := h.isCompl_ker_torsion hH hker
  refine ⟨(injective_iff_map_eq_one _).2 fun x hx ↦
    Subtype.ext (disjoint_def.1 hc.disjoint hx x.property), fun b ↦ ?_⟩
  obtain ⟨x, rfl⟩ := hh b
  obtain ⟨y, hy, t, ht, rfl⟩ := mem_sup.1 (hc.sup_eq_top ▸ mem_top x)
  exact ⟨⟨t, ht⟩, by simp [mem_ker.1 hy]⟩

end MonoidHom
