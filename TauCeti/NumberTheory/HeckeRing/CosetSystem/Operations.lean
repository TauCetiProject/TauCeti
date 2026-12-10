/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HeckeRing.CosetSystem.Basic

/-!
# Coset systems along a retraction, under translation, and their coset functions

Let `a : H →* G` be a homomorphism of groups with a retraction `r : G →* H`, `r ∘ a = id`, and
let `L₀ ≤ H`, `L ≤ G` be subgroups with `a(L₀) ⊆ L` and `r(L) ⊆ L₀`. If `a x` commutes with every
element of `L` killed by `r`, then `a` carries a coset system of `L₀ x L₀` to a coset system of
`L a(x) L`: every `k ∈ L` is `a(r k)` times an element of `L ∩ ker r`, which moves past `a x`, so
the left cosets of `L` in `L a(x) L` are the images of those of `L₀` in `L₀ x L₀`, and `r` tells
them apart. Left multiplication by an element `c` commuting with a subgroup `K` carries a coset
system of `KgL` to one of `K(cg)L`. The coset function `x ↦ #{i : reps i L = x L}` of a finite coset
system of `KgL`, the image of `∑ᵢ [reps i]` in the functions on `G ⧸ L`, is the indicator of `KgL`.

## Main results

* `Subgroup.IsCosetSystem.map_of_retraction`: the image of a coset system along a group
  homomorphism with a retraction.
* `Subgroup.IsCosetSystem.mul_left_of_commute`: left translation of a coset system by an element
  commuting with the left subgroup.
* `Subgroup.IsCosetSystem.mapDomain_sum_single_apply`: the coset function of a finite coset system
  of `KgL` is the indicator of `KgL`.

## Attribution

The retraction argument is the coset form of the proof that the Hecke sum at a split place lies in
the Hecke algebra, `New.Variety.heckeSum_mem_heckeAlgebra` in
`src/Lib/Shimura/HeckeTower/Model.lean` of the Riemann Hypothesis project of the Lean community
(https://github.com/leanprover-community/riemann-hypothesis, Apache 2.0, at commit `bc0e48a9c6`),
which descends from grh-lean (https://github.com/lsernau/grh-lean).
-/

public section

open DoubleCoset
open scoped Pointwise

namespace Subgroup.IsCosetSystem

variable {G H : Type*} [Group G] [Group H] {ι : Type*}

/-- **Coset systems along a retraction.** Let `r ∘ a = id` for `a : H →* G` and `r : G →* H`, and
`L₀ ≤ H`, `L ≤ G` with `a(L₀) ⊆ L` and `r(L) ⊆ L₀`. If `a x` commutes with `L ∩ ker r`, then the
image under `a` of a coset system of `L₀ x L₀` is a coset system of `L a(x) L`. -/
theorem map_of_retraction {a : H →* G} {r : G →* H} (hr : ∀ h, r (a h) = h) {L : Subgroup G}
    {L₀ : Subgroup H} (hL₀ : L₀ ≤ L.comap a) (hL : L ≤ L₀.comap r) {x : H}
    (hcomm : ∀ k ∈ r.ker ⊓ L, Commute (a x) k) {reps : ι → H}
    (h : IsCosetSystem L₀ L₀ x reps) : IsCosetSystem L L (a x) fun i ↦ a (reps i) where
  mem_doubleCoset i := by
    obtain ⟨h₁, hh₁, h₂, hh₂, he⟩ := DoubleCoset.mem_doubleCoset.mp (h.mem_doubleCoset i)
    exact DoubleCoset.mem_doubleCoset.mpr
      ⟨a h₁, hL₀ hh₁, a h₂, hL₀ hh₂, by rw [he, map_mul, map_mul]⟩
  doubleCoset_subset_iUnion y hy := by
    obtain ⟨k₁, hk₁, k₂, hk₂, rfl⟩ := DoubleCoset.mem_doubleCoset.mp hy
    -- `k₁ = a (r k₁) m` with `m ∈ L ∩ ker r`, and `m` commutes with `a x`
    have hm : (a (r k₁))⁻¹ * k₁ ∈ r.ker ⊓ L :=
      Subgroup.mem_inf.mpr ⟨by rw [MonoidHom.mem_ker, map_mul, map_inv, hr, inv_mul_cancel],
        L.mul_mem (L.inv_mem (hL₀ (hL hk₁))) hk₁⟩
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (h.doubleCoset_subset_iUnion
      (DoubleCoset.mem_doubleCoset.mpr ⟨r k₁, hL hk₁, 1, L₀.one_mem, (mul_one _).symm⟩))
    refine Set.mem_iUnion.mpr ⟨i, (mem_leftCoset_iff _).mpr ?_⟩
    have hi' : a ((reps i)⁻¹ * (r k₁ * x)) ∈ L := hL₀ ((mem_leftCoset_iff _).mp hi)
    have hk : k₁ * a x * k₂ = a (r k₁ * x) * ((a (r k₁))⁻¹ * k₁) * k₂ := by
      rw [map_mul, mul_assoc (a (r k₁)), (hcomm _ hm).eq, ← mul_assoc, mul_inv_cancel_left]
    rw [hk, ← mul_assoc, ← mul_assoc, ← map_inv, ← map_mul]
    exact L.mul_mem (L.mul_mem hi' hm.2) hk₂
  injective i j hij := h.injective (QuotientGroup.eq.mpr (by
    simpa only [Subgroup.mem_comap, map_mul, map_inv, hr] using hL (QuotientGroup.eq.mp hij)))

/-- **Left translation of a coset system.** If `c` commutes with every element of `K`, then left
multiplication by `c` carries a coset system of `KgL` to a coset system of `K(cg)L`. -/
theorem mul_left_of_commute {K L : Subgroup G} {g c : G} (hc : ∀ k ∈ K, Commute c k)
    {reps : ι → G} (h : IsCosetSystem K L g reps) :
    IsCosetSystem K L (c * g) fun i ↦ c * reps i where
  mem_doubleCoset i := by
    obtain ⟨k₁, hk₁, k₂, hk₂, he⟩ := DoubleCoset.mem_doubleCoset.mp (h.mem_doubleCoset i)
    refine DoubleCoset.mem_doubleCoset.mpr ⟨k₁, hk₁, k₂, hk₂, ?_⟩
    rw [he, ← mul_assoc, ← mul_assoc, ← mul_assoc, (hc k₁ hk₁).eq]
  doubleCoset_subset_iUnion y hy := by
    obtain ⟨k₁, hk₁, k₂, hk₂, rfl⟩ := DoubleCoset.mem_doubleCoset.mp hy
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (h.doubleCoset_subset_iUnion
      (DoubleCoset.mem_doubleCoset.mpr ⟨k₁, hk₁, k₂, hk₂, rfl⟩))
    refine Set.mem_iUnion.mpr ⟨i, (mem_leftCoset_iff _).mpr ?_⟩
    rw [← mul_assoc k₁, ← (hc k₁ hk₁).eq]
    simpa only [mul_inv_rev, mul_assoc, inv_mul_cancel_left] using (mem_leftCoset_iff _).mp hi
  injective i j hij := h.injective (QuotientGroup.eq.mpr (by
    simpa only [mul_inv_rev, mul_assoc, inv_mul_cancel_left] using QuotientGroup.eq.mp hij))

/-- **The coset function of a coset system.** For a finite coset system `reps` of `KgL`, the image
of `∑ᵢ [reps i]` under `G → G ⧸ L`, evaluated at the coset of `x`, is `1` for `x ∈ KgL` and `0`
otherwise. -/
theorem mapDomain_sum_single_apply {S : Type*} [Semiring S] {K L : Subgroup G} {g : G}
    [Fintype ι] {reps : ι → G} (h : IsCosetSystem K L g reps) (x : G) :
    Finsupp.mapDomain (QuotientGroup.mk : G → G ⧸ L) (∑ i, Finsupp.single (reps i) (1 : S)) x =
      (doubleCoset g K L).indicator 1 x := by
  classical
  simp only [Finsupp.mapDomain_finsetSum, Finsupp.mapDomain_single, Finsupp.finsetSum_apply,
    Finsupp.single_apply]
  by_cases hx : x ∈ doubleCoset g K L
  · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (h.doubleCoset_subset_iUnion hx)
    have hi' : (reps i : G ⧸ L) = x := QuotientGroup.eq.mpr ((mem_leftCoset_iff _).mp hi)
    rw [Set.indicator_of_mem hx, Pi.one_apply, Finset.sum_eq_single i (fun i' _ hne ↦
      ite_eq_right_iff.mpr fun he ↦ absurd (h.injective (he.trans hi'.symm)) hne) (by simp),
      ite_eq_left hi']
  · rw [Set.indicator_of_notMem hx]
    refine Finset.sum_eq_zero fun i _ ↦ ite_eq_right_iff.mpr fun he ↦ absurd (h.smul_subset i ?_) hx
    exact (mem_leftCoset_iff _).mpr (QuotientGroup.eq.mp he)

end Subgroup.IsCosetSystem
