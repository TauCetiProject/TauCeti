/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.DoubleCoset.RelPosition
public import TauCeti.GroupTheory.Subgroup.IwahoriFactorization

import Mathlib.Tactic.Group
import TauCeti.GroupTheory.DoubleCoset.Basic

/-!
# Contracting elements

Let `K` and `N` be subgroups of a group `G`. An element `t` of `G` is *contracting* for `(K, N)` if
it normalizes `N`, maps `K ∩ N` into `K` by conjugation, that is `t (K ∩ N) t⁻¹ ⊆ K`, and satisfies
`K = (K ∩ N) (K ∩ t K t⁻¹)`. The contracting elements form a submonoid
`Subgroup.contractingSubmonoid K N` of `G`. On it the double cosets multiply like the elements,
`K s K · K t K = K s t K`, and the coset of a product `y z`, with `y ∈ K s K` and `z ∈ K t K`,
determines the coset `y K`. In other words, the product of `K s K` and `K t K` is exact
(`DoubleCoset.IsExactMul.of_mem_contractingSubmonoid`).

The example to have in mind is a `p`-adic reductive group with a parabolic subgroup `P = M N`,
opposite parabolic `M N⁻`, and a compact open subgroup with an Iwahori decomposition
`K = (K ∩ N) (K ∩ M) (K ∩ N⁻)`. If `t ∈ M` normalizes `K ∩ M`, contracts `K ∩ N` and expands
`K ∩ N⁻`, then `t⁻¹ (K ∩ M) (K ∩ N⁻) t ⊆ K`, so `t` is contracting. Such `t` are called positive in
the literature. The definition only refers to `K` and `N`, and needs neither a Levi subgroup nor a
topology.

## Main definitions

* `Subgroup.contractingSubmonoid K N`: the submonoid of the elements contracting for `(K, N)`.

## Main results

* `Subgroup.mem_contractingSubmonoid_of_forall_exists_eq_mul`: if `K = (K ∩ N) (K ∩ M) (K ∩ N')`,
  then the positive elements `a` with `a⁻¹ (K ∩ M) a ⊆ K ∩ M` that normalize `N` are contracting.
  `Subgroup.HasIwahoriFactorization.mem_contractingSubmonoid` is the case of an Iwahori
  factorization.
* `DoubleCoset.exists_eq_mul_mul_of_mem_contractingSubmonoid`: `K t K = (K ∩ N) t K` for contracting
  `t`.
* `DoubleCoset.IsExactMul.of_mem_contractingSubmonoid`: the product of the double cosets of two
  contracting elements is exact.

## References

* W. Casselman, *Introduction to the theory of admissible representations of `p`-adic reductive
  groups* (unpublished notes, 1995), §§1.4, 4.1.
* P. Allen, F. Calegari, A. Caraiani, T. Gee, D. Helm, B. Le Hung, J. Newton, P. Scholze,
  R. Taylor and J. Thorne, *Potential automorphy over CM fields*, Ann. of Math. 197 (2023),
  §2.1.9, for the monoid of positive elements of a Levi subgroup.
* A. Caraiani and J. Newton, *On the modularity of elliptic curves over imaginary quadratic
  fields*, Lemma 2.1.15 (3), for the product formula on the positive parahoric monoid of `GLₙ`. The
  argument here is the one for that lemma, and the case of `GLₙ` is deduced from this file in
  `TauCeti.NumberTheory.HeckeRing.GLn.PositiveParahoric`.
-/

public section

open DoubleCoset
open scoped Pointwise

namespace Subgroup

variable {G : Type*} [Group G] {K N : Subgroup G} {s t : G}

/-- The submonoid of the elements `t` which are **contracting** for the subgroups `K` and `N`: `t`
normalizes `N`, `t (K ∩ N) t⁻¹ ⊆ K`, and `K = (K ∩ N) (K ∩ t K t⁻¹)`. The last condition says that
every `k ∈ K` is `u k'` with `u ∈ K ∩ N` and `t⁻¹ k' t ∈ K`. -/
def contractingSubmonoid (K N : Subgroup G) : Submonoid G where
  carrier := {t | t ∈ normalizer (N : Set G) ∧ (∀ u ∈ K ⊓ N, t * u * t⁻¹ ∈ K) ∧
    ∀ k ∈ K, ∃ u ∈ K ⊓ N, t⁻¹ * (u⁻¹ * k) * t ∈ K}
  one_mem' := ⟨one_mem _, fun u hu ↦ by simpa using hu.1, fun k hk ↦ ⟨1, one_mem _, by simpa⟩⟩
  mul_mem' := by
    rintro s t ⟨hsN, hsK, hs⟩ ⟨htN, htK, ht⟩
    have hconj {u : G} (hu : u ∈ K ⊓ N) : s * u * s⁻¹ ∈ K ⊓ N :=
      ⟨hsK u hu, (mem_normalizer_iff.mp hsN u).mp hu.2⟩
    refine ⟨mul_mem hsN htN, fun u hu ↦ ?_, fun k hk ↦ ?_⟩
    · have := hsK _ ⟨htK u hu, (mem_normalizer_iff.mp htN u).mp hu.2⟩
      simpa only [mul_inv_rev, mul_assoc] using this
    · -- `k = u k'` with `s⁻¹ k' s = w k''` and `t⁻¹ k'' t ∈ K`, so `k = u (s w s⁻¹) (s k'' s⁻¹)`.
      obtain ⟨u, hu, hu'⟩ := hs k hk
      obtain ⟨w, hw, hw'⟩ := ht _ hu'
      refine ⟨u * (s * w * s⁻¹), mul_mem hu (hconj hw), ?_⟩
      convert hw' using 1
      group

/-- Membership in the submonoid of contracting elements. -/
theorem mem_contractingSubmonoid_iff :
    t ∈ contractingSubmonoid K N ↔ t ∈ normalizer (N : Set G) ∧ (∀ u ∈ K ⊓ N, t * u * t⁻¹ ∈ K) ∧
      ∀ k ∈ K, ∃ u ∈ K ⊓ N, t⁻¹ * (u⁻¹ * k) * t ∈ K :=
  Iff.rfl

/-- The elements of `K` that normalize `N` are contracting for `(K, N)`. -/
theorem inf_normalizer_le_contractingSubmonoid :
    (K ⊓ normalizer (N : Set G)).toSubmonoid ≤ contractingSubmonoid K N := by
  rintro t ⟨htK : t ∈ K, htN⟩
  exact mem_contractingSubmonoid_iff.mpr ⟨htN, fun _ hu ↦ mul_mem (mul_mem htK hu.1) (inv_mem htK),
    fun _ hk ↦ ⟨1, one_mem _, by simpa using mul_mem (mul_mem (inv_mem htK) hk) htK⟩⟩

/-- For `N = 1`, the contracting elements are the `t` with `t⁻¹ K t ⊆ K`. -/
@[simp]
theorem mem_contractingSubmonoid_bot : t ∈ contractingSubmonoid K ⊥ ↔ ∀ k ∈ K, t⁻¹ * k * t ∈ K := by
  have ht : t ∈ normalizer ((⊥ : Subgroup G) : Set G) := by
    rw [normalizer_eq_top]
    exact mem_top t
  simp only [mem_contractingSubmonoid_iff, inf_bot_eq, mem_bot]
  refine ⟨fun h k hk ↦ ?_, fun h ↦ ⟨ht, by simp, fun k hk ↦ ⟨1, rfl, by simpa using h k hk⟩⟩⟩
  obtain ⟨_, rfl, h'⟩ := h.2.2 k hk
  simpa using h'

/-- For `N = G`, the contracting elements are the `t` with `t K t⁻¹ ⊆ K`. -/
@[simp]
theorem mem_contractingSubmonoid_top : t ∈ contractingSubmonoid K ⊤ ↔ ∀ k ∈ K, t * k * t⁻¹ ∈ K := by
  have ht : t ∈ normalizer ((⊤ : Subgroup G) : Set G) := by
    rw [normalizer_eq_top]
    exact mem_top t
  simp only [mem_contractingSubmonoid_iff, inf_top_eq]
  exact ⟨fun h ↦ h.2.1, fun h ↦ ⟨ht, h, fun k hk ↦ ⟨k, hk, by simp⟩⟩⟩

/-- **Positive elements are contracting.** Let every element of `K` be a product `n * φ m * n'` with
`n ∈ K ∩ N`, `m ∈ φ⁻¹(K)` and `n' ∈ K ∩ N'`; the factors need not be unique. Let `a` be a positive
element of `M` such that conjugation by `a⁻¹` maps `φ⁻¹(K)` into itself, for instance a positive
element of the centre of `M`. If `φ a` normalizes `N`, then it is contracting for `(K, N)`. -/
theorem mem_contractingSubmonoid_of_forall_exists_eq_mul {M : Type*} [Group M] {N' : Subgroup G}
    {φ : M →* G}
    (h : ∀ c ∈ K, ∃ n ∈ K ⊓ N, ∃ m ∈ K.comap φ, ∃ n' ∈ K ⊓ N', c = n * φ m * n') {a : M}
    (ha : a ∈ K.positiveSubmonoid N N' φ) (haK : ∀ m ∈ K.comap φ, a⁻¹ * m * a ∈ K.comap φ)
    (haN : φ a ∈ normalizer (N : Set G)) : φ a ∈ contractingSubmonoid K N := by
  refine mem_contractingSubmonoid_iff.mpr
    ⟨haN, fun u hu ↦ ((mem_positiveSubmonoid_iff.mp ha).1 u hu).1, fun k hk ↦ ?_⟩
  obtain ⟨n, hn, y, rfl, hy⟩ := exists_eq_mul_forall_inv_pow_mul_mul_mem h (fun _ hl ↦ hl.1) haK
    (mem_positiveSubmonoid_iff.mp ha).2 hk
  exact ⟨n, hn, by simpa using hy 1⟩

/-- **Positive elements are contracting**, for a subgroup `K` with an Iwahori factorization with
respect to `N`, `φ : M → G` and `N'`. Let `a` be a positive element of `M` such that conjugation by
`a⁻¹` maps `φ⁻¹(K)` into itself, and let `φ a` normalize `N`. Then `φ a` is contracting for
`(K, N)`. This is a case of `Subgroup.mem_contractingSubmonoid_of_forall_exists_eq_mul`, which does
not use that the factors are unique. -/
theorem HasIwahoriFactorization.mem_contractingSubmonoid {M : Type*} [Group M] {N' : Subgroup G}
    {φ : M →* G} (h : K.HasIwahoriFactorization N N' φ) {a : M}
    (ha : a ∈ K.positiveSubmonoid N N' φ) (haK : ∀ m ∈ K.comap φ, a⁻¹ * m * a ∈ K.comap φ)
    (haN : φ a ∈ normalizer (N : Set G)) : φ a ∈ contractingSubmonoid K N :=
  mem_contractingSubmonoid_of_forall_exists_eq_mul h.exists_eq_mul ha haK haN

end Subgroup

namespace DoubleCoset

variable {G : Type*} [Group G] {K N : Subgroup G} {s t : G}

open Subgroup

/-- **The left cosets in the double coset of a contracting element**: `K t K = (K ∩ N) t K`. -/
theorem exists_eq_mul_mul_of_mem_contractingSubmonoid (ht : t ∈ contractingSubmonoid K N) {y : G}
    (hy : y ∈ doubleCoset t K K) : ∃ u ∈ K ⊓ N, ∃ k ∈ K, y = u * t * k := by
  obtain ⟨k₁, hk₁, k₂, hk₂, rfl⟩ := mem_doubleCoset.mp hy
  obtain ⟨u, hu, h⟩ := (mem_contractingSubmonoid_iff.mp ht).2.2 k₁ hk₁
  exact ⟨u, hu, t⁻¹ * (u⁻¹ * k₁) * t * k₂, mul_mem h hk₂, by group⟩

/-- **The product of the double cosets of contracting elements is exact.** If `s` and `t` are
contracting for `(K, N)`, then `K s K · K t K = K s t K`, and the factorizations of the elements of
`K s t K` are unique up to the action of `K` on the two factors. -/
theorem IsExactMul.of_mem_contractingSubmonoid (hs : s ∈ contractingSubmonoid K N)
    (ht : t ∈ contractingSubmonoid K N) : IsExactMul K s t where
  mul_subset := by
    rintro _ ⟨y, hy, z, hz, rfl⟩
    obtain ⟨k₁, hk₁, k₂, hk₂, rfl⟩ := mem_doubleCoset.mp hy
    obtain ⟨u, hu, k, hk, h⟩ :=
      exists_eq_mul_mul_of_mem_contractingSubmonoid ht ((mul_mem_doubleCoset_iff hk₂).mpr hz)
    refine mem_doubleCoset.mpr ⟨k₁ * (s * u * s⁻¹), mul_mem hk₁
      ((mem_contractingSubmonoid_iff.mp hs).2.1 u hu), k, hk, ?_⟩
    calc k₁ * s * k₂ * z = k₁ * s * (k₂ * z) := by group
      _ = _ := by rw [h]; group
  conj_mem x hx hxt := by
    obtain ⟨hsN, -, hsK⟩ := mem_contractingSubmonoid_iff.mp hs
    obtain ⟨htN, htK, -⟩ := mem_contractingSubmonoid_iff.mp ht
    -- Write `x = u k` with `u ∈ K ∩ N` and `s⁻¹ k s ∈ K`. It remains to show `n = s⁻¹ u s ∈ K`.
    obtain ⟨u, hu, hk⟩ := hsK x hx
    set n := s⁻¹ * u * s with hn
    have hnN : n ∈ N := (mem_normalizer_iff''.mp hsN u).mp hu.2
    suffices hnK : n ∈ K by
      convert mul_mem hnK hk using 1
      rw [hn]
      group
    -- Write `(s⁻¹ k s) t = w t r` and `n w t = w' t r'` with `w, w' ∈ K ∩ N` and `r, r' ∈ K`.
    obtain ⟨w, hw, r, hr, hwr⟩ := exists_eq_mul_mul_of_mem_contractingSubmonoid ht
      ((mul_mem_doubleCoset_iff hk).mpr (mem_doubleCoset_self K K t))
    have hnw : n * w * t ∈ doubleCoset t K K := by
      rw [← mul_mem_doubleCoset_iff_right hr]
      convert hxt using 1
      calc n * w * t * r = n * (w * t * r) := by group
        _ = _ := by rw [← hwr, hn]; group
    obtain ⟨w', hw', r', hr', hwr'⟩ := exists_eq_mul_mul_of_mem_contractingSubmonoid ht hnw
    -- So `r' = t⁻¹ (w'⁻¹ n w) t` lies in `K ∩ N`, and its conjugate `w'⁻¹ n w` by `t` lies in `K`.
    have hr'' : r' = t⁻¹ * (w'⁻¹ * n * w) * t := by
      calc r' = t⁻¹ * w'⁻¹ * (w' * t * r') := by group
        _ = _ := by rw [← hwr']; group
    have hK := htK r' ⟨hr', hr'' ▸ (mem_normalizer_iff''.mp htN _).mp
      (mul_mem (mul_mem (inv_mem hw'.2) hnN) hw.2)⟩
    convert mul_mem (mul_mem (mem_inf.mp hw').1 hK) (inv_mem (mem_inf.mp hw).1) using 1
    rw [hr'']
    group

end DoubleCoset
