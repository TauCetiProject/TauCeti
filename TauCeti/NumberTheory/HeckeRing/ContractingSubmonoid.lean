/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HeckeRing.Associativity

import Mathlib.Tactic.Group
import TauCeti.GroupTheory.DoubleCoset.Basic

/-!
# Contracting elements and products of double cosets

Let `K` and `N` be subgroups of a group `G`. An element `t` of `G` is *contracting* for `(K, N)` if
it normalizes `N`, maps `K ∩ N` into `K` by conjugation, that is `t (K ∩ N) t⁻¹ ⊆ K`, and satisfies
`K = (K ∩ N) (K ∩ t K t⁻¹)`. The contracting elements form a submonoid
`Subgroup.contractingSubmonoid K N` of `G`, and on it the double cosets multiply like the elements:

`K s K · K t K = K s t K`, and `[K s K] * [K t K] = [K s t K]` in the Hecke ring,

with multiplicity one. So `t ↦ [K t K]` is a homomorphism from the monoid of contracting elements to
the Hecke ring (`HeckeCosetModule.contractingSubmonoidHom`).

The example to have in mind is a `p`-adic reductive group with a parabolic subgroup `P = M N`,
opposite parabolic `M N⁻`, and a compact open subgroup with an Iwahori decomposition
`K = (K ∩ N) (K ∩ M) (K ∩ N⁻)`. If `t ∈ M` normalizes `K ∩ M`, contracts `K ∩ N` and expands
`K ∩ N⁻`, then `t⁻¹ (K ∩ M) (K ∩ N⁻) t ⊆ K`, so `t` is contracting. Such `t` are called positive in
the literature. The definition only refers to `K` and `N`, and needs neither a Levi subgroup nor a
topology.

## Main definitions

* `Subgroup.contractingSubmonoid K N`: the submonoid of the elements contracting for `(K, N)`.
* `HeckeCosetModule.contractingSubmonoidHom K N R`: the homomorphism `t ↦ [K t K]` from the
  contracting elements to the Hecke ring of `(G, K)` over `R`.

## Main results

* `DoubleCoset.doubleCoset_mul_doubleCoset_of_mem_contractingSubmonoid`: `K s K · K t K = K s t K`.
* `DoubleCoset.mk_eq_mk_of_mk_mul_eq_mk_of_mem_contractingSubmonoid`: for `y, y' ∈ K s K` and
  `z, z' ∈ K t K`, `y z K = y' z' K` implies `y K = y' K`.
* `HeckeCosetModule.single_mul_single_of_mem_contractingSubmonoid`:
  `[K s K] * [K t K] = [K s t K]`.

## References

* W. Casselman, *Introduction to the theory of admissible representations of `p`-adic reductive
  groups* (unpublished notes, 1995), §§1.4, 4.1.
* P. Allen, F. Calegari, A. Caraiani, T. Gee, D. Helm, B. Le Hung, J. Newton, P. Scholze,
  R. Taylor and J. Thorne, *Potential automorphy over CM fields*, Ann. of Math. 197 (2023),
  §2.1.9, for the monoid of positive elements of a Levi subgroup.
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
  exact ⟨htN, fun _ hu ↦ mul_mem (mul_mem htK hu.1) (inv_mem htK), fun _ hk ↦
    ⟨1, one_mem _, by simpa using mul_mem (mul_mem (inv_mem htK) hk) htK⟩⟩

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

end Subgroup

namespace DoubleCoset

variable {G : Type*} [Group G] {K N : Subgroup G} {s t : G}

open Subgroup

/-- **The left cosets in the double coset of a contracting element**: `K t K = (K ∩ N) t K`. -/
theorem exists_eq_mul_mul_of_mem_contractingSubmonoid (ht : t ∈ contractingSubmonoid K N) {y : G}
    (hy : y ∈ doubleCoset t K K) : ∃ u ∈ K ⊓ N, ∃ k ∈ K, y = u * t * k := by
  obtain ⟨k₁, hk₁, k₂, hk₂, rfl⟩ := mem_doubleCoset.mp hy
  obtain ⟨u, hu, h⟩ := ht.2.2 k₁ hk₁
  exact ⟨u, hu, t⁻¹ * (u⁻¹ * k₁) * t * k₂, mul_mem h hk₂, by group⟩

/-- **Double cosets of contracting elements multiply**: `K s K · K t K = K s t K`. -/
theorem doubleCoset_mul_doubleCoset_of_mem_contractingSubmonoid (hs : s ∈ contractingSubmonoid K N)
    (ht : t ∈ contractingSubmonoid K N) :
    doubleCoset s K K * doubleCoset t K K = doubleCoset (s * t) K K := by
  refine Set.Subset.antisymm ?_ fun x hx ↦ ?_
  · rintro _ ⟨y, hy, z, hz, rfl⟩
    obtain ⟨k₁, hk₁, k₂, hk₂, rfl⟩ := mem_doubleCoset.mp hy
    obtain ⟨u, hu, k, hk, h⟩ :=
      exists_eq_mul_mul_of_mem_contractingSubmonoid ht ((mul_mem_doubleCoset_iff hk₂).mpr hz)
    refine mem_doubleCoset.mpr ⟨k₁ * (s * u * s⁻¹), mul_mem hk₁ (hs.2.1 u hu), k, hk, ?_⟩
    calc k₁ * s * k₂ * z = k₁ * s * (k₂ * z) := by group
      _ = _ := by rw [h]; group
  · obtain ⟨k₁, hk₁, k₂, hk₂, rfl⟩ := mem_doubleCoset.mp hx
    exact ⟨k₁ * s, mem_doubleCoset.mpr ⟨k₁, hk₁, 1, one_mem _, by simp⟩, t * k₂,
      mem_doubleCoset.mpr ⟨1, one_mem _, k₂, hk₂, by simp⟩, by group⟩

/-- **The coset of a product determines the coset of the first factor.** Let `s` and `t` be
contracting for `(K, N)`. If `y, y' ∈ K s K` and `z, z' ∈ K t K` satisfy `y z K = y' z' K`, then
`y K = y' K`. -/
theorem mk_eq_mk_of_mk_mul_eq_mk_of_mem_contractingSubmonoid (hs : s ∈ contractingSubmonoid K N)
    (ht : t ∈ contractingSubmonoid K N) {y y' z z' : G} (hy : y ∈ doubleCoset s K K)
    (hy' : y' ∈ doubleCoset s K K) (hz : z ∈ doubleCoset t K K) (hz' : z' ∈ doubleCoset t K K)
    (h : ((y * z : G) : G ⧸ K) = ((y' * z' : G) : G ⧸ K)) : (y : G ⧸ K) = y' := by
  -- Write `y = u s k` and `k z = w t r`, and similarly for `y'` and `z'`.
  obtain ⟨u, hu, k, hk, rfl⟩ := exists_eq_mul_mul_of_mem_contractingSubmonoid hs hy
  obtain ⟨u', hu', k', hk', rfl⟩ := exists_eq_mul_mul_of_mem_contractingSubmonoid hs hy'
  obtain ⟨w, hw, r, hr, hwr⟩ :=
    exists_eq_mul_mul_of_mem_contractingSubmonoid ht ((mul_mem_doubleCoset_iff hk).mpr hz)
  obtain ⟨w', hw', r', hr', hwr'⟩ :=
    exists_eq_mul_mul_of_mem_contractingSubmonoid ht ((mul_mem_doubleCoset_iff hk').mpr hz')
  rw [mul_assoc, hwr, mul_assoc _ k', hwr', QuotientGroup.eq] at h
  rw [QuotientGroup.eq]
  -- `x = s⁻¹ u⁻¹ u' s` lies in `N`, and `t⁻¹ (w⁻¹ x w') t ∈ K` by hypothesis.
  set x := s⁻¹ * (u⁻¹ * u') * s
  have hx : x ∈ N := (mem_normalizer_iff''.mp hs.1 _).mp (mul_mem (inv_mem hu.2) hu'.2)
  have hx' : t⁻¹ * (w⁻¹ * x * w') * t ∈ K := by
    convert mul_mem (mul_mem hr h) (inv_mem hr') using 1
    simp only [x]
    group
  -- So `w⁻¹ x w'`, the conjugate by `t` of an element of `K ∩ N`, lies in `K`, and `x` as well.
  have hxK : w⁻¹ * x * w' ∈ K := by
    have := ht.2.1 _ ⟨hx', (mem_normalizer_iff''.mp ht.1 _).mp
      (mul_mem (mul_mem (inv_mem hw.2) hx) hw'.2)⟩
    convert this using 1
    group
  convert mul_mem (mul_mem (inv_mem hk) (mul_mem (mul_mem hw.1 hxK) (inv_mem hw'.1))) hk' using 1
  simp only [x]
  group

/-- **Multiplicity one.** For `g ∈ K s K` and `h ∈ K t K`, with `s` and `t` contracting for
`(K, N)`, Shimura's multiplicity of a double coset in the product of `K g K` and `K h K` is at most
one. -/
theorem multiplicity_le_one_of_mem_contractingSubmonoid (hs : s ∈ contractingSubmonoid K N)
    (ht : t ∈ contractingSubmonoid K N) {g h : G} (hg : g ∈ doubleCoset s K K)
    (hh : h ∈ doubleCoset t K K) (d : G) : multiplicity K K K g h d ≤ 1 := by
  rw [multiplicity_def]
  have : Subsingleton {p : DecompQuotient K K g × DecompQuotient K K h |
      ((p.1.out : G) * g * ((p.2.out : G) * h) : G ⧸ K) = (d : G ⧸ K)} := by
    constructor
    rintro ⟨⟨i₁, j₁⟩, hp₁⟩ ⟨⟨i₂, j₂⟩, hp₂⟩
    simp only [Set.mem_ofPred_eq] at hp₁ hp₂
    obtain rfl : i₁ = i₂ := mk_out_mul_injective _ _ g <|
      mk_eq_mk_of_mk_mul_eq_mk_of_mem_contractingSubmonoid hs ht
        ((mul_mem_doubleCoset_iff i₁.out.property).mpr hg)
        ((mul_mem_doubleCoset_iff i₂.out.property).mpr hg)
        ((mul_mem_doubleCoset_iff j₁.out.property).mpr hh)
        ((mul_mem_doubleCoset_iff j₂.out.property).mpr hh) (hp₁.trans hp₂.symm)
    obtain rfl := snd_eq_of_fst_eq hp₁ hp₂
    rfl
  exact Finite.card_le_one_iff_subsingleton.mpr this

end DoubleCoset

namespace HeckeCosetModule

open Subgroup
open scoped HeckeCosetModule

variable {G : Type*} [Group G] {K N : Subgroup G} (R : Type*) [Semiring R]

/-- **Basis elements of contracting elements multiply**: `[K s K] * [K t K] = [K s t K]` in the
Hecke ring of a Hecke pair `(Δ, K)`, if `s` and `t` are contracting for `(K, N)`. -/
theorem single_mul_single_of_mem_contractingSubmonoid {Δ : Submonoid G} [IsHeckeTriple Δ K K]
    {s t : Δ} (hs : (s : G) ∈ contractingSubmonoid K N) (ht : (t : G) ∈ contractingSubmonoid K N) :
    single R (HeckeCoset.mk K K s) 1 * single R (HeckeCoset.mk K K t) 1 =
      single R (HeckeCoset.mk K K (s * t)) 1 := by
  rw [mul_def]
  refine mul_single_single_of_mulMap_eq R _ _ _ (fun p ↦ ?_) ?_
  · refine HeckeCoset.mulMap_eq_of_mul_subset_doubleCoset ?_ p
    simp only [HeckeCoset.doubleCoset_rep_mk]
    exact (doubleCoset_mul_doubleCoset_of_mem_contractingSubmonoid hs ht).subset
  · exact multiplicity_le_one_of_mem_contractingSubmonoid hs ht
      (HeckeCoset.rep_mk_mem_doubleCoset s) (HeckeCoset.rep_mk_mem_doubleCoset t) _

/-- The basis elements of commuting contracting elements commute. -/
theorem commute_single_of_mem_contractingSubmonoid {Δ : Submonoid G} [IsHeckeTriple Δ K K]
    {s t : Δ} (hs : (s : G) ∈ contractingSubmonoid K N) (ht : (t : G) ∈ contractingSubmonoid K N)
    (h : Commute (s : G) t) :
    Commute (single R (HeckeCoset.mk K K s) 1) (single R (HeckeCoset.mk K K t) 1) := by
  rw [Commute, SemiconjBy, single_mul_single_of_mem_contractingSubmonoid R hs ht,
    single_mul_single_of_mem_contractingSubmonoid R ht hs,
    HeckeCoset.mk_congr_val (g₁ := s * t) (g₂ := t * s) h.eq]

variable (K N) in
/-- **The Hecke homomorphism on contracting elements** `t ↦ [K t K]`, from the monoid of the
elements contracting for `(K, N)` to the Hecke ring of `(G, K)` over `R`. -/
noncomputable def contractingSubmonoidHom [IsHeckeTriple (⊤ : Submonoid G) K K] :
    contractingSubmonoid K N →* 𝕋 (⊤ : Submonoid G) K R where
  toFun t := single R (HeckeCoset.mk K K ⟨t, Submonoid.mem_top _⟩) 1
  map_one' := by rw [one_def R, HeckeCoset.one_def]; rfl
  map_mul' s t := (single_mul_single_of_mem_contractingSubmonoid R
    (s := (⟨s, Submonoid.mem_top _⟩ : (⊤ : Submonoid G)))
    (t := (⟨t, Submonoid.mem_top _⟩ : (⊤ : Submonoid G))) s.property t.property).symm

@[simp]
theorem contractingSubmonoidHom_apply [IsHeckeTriple (⊤ : Submonoid G) K K]
    (t : contractingSubmonoid K N) : contractingSubmonoidHom K N R t =
      single R (HeckeCoset.mk K K ⟨t, Submonoid.mem_top _⟩) 1 :=
  (rfl)

end HeckeCosetModule
