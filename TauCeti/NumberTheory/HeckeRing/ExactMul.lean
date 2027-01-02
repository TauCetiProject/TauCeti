/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.DoubleCoset.RelPosition
public import TauCeti.NumberTheory.HeckeRing.Associativity

import TauCeti.NumberTheory.HeckeRing.Degree
import TauCeti.NumberTheory.HeckeRing.Multiplicity.Equiv

/-!
# Exact products of double cosets in the Hecke ring

Let `K` be a subgroup of a group `G`. If the product of the double cosets `K s K` and `K t K` is
exact (`DoubleCoset.IsExactMul K s t`), then every double coset occurs in it with multiplicity at
most one. So in the Hecke ring of a Hecke pair `(Δ, K)` with `s, t ∈ Δ`

`[K s K] * [K t K] = [K s t K]`.

If the products of the double cosets of the elements of a submonoid `S ≤ Δ` are exact, `t ↦ [K t K]`
is a homomorphism from `S` to the Hecke ring of `(Δ, K)` (`Subgroup.singleHomOfIsExactMul`).

This applies to the elements contracting for `K` and an auxiliary subgroup `N`
(`Subgroup.contractingSubmonoid K N`), by `DoubleCoset.IsExactMul.of_mem_contractingSubmonoid`, and
to those normalizing `K`, by `DoubleCoset.IsExactMul.of_mem_normalizer_left`.

## Main definitions

* `Subgroup.singleHomOfIsExactMul K R hS hΔ`: the homomorphism `t ↦ [K t K]` from a monoid `S ≤ Δ`
  whose double cosets have exact products to the Hecke ring of `(Δ, K)` over `R`.

## Main results

* `DoubleCoset.IsExactMul.multiplicity_le_one`: multiplicity one for an exact product.
* `HeckeCosetModule.single_mul_single_of_isExactMul`: `[K s K] * [K t K] = [K s t K]`.
* `HeckeCosetModule.single_mul_single_eq_single_mul_of_isExactMul`: the same with coefficients,
  `a [K s K] * b [K t K] = (a b) [K s t K]`.
* `HeckeCosetModule.commute_single_of_mul_subset_doubleCoset`: `[K s K]` and `[K t K]` commute if
  both products of `K s K` and `K t K` are the double coset `K s t K`, exact or not.

## References

* [G. Shimura, *Introduction to the arithmetic theory of automorphic functions*][shimura1971],
  §3.1, for the multiplicities.
* A. Caraiani and J. Newton, *On the modularity of elliptic curves over imaginary quadratic
  fields*, Lemma 2.1.15 (3), for the product formula on the positive parahoric monoid of `GLₙ`. The
  argument here is the one for that lemma, and the case of `GLₙ` is deduced from this file in
  `TauCeti.NumberTheory.HeckeRing.GLn.PositiveParahoric`.
-/

public section

open DoubleCoset Subgroup
open scoped HeckeCosetModule

variable {G : Type*} [Group G]

/-- **Multiplicity one for an exact product.** If the product of `K s K` and `K t K` is exact, then
for `g ∈ K s K` and `h ∈ K t K` Shimura's multiplicity of a double coset in the product of `K g K`
and `K h K` is at most one. -/
theorem DoubleCoset.IsExactMul.multiplicity_le_one {K : Subgroup G} {s t : G}
    (hst : IsExactMul K s t) {g h : G} (hg : g ∈ doubleCoset s K K) (hh : h ∈ doubleCoset t K K)
    (d : G) : multiplicity K K K g h d ≤ 1 := by
  rw [multiplicity_eq_natCard_image, doubleCoset_eq_of_mem hg, doubleCoset_eq_of_mem hh]
  have : Subsingleton (QuotientGroup.mk ''
      (doubleCoset s K K ∩ {x | x⁻¹ * d ∈ doubleCoset t K K}) : Set (G ⧸ K)) := by
    rw [Set.subsingleton_coe]
    rintro _ ⟨x, ⟨hx, hxd⟩, rfl⟩ _ ⟨y, ⟨hy, hyd⟩, rfl⟩
    exact hst.mk_eq_mk_of_mk_mul_eq_mk hx hy hxd hyd (by simp only [mul_inv_cancel_left])
  exact Finite.card_le_one_iff_subsingleton.mpr this

namespace HeckeCosetModule

variable {Δ : Submonoid G} {K : Subgroup G} [IsHeckeTriple Δ K K] (R : Type*) [Semiring R] {s t : Δ}

/-- **The basis elements of an exact product multiply**: `[K s K] * [K t K] = [K s t K]` in the
Hecke ring of a Hecke pair `(Δ, K)`, if the product of `K s K` and `K t K` is exact. -/
theorem single_mul_single_of_isExactMul (h : IsExactMul K (s : G) t) :
    single R (HeckeCoset.mk K K s) 1 * single R (HeckeCoset.mk K K t) 1 =
      single R (HeckeCoset.mk K K (s * t)) 1 := by
  rw [mul_def]
  refine mul_single_single_of_mulMap_eq R _ _ _
    (HeckeCoset.mulMap_eq_of_mul_subset_doubleCoset ?_)
    (h.multiplicity_le_one (HeckeCoset.rep_mk_mem_doubleCoset s)
      (HeckeCoset.rep_mk_mem_doubleCoset t) _)
  simpa only [HeckeCoset.doubleCoset_rep_mk, Submonoid.coe_mul] using h.mul_subset

/-- The product formula for an exact product with coefficients:
`a [K s K] * b [K t K] = (a b) [K s t K]`. -/
theorem single_mul_single_eq_single_mul_of_isExactMul (h : IsExactMul K (s : G) t) (a b : R) :
    single R (HeckeCoset.mk K K s) a * single R (HeckeCoset.mk K K t) b =
      single R (HeckeCoset.mk K K (s * t)) (a * b) := by
  have h₁ := single_mul_single_of_isExactMul R h
  rw [single_mul_single, one_smul, one_smul] at h₁
  rw [single_mul_single, h₁, smul_smul, smul_single_one]

/-- If the product of `K t K` and `K s K` is exact and `K s t K = K t s K`, the basis elements
`[K s K]` and `[K t K]` commute. -/
theorem commute_single_of_isExactMul (hts : IsExactMul K (t : G) s)
    (h : HeckeCoset.mk K K (s * t) = HeckeCoset.mk K K (t * s)) :
    Commute (single R (HeckeCoset.mk K K s) 1) (single R (HeckeCoset.mk K K t) 1) := by
  classical
  -- The double coset `K s t K` occurs in the product of `K s K` and `K t K`, with full degree.
  have hdeg : (HeckeCoset.mk K K (s * t)).degree =
      (HeckeCoset.mk K K s).degree * (HeckeCoset.mk K K t).degree := by
    have := congrArg (LeftCosetModule.deg Δ K ℕ) (single_mul_single_of_isExactMul ℕ hts)
    rw [map_mul, LeftCosetModule.deg_single, LeftCosetModule.deg_single, LeftCosetModule.deg_single,
      ← h] at this
    simpa only [smul_eq_mul, _root_.mul_one, _root_.mul_comm] using this.symm
  rw [Commute, SemiconjBy, single_mul_single_of_isExactMul R hts, ← h, mul_def]
  obtain ⟨p, -, hp⟩ := Finset.mem_image.mp
    ((HeckeCoset.mem_image_mulMap_iff (H₂ := K) _ _ (HeckeCoset.mk K K (s * t))).mpr
      (HeckeCoset.multiplicity_rep_mk_mul_ne_zero s t))
  exact mul_single_single_of_exists_mulMap_eq_of_degree_eq_mul R _ _ _ ⟨p, hp⟩ hdeg

open scoped Pointwise in
/-- If the product of `K s K` and `K t K` is contained in `K u K`, then `[K s K] * [K t K]` is a
multiple of `[K u K]`. -/
private theorem single_mul_single_of_mul_subset_doubleCoset {u : Δ}
    (h : doubleCoset (s : G) K K * doubleCoset (t : G) K K ⊆ doubleCoset (u : G) K K) :
    single R (HeckeCoset.mk K K s) 1 * single R (HeckeCoset.mk K K t) 1 =
      single R (HeckeCoset.mk K K u) (multiplicity K K K ((HeckeCoset.mk K K s).rep : G)
        (HeckeCoset.mk K K t).rep (HeckeCoset.mk K K u).rep : R) := by
  rw [mul_def]
  refine mul_single_single_eq_single_of_mulMap_eq R _ _ _
    (HeckeCoset.mulMap_eq_of_mul_subset_doubleCoset ?_)
  simpa only [HeckeCoset.doubleCoset_rep_mk] using h

open scoped Pointwise in
/-- If the products of `K s K` and `K t K` in both orders are contained in `K s t K`, the basis
elements `[K s K]` and `[K t K]` commute. Unlike in `commute_single_of_isExactMul`, the products
need not be exact. -/
theorem commute_single_of_mul_subset_doubleCoset
    (hst : doubleCoset (s : G) K K * doubleCoset (t : G) K K ⊆ doubleCoset ((s * t : Δ) : G) K K)
    (hts : doubleCoset (t : G) K K * doubleCoset (s : G) K K ⊆ doubleCoset ((s * t : Δ) : G) K K) :
    Commute (single R (HeckeCoset.mk K K s) 1) (single R (HeckeCoset.mk K K t) 1) := by
  -- Both products are multiples of `[K s t K]`, and the degree shows that the multiples agree.
  have h₁ := congrArg (LeftCosetModule.deg Δ K ℕ)
    (single_mul_single_of_mul_subset_doubleCoset ℕ hst)
  have h₂ := congrArg (LeftCosetModule.deg Δ K ℕ)
    (single_mul_single_of_mul_subset_doubleCoset ℕ hts)
  rw [map_mul, _root_.mul_comm, ← map_mul, h₂] at h₁
  simp only [LeftCosetModule.deg_single, smul_eq_mul, Nat.cast_id] at h₁
  rw [Commute, SemiconjBy, single_mul_single_of_mul_subset_doubleCoset R hst,
    single_mul_single_of_mul_subset_doubleCoset R hts,
    Nat.eq_of_mul_eq_mul_left (HeckeCoset.degree_pos _) h₁]

end HeckeCosetModule

namespace Subgroup

open HeckeCosetModule

variable (K : Subgroup G) (R : Type*) [Semiring R] {S Δ : Submonoid G} [IsHeckeTriple Δ K K]

/-- **The Hecke homomorphism of a monoid with exact products** `t ↦ [K t K]`, from a monoid `S ≤ Δ`
such that the product of `K s K` and `K t K` is exact for all `s, t ∈ S`, to the Hecke ring of the
Hecke pair `(Δ, K)` over `R`. -/
noncomputable def singleHomOfIsExactMul (hS : ∀ s ∈ S, ∀ t ∈ S, IsExactMul K s t) (hΔ : S ≤ Δ) :
    S →* 𝕋 Δ K R where
  toFun t := single R (HeckeCoset.mk K K ⟨t, hΔ t.property⟩) 1
  map_one' := by
    rw [one_def R, HeckeCoset.one_def]
    exact congrArg (single R · 1) (HeckeCoset.mk_congr_val (by simp))
  map_mul' s t := by
    rw [single_mul_single_of_isExactMul R (s := (⟨s, hΔ s.property⟩ : Δ)) (t := ⟨t, hΔ t.property⟩)
      (hS s s.property t t.property)]
    exact congrArg (single R · 1) (HeckeCoset.mk_congr_val (by simp))

/-- The Hecke homomorphism sends `t` to the basis element `[K t K]`. -/
@[simp]
theorem singleHomOfIsExactMul_apply (hS : ∀ s ∈ S, ∀ t ∈ S, IsExactMul K s t) (hΔ : S ≤ Δ) (t : S) :
    singleHomOfIsExactMul K R hS hΔ t = single R (HeckeCoset.mk K K ⟨t, hΔ t.property⟩) 1 :=
  (rfl)

end Subgroup
