/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.DoubleCoset.ContractingSubmonoid
public import TauCeti.GroupTheory.Subgroup.IwahoriFactorization
public import TauCeti.NumberTheory.HeckeRing.DoubleCosetSpan.Mul

import Mathlib.RingTheory.Finiteness.Subalgebra
import TauCeti.RingTheory.Finiteness.Bilinear

/-!
# Decomposition of a Hecke ring along a Cartan decomposition

Let `K` be a subgroup of a group `G` commensurated by `G`, and let `H` be the Hecke ring of `(G, K)`
over a commutative semiring `A`. For a set `X ⊆ G`, write `H(X) ⊆ H`
(`Subgroup.doubleCosetSpan K A X`) for the span of the basis elements `[K x K]`, `x ∈ X`.
This file turns a decomposition

`G = K₀ D S K₀`

into a decomposition of the Hecke ring,

`H = H(K₀) · H(D) · H(S) · H(K₀)`,

if `K₀` is a subgroup of the normalizer of `K`, and the elements of the sets `D` and `S` are
contracting for `K` and an auxiliary subgroup `N` (`Subgroup.contractingSubmonoid K N`). The proof
is that `[K x K] * [K y K] = [K x y K]` if `x` and `y` are contracting, or if one of them normalizes
`K` (`TauCeti.NumberTheory.HeckeRing.DoubleCosetSpan.Mul`).

If `K ∩ K₀` has finite index in `K₀`, `D` is finite and `S` is a finitely generated submonoid whose
elements commute up to `K`, that is `K s t K = K t s K`, then `H(K₀)` and `H(D)` are finitely
generated modules, `H(S)` is a finitely generated commutative subalgebra `C`
(`Subgroup.exists_finite_doubleCosetSpan_eq_adjoin`), and `H` is a finite sum `∑ uᵢ C vⱼ`.

The example to have in mind is a reductive group `G` over a nonarchimedean local field, `K₀` a
special maximal compact subgroup, `K` a congruence subgroup normal in `K₀` with Iwahori
decompositions, and `S` a lattice cone of dominant elements in the centre of the minimal Levi
subgroup. By the Cartan decomposition `G = K₀ D S K₀` with `D` finite, and one can take `D = {1}` if
`G` is split.

## Main results

* `Subgroup.doubleCosetSpan_mul_doubleCosetSpan_eq_top_of_mul_eq_univ`:
  `H = H(K₀) · H(D) · H(S) · H(K₀)`. It is a case of
  `Subgroup.doubleCosetSpan_mul_doubleCosetSpan_eq_top_of_isExactMul`, for four sets whose
  successive products are exact and whose product meets every double coset of `K`.
* `Subgroup.exists_finite_span_mul_doubleCosetSpan_mul_span_eq_top`: `H` is a finite sum
  `∑ uᵢ H(S) vⱼ`.
* `Subgroup.exists_finite_span_mul_adjoin_mul_span_eq_top_of_hasIwahoriFactorization`: if
  `K` has an Iwahori factorization with a commutative Levi factor `M`, and `G = K₀ T K₀` for a
  finitely generated monoid `T` of positive elements of `M`, then `H` is a finite sum `∑ uᵢ C vⱼ`
  with `C` a finitely generated commutative subalgebra.

## References

* J. Bernstein, *Representations of `p`-adic groups* (lecture notes by K. E. Rumelhart, Harvard
  University, 1992), Chapter II, §1.1, Theorem 9, and §2.1, Theorem 13.
* W. Casselman, *Introduction to the theory of admissible representations of `p`-adic reductive
  groups* (unpublished notes, 1995), §§1.4, 4.1.
-/

public section

open DoubleCoset HeckeCosetModule
open scoped Pointwise HeckeCosetModule

namespace Subgroup

variable {G : Type*} [Group G] {K : Subgroup G} {A : Type*} [CommSemiring A]
  [IsHeckeTriple (⊤ : Submonoid G) K K] {N K₀ : Subgroup G}

/-- **Decomposition of the Hecke ring along exact products.** Let `X`, `D`, `S` and `Y` be sets such
that the products of the double cosets of `d` and `s`, of `x` and `d s`, and of `x d s` and `y` are
exact for `x ∈ X`, `d ∈ D`, `s ∈ S` and `y ∈ Y`. If `X D S Y` meets every double coset `K g K`, then
the Hecke ring of `(G, K)` is the product of the spans of the double cosets of `X`, `D`, `S` and
`Y`. -/
theorem doubleCosetSpan_mul_doubleCosetSpan_eq_top_of_isExactMul {X Y D S : Set G}
    (hDS : ∀ d ∈ D, ∀ s ∈ S, IsExactMul K d s) (hX : ∀ x ∈ X, ∀ z ∈ D * S, IsExactMul K x z)
    (hY : ∀ z ∈ X * (D * S), ∀ y ∈ Y, IsExactMul K z y)
    (h : ∀ g : G, ∃ z ∈ X * D * S * Y, g ∈ doubleCoset z K K) :
    doubleCosetSpan K A X * doubleCosetSpan K A D * doubleCosetSpan K A S * doubleCosetSpan K A Y =
      ⊤ := by
  rw [_root_.mul_assoc (doubleCosetSpan K A X),
    doubleCosetSpan_mul_doubleCosetSpan_of_isExactMul hDS,
    doubleCosetSpan_mul_doubleCosetSpan_of_isExactMul hX,
    doubleCosetSpan_mul_doubleCosetSpan_of_isExactMul hY, ← _root_.mul_assoc, ← top_le_iff,
    ← doubleCosetSpan_univ]
  exact doubleCosetSpan_le_of_forall_exists fun g _ ↦ h g

/-- **Decomposition of the Hecke ring along a Cartan decomposition.** Let `K₀` be a subgroup of the
normalizer of `K`, and let the elements of the sets `D` and `S` be contracting for `(K, N)`.
If `G = K₀ D S K₀`, then the Hecke ring `H` of `(G, K)` is the product `H₀ · 𝒟 · C · H₀` of the
spans of the double cosets of `K₀`, `D`, `S` and `K₀`. -/
theorem doubleCosetSpan_mul_doubleCosetSpan_eq_top_of_mul_eq_univ
    (hK₀ : K₀ ≤ normalizer (K : Set G)) {D S : Set G}
    (hD : D ⊆ contractingSubmonoid K N) (hS : S ⊆ contractingSubmonoid K N)
    (h : (K₀ : Set G) * D * S * (K₀ : Set G) = Set.univ) :
    doubleCosetSpan K A (K₀ : Set G) * doubleCosetSpan K A D * doubleCosetSpan K A S *
      doubleCosetSpan K A (K₀ : Set G) = ⊤ :=
  doubleCosetSpan_mul_doubleCosetSpan_eq_top_of_isExactMul
    (fun _ hd _ hs ↦ .of_mem_contractingSubmonoid (hD hd) (hS hs))
    (fun _ hx _ _ ↦ .of_mem_normalizer_left (hK₀ hx))
    (fun _ _ _ hy ↦ .of_mem_normalizer_right (hK₀ hy))
    fun g ↦ ⟨g, h ▸ Set.mem_univ g, mem_doubleCoset_self K K g⟩

/-- **The Hecke ring is a finite sum `∑ uᵢ C vⱼ`.** Suppose that the Hecke ring `H` of `(G, K)` is
the product `H₀ · 𝒟 · C · H₀` of the spans of the double cosets of `K₀`, `D`, `S` and `K₀`, where
`K ∩ K₀` has finite index in the subgroup `K₀` and `D` is a finite set; see
`Subgroup.doubleCosetSpan_mul_doubleCosetSpan_eq_top_of_mul_eq_univ`. Then there are finite sets `u`
and `v` in `H` such that `H` is spanned by the products `uᵢ x vⱼ` with `x ∈ C`. If `S` is a finitely
generated monoid of contracting elements that commute up to `K`, then `C` is a finitely generated
commutative subalgebra by `Subgroup.exists_finite_doubleCosetSpan_eq_adjoin`.

This is a case of `Submodule.FG.exists_finite_span_mul_mul_span_eq`, which also applies to the
decompositions of `Subgroup.doubleCosetSpan_mul_doubleCosetSpan_eq_top_of_isExactMul`. -/
theorem exists_finite_span_mul_doubleCosetSpan_mul_span_eq_top [K.IsFiniteRelIndex K₀] {D S : Set G}
    (hD : D.Finite)
    (h : doubleCosetSpan K A (K₀ : Set G) * doubleCosetSpan K A D * doubleCosetSpan K A S *
      doubleCosetSpan K A (K₀ : Set G) = ⊤) :
    ∃ u v : Set (𝕋 (⊤ : Submonoid G) K A), u.Finite ∧ v.Finite ∧
      Submodule.span A u * doubleCosetSpan K A S * Submodule.span A v = ⊤ := by
  have hK₀ := fg_doubleCosetSpan_subgroup K A K₀
  have hD' := fg_doubleCosetSpan_of_finite_image (K := K) (A := A) (hD.image _)
  rw [← h]
  exact (hK₀.mul hD').exists_finite_span_mul_mul_span_eq hK₀ _

/-- **The Hecke ring for a Cartan decomposition with an Iwahori factorization.** Let `K` be a
subgroup of `G` with an Iwahori factorization for `N`, `φ : M → G` and `N'`, where `M` is
commutative and `φ(M)` normalizes `N`. Let `K₀` be a subgroup of the normalizer of `K` in which
`K ∩ K₀` has finite index, and suppose that `G = K₀ φ(T) K₀` for a finitely generated monoid `T` of
positive elements of `M`. Then the Hecke ring of `(G, K)` is a finite sum `∑ uᵢ C vⱼ`, where `C` is
the subalgebra generated by a finite set `c` of commuting elements.

The example to have in mind is a quasi-split group over a nonarchimedean local field, with `φ` the
inclusion of a maximal torus that contains a maximal split torus. -/
theorem exists_finite_span_mul_adjoin_mul_span_eq_top_of_hasIwahoriFactorization {M : Type*}
    [Group M] [IsMulCommutative M] {N' : Subgroup G} [K.IsFiniteRelIndex K₀] {φ : M →* G}
    (hK₀ : K₀ ≤ normalizer (K : Set G)) (hK : K.HasIwahoriFactorization N N' φ)
    (hN : φ.range ≤ normalizer (N : Set G)) {T : Submonoid M} (hT : T.FG)
    (hTK : T ≤ K.positiveSubmonoid N N' φ)
    (h : (K₀ : Set G) * (T.map φ : Set G) * (K₀ : Set G) = Set.univ) :
    ∃ u c v : Set (𝕋 (⊤ : Submonoid G) K A), u.Finite ∧ c.Finite ∧ v.Finite ∧
      c.Pairwise Commute ∧
      Submodule.span A u * Subalgebra.toSubmodule (Algebra.adjoin A c) * Submodule.span A v =
        ⊤ := by
  have hc : (T.map φ : Set G) ⊆ contractingSubmonoid K N := by
    rintro _ ⟨t, ht, rfl⟩
    refine mem_contractingSubmonoid_iff.2 ⟨hN ⟨t, rfl⟩,
      fun u hu ↦ ((mem_positiveSubmonoid_iff.1 (hTK ht)).1 u hu).1, fun k hk ↦ ?_⟩
    obtain ⟨n, hn, y, rfl, hy⟩ := hK.exists_eq_mul_forall_inv_pow_mul_mul_mem (hTK ht)
      (fun m hm ↦ by rwa [mul_comm' t⁻¹, inv_mul_cancel_right]) hk
    exact ⟨n, hn, by simpa using hy 1⟩
  have hspan := doubleCosetSpan_mul_doubleCosetSpan_eq_top_of_mul_eq_univ (A := A) hK₀
    (D := {1}) (by simp) hc (by rwa [Set.singleton_one, _root_.mul_one])
  obtain ⟨u, v, hu, hv, huv⟩ :=
    exists_finite_span_mul_doubleCosetSpan_mul_span_eq_top (Set.finite_singleton 1) hspan
  obtain ⟨c, hcf, hcc, hcT⟩ := exists_finite_doubleCosetSpan_eq_adjoin (K := K) (A := A) (hT.map φ)
    (by
      rintro _ ⟨s, -, rfl⟩ _ ⟨t, -, rfl⟩
      rw [← map_mul, ← map_mul, mul_comm' s]
      exact mem_doubleCoset_self K K _)
    fun s hs t ht ↦ .of_mem_contractingSubmonoid (hc hs) (hc ht)
  exact ⟨u, c, v, hu, hcf, hv, fun x hx y hy _ ↦ hcc x hx y hy, hcT ▸ huv⟩

end Subgroup
