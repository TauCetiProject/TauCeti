/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Mathlib.RingTheory.PrincipalIdealDomain
public import TauCeti.LinearAlgebra.Unimodular

/-!
# Affine spanning by signed unimodular vectors

Choose either sign of each primitive vector in a free integral lattice of rank at least two.
Their pairwise differences generate the entire lattice. In particular the representatives
affinely span the rational coordinate space.

Indeed, the difference of two signed basis vectors is itself primitive. Some representative
of that difference belongs to the span of differences. Subtracting this representative shows
that every chosen vector belongs to that span.

After any additive map, the span of differences contains the entire image. Indeed every
scalar multiple of a basis vector is a difference of two unimodular vectors.
This is the lattice argument used for liftable curves in B. Lawrence and A. Venkatesh,
*Diophantine problems and p-adic period mappings*, §8.5.
-/

public section

open Module

/-- A finite coordinate vector over a Bézout domain is unimodular exactly when its
coordinates have normalized greatest common divisor one. -/
theorem TauCeti.Module.isUnimodular_pi_iff_gcd_eq_one {R ι : Type*} [CommRing R] [IsBezout R]
    [NormalizedGCDMonoid R] [Fintype ι] {v : ι → R} :
    IsUnimodular R v ↔ Finset.univ.gcd v = 1 := by
  rw [TauCeti.Module.isUnimodular_pi_iff]
  constructor
  · rintro ⟨c, hc⟩
    refine dvd_antisymm_of_normalize_eq Finset.normalize_gcd normalize_one ?_ (one_dvd _)
    rw [← hc]
    exact Finset.dvd_sum fun i hi ↦ (Finset.gcd_dvd hi).mul_right _
  · intro h
    obtain ⟨c, hc⟩ := Finset.univ.gcd_eq_sum_mul v
    exact ⟨c, hc.symm.trans h⟩

namespace Module.Basis

variable {R M K N ι : Type*} [Ring R] [AddCommGroup M] [Module R M]
  [Ring K] [AddCommGroup N] [Module K N] [Nontrivial ι]

private theorem exists_mem_vectorSpan_of_signed_isUnimodular (b : Basis ι R M) (f : M →+ N)
    {s : Set N} (hs : ∀ x, IsUnimodular R x → f x ∈ s ∨ -f x ∈ s) :
    ∃ z ∈ s, z ∈ vectorSpan K s := by
  classical
  have pick (i : ι) : ∃ x, f x ∈ s ∧ (x = b i ∨ x = -b i) := by
    rcases hs _ (b.isUnimodular i) with h | h
    · exact ⟨b i, h, Or.inl rfl⟩
    · exact ⟨-b i, by rwa [map_neg], Or.inr rfl⟩
  obtain ⟨i, j, hij⟩ := exists_pair_ne ι
  obtain ⟨x, hx, hx'⟩ := pick i
  obtain ⟨y, hy, hy'⟩ := pick j
  have hz : b.coord i y = 0 := by
    rcases hy' with rfl | rfl <;> simp [hij]
  have hxy : IsUnimodular R (x - y) := by
    rcases hx' with rfl | rfl
    · apply isUnimodular_of_apply_eq_one (f := b.coord i)
      rw [map_sub, hz, sub_zero]
      simp
    · apply isUnimodular_of_apply_eq_one (f := -b.coord i)
      rw [LinearMap.neg_apply, map_sub, hz, sub_zero]
      simp
  have hd : f (x - y) ∈ vectorSpan K s := by
    rw [map_sub]
    exact vsub_mem_vectorSpan K hx hy
  rcases hs _ hxy with h | h
  · exact ⟨_, h, hd⟩
  · exact ⟨_, h, (vectorSpan K s).neg_mem hd⟩

/-- The differences between signed images of unimodular vectors span the whole image of
an additive map from a free module with at least two basis vectors. The map need not
respect the scalar actions. -/
theorem range_subset_vectorSpan_of_signed_isUnimodular (b : Basis ι R M) (f : M →+ N)
    {s : Set N} (hs : ∀ x, IsUnimodular R x → f x ∈ s ∨ -f x ∈ s) :
    Set.range f ⊆ vectorSpan K s := by
  classical
  obtain ⟨z, hz, hz'⟩ := b.exists_mem_vectorSpan_of_signed_isUnimodular (K := K) f hs
  have hsub : s ⊆ vectorSpan K s := by
    intro x hx
    have hd : x - z ∈ vectorSpan K s := vsub_mem_vectorSpan K hx hz
    exact ((vectorSpan K s).sub_mem_iff_left hz').mp hd
  have hmem (x : M) (hx : IsUnimodular R x) : f x ∈ vectorSpan K s := by
    rcases hs x hx with h | h
    · exact hsub h
    · exact (vectorSpan K s).neg_mem_iff.mp (hsub h)
  rintro _ ⟨x, rfl⟩
  rw [← b.linearCombination_repr x, Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  obtain ⟨j, hji⟩ := exists_ne i
  have h : IsUnimodular R (b.repr x i • b i + b j) := by
    apply isUnimodular_of_apply_eq_one (f := b.coord j)
    simp [hji]
  rw [← (vectorSpan K s).add_mem_iff_left (hmem _ (b.isUnimodular j)), ← map_add]
  exact hmem _ h

end Module.Basis

/-- Signed representatives of unimodular coordinate vectors affinely span after any
change of coefficients. In particular, signed primitive integral vectors span affinely
over the rationals. -/
theorem RingHom.vectorSpan_eq_top_of_signed_isUnimodular {R K ι : Type*}
    [Ring R] [Ring K] [_root_.Finite ι] [Nontrivial ι] (σ : R →+* K) {s : Set (ι → K)}
    (hs : ∀ x : ι → R, IsUnimodular R x → σ ∘ x ∈ s ∨ -(σ ∘ x) ∈ s) :
    vectorSpan K s = ⊤ := by
  classical
  let f := σ.toAddMonoidHom.compLeft ι
  refine top_unique ?_
  rw [← (Pi.basisFun K ι).span_eq, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  apply (Pi.basisFun R ι).range_subset_vectorSpan_of_signed_isUnimodular f hs
  refine ⟨Pi.basisFun R ι i, ?_⟩
  funext j
  by_cases h : j = i <;> simp [f, Pi.basisFun_apply, h]
