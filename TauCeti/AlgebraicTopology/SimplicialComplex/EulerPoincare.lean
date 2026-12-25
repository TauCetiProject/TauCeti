/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import TauCeti.AlgebraicTopology.SimplicialComplex.InducedChainMap
import TauCeti.Algebra.Homology.EulerCharacteristic.ChainComplex

/-!
# The Euler–Poincaré formula and positive and negative simplices

The Euler characteristic of a simplicial complex `K` is the alternating count
`∑ σ, (-1) ^ dim σ` of its faces, and its `p`-th Betti number over a ring `𝕜` is the rank of the
degree-`p` homology of its ordered simplicial chain complex. For a finite complex whose faces have
at most `N` vertices, over a division ring, the Euler characteristic is the alternating sum of the
Betti numbers `∑_{p < N} (-1) ^ p β_p` (`AbstractSimplicialComplex.eulerChar_eq_sum_betti`). The
Betti numbers depend on the coefficients, the Euler characteristic does not.

Adding to a finite complex one `(p + 1)`-simplex whose proper faces are present either raises
`β_{p+1}` by one (a positive simplex) or lowers `β_p` by one (a negative simplex), and no other
Betti number changes (`AbstractSimplicialComplex.betti_insert_face`). The chain complexes differ by
one basis vector in degree `p + 1`, so this is
`ChainComplex.finrank_homology_eq_add_one_or_add_one_eq` for the chain map induced by the
inclusion.

## Main definitions

* `PreAbstractSimplicialComplex.eulerChar`: the Euler characteristic `∑ σ, (-1) ^ dim σ`.
* `AbstractSimplicialComplex.betti`: the `p`-th Betti number over `𝕜`.

## Main statements

* `PreAbstractSimplicialComplex.eulerChar_eq_sum_ncard`: the Euler characteristic as the
  alternating count of the faces of each dimension.
* `PreAbstractSimplicialComplex.eulerChar_map_of_injective`: injective relabeling preserves the
  Euler characteristic.
* `AbstractSimplicialComplex.eulerChar_eq_sum_betti`: the Euler–Poincaré formula.
* `AbstractSimplicialComplex.betti_insert_face`: positive and negative simplices.

## References

* H. Edelsbrunner and J. Harer, *Computational Topology: An Introduction*, AMS, 2010,
  §IV.2 (Euler–Poincaré Theorem, p. 101) and §VII.1 (positive and negative simplices, p. 183).
-/

public section

noncomputable section

open CategoryTheory Module Finsupp

universe u v

namespace PreAbstractSimplicialComplex

variable {ι : Type u}

/-- The **Euler characteristic** `∑ σ, (-1) ^ dim σ` of a simplicial complex, where a face `σ` has
dimension `σ.card - 1`. It is the junk value `0` when the complex has infinitely many faces. -/
def eulerChar (K : PreAbstractSimplicialComplex ι) : ℤ :=
  ∑ᶠ σ ∈ K.faces, (-1 : ℤ) ^ (σ.card + 1)

/-- The Euler characteristic is the alternating sum over the faces. -/
theorem eulerChar_def (K : PreAbstractSimplicialComplex ι) :
    K.eulerChar = ∑ᶠ σ ∈ K.faces, (-1 : ℤ) ^ (σ.card + 1) :=
  (rfl)

/-- A complex with infinitely many faces has the junk Euler characteristic `0`. -/
theorem eulerChar_eq_zero_of_infinite {K : PreAbstractSimplicialComplex ι} (hK : K.faces.Infinite) :
    K.eulerChar = 0 := by
  have hsupp : Function.support (fun τ : Finset ι => (-1 : ℤ) ^ (τ.card + 1)) = Set.univ :=
    Set.eq_univ_of_forall fun τ => by simp
  rw [eulerChar_def]
  exact finsum_mem_eq_zero_of_infinite (by rwa [hsupp, Set.inter_univ])

/-- Injectively relabeling the vertices of a complex preserves its Euler characteristic. -/
@[simp]
theorem eulerChar_map_of_injective {κ : Type*} [DecidableEq κ]
    (K : PreAbstractSimplicialComplex ι) (f : ι → κ) (hf : Function.Injective f) :
    (K.map f).eulerChar = K.eulerChar := by
  rw [eulerChar_def, eulerChar_def, faces_map]
  refine (finsum_mem_eq_of_bijOn (fun σ : Finset ι => σ.image f) ⟨?_, ?_, ?_⟩ fun σ _ => ?_).symm
  · exact fun σ hσ => ⟨σ, hσ, rfl⟩
  · exact fun _ _ _ _ h => Finset.image_injective hf h
  · rintro τ ⟨σ, hσ, rfl⟩
    exact ⟨σ, hσ, rfl⟩
  · rw [Finset.card_image_of_injective _ hf]

/-- The Euler characteristic of a finite complex whose faces have at most `N` vertices is the
alternating count `∑_{p < N} (-1) ^ p · #{p-dimensional faces}`. -/
theorem eulerChar_eq_sum_ncard (K : PreAbstractSimplicialComplex ι) (hK : K.faces.Finite)
    {N : ℕ} (hN : ∀ σ ∈ K, σ.card ≤ N) :
    K.eulerChar =
      ∑ p ∈ Finset.range N, (-1 : ℤ) ^ p * {σ | σ ∈ K ∧ σ.card = p + 1}.ncard := by
  classical
  have hpos : ∀ σ ∈ K, 0 < σ.card := fun σ hσ ↦ (K.isRelLowerSet_faces hσ).1.card_pos
  rw [eulerChar, finsum_mem_eq_finite_toFinset_sum _ hK,
    ← Finset.sum_fiberwise_of_maps_to (g := fun σ ↦ σ.card - 1) (t := Finset.range N)
      fun σ hσ ↦ by
        rw [Set.Finite.mem_toFinset] at hσ
        have := hN σ hσ
        have := hpos σ hσ
        simp only [Finset.mem_range]
        omega]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hset : {σ | σ ∈ K ∧ σ.card = p + 1} =
      ↑(hK.toFinset.filter fun σ ↦ σ.card - 1 = p) := by
    ext σ
    simp only [Set.mem_ofPred_eq, Finset.coe_filter, Set.Finite.mem_toFinset]
    refine ⟨fun h ↦ ⟨h.1, by omega⟩, fun h ↦ ⟨h.1, ?_⟩⟩
    have := hpos σ h.1
    omega
  rw [hset, Set.ncard_coe_finset, Finset.sum_congr rfl (g := fun _ ↦ (-1 : ℤ) ^ p),
    Finset.sum_const, nsmul_eq_mul, mul_comm]
  intro σ hσ
  simp only [Finset.mem_filter, Set.Finite.mem_toFinset] at hσ
  have := hpos σ hσ.1
  rw [show σ.card + 1 = p + 2 by omega, pow_add]
  simp

end PreAbstractSimplicialComplex

namespace AbstractSimplicialComplex

variable {ι : Type u} [LinearOrder ι]

section Ring

variable (𝕜 : Type v) [Ring 𝕜]

/-- The `p`-th **Betti number** of `K` over `𝕜`: the rank of the degree-`p` homology of the
ordered simplicial chain complex. It is the junk value `0` when that homology has infinite
rank. -/
def betti (K : AbstractSimplicialComplex ι) (p : ℕ) : ℕ :=
  finrank 𝕜 ((TauCeti.orderedSimplicialChainComplex K 𝕜).homology p)

/-- The Betti number is the rank of the homology of the ordered chain complex. -/
theorem betti_def (K : AbstractSimplicialComplex ι) (p : ℕ) :
    K.betti 𝕜 p = finrank 𝕜 ((TauCeti.orderedSimplicialChainComplex K 𝕜).homology p) :=
  (rfl)

/-- The Betti numbers vanish in every degree `p` such that every face has at most `p`
vertices. -/
theorem betti_eq_zero_of_forall_card_le [Nontrivial 𝕜] (K : AbstractSimplicialComplex ι) {p : ℕ}
    (h : ∀ σ ∈ K, σ.card ≤ p) : K.betti 𝕜 p = 0 := by
  have hC : (TauCeti.orderedSimplicialChainComplex K 𝕜).ExactAt p :=
    .of_isZero (TauCeti.isZero_orderedSimplicialChainComplex_X 𝕜 h)
  have := ModuleCat.subsingleton_of_isZero hC.isZero_homology
  rw [betti_def]
  exact finrank_zero_of_subsingleton

end Ring

variable (𝕜 : Type v) [DivisionRing 𝕜]

/-- **The Euler–Poincaré formula.** For a complex on a finite vertex type whose faces have at most
`N` vertices, the Euler characteristic is the alternating sum `∑_{p < N} (-1) ^ p β_p` of the
Betti numbers over any division ring. -/
theorem eulerChar_eq_sum_betti [Finite ι] (K : AbstractSimplicialComplex ι) {N : ℕ}
    (hN : ∀ σ ∈ K, σ.card ≤ N) :
    K.eulerChar = ∑ p ∈ Finset.range N, (-1 : ℤ) ^ p * (K.betti 𝕜 p : ℤ) := by
  have hd : (TauCeti.orderedSimplicialChainComplex K 𝕜).d (N + 1) N = 0 :=
    (TauCeti.isZero_orderedSimplicialChainComplex_X 𝕜 fun σ hσ ↦
      (hN σ hσ).trans N.le_succ).eq_of_src _ _
  have h := ChainComplex.sum_range_finrank_X_eq_sum_range_finrank_homology
    (TauCeti.orderedSimplicialChainComplex K 𝕜) (n := N) (fun _ _ ↦ inferInstance) hd
  have hXN : finrank 𝕜 ((TauCeti.orderedSimplicialChainComplex K 𝕜).X N) = 0 := by
    have : Subsingleton ((TauCeti.orderedSimplicialChainComplex K 𝕜).X N) :=
      ModuleCat.subsingleton_of_isZero (TauCeti.isZero_orderedSimplicialChainComplex_X 𝕜 hN)
    exact finrank_zero_of_subsingleton
  have hHN := betti_eq_zero_of_forall_card_le 𝕜 K hN
  rw [betti_def] at hHN
  rw [Finset.sum_range_succ, Finset.sum_range_succ _ N, hXN, hHN] at h
  simp only [Nat.cast_zero, mul_zero, add_zero] at h
  rw [K.toPreAbstractSimplicialComplex.eulerChar_eq_sum_ncard
    K.toPreAbstractSimplicialComplex.finite_faces hN]
  simp_rw [mem_toPreAbstractSimplicialComplex,
    ← TauCeti.finrank_orderedSimplicialChainComplex_X (K := K) 𝕜, betti_def]
  exact h

omit [LinearOrder ι] in
/-- If the faces of `L` are those of `K` and one more face `σ` with `n + 1` vertices, the faces of
`L` with `n + 1` vertices are those of `K` and `σ`. -/
theorem setOf_mem_card_eq_of_faces_eq_insert {K L : AbstractSimplicialComplex ι} {σ : Finset ι}
    (hL : L.faces = insert σ K.faces) {n : ℕ} (hσ : σ.card = n + 1) :
    {τ | τ ∈ L ∧ τ.card = n + 1} = insert σ {τ | τ ∈ K ∧ τ.card = n + 1} := by
  ext τ
  rw [Set.mem_ofPred_eq, ← mem_toPreAbstractSimplicialComplex,
    ← PreAbstractSimplicialComplex.mem_faces, hL]
  simp only [Set.mem_insert_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨rfl | h, h'⟩
    exacts [Or.inl rfl, Or.inr ⟨h, h'⟩]
  · rintro (rfl | ⟨h, h'⟩)
    exacts [⟨Or.inl rfl, hσ⟩, ⟨Or.inr h, h'⟩]

/-- **Positive and negative simplices.** Adding to a complex on a finite vertex type one
`(p + 1)`-simplex `σ` whose proper faces are present either raises `β_{p+1}` by one or lowers
`β_p` by one, and changes no other Betti number. -/
theorem betti_insert_face [Finite ι] {K L : AbstractSimplicialComplex ι} {σ : Finset ι}
    (hσK : σ ∉ K) (hL : L.faces = insert σ K.faces) {p : ℕ} (hσ : σ.card = p + 2) :
    (L.betti 𝕜 (p + 1) = K.betti 𝕜 (p + 1) + 1 ∧ ∀ q ≠ p + 1, L.betti 𝕜 q = K.betti 𝕜 q) ∨
      (L.betti 𝕜 p + 1 = K.betti 𝕜 p ∧ ∀ q ≠ p, L.betti 𝕜 q = K.betti 𝕜 q) := by
  simp only [betti_def]
  have hKL : K.toPreAbstractSimplicialComplex ≤ L.toPreAbstractSimplicialComplex :=
    fun τ hτ ↦ by
      rw [hL]
      exact Set.mem_insert_of_mem _ hτ
  refine ChainComplex.finrank_homology_eq_add_one_or_add_one_eq
    (TauCeti.orderedSimplicialChainComplexMap 𝕜
      (PreAbstractSimplicialComplex.SimplicialMap.inclusion hKL)) (m := p)
    (TauCeti.orderedSimplicialChainComplexMap_inclusion_f_injective 𝕜 hKL)
    (fun n hn ↦ TauCeti.orderedSimplicialChainComplexMap_inclusion_f_surjective 𝕜 hKL
      fun τ hτ hτn ↦ by
        rw [← mem_toPreAbstractSimplicialComplex, ← PreAbstractSimplicialComplex.mem_faces,
          hL] at hτ
        refine hτ.resolve_left fun h ↦ hn ?_
        rw [h, hσ] at hτn
        omega) ?_
  rw [TauCeti.finrank_orderedSimplicialChainComplex_X,
    TauCeti.finrank_orderedSimplicialChainComplex_X,
    setOf_mem_card_eq_of_faces_eq_insert hL (by omega : σ.card = p + 1 + 1)]
  exact Set.ncard_insert_of_notMem (fun h : σ ∈ {τ | τ ∈ K ∧ τ.card = p + 1 + 1} ↦ hσK h.1)
    (K.toPreAbstractSimplicialComplex.finite_faces.subset fun τ hτ ↦ hτ.1)

end AbstractSimplicialComplex
