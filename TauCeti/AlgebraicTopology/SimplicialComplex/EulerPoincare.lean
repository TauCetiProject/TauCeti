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
public import TauCeti.AlgebraicTopology.SimplicialComplex.OrderComplex.Basic
import TauCeti.Algebra.Homology.EulerCharacteristic.ChainComplex

/-!
# The Euler characteristic, the Euler–Poincaré formula, and positive and negative simplices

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

The reduced Euler characteristic also counts the empty set, as a face of dimension `-1`. Mathlib's
complexes leave out the empty face, so it is `χ - 1`. For the order complex of a finite preorder
these are the alternating counts of the nonempty chains and of all chains.

## Main definitions

* `PreAbstractSimplicialComplex.eulerChar`: the Euler characteristic `∑ σ, (-1) ^ dim σ`.
* `PreAbstractSimplicialComplex.reducedEulerChar`: the reduced Euler characteristic `χ - 1`.
* `AbstractSimplicialComplex.betti`: the `p`-th Betti number over `𝕜`.

## Main statements

* `PreAbstractSimplicialComplex.eulerChar_eq_sum_ncard`: the Euler characteristic as the
  alternating count of the faces of each dimension.
* `PreAbstractSimplicialComplex.eulerChar_map_of_injOn`: relabeling the vertices injectively does
  not change the Euler characteristic.
* `PreAbstractSimplicialComplex.reducedEulerChar_eq_finsum_insert_empty`: the reduced Euler
  characteristic of a finite complex as an alternating sum over its faces and the empty set.
* `TauCeti.AbstractSimplicialComplex.reducedEulerChar_orderComplex`: the reduced Euler
  characteristic of the order complex of a finite preorder as an alternating sum over its chains.
* `Equiv.reducedEulerChar_orderComplex_eq`: it depends only on which elements are comparable, so it
  is the same for isomorphic preorders and for the order dual.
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

/-- The Euler characteristic of a complex with infinitely many faces is `0` by convention. -/
theorem eulerChar_of_infinite {K : PreAbstractSimplicialComplex ι} (hK : K.faces.Infinite) :
    K.eulerChar = 0 := by
  rw [eulerChar_def]
  refine finsum_mem_eq_zero_of_infinite ?_
  simpa [Function.support, Set.inter_def] using hK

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

/-- The Euler characteristic of the void complex, which has no faces, is `0`. -/
@[simp]
theorem eulerChar_bot : (⊥ : PreAbstractSimplicialComplex ι).eulerChar = 0 := by
  simp [eulerChar_def, mem_faces]

/-- A relabeling that is injective on the vertices of a complex preserves its Euler
characteristic. -/
theorem eulerChar_map_of_injOn {κ : Type*} [DecidableEq κ] {K : PreAbstractSimplicialComplex ι}
    {f : ι → κ} (hf : Set.InjOn f {v | ({v} : Finset ι) ∈ K}) :
    (K.map f).eulerChar = K.eulerChar := by
  rw [eulerChar_def, eulerChar_def, faces_map, finsum_mem_image (injOn_image_faces_of_injOn hf)]
  refine finsum_mem_congr rfl fun σ hσ ↦ ?_
  rw [Finset.card_image_of_injOn (hf.mono fun v hv ↦ singleton_mem_of_mem hσ hv)]

/-- The **reduced Euler characteristic** `χ - 1` of a simplicial complex. The `-1` is the
contribution `(-1) ^ (-1)` of the empty face, which `PreAbstractSimplicialComplex` leaves out and
which is always counted here. It is the junk value `-1` when the complex has infinitely many
faces. -/
def reducedEulerChar (K : PreAbstractSimplicialComplex ι) : ℤ :=
  K.eulerChar - 1

/-- The reduced Euler characteristic is one less than the Euler characteristic. -/
theorem reducedEulerChar_def (K : PreAbstractSimplicialComplex ι) :
    K.reducedEulerChar = K.eulerChar - 1 :=
  (rfl)

/-- The reduced Euler characteristic of a complex with infinitely many faces is `-1` by
convention. -/
theorem reducedEulerChar_of_infinite {K : PreAbstractSimplicialComplex ι} (hK : K.faces.Infinite) :
    K.reducedEulerChar = -1 := by
  rw [reducedEulerChar_def, eulerChar_of_infinite hK, zero_sub]

/-- The reduced Euler characteristic of a complex with finitely many faces is the alternating sum
over its faces and the empty set, where the empty set contributes `-1`. -/
theorem reducedEulerChar_eq_finsum_insert_empty {K : PreAbstractSimplicialComplex ι}
    (hK : K.faces.Finite) :
    K.reducedEulerChar = ∑ᶠ σ ∈ insert ∅ K.faces, (-1 : ℤ) ^ (σ.card + 1) := by
  have h : ∅ ∉ K.faces := fun h ↦ Finset.not_nonempty_empty (K.isRelLowerSet_faces h).1
  rw [finsum_mem_insert _ h hK, reducedEulerChar_def, eulerChar_def]
  simp [sub_eq_neg_add]

/-- The reduced Euler characteristic of the complex with no nonempty faces is `-1`, the contribution
of the empty face. -/
@[simp]
theorem reducedEulerChar_bot : (⊥ : PreAbstractSimplicialComplex ι).reducedEulerChar = -1 := by
  simp [reducedEulerChar_def]

/-- A relabeling that is injective on the vertices of a complex preserves its reduced Euler
characteristic. -/
theorem reducedEulerChar_map_of_injOn {κ : Type*} [DecidableEq κ]
    {K : PreAbstractSimplicialComplex ι} {f : ι → κ}
    (hf : Set.InjOn f {v | ({v} : Finset ι) ∈ K}) :
    (K.map f).reducedEulerChar = K.reducedEulerChar := by
  rw [reducedEulerChar_def, eulerChar_map_of_injOn hf, reducedEulerChar_def]

end PreAbstractSimplicialComplex

namespace TauCeti.AbstractSimplicialComplex

variable {P Q : Type*} [Preorder P] [Preorder Q]

/-- The Euler characteristic of the order complex of a finite preorder is the alternating sum of
`(-1) ^ (#C + 1)` over its nonempty chains `C`. -/
theorem eulerChar_orderComplex [Fintype P]
    [DecidablePred fun C : Finset P ↦ IsChain (· ≤ ·) (C : Set P)] :
    (orderComplex P).eulerChar =
      ∑ C ∈ Finset.univ.filter fun C : Finset P ↦ C.Nonempty ∧ IsChain (· ≤ ·) (C : Set P),
        (-1 : ℤ) ^ (C.card + 1) := by
  rw [PreAbstractSimplicialComplex.eulerChar_def, ← finsum_mem_coe_finset]
  refine finsum_mem_congr (Set.ext fun C ↦ ?_) fun _ _ ↦ rfl
  simp [PreAbstractSimplicialComplex.mem_faces]

/-- The reduced Euler characteristic of the order complex of a finite preorder is the alternating
sum of `(-1) ^ (#C + 1)` over all its chains `C`, where the empty chain contributes `-1`. -/
theorem reducedEulerChar_orderComplex [Fintype P]
    [DecidablePred fun C : Finset P ↦ IsChain (· ≤ ·) (C : Set P)] :
    (orderComplex P).reducedEulerChar =
      ∑ C ∈ Finset.univ.filter fun C : Finset P ↦ IsChain (· ≤ ·) (C : Set P),
        (-1 : ℤ) ^ (C.card + 1) := by
  rw [PreAbstractSimplicialComplex.reducedEulerChar_eq_finsum_insert_empty
    (PreAbstractSimplicialComplex.finite_faces _), ← finsum_mem_coe_finset]
  refine finsum_mem_congr (Set.ext fun C ↦ ?_) fun _ _ ↦ rfl
  obtain rfl | hC := C.eq_empty_or_nonempty
  · simp
  · simp [PreAbstractSimplicialComplex.mem_faces, hC, hC.ne_empty]

/-- The Euler characteristic of the order complex depends only on which elements are
comparable. -/
theorem _root_.Equiv.eulerChar_orderComplex_eq (e : P ≃ Q)
    (he : ∀ p q, e p ≤ e q ∨ e q ≤ e p ↔ p ≤ q ∨ q ≤ p) :
    (orderComplex P).eulerChar = (orderComplex Q).eulerChar := by
  classical
  rw [← e.map_orderComplex he,
    PreAbstractSimplicialComplex.eulerChar_map_of_injOn e.injective.injOn]

/-- The reduced Euler characteristic of the order complex depends only on which elements are
comparable. -/
theorem _root_.Equiv.reducedEulerChar_orderComplex_eq (e : P ≃ Q)
    (he : ∀ p q, e p ≤ e q ∨ e q ≤ e p ↔ p ≤ q ∨ q ≤ p) :
    (orderComplex P).reducedEulerChar = (orderComplex Q).reducedEulerChar := by
  classical
  rw [← e.map_orderComplex he,
    PreAbstractSimplicialComplex.reducedEulerChar_map_of_injOn e.injective.injOn]

/-- Isomorphic preorders have order complexes with the same Euler characteristic. -/
theorem _root_.OrderIso.eulerChar_orderComplex_eq (e : P ≃o Q) :
    (orderComplex P).eulerChar = (orderComplex Q).eulerChar :=
  e.toEquiv.eulerChar_orderComplex_eq (by simp)

/-- Isomorphic preorders have order complexes with the same reduced Euler characteristic. -/
theorem _root_.OrderIso.reducedEulerChar_orderComplex_eq (e : P ≃o Q) :
    (orderComplex P).reducedEulerChar = (orderComplex Q).reducedEulerChar :=
  e.toEquiv.reducedEulerChar_orderComplex_eq (by simp)

/-- Reversing the order does not change the Euler characteristic of the order complex. -/
@[simp]
theorem eulerChar_orderComplex_orderDual :
    (orderComplex Pᵒᵈ).eulerChar = (orderComplex P).eulerChar := by
  classical
  rw [← map_toDual_orderComplex,
    PreAbstractSimplicialComplex.eulerChar_map_of_injOn OrderDual.toDual.injective.injOn]

/-- Reversing the order does not change the reduced Euler characteristic of the order complex. -/
@[simp]
theorem reducedEulerChar_orderComplex_orderDual :
    (orderComplex Pᵒᵈ).reducedEulerChar = (orderComplex P).reducedEulerChar := by
  classical
  rw [← map_toDual_orderComplex,
    PreAbstractSimplicialComplex.reducedEulerChar_map_of_injOn OrderDual.toDual.injective.injOn]

end TauCeti.AbstractSimplicialComplex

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
