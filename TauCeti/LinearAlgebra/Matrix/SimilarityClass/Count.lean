/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.PiTopology
public import TauCeti.Combinatorics.Enumerative.Partition.WeightedGenFun
public import TauCeti.LinearAlgebra.Matrix.SimilarityClass.InvariantFactors
import TauCeti.Algebra.Group.Conj
import TauCeti.Combinatorics.Enumerative.Partition.Multiplicity
import TauCeti.RingTheory.Polynomial.DegreeLT
import TauCeti.RingTheory.QCalculus.FormalProduct

/-!
# The number of conjugacy classes of square matrices over a finite field

The conjugacy classes of `n × n` matrices over a field `K` correspond to the families of monic
polynomials with `hₙ₋₁ ∣ ⋯ ∣ h₁ ∣ h₀` and `∑ deg hᵢ = n`, the invariant factors
(`TauCeti.conjClassesMatrixEquiv`). This file counts these families.

The successive quotients `eᵢ = hᵢ / hᵢ₊₁` are arbitrary monic polynomials with
`∑ (i + 1) deg eᵢ = n`, and `deg eᵢ` is the multiplicity of the part `i + 1` in a partition of `n`.
Over a field with `q` elements there are `q ^ d` monic polynomials of degree `d`, so there are

`∑_{λ ⊢ n} q ^ ℓ(λ)`

conjugacy classes of `n × n` matrices, `ℓ(λ)` being the number of parts of `λ`. For instance there
are `q` classes for `n = 1` and `q ^ 2 + q` for `n = 2`. The generating function of these numbers
is `∏_{j ≥ 1} (1 - q x ^ j)⁻¹`.

These are the conjugacy classes of the monoid of all matrices, invertible or not; two matrices are
conjugate in it exactly when an invertible matrix conjugates one into the other.

## Main results

* `TauCeti.ncard_invariantFactorChains`, `TauCeti.natCard_conjClasses_matrix`: over any
  field `K` there are `∑_{λ ⊢ n} (Nat.card K) ^ ℓ(λ)` families of invariant factors, and as many
  conjugacy classes of `n × n` matrices; for infinite `K` and `n ≠ 0` both sides are `0`.
* `TauCeti.natCard_conjClasses_end`: the same count for the endomorphisms of a vector space.
* `TauCeti.mk_natCard_conjClasses_matrix`, `TauCeti.mk_natCard_conjClasses_matrix_mul_tprod`: the
  generating function, as a weighted partition series and as an infinite product.

## References

* R. P. Stanley, *Enumerative Combinatorics*, volume 1, second edition, Cambridge University Press,
  2012, Proposition 1.10.2 and (1.103), (1.112), where the classes are counted through the primary
  decomposition.
* The Axiom formalization of Stanley's *Enumerative Combinatorics* in Lean 4,
  <https://github.com/AxiomMath/EnumerativeCombinatorics>, commit `21382f1`, Apache-2.0:
  `FiniteFieldMatrix/OrbitType.lean` also proves the count and its generating function, by
  orbit types (`numConjClasses_eq_sum_partitions`, `hasProd_numConjClasses`).
-/

public section

open Finset Module Polynomial

namespace TauCeti

variable {K : Type*} [Field K] {n : ℕ}

/-- The total degree of the products `∏ j ≥ i, e j` counts the degree of `e j` with multiplicity
`j + 1`. -/
private theorem sum_natDegree_prod_Ici {e : Fin n → K[X]} (he : ∀ j, (e j).Monic) :
    ∑ i, (∏ j ∈ Ici i, e j).natDegree = ∑ j, (j.val + 1) * (e j).natDegree := by
  simp_rw [natDegree_prod_of_monic _ _ fun j _ ↦ he j]
  rw [sum_comm' (t' := univ) (s' := fun j ↦ Iic j) (by simp)]
  simp

/-- A family of monic polynomials, each divisible by the next, consists of the products
`∏ j ≥ i, e j` of its successive quotients `e`. -/
private theorem exists_eq_prod_Ici {h : Fin n → K[X]} (hm : ∀ i, (h i).Monic)
    (hdvd : ∀ i j, i ≤ j → h j ∣ h i) :
    ∃ e : Fin n → K[X], (∀ j, (e j).Monic) ∧ ∀ i, h i = ∏ j ∈ Ici i, e j := by
  -- Extend the family by `1` to all natural numbers.
  let H (k : ℕ) : K[X] := if hk : k < n then h ⟨k, hk⟩ else 1
  have hH (i : Fin n) : H i = h i := dite_eq_left i.isLt
  have hHm (k : ℕ) : (H k).Monic := by
    unfold H
    split_ifs
    exacts [hm _, monic_one]
  have hHdvd (k : ℕ) : H (k + 1) ∣ H k := by
    by_cases hk : k + 1 < n
    · simpa [H, hk, Nat.lt_of_succ_lt hk] using hdvd _ _ (Fin.mk_le_mk.2 k.le_succ)
    · simp [H, hk]
  choose E hE using hHdvd
  have hprod (m : ℕ) (hmn : m ≤ n) : ∏ k ∈ Ico m n, E k = H m := by
    induction hmn using Nat.decreasingInduction with
    | self => simp [H]
    | @of_succ k hk ih => rw [prod_eq_prod_Ico_succ_bot hk, ih, hE k, mul_comm]
  refine ⟨fun j ↦ E j, fun j ↦ (hHm _).of_mul_monic_left (hE j ▸ hHm j), fun i ↦ ?_⟩
  rw [← hH, ← hprod i i.isLt.le, ← Fin.map_valEmbedding_Ici, prod_map]
  rfl

/-- A family of monic polynomials is determined by its products `∏ j ≥ i, e j`. -/
private theorem eq_of_prod_Ici_eq {e e' : Fin n → K[X]} (he : ∀ j, (e j).Monic)
    (h : ∀ i, ∏ j ∈ Ici i, e j = ∏ j ∈ Ici i, e' j) : e = e' := by
  funext i
  induction i using WellFoundedGT.induction with
  | ind i ih =>
    have hi := h i
    rw [← mul_prod_Ioi_eq_prod_Ici, ← mul_prod_Ioi_eq_prod_Ici,
      ← prod_congr rfl fun j hj ↦ ih j (mem_Ioi.1 hj)] at hi
    exact mul_right_cancel₀ (monic_prod_of_monic _ _ fun j _ ↦ he j).ne_zero hi

/-- The families in `invariantFactorChains K n` correspond to a multiplicity vector `d` of a
partition of `n` with, for each `j`, a monic polynomial of degree `d j`: the successive quotients.
-/
private theorem nonempty_sigma_equiv_invariantFactorChains :
    Nonempty ((Σ d : {d : Fin n → ℕ // ∑ j, (j.val + 1) * d j = n},
      ∀ j, {f : K[X] | f.Monic ∧ f.natDegree = d.val j}) ≃
      invariantFactorChains K n) := by
  refine ⟨.ofBijective (fun x ↦ ⟨fun i ↦ ∏ j ∈ Ici i, (x.2 j).val,
    mem_invariantFactorChains.2 ⟨fun i ↦ monic_prod_of_monic _ _ fun j _ ↦ (x.2 j).property.1,
      fun i j hij ↦ prod_dvd_prod_of_subset _ _ _ (Ici_subset_Ici.2 hij), ?_⟩⟩) ⟨?_, fun h ↦ ?_⟩⟩
  · rw [sum_natDegree_prod_Ici fun j ↦ (x.2 j).property.1]
    simp_rw [(x.2 _).property.2]
    exact x.1.property
  · rintro ⟨⟨d, hd⟩, f⟩ ⟨⟨d', hd'⟩, f'⟩ hff'
    have heq := eq_of_prod_Ici_eq (fun j ↦ (f j).property.1) (congrFun (congrArg Subtype.val hff'))
    obtain rfl : d = d' := funext fun j ↦ by
      exact (f j).property.2.symm.trans <| (congrArg natDegree (congrFun heq j)).trans
        (f' j).property.2
    obtain rfl : f = f' := funext fun j ↦ Subtype.ext (congrFun heq j)
    rfl
  · obtain ⟨h, hh⟩ := h
    obtain ⟨hm, hdvd, hdeg⟩ := mem_invariantFactorChains.1 hh
    obtain ⟨e, he, hprod⟩ := exists_eq_prod_Ici hm hdvd
    refine ⟨⟨⟨fun j ↦ (e j).natDegree, ?_⟩, fun j ↦ ⟨e j, he j, rfl⟩⟩, ?_⟩
    · simpa only [← hprod, hdeg] using (sum_natDegree_prod_Ici he).symm
    · exact Subtype.ext (funext fun i ↦ (hprod i).symm)

/-- There are `∑_{λ ⊢ n} (Nat.card K) ^ ℓ(λ)` families in `invariantFactorChains K n`. For infinite
`K` and `n ≠ 0` both sides are `0`. -/
theorem ncard_invariantFactorChains (K : Type*) [Field K] (n : ℕ) :
    (invariantFactorChains K n).ncard = ∑ μ : n.Partition, Nat.card K ^ μ.parts.card := by
  classical
  let E := (partitionEquivMultiplicity n).symm
  obtain ⟨Φ⟩ := nonempty_sigma_equiv_invariantFactorChains (K := K) (n := n)
  let _ : Fintype {d : Fin n → ℕ // ∑ j, (j.val + 1) * d j = n} := .ofEquiv _ E.symm
  have hfib (d : {d : Fin n → ℕ // ∑ j, (j.val + 1) * d j = n}) :
      Nat.card (∀ j, {f : K[X] | f.Monic ∧ f.natDegree = d.val j}) =
        Nat.card K ^ (E d).parts.card := by
    simp_rw [Nat.card_pi, Nat.card_coe_set_eq, ncard_setOf_monic_natDegree_eq, prod_pow_eq_pow_sum,
      E, card_parts_partitionEquivMultiplicity_symm]
  rw [← Nat.card_coe_set_eq, ← Nat.card_congr Φ, ← E.sum_comp]
  simp_rw [← hfib]
  by_cases h : ∀ d : {d : Fin n → ℕ // ∑ j, (j.val + 1) * d j = n},
      Finite (∀ j, {f : K[X] | f.Monic ∧ f.natDegree = d.val j})
  · exact Nat.card_sigma
  -- Otherwise `K` is infinite and `n ≠ 0`, and all fibres are infinite.
  · obtain ⟨d₀, hd₀⟩ := not_forall.1 h
    have := not_finite_iff_infinite.1 hd₀
    obtain ⟨hK, hd₀⟩ := pow_eq_zero_iff'.1 ((hfib d₀).symm.trans Nat.card_eq_zero_of_infinite)
    have hn : n ≠ 0 := by
      rintro rfl
      simp at hd₀
    have := Infinite.sigma_of_right (a := d₀)
      (β := fun d : {d : Fin n → ℕ // ∑ j, (j.val + 1) * d j = n} ↦
        ∀ j, {f : K[X] | f.Monic ∧ f.natDegree = d.val j})
    rw [Nat.card_eq_zero_of_infinite, eq_comm]
    refine sum_eq_zero fun d _ ↦ (hfib d).trans (pow_eq_zero_iff'.2 ⟨hK, fun h0 ↦ hn ?_⟩)
    rw [← (E d).parts_sum, Multiset.card_eq_zero.1 h0, Multiset.sum_zero]

/-- **The number of conjugacy classes of matrices.** Over a field `K` there are
`∑_{λ ⊢ n} (Nat.card K) ^ ℓ(λ)` conjugacy classes of `n × n` matrices, where `ℓ(λ)` is the number
of parts of the partition `λ`. For infinite `K` and `n ≠ 0` there are infinitely many classes, and
both sides are `0`. -/
theorem natCard_conjClasses_matrix (K : Type*) [Field K] (n : ℕ) :
    Nat.card (ConjClasses (Matrix (Fin n) (Fin n) K)) =
      ∑ μ : n.Partition, Nat.card K ^ μ.parts.card := by
  rw [Nat.card_congr (conjClassesMatrixEquiv K n), Nat.card_coe_set_eq,
    ncard_invariantFactorChains]

/-- The endomorphisms of a vector space `V` of dimension `n` over `K` fall into
`∑_{λ ⊢ n} (Nat.card K) ^ ℓ(λ)` conjugacy classes. -/
theorem natCard_conjClasses_end {V : Type*} [AddCommGroup V] [Module K V] [Module.Finite K V] :
    Nat.card (ConjClasses (Module.End K V)) =
      ∑ μ : (finrank K V).Partition, Nat.card K ^ μ.parts.card := by
  rw [← natCard_conjClasses_matrix]
  exact Nat.card_congr (algEquivMatrix (finBasis K V)).toMulEquiv.conjClassesEquiv

/-- The generating function of the numbers of conjugacy classes of `n × n` matrices over `K` is the
partition series with every part weighted by `Nat.card K`. -/
theorem mk_natCard_conjClasses_matrix (K R : Type*) [Field K] [Semiring R] :
    PowerSeries.mk (fun n ↦ (Nat.card (ConjClasses (Matrix (Fin n) (Fin n) K)) : R)) =
      Nat.Partition.partCountGenFun (Nat.card K : R) := by
  ext n
  simp [natCard_conjClasses_matrix]

open scoped PowerSeries.WithPiTopology in
/-- **The generating function of the numbers of conjugacy classes of matrices** over a field with
`q` elements is `∏_{j ≥ 1} (1 - q X ^ j)⁻¹`: its product with the infinite product
`∏_{j ≥ 1} (1 - q X ^ j)`, which converges by `hasProd_formalQPochhammerTail`, is `1`. -/
theorem mk_natCard_conjClasses_matrix_mul_tprod (K R : Type*) [Field K] [CommRing R]
    [TopologicalSpace R] [T2Space R] :
    PowerSeries.mk (fun n ↦ (Nat.card (ConjClasses (Matrix (Fin n) (Fin n) K)) : R)) *
      ∏' j : ℕ, (1 - PowerSeries.C (Nat.card K : R) * PowerSeries.X ^ (j + 1)) = 1 := by
  rw [mk_natCard_conjClasses_matrix, (hasProd_formalQPochhammerTail _).tprod_eq,
    Nat.Partition.partCountGenFun_mul_formalQPochhammerTail]

end TauCeti
