/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.RingTheory.PowerSeries.PiTopology
public import TauCeti.Combinatorics.Enumerative.Partition.Conjugate
import Mathlib.Combinatorics.Enumerative.Partition.GenFun
import TauCeti.Combinatorics.Young.OfArms

/-!
# Self-conjugate partitions

A partition is self-conjugate when it equals its conjugate, that is, when its Young diagram is
symmetric about the diagonal. The number of self-conjugate partitions of `n` equals the number of
partitions of `n` into distinct odd parts (fold each diagonal hook into one odd part), and their
generating function is `∏_{i ≥ 0} (1 + q^{2i+1})`.

The bijection goes through Frobenius coordinates: a symmetric Young diagram is determined by the
arm lengths `t` of its diagonal cells, a finite set `T` of naturals, and the hook with arm `t` has
`2t + 1` cells (`YoungDiagram.ofArms`, `YoungDiagram.card_ofArms`).

## Main definitions

* `Nat.Partition.selfConjugates n`: the self-conjugate partitions of `n`.

## Main results

* `Nat.Partition.card_selfConjugates_eq_card_oddDistincts`: self-conjugate partitions are
  equinumerous with partitions into distinct odd parts.
* `Nat.Partition.hasProd_oddDistincts`: the partitions into distinct odd parts have generating
  function `∏_{i ≥ 0} (1 + q^{2i+1})`.
* `Nat.Partition.hasProd_selfConjugates`: so do the self-conjugate partitions.

## References

* R. P. Stanley, *Enumerative Combinatorics*, vol. 1, 2nd ed., Cambridge University Press, 2012,
  Proposition 1.8.4 and (1.80).
* Ch. A. Charalambides, *Enumerative Combinatorics*, Chapman & Hall/CRC, 2002, Theorem 10.8.

The proofs are adapted from B. Braams, `lean-COMB` (<https://github.com/bjbraams/lean-COMB>),
file `COMB/Partitions/SelfConjugate.lean`.
-/

public section

open Finset PowerSeries
open scoped PowerSeries.WithPiTopology

namespace Nat.Partition

/-! ### Self-conjugate partitions and partitions into distinct odd parts -/

/-- The self-conjugate partitions of `n`: those equal to their conjugate. -/
def selfConjugates (n : ℕ) : Finset n.Partition :=
  {μ | μ.conjugate = μ}

/-- A partition belongs to `selfConjugates n` exactly when it equals its conjugate. -/
@[simp]
theorem mem_selfConjugates {n : ℕ} {μ : n.Partition} :
    μ ∈ selfConjugates n ↔ μ.conjugate = μ := by
  rw [selfConjugates, mem_filter, and_iff_right (mem_univ _)]

/-- A partition is self-conjugate exactly when its Young diagram is symmetric. -/
theorem conjugate_eq_self_iff {n : ℕ} {μ : n.Partition} :
    μ.conjugate = μ ↔ (YoungDiagram.ofPartition μ).transpose = YoungDiagram.ofPartition μ := by
  rw [← YoungDiagram.ofPartition_conjugate]
  exact YoungDiagram.ofPartition_injective.eq_iff.symm

/-- A partition is into distinct odd parts exactly when its parts are odd and pairwise
distinct. -/
theorem mem_oddDistincts {n : ℕ} {μ : n.Partition} :
    μ ∈ oddDistincts n ↔ (∀ i ∈ μ.parts, Odd i) ∧ μ.parts.Nodup := by
  simp only [oddDistincts, odds, distincts, restricted, mem_inter, mem_filter, mem_univ, true_and,
    Nat.not_even_iff_odd]

/-- The finite sets `T` of naturals with `∑_{t ∈ T} (2t + 1) = n`. -/
private def armSets (n : ℕ) : Finset (Finset ℕ) :=
  {T ∈ (range (n + 1)).powerset | ∑ t ∈ T, (2 * t + 1) = n}

private theorem mem_armSets {n : ℕ} {T : Finset ℕ} :
    T ∈ armSets n ↔ ∑ t ∈ T, (2 * t + 1) = n := by
  rw [armSets, mem_filter, mem_powerset, and_iff_right_iff_imp]
  intro h t ht
  have := single_le_sum (f := fun t ↦ 2 * t + 1) (fun _ _ ↦ Nat.zero_le _) ht
  rw [mem_range]
  omega

/-- The self-conjugate partitions of `n` correspond to the finite sets `T` with
`∑_{t ∈ T} (2t + 1) = n`, through the symmetric diagram with Frobenius coordinates `(T | T)`. -/
private theorem card_armSets_eq_card_selfConjugates (n : ℕ) :
    #(armSets n) = #(selfConjugates n) := by
  have hcard {T : Finset ℕ} (hT : T ∈ armSets n) : (YoungDiagram.ofArms T).card = n := by
    rw [YoungDiagram.card_ofArms, mem_armSets.mp hT]
  refine card_bij (fun T hT ↦ (YoungDiagram.ofArms T).toPartition (hcard hT)) ?_ ?_ ?_
  · intro T hT
    rw [mem_selfConjugates, conjugate_eq_self_iff, YoungDiagram.ofPartition_toPartition,
      YoungDiagram.transpose_ofArms]
  · intro T₁ h₁ T₂ h₂ h
    have h' := congrArg YoungDiagram.ofPartition h
    rw [YoungDiagram.ofPartition_toPartition, YoungDiagram.ofPartition_toPartition] at h'
    exact YoungDiagram.ofArms_injective h'
  · intro μ hμ
    obtain ⟨T, hT⟩ := YoungDiagram.exists_ofArms_eq _
      (conjugate_eq_self_iff.mp (mem_selfConjugates.mp hμ))
    have hTn : T ∈ armSets n := by
      rw [mem_armSets, ← YoungDiagram.card_ofArms, hT, YoungDiagram.card_ofPartition]
    refine ⟨T, hTn, YoungDiagram.ofPartition_injective ?_⟩
    rw [YoungDiagram.ofPartition_toPartition, hT]

/-- The partitions of `n` into distinct odd parts correspond to the finite sets `T` with
`∑_{t ∈ T} (2t + 1) = n`, through `T ↦ {2t + 1 | t ∈ T}`. -/
private theorem card_armSets_eq_card_oddDistincts (n : ℕ) :
    #(armSets n) = #(oddDistincts n) := by
  have hinj : Function.Injective fun t : ℕ ↦ 2 * t + 1 := fun a b h ↦ by
    simp only at h
    omega
  refine card_bij (fun T hT ↦ ⟨T.val.map (2 * · + 1), @fun i hi ↦ by
    obtain ⟨t, -, rfl⟩ := Multiset.mem_map.mp hi
    omega, by rw [← mem_armSets.mp hT, sum_eq_multiset_sum]⟩) ?_ ?_ ?_
  · intro T hT
    refine mem_oddDistincts.mpr ⟨fun i hi ↦ ?_, T.nodup.map hinj⟩
    obtain ⟨t, -, rfl⟩ := Multiset.mem_map.mp hi
    exact odd_two_mul_add_one t
  · intro T₁ h₁ T₂ h₂ h
    exact Finset.val_injective (Multiset.map_injective hinj (congrArg Nat.Partition.parts h))
  · intro μ hμ
    obtain ⟨hodd, hnodup⟩ := mem_oddDistincts.mp hμ
    have hmod (x : ℕ) (hx : x ∈ μ.parts) : x % 2 = 1 := Nat.odd_iff.mp (hodd x hx)
    let T : Finset ℕ := ⟨μ.parts.map (· / 2), hnodup.map_on fun x hx y hy h ↦ by
      have := hmod x hx
      have := hmod y hy
      omega⟩
    have hmap : T.val.map (2 * · + 1) = μ.parts := by
      rw [Multiset.map_map]
      conv_rhs => rw [← Multiset.map_id μ.parts]
      exact Multiset.map_congr rfl fun x hx ↦ by
        have := hmod x hx
        rw [Function.comp_apply, id]
        omega
    have hTn : T ∈ armSets n := by
      rw [mem_armSets, sum_eq_multiset_sum, hmap, μ.parts_sum]
    exact ⟨T, hTn, Nat.Partition.ext hmap⟩

/-- **Self-conjugate partitions** (Stanley, *EC1*, Proposition 1.8.4): the number of
self-conjugate partitions of `n` equals the number of partitions of `n` into distinct odd
parts. -/
theorem card_selfConjugates_eq_card_oddDistincts (n : ℕ) :
    #(selfConjugates n) = #(oddDistincts n) := by
  rw [← card_armSets_eq_card_selfConjugates, card_armSets_eq_card_oddDistincts]

/-! ### Generating functions -/

/-- The generating function of the partitions into distinct odd parts, over a commutative
semiring with a Hausdorff topology. -/
private theorem hasProd_oddDistincts_of_t2Space (R : Type*) [CommSemiring R] [TopologicalSpace R]
    [T2Space R] :
    HasProd (fun i : ℕ ↦ (1 + X ^ (2 * i + 1) : R⟦X⟧))
      (PowerSeries.mk fun n ↦ (#(oddDistincts n) : R)) := by
  let f : ℕ → ℕ → R := fun i c ↦ if ¬ Even i ∧ c = 1 then 1 else 0
  have h := hasProd_genFun f
  have hF (i : ℕ) : (1 + ∑' j : ℕ, f (i + 1) (j + 1) • X ^ ((i + 1) * (j + 1)) : R⟦X⟧) =
      if ¬ Even (i + 1) then 1 + X ^ (i + 1) else 1 := by
    rw [tsum_eq_single 0 fun j hj ↦ by simp [f, hj]]
    split_ifs with hi
    · simp [f, Nat.not_odd_iff_even.mpr hi]
    · simp [f, Nat.not_even_iff_odd.mp hi]
  simp_rw [hF] at h
  have hg : Function.Injective fun i : ℕ ↦ 2 * i := fun a b hab ↦ by simpa using hab
  rw [← hg.hasProd_iff fun x hx ↦ ?_] at h
  · convert h using 1
    · ext1 i
      simp
    · refine PowerSeries.ext fun n ↦ ?_
      rw [coeff_mk, coeff_genFun]
      simp only [Finsupp.prod, Multiset.toFinsupp_support, Multiset.toFinsupp_apply, f,
        prod_boole, sum_boole]
      congr 2
      ext μ
      simp only [mem_oddDistincts, mem_filter, mem_univ, true_and, Multiset.mem_toFinset,
        Multiset.nodup_iff_count_le_one, ← Nat.not_even_iff_odd]
      constructor
      · rintro ⟨h1, h2⟩ i hi
        exact ⟨h1 i hi, le_antisymm (h2 i) (Multiset.one_le_count_iff_mem.mpr hi)⟩
      · intro hμ
        refine ⟨fun i hi ↦ (hμ i hi).1, fun i ↦ ?_⟩
        by_cases hi : i ∈ μ.parts
        · exact (hμ i hi).2.le
        · rw [Multiset.count_eq_zero.mpr hi]
          exact zero_le_one
  · have : ¬ Even (x + 1) → x ∈ Set.range fun i : ℕ ↦ 2 * i := fun hx' ↦ by
      obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp hx'
      exact ⟨k, by beta_reduce; omega⟩
    simp only [ite_eq_right_iff]
    exact fun h' ↦ absurd (this h') hx

/-- The generating function of the partitions into distinct odd parts: over a commutative
topological semiring `R`,
`∑ₙ #{partitions of n into distinct odd parts} Xⁿ = ∏_{i ≥ 0} (1 + X^{2i+1})` in `R⟦X⟧`, for the
coefficientwise topology. The coefficients of the partial products are eventually constant, so
the product converges for the discrete topology on `R`, hence for every topology. -/
theorem hasProd_oddDistincts (R : Type*) [CommSemiring R] [TopologicalSpace R] :
    HasProd (fun i : ℕ ↦ (1 + X ^ (2 * i + 1) : R⟦X⟧))
      (PowerSeries.mk fun n ↦ (#(oddDistincts n) : R)) := by
  -- The product converges for the discrete topology `⊥` on `R`, which is Hausdorff.
  have h := @hasProd_oddDistincts_of_t2Space R _ ⊥
    (@DiscreteTopology.toT2Space R ⊥ (discreteTopology_bot R))
  unfold HasProd at h
  have h' := (@WithPiTopology.tendsto_iff_coeff_tendsto R ⊥ _ _ _ _ _).1 h
  rw [HasProd, WithPiTopology.tendsto_iff_coeff_tendsto]
  -- For `⊥` the coefficients are eventually constant, so they converge for every topology.
  intro d
  have hd := h' d
  rw [@nhds_discrete R ⊥ (discreteTopology_bot R)] at hd
  exact hd.mono_right (pure_le_nhds _)

/-- **Generating function of self-conjugate partitions** (Stanley, *EC1*, (1.80)): over a
commutative topological semiring `R`,
`∑ₙ #{self-conjugate partitions of n} Xⁿ = ∏_{i ≥ 0} (1 + X^{2i+1})` in `R⟦X⟧`, for the
coefficientwise topology. -/
theorem hasProd_selfConjugates (R : Type*) [CommSemiring R] [TopologicalSpace R] :
    HasProd (fun i : ℕ ↦ (1 + X ^ (2 * i + 1) : R⟦X⟧))
      (PowerSeries.mk fun n ↦ (#(selfConjugates n) : R)) := by
  simpa only [card_selfConjugates_eq_card_oddDistincts] using hasProd_oddDistincts R

end Nat.Partition
