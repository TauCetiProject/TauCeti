/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Heegaard.AlphaComponent
public import TauCeti.LowDimTopology.Heegaard.BetaComponent
public import TauCeti.LowDimTopology.Heegaard.HatDifferential
public import TauCeti.LowDimTopology.Heegaard.RegionBoundary
import TauCeti.LowDimTopology.Heegaard.Nice.Factorization
import TauCeti.LowDimTopology.Heegaard.Nice.NonSquareRegion
import Mathlib.Algebra.CharP.Two

/-!
# The hat differential of a nice Heegaard diagram squares to zero

Consider a nice Heegaard diagram in which every component of the complement of the `α`-curves, and
every component of the complement of the `β`-curves, contains a basepoint, as in a multi-pointed
Heegaard diagram of a closed three-manifold. This file proves that the hat differential of such a
diagram squares to zero (`TauCeti.HeegaardRegionSystem.IsNice.hatDifferential_comp_self`). No
admissibility is assumed.

The coefficient of the square from `x` to `z` counts the pairs of a domain counted from `x` to some
`y` and one counted from `y` to `z`. Group them by their sum `D`. The pairs with sum `D` come in
twos:

* if in some pair both domains move the point of `y` on the same `α`-curve, there are exactly two
  pairs (`TauCeti.HeegaardRegionSystem.IsNice.exists_setOf_eq_pair`);
* otherwise the two domains of each pair can be taken in the other order. They are different, since
  no domain is counted from a generator to itself
  (`TauCeti.HeegaardRegionSystem.IsNice.hatDomains_self`).

The hypothesis on the components is needed for the first case: if an annulus between two `α`-curves
contains no basepoint and is cut by two `β`-arcs into two rectangles, one counted from `x` to `y`
and the other one from `y` to `x`, then their sum has only this decomposition as a domain from `x`
to itself.

## Main results

* `TauCeti.HeegaardRegionSystem.IsNice.hatDifferential_comp_self`: the hat differential of a nice
  diagram squares to zero.

## References

* P. Ozsváth, A. Stipsicz and Z. Szabó, *Combinatorial Heegaard Floer homology and nice Heegaard
  diagrams*, Adv. Math. **231** (2012), [arXiv:0912.0830](https://arxiv.org/abs/0912.0830),
  Theorem 6.11.
* S. Sarkar and J. Wang, *An algorithm for computing some Heegaard Floer homologies*, Ann. of
  Math. **171** (2010), [arXiv:math/0607777](https://arxiv.org/abs/math/0607777), §3.
-/

public section

namespace TauCeti

namespace HeegaardRegionSystem

universe u v w

variable {n : ℕ} {Point : Type u} {Region : Type v} {Basepoint : Type w}
  {H : HeegaardRegionSystem n Point Region Basepoint} {σ : Point → Bool}
  [Fintype Point] [DecidableEq Region] [Fintype Region] {χ : Region → ℤ}
  {x y z : H.Generator} {D E : Region → ℤ}

/-! ### Domains moving disjoint sets of curves -/

omit [Fintype Point] [DecidableEq Region] [Fintype Region] in
/-- If on every `α`-curve at most one of the two steps from `x` to `y` and from `y` to `z` moves the
point, then the two steps can be made in the other order, through the generator `w`. -/
private theorem exists_generatorChain_sub_eq
    (h : ∀ i, H.point x i = H.point y i ∨ H.point y i = H.point z i) :
    ∃ w : H.Generator, H.generatorChain w - H.generatorChain x =
      H.generatorChain z - H.generatorChain y ∧
      ∀ i, H.point x i = H.point y i → H.point w i = H.point z i := by
  classical
  have hβ (g : H.Generator) (i : Fin n) : H.beta (H.point g i) = g.1 i := by simp
  let p (i : Fin n) : Point := if H.point x i = H.point y i then H.point z i else H.point x i
  have hp₁ {i : Fin n} (hi : H.point x i = H.point y i) : p i = H.point z i := ite_eq_left hi
  have hp₂ {i : Fin n} (hi : H.point x i ≠ H.point y i) : p i = H.point x i := ite_eq_right hi
  have hα (i : Fin n) : H.alpha (p i) = i := by
    by_cases hi : H.point x i = H.point y i
    · rw [hp₁ hi]; simp
    · rw [hp₂ hi]; simp
  have hp (i : Fin n) : H.beta (p i) = (z.1.trans (y.1.symm.trans x.1)) i := by
    simp only [Equiv.trans_apply]
    by_cases hi : H.point x i = H.point y i
    · rw [hp₁ hi, hβ]
      obtain ⟨j, hj⟩ := y.1.surjective (z.1 i)
      rw [← hj, Equiv.symm_apply_apply, ← hβ, ← hβ]
      rcases h j with h' | h'
      · rw [h']
      · have hji : j = i := z.1.injective (by rw [← hj, ← hβ, ← hβ, h'])
        rw [hji, hi]
    · rw [hp₂ hi, hβ, ← hβ z, ← (h i).resolve_left hi, hβ, Equiv.symm_apply_apply]
  refine ⟨H.generatorOf _ p hα hp, ?_, fun i hi => ?_⟩
  · rw [sub_eq_sub_iff_add_eq_add]
    simp only [HeegaardIntersectionSystem.generatorChain_eq_sum_single, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [HeegaardIntersectionSystem.point_apply, HeegaardIntersectionSystem.generatorOf_val]
    by_cases hi : H.point x i = H.point y i
    · rw [hp₁ hi, hi]
    · rw [hp₂ hi, (h i).resolve_left hi, add_comm]
  · rw [HeegaardIntersectionSystem.point_apply, HeegaardIntersectionSystem.generatorOf_val, hp₁ hi]

/-- A counted domain is not zero. -/
private theorem ne_zero_of_mem_hatDomains (hD : D ∈ H.hatDomains χ x y) : D ≠ 0 := by
  rintro rfl
  simpa using (mem_hatDomains_iff.mp hD).2.2.2

/-- If on every `α`-curve at most one of two successive counted domains moves the point, then the
second domain can be made first. The two decompositions of the sum obtained in this way are
different. -/
private theorem exists_mem_hatDomains_of_forall (hN : H.IsNice χ)
    (hσ : H.IsConnectedCrossingSign σ) {A B : Region → ℤ} (hA : A ∈ H.hatDomains χ x y)
    (hB : B ∈ H.hatDomains χ y z) (h : ∀ i, H.point x i = H.point y i ∨ H.point y i = H.point z i) :
    (∃ w, B ∈ H.hatDomains χ x w ∧ A ∈ H.hatDomains χ w z) ∧ B ≠ A := by
  obtain ⟨hA', hAz, hA0, hAμ⟩ := mem_hatDomains_iff.mp hA
  obtain ⟨hB', hBz, hB0, hBμ⟩ := mem_hatDomains_iff.mp hB
  obtain ⟨w, hw, hw'⟩ := exists_generatorChain_sub_eq h
  have hBw : H.IsDomainBetween x w B := by
    obtain ⟨h₁, h₂⟩ := isDomainBetween_iff.mp hB'
    exact isDomainBetween_iff.mpr ⟨h₁.trans hw.symm, by rw [h₂, ← neg_sub, ← hw, neg_sub]⟩
  have hmem := hN.mem_hatDomains_of_le (hA'.add hB') (fun b => by simp [hAz b, hBz b])
    (by rw [hA'.maslovIndex_add χ hB', hAμ, hBμ]; norm_num) hBw hB0
    (le_add_of_nonneg_left hA0) (ne_zero_of_mem_hatDomains hB)
    fun h => ne_zero_of_mem_hatDomains hA (left_eq_add.mp (h.trans (add_comm A B)))
  rw [add_sub_cancel_right] at hmem
  refine ⟨⟨w, hmem⟩, ?_⟩
  rintro rfl
  -- Otherwise the two orders agree, and the second domain starts where it ends.
  obtain rfl : y = w := hN.right_eq_of_mem_hatDomains_of_le hmem.1 hA le_rfl
  obtain rfl : y = z := H.point_injective <| funext fun i => (h i).elim (hw' i) id
  rw [hN.hatDomains_self hσ] at hB
  exact hB

/-! ### The count -/

/-- The decompositions of a given domain into two successive counted domains are even in number. -/
private theorem card_eq_zero (hN : H.IsNice χ) (hσ : H.IsConnectedCrossingSign σ)
    (hα : ∀ r, ∃ w, H.SameAlphaComponent r (H.basepoint w))
    (hβ : ∀ r, ∃ w, H.SameBetaComponent r (H.basepoint w)) (D : Region → ℤ)
    {s : Finset (Region → ℤ)}
    (hs : ∀ E, E ∈ s ↔ ∃ y, E ∈ H.hatDomains χ x y ∧ D - E ∈ H.hatDomains χ y z) :
    (s.card : ZMod 2) = 0 := by
  by_cases h : ∃ y E, ∃ i, E ∈ H.hatDomains χ x y ∧ D - E ∈ H.hatDomains χ y z ∧
      H.point x i ≠ H.point y i ∧ H.point y i ≠ H.point z i
  · obtain ⟨y, A, i, hA, hB, hxy, hyz⟩ := h
    obtain ⟨E, hE, hpair⟩ := hN.exists_setOf_eq_pair hσ hα hβ hA hB hxy hyz
    classical
    have hsE : s = {A, E} := by
      ext E'
      rw [hs, Finset.mem_insert, Finset.mem_singleton]
      simpa using Set.ext_iff.mp hpair E'
    rw [hsE, Finset.card_pair hE.symm]
    exact CharTwo.two_eq_zero
  · push Not at h
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
    have key {E : Region → ℤ} (hE : E ∈ s) :
        (∃ w, D - E ∈ H.hatDomains χ x w ∧ E ∈ H.hatDomains χ w z) ∧ D - E ≠ E := by
      obtain ⟨y, hA, hB⟩ := (hs E).mp hE
      exact exists_mem_hatDomains_of_forall hN hσ hA hB fun i =>
        or_iff_not_imp_left.mpr (h y E i hA hB)
    refine Finset.sum_involution (fun E _ => D - E) (fun _ _ => CharTwo.add_self_eq_zero 1)
      (fun E hE _ => (key hE).2) (fun E hE => (hs _).mpr ?_) fun E _ => sub_sub_cancel D E
    rw [sub_sub_cancel]
    exact (key hE).1

/-- **The hat differential of a nice diagram squares to zero** (Ozsváth–Stipsicz–Szabó, Theorem
6.11), when every component of the complement of the `α`-curves, and of that of the `β`-curves,
contains a basepoint. No admissibility is assumed. The hypothesis `hσ` says that the regions without
basepoints have connected boundary, as disks do. -/
theorem IsNice.hatDifferential_comp_self (hN : H.IsNice χ) (hσ : H.IsConnectedCrossingSign σ)
    (hα : ∀ r, ∃ w, H.SameAlphaComponent r (H.basepoint w))
    (hβ : ∀ r, ∃ w, H.SameBetaComponent r (H.basepoint w)) :
    H.hatDifferential χ ∘ₗ H.hatDifferential χ = 0 := by
  classical
  refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring (Finsupp.ext fun z => ?_)
  let T (x y : H.Generator) : Finset (Region → ℤ) := (hN.finite_hatDomains x y).toFinset
  have hT {x y : H.Generator} {D : Region → ℤ} : D ∈ T x y ↔ D ∈ H.hatDomains χ x y :=
    Set.Finite.mem_toFinset _
  -- The coefficient counts the pairs of successive counted domains from `x` to `z`.
  let S : Finset (Σ _ : H.Generator, (Region → ℤ) × (Region → ℤ)) :=
    Finset.univ.sigma fun y => T x y ×ˢ T y z
  have hS : ((H.hatDifferential χ ∘ₗ H.hatDifferential χ) (Finsupp.single x 1)) z =
      (S.card : ZMod 2) := by
    rw [LinearMap.comp_apply, hatDifferential_apply, Finsupp.sum_fintype _ _ fun _ => zero_mul _,
      Finset.card_sigma, Nat.cast_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [hatDifferential_single_apply, one_mul, hatCoefficient_def, hatCoefficient_def,
      Finset.card_product, Nat.cast_mul, Set.ncard_eq_toFinset_card _ (hN.finite_hatDomains x y),
      Set.ncard_eq_toFinset_card _ (hN.finite_hatDomains y z)]
  rw [LinearMap.comp_apply, Finsupp.lsingle_apply, hS, LinearMap.zero_comp, LinearMap.zero_apply,
    zero_apply, Finset.card_eq_sum_card_image (fun t => t.2.1 + t.2.2), Nat.cast_sum]
  -- Group the pairs by their sums, and read off a decomposition from its first domain.
  refine Finset.sum_eq_zero fun D _ => ?_
  rw [← Finset.card_image_of_injOn (f := fun t => t.2.1)]
  · refine card_eq_zero (x := x) (z := z) hN hσ hα hβ D fun E => ?_
    simp only [S, Finset.mem_image, Finset.mem_filter, Finset.mem_sigma, Finset.mem_univ, true_and,
      Finset.mem_product, hT]
    constructor
    · rintro ⟨⟨y, A, B⟩, ⟨⟨hA, hB⟩, rfl⟩, rfl⟩
      exact ⟨y, hA, by rwa [add_sub_cancel_left]⟩
    · rintro ⟨y, hA, hB⟩
      exact ⟨⟨y, E, D - E⟩, ⟨⟨hA, hB⟩, add_sub_cancel E D⟩, rfl⟩
  · rintro ⟨y, A, B⟩ h₁ ⟨y', A', B'⟩ h₂ (rfl : A = A')
    simp only [S, Finset.coe_filter, Finset.mem_sigma, Finset.mem_univ, true_and,
      Finset.mem_product, hT, Set.mem_ofPred_eq] at h₁ h₂
    obtain rfl := hN.right_eq_of_mem_hatDomains_of_le h₁.1.1 h₂.1.1 le_rfl
    obtain rfl := add_left_cancel (h₁.2.trans h₂.2.symm)
    rfl

end HeegaardRegionSystem

end TauCeti
