/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.EulerCharacteristic
public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import Mathlib.Algebra.Homology.SingleHomology
public import Mathlib.Algebra.Homology.Additive
public import Mathlib.Algebra.Homology.HomotopyCategory
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.Data.Int.Interval
import Mathlib.Algebra.Order.Interval.Finset.SuccPred
import Mathlib.Order.SuccPred.Int
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.Category.ModuleCat.Finrank

/-!
# Truncated homology Euler characteristics and semicharacteristics

For a cochain complex `K` of modules indexed by `ℤ` and a cutoff `m : ℤ`,
`CochainComplex.homologyEulerCharLE K m` is the alternating sum of the cohomology dimensions in
degrees at most `m`,
$$\chi_{\le m}(K) = \sum_{q \le m} (-1)^q \dim H^q(K).$$
It is the homology Euler characteristic of the canonical truncation `K.truncLE m`.

For a Poincaré complex of dimension `2m + 1` the value at the cutoff `m` is the
*semicharacteristic* `χ½`: the full Euler characteristic of an odd-dimensional Poincaré complex
vanishes, and `χ½` is the invariant that remains. For a local system on a closed three-manifold,
whose cochains are concentrated in degrees `0` to `3`, it is `dim H⁰ - dim H¹`
(`CochainComplex.homologyEulerCharLE_one`). The semicharacteristic enters the normalization
`(-1) ^ (χ½ / 2)` of Reidemeister torsion modulo squares (Abdurrahman–Venkatesh).

Like Mathlib's `HomologicalComplex.homologyEulerChar`, the definition is a `finsum`, so it takes the
junk value `0` when infinitely many cohomology modules of degree at most `m` have nonzero finrank.
For a complex that is cohomologically bounded below (`CochainComplex.IsGE`) it is an honest finite
sum over any interval from a lower bound to the cutoff.

## Main definitions

* `CochainComplex.homologyEulerCharLE`: the truncated homology Euler characteristic `χ≤m`.

## Main results

* `CochainComplex.homologyEulerCharLE_eq_sum_Icc`: `χ≤m` is the finite sum over `[a, m]` when the
  cohomology vanishes below `a`.
* `CochainComplex.homologyEulerCharLE_eq_of_quasiIso`: quasi-isomorphic complexes have the same
  value at every cutoff.
* `CochainComplex.homologyEulerCharLE_biprod`: additivity on direct sums of complexes whose
  cohomology is finitely generated and bounded below.
* `CochainComplex.homologyEulerCharLE_shift`: `χ≤m(K⟦a⟧) = (-1) ^ a χ≤(m + a)(K)`.
* `CochainComplex.homologyEulerCharLE_eq_homologyEulerChar_truncLE`: `χ≤m(K)` is the homology
  Euler characteristic of `K.truncLE m`.
* `CochainComplex.homologyEulerCharLE_one`: for a complex with no cohomology in negative degrees,
  `χ≤1 = dim H⁰ - dim H¹`.

## References

* A. Abdurrahman, A. Venkatesh, *Symplectic L-functions and symplectic Reidemeister torsion
  (mod squares)*, arXiv:2303.13436v1, Appendix A.6, (A.10).
-/

public section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace CochainComplex

variable {R : Type u} [Ring R]

/-- The truncated homology Euler characteristic `χ≤m(K) = ∑_{q ≤ m} (-1) ^ q dim H^q(K)` of a
cochain complex of modules. For a Poincaré complex of dimension `2m + 1` this is its
semicharacteristic. It is a `finsum`, with junk value `0` when infinitely many of the summands are
nonzero. -/
noncomputable def homologyEulerCharLE (K : CochainComplex (ModuleCat.{v} R) ℤ) (m : ℤ) : ℤ :=
  ∑ᶠ q ∈ Set.Iic m, (q.negOnePow : ℤ) * Module.finrank R (K.homology q)

variable (K L : CochainComplex (ModuleCat.{v} R) ℤ)

/-- Unfolding `CochainComplex.homologyEulerCharLE` into its defining `finsum`. -/
lemma homologyEulerCharLE_def (m : ℤ) :
    K.homologyEulerCharLE m =
      ∑ᶠ q ∈ Set.Iic m, (q.negOnePow : ℤ) * Module.finrank R (K.homology q) := (rfl)

/-- If the cohomology of `K` has finrank zero in every degree below `a`, then `χ≤m(K)` is the
finite alternating sum over the degrees from `a` to `m`. In particular the sum does not depend on
the lower bound `a` used to compute it. -/
theorem homologyEulerCharLE_eq_sum_Icc_of_finrank_eq_zero (a m : ℤ)
    (h : ∀ q < a, Module.finrank R (K.homology q) = 0) :
    K.homologyEulerCharLE m =
      ∑ q ∈ Finset.Icc a m, (q.negOnePow : ℤ) * Module.finrank R (K.homology q) := by
  refine finsum_mem_eq_sum_of_subset _ (fun q ⟨hqm, hq⟩ ↦ ?_) (fun q hq ↦ ?_)
  · simp only [Set.mem_Iic] at hqm
    simp only [Finset.coe_Icc, Set.mem_Icc, hqm, and_true]
    by_contra! hqa
    exact hq (by simp [h q hqa])
  · simp only [Finset.coe_Icc, Set.mem_Icc] at hq
    exact hq.2

/-- Complexes whose cohomology agrees in degrees at most `m`, through a morphism that is a
quasi-isomorphism in those degrees, have the same `χ≤m`. -/
theorem homologyEulerCharLE_eq_of_quasiIsoAt {K L : CochainComplex (ModuleCat.{v} R) ℤ}
    (φ : K ⟶ L) (m : ℤ) (hφ : ∀ q ≤ m, QuasiIsoAt φ q) :
    K.homologyEulerCharLE m = L.homologyEulerCharLE m :=
  finsum_mem_congr rfl fun q hq ↦ by
    have := hφ q hq
    rw [(isoOfQuasiIsoAt φ q).toLinearEquiv.finrank_eq]

/-- Quasi-isomorphic complexes have the same truncated homology Euler characteristic at every
cutoff. -/
theorem homologyEulerCharLE_eq_of_quasiIso {K L : CochainComplex (ModuleCat.{v} R) ℤ}
    (φ : K ⟶ L) [QuasiIso φ] (m : ℤ) :
    K.homologyEulerCharLE m = L.homologyEulerCharLE m :=
  homologyEulerCharLE_eq_of_quasiIsoAt φ m fun _ _ ↦ inferInstance

/-- Shifting multiplies the truncated homology Euler characteristic by `(-1) ^ a` and moves the
cutoff: `χ≤m(K⟦a⟧) = (-1) ^ a χ≤(m + a)(K)`. -/
@[simp]
theorem homologyEulerCharLE_shift (a m : ℤ) :
    (K⟦a⟧).homologyEulerCharLE m = a.negOnePow * K.homologyEulerCharLE (m + a) := by
  rw [homologyEulerCharLE_def, homologyEulerCharLE_def, mul_finsum_mem]
  refine finsum_mem_eq_of_bijOn (· + a) ⟨fun q hq ↦ ?_, (add_left_injective a).injOn,
    fun q hq ↦ ⟨q - a, ?_, by simp⟩⟩ fun q _ ↦ ?_
  · simp only [Set.mem_Iic] at hq ⊢
    lia
  · simp only [Set.mem_Iic] at hq ⊢
    lia
  · -- The homology of `K⟦a⟧` in degree `q` is that of `K` in degree `q + a`.
    have e : (K⟦a⟧).homology q ≅ K.homology (q + a) :=
      (ShiftSequence.shiftIso (ModuleCat.{v} R) a q (q + a) (add_comm a q)).app K
    have ha : (a.negOnePow : ℤ) * a.negOnePow = 1 := by
      rw [← Units.val_mul, ← Int.negOnePow_add, ← two_mul, Int.negOnePow_two_mul, Units.val_one]
    rw [e.toLinearEquiv.finrank_eq, Int.negOnePow_add, Units.val_mul]
    linear_combination (-(q.negOnePow : ℤ) * Module.finrank R (K.homology (q + a))) * ha

section Nontrivial

variable [Nontrivial R]

/-- If `K` has no cohomology below degree `a`, then `χ≤m(K)` is the finite alternating sum over the
degrees from `a` to `m`. -/
theorem homologyEulerCharLE_eq_sum_Icc (a m : ℤ) [K.IsGE a] :
    K.homologyEulerCharLE m =
      ∑ q ∈ Finset.Icc a m, (q.negOnePow : ℤ) * Module.finrank R (K.homology q) :=
  K.homologyEulerCharLE_eq_sum_Icc_of_finrank_eq_zero a m fun q hq ↦
    ModuleCat.finrank_eq_zero_of_isZero (K.isZero_of_isGE a q hq)

/-- `χ≤m(K)` vanishes when `K` has no cohomology in degrees at most `m`. -/
theorem homologyEulerCharLE_eq_zero_of_isGE (a m : ℤ) (hm : m < a) [K.IsGE a] :
    K.homologyEulerCharLE m = 0 := by
  rw [K.homologyEulerCharLE_eq_sum_Icc a m, Finset.Icc_eq_empty_of_lt hm, Finset.sum_empty]

/-- When `K` has no cohomology above degree `m`, `χ≤m(K)` is the full homology Euler
characteristic of `K`. -/
theorem homologyEulerCharLE_eq_homologyEulerChar (m : ℤ) [K.IsLE m] :
    K.homologyEulerCharLE m = K.homologyEulerChar := by
  rw [homologyEulerCharLE_def, HomologicalComplex.homologyEulerChar, GradedObject.eulerChar]
  refine (finsum_mem_inter_support_eq' _ _ Set.univ fun q hq ↦ ?_).trans (finsum_mem_univ _)
  simp only [Set.mem_Iic, Set.mem_univ, iff_true]
  by_contra! hmq
  exact hq (by simp [ModuleCat.finrank_eq_zero_of_isZero (K.isZero_of_isLE m q hmq)])

/-- `χ≤m(K)` is the homology Euler characteristic of the canonical truncation `K.truncLE m`. -/
theorem homologyEulerCharLE_eq_homologyEulerChar_truncLE (m : ℤ) :
    K.homologyEulerCharLE m = (K.truncLE m).homologyEulerChar := by
  rw [← (K.truncLE m).homologyEulerCharLE_eq_homologyEulerChar m,
    homologyEulerCharLE_eq_of_quasiIsoAt (K.ιTruncLE m) m (K.quasiIsoAt_ιTruncLE m)]

/-- Adding the next degree: `χ≤(m + 1)(K) = χ≤m(K) + (-1) ^ (m + 1) dim H^(m + 1)(K)` when the
cohomology of `K` is bounded below. -/
theorem homologyEulerCharLE_add_one (a m : ℤ) [K.IsGE a] :
    K.homologyEulerCharLE (m + 1) =
      K.homologyEulerCharLE m +
        ((m + 1).negOnePow : ℤ) * Module.finrank R (K.homology (m + 1)) := by
  rcases lt_or_ge (m + 1) a with h | h
  · rw [K.homologyEulerCharLE_eq_zero_of_isGE a _ h,
      K.homologyEulerCharLE_eq_zero_of_isGE a m (by lia),
      ModuleCat.finrank_eq_zero_of_isZero (K.isZero_of_isGE a (m + 1) h)]
    simp
  · rw [K.homologyEulerCharLE_eq_sum_Icc a, K.homologyEulerCharLE_eq_sum_Icc a,
      ← Finset.insert_Icc_right_eq_Icc_add_one h, Finset.sum_insert (by simp), add_comm]

/-- For a complex with no cohomology in negative degrees, such as the cochains of a space,
`χ≤1 = dim H⁰ - dim H¹`. This is the semicharacteristic of a three-dimensional Poincaré complex. -/
theorem homologyEulerCharLE_one [K.IsGE 0] :
    K.homologyEulerCharLE 1 =
      Module.finrank R (K.homology 0) - Module.finrank R (K.homology 1) := by
  have h₁ := K.homologyEulerCharLE_add_one 0 0
  have h₀ := K.homologyEulerCharLE_add_one 0 (-1)
  rw [K.homologyEulerCharLE_eq_zero_of_isGE 0 (-1) (by lia)] at h₀
  rw [show (-1 : ℤ) + 1 = 0 by norm_num] at h₀
  rw [zero_add] at h₁
  rw [h₁, h₀]
  simp [sub_eq_add_neg]

/-- The truncated homology Euler characteristic of a module placed in degree `n`. -/
@[simp]
theorem homologyEulerCharLE_single (M : ModuleCat.{v} R) (n m : ℤ) :
    ((singleFunctor (ModuleCat.{v} R) n).obj M).homologyEulerCharLE m =
      if n ≤ m then (n.negOnePow : ℤ) * Module.finrank R M else 0 := by
  have h₀ (q : ℤ) (hq : q ≠ n) :
      Module.finrank R (((singleFunctor (ModuleCat.{v} R) n).obj M).homology q) = 0 :=
    ModuleCat.finrank_eq_zero_of_isZero (HomologicalComplex.isZero_single_obj_homology _ n M q hq)
  rw [homologyEulerCharLE_eq_sum_Icc_of_finrank_eq_zero _ n m fun q hq ↦ h₀ q hq.ne]
  split_ifs with hnm
  · rw [Finset.sum_eq_single_of_mem n (by simp [hnm]) fun q _ hq ↦ by simp [h₀ q hq],
      (HomologicalComplex.singleObjHomologySelfIso _ n M).toLinearEquiv.finrank_eq]
  · rw [Finset.Icc_eq_empty_of_lt (not_le.mp hnm), Finset.sum_empty]

/-- The finitely many degrees at most `m` in which a complex that is cohomologically bounded below
contributes to `χ≤m`. -/
private lemma finite_Iic_inter_support (a m : ℤ) [K.IsGE a] :
    (Set.Iic m ∩ Function.support fun q ↦
      (q.negOnePow : ℤ) * Module.finrank R (K.homology q)).Finite :=
  (Set.finite_Icc a m).subset fun q ⟨hqm, hq⟩ ↦ ⟨by
    by_contra! hqa
    simp [ModuleCat.finrank_eq_zero_of_isZero (K.isZero_of_isGE a q hqa)] at hq, hqm⟩

end Nontrivial

/-- The truncated homology Euler characteristic is additive on direct sums of complexes whose
cohomology is bounded below and finitely generated in degrees at most `m`. -/
theorem homologyEulerCharLE_biprod [StrongRankCondition R] [HasRankNullity.{v} R] (a b m : ℤ)
    [K.IsGE a] [L.IsGE b] (hK : ∀ q ≤ m, Module.Finite R (K.homology q))
    (hL : ∀ q ≤ m, Module.Finite R (L.homology q)) :
    (K ⊞ L).homologyEulerCharLE m = K.homologyEulerCharLE m + L.homologyEulerCharLE m := by
  rw [homologyEulerCharLE_def, homologyEulerCharLE_def, homologyEulerCharLE_def,
    ← finsum_mem_add_distrib' (K.finite_Iic_inter_support a m) (L.finite_Iic_inter_support b m)]
  refine finsum_mem_congr rfl fun q hq ↦ ?_
  have := hK q hq
  have := hL q hq
  -- Homology is an additive functor, so it preserves the biproduct `K ⊞ L`.
  have := preservesBinaryBiproduct_of_preservesBiproduct
    (HomologicalComplex.homologyFunctor (ModuleCat.{v} R) (ComplexShape.up ℤ) q) K L
  have e : (K ⊞ L).homology q ≅ K.homology q ⊞ L.homology q :=
    (HomologicalComplex.homologyFunctor (ModuleCat.{v} R) (ComplexShape.up ℤ) q).mapBiprod K L
  rw [e.toLinearEquiv.finrank_eq,
    ModuleCat.finrank_biprod_of_hasRankNullity, Nat.cast_add, mul_add]

end CochainComplex
