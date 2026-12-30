/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Cartan.Composition
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.Basic
import TauCeti.Algebra.BigOperators.WithZero
import TauCeti.Algebra.Order.BigOperators.Majorization.SubsetSum
import TauCeti.LinearAlgebra.Matrix.Charpoly.Compound
import TauCeti.LinearAlgebra.Matrix.CornerMinor
import TauCeti.LinearAlgebra.Matrix.Determinant.Valuation
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.ValuationSubring
import TauCeti.LinearAlgebra.Matrix.Valuation.DiscreteValuationRing
import TauCeti.Order.Fin.Basic
import TauCeti.RingTheory.DiscreteValuationRing.Valuation

/-!
# Cartan exponents of an upper triangular matrix

Let `R` be a discrete valuation ring with fraction field `K` and uniformizer `ϖ`. This file compares
the Cartan exponents of an upper triangular matrix in `GL_n(K)` with the orders of its diagonal
entries, that is, the Cartan decomposition with the Iwasawa decomposition. The sum of the smallest
`k` Cartan exponents is the minimum order of vanishing of the size-`k` minors
(`Matrix.GeneralLinearGroup.forall_valuation_compound_le_iff`), and the results follow by choosing
suitable minors.

## Main results

* `Matrix.GeneralLinearGroup.majorizes_cartanExponents_of_isUpperTriangular`: the orders of the
  diagonal entries of an upper triangular matrix are majorized by its Cartan exponents.
* `Matrix.GeneralLinearGroup.valuation_apply_le_of_isUpperTriangular`: if the first `i` diagonal
  entries have the `i` smallest Cartan exponents as orders, in increasing order, then every entry of
  row `i` (counted from `0`) has order at least the next Cartan exponent.
* `Matrix.GeneralLinearGroup.majorizes_cartanExponents_diagGL_zpow_mul`: for `u` upper
  unitriangular, the Cartan exponents of `ϖ ^ a * u` majorize `a`.
* `Matrix.GeneralLinearGroup.cartanExponents_diagGL_zpow_mul_eq_iff`: for `u` upper unitriangular
  and increasing `a`, the Cartan exponents of `ϖ ^ a * u` are `a` exactly when `u` is integral.

The last two are the facts behind the triangularity of the Satake transform.

## References

* F. Bruhat and J. Tits, *Groupes réductifs sur un corps local I*, Publ. Math. IHÉS 41 (1972), §4.4.
-/

public section

open TauCeti Matrix Finset IsDedekindDomain.HeightOneSpectrum
open scoped WithZero

namespace Matrix.GeneralLinearGroup

variable {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Field K] [Algebra R K] [IsFractionRing R K] {n : ℕ}

/-- **Diagonal minors bound the Cartan exponents.** If `g` is upper triangular and its diagonal
entries at the indices `i` of a set `s` have orders `a i`, then the sum of the `#s` smallest Cartan
exponents of `g` is at most `∑ i ∈ s, a i`. -/
theorem prefixSum_cartanExponents_le_sum_of_isUpperTriangular {g : GL (Fin n) K}
    (hg : (g : Matrix (Fin n) (Fin n) K).IsUpperTriangular) {a : Fin n → ℤ}
    {s : Finset (Fin n)} (ha : ∀ i ∈ s,
      (IsDiscreteValuationRing.maximalIdeal R).valuation K (g i i) = WithZero.exp (-a i)) :
    prefixSum #s (g.cartanExponents R) ≤ ∑ i ∈ s, a i := by
  have h := (forall_valuation_compound_le_iff (R := R) g (by simpa using s.card_le_univ) _).2
    le_rfl ⟨s, rfl⟩ ⟨s, rfl⟩
  simpa only [hg.compound_apply_self, map_prod, prod_congr rfl ha, ← WithZero.exp_sum,
    sum_neg_distrib, WithZero.exp_le_exp, neg_le_neg_iff] using h

/-- The orders of the diagonal entries of an upper triangular matrix are majorized by its Cartan
exponents. This is the inequality between the Iwasawa and the Cartan decomposition of the general
linear group. -/
theorem majorizes_cartanExponents_of_isUpperTriangular {g : GL (Fin n) K}
    (hg : (g : Matrix (Fin n) (Fin n) K).IsUpperTriangular) {a : Fin n → ℤ}
    (ha : ∀ i, (IsDiscreteValuationRing.maximalIdeal R).valuation K (g i i) =
      WithZero.exp (-a i)) :
    Majorizes a (g.cartanExponents R) := by
  refine majorizes_iff_forall_exists_sum_le.2 ⟨?_, fun s ↦ ⟨univ.filter fun i : Fin n ↦ i.val < #s,
    Fin.card_filter_val_lt.trans (min_eq_right (by simpa using s.card_le_univ)), ?_⟩⟩
  · simpa [Matrix.valuation_det_of_isUpperTriangular _ hg, ha, ← WithZero.exp_sum] using
      valuation_det_eq_exp_neg_sum_cartanExponents (R := R) g
  · simpa only [prefixSum_def] using
      prefixSum_cartanExponents_le_sum_of_isUpperTriangular hg fun i _ ↦ ha i

/-- Let `g` be upper triangular. If the diagonal entries of `g` in the rows before the `i`-th have
orders equal to the Cartan exponents of `g` at the same indices, then every entry of the `i`-th row
of `g` has order at least the `i`-th Cartan exponent. -/
theorem valuation_apply_le_of_isUpperTriangular {g : GL (Fin n) K}
    (hg : (g : Matrix (Fin n) (Fin n) K).IsUpperTriangular) {i : Fin n}
    (ha : ∀ k < i, (IsDiscreteValuationRing.maximalIdeal R).valuation K (g k k) =
      WithZero.exp (-g.cartanExponents R k)) (j : Fin n) :
    (IsDiscreteValuationRing.maximalIdeal R).valuation K (g i j) ≤
      WithZero.exp (-g.cartanExponents R i) := by
  obtain hji | hij := lt_or_ge j i
  · rw [hg hji, map_zero]
    exact zero_le
  -- The rows `0, …, i` and the columns `0, …, i - 1, j` give a triangular minor.
  let c : Fin i ↪o Fin n := Fin.castLEOrderEmb i.isLt.le
  have hc (l : Fin i) : c l < i := l.isLt
  let e : Fin (i + 1) ↪o Fin n :=
    OrderEmbedding.ofStrictMono (Fin.snoc c i) (Fin.strictMono_snoc c.strictMono hc)
  let f : Fin (i + 1) ↪o Fin n :=
    OrderEmbedding.ofStrictMono (Fin.snoc c j)
      (Fin.strictMono_snoc c.strictMono fun l ↦ (hc l).trans_le hij)
  have h := (forall_valuation_compound_le_iff (R := R) g i.isLt _).2 le_rfl
    (Set.powersetCard.ofFinEmbEquiv e) (Set.powersetCard.ofFinEmbEquiv f)
  -- The row `i` vanishes in the columns `0, …, i - 1`, so only the corner entry contributes.
  have hminor : (g.val.submatrix e f).det = g i j * (g.val.submatrix c c).det := by
    simpa [e, f, fun l ↦ hg (hc l)] using Matrix.det_submatrix_snoc_snoc g.val c c i j
  have hlead : (IsDiscreteValuationRing.maximalIdeal R).valuation K (g.val.submatrix c c).det =
      WithZero.exp (-prefixSum i (g.cartanExponents R)) := by
    rw [Matrix.valuation_det_of_isUpperTriangular _ (hg.submatrix_of_strictMono c.strictMono),
      prefixSum_eq_sum_castLE i.isLt.le]
    simp only [submatrix_apply, fun l ↦ ha (c l) (hc l)]
    simp [c, ← WithZero.exp_sum]
  simp only [Matrix.compound_apply, Equiv.symm_apply_apply] at h
  rw [hminor, map_mul, hlead, prefixSum_succ i.isLt, neg_add_rev, WithZero.exp_add] at h
  exact le_of_mul_le_mul_right h (pos_iff_ne_zero.2 WithZero.exp_ne_zero)

section Unitriangular

variable {ϖ : R} {π : Kˣ} {u : GL (Fin n) K}

/-- For a uniformizer `ϖ` and `u` upper unitriangular, the exponents `a` are majorized by the Cartan
exponents of `ϖ ^ a * u`: if `ϖ ^ a N(K)` meets `GL_n(R) ϖ ^ b GL_n(R)`, then `a` is majorized by
`b`. -/
theorem majorizes_cartanExponents_diagGL_zpow_mul (hϖ : Irreducible ϖ)
    (hπ : algebraMap R K ϖ = π) (a : Fin n → ℤ) (hu : u ∈ upperUnitriangularGroup (Fin n) K) :
    Majorizes a ((GeneralLinearGroup.diagonal (fun i ↦ π ^ a i) * u).cartanExponents R) :=
  majorizes_cartanExponents_of_isUpperTriangular
    (UpperTriangularGroup.mem_iff.1 (mul_mem (diagGL_mem_upperTriangularGroup _)
      (UpperTriangularGroup.upperUnitriangularGroup_le_upperTriangularGroup hu))) fun i ↦
      valuation_diagGL_zpow_mul_apply_self hϖ hπ a (UpperUnitriangularGroup.apply_diag ⟨u, hu⟩ i)

/-- For a uniformizer `ϖ`, increasing exponents `a` and `u` upper unitriangular, the Cartan
exponents of `ϖ ^ a * u` are `a` exactly when `u` is integral:
`ϖ ^ a N(K) ∩ GL_n(R) ϖ ^ a GL_n(R) = ϖ ^ a N(R)`. -/
theorem cartanExponents_diagGL_zpow_mul_eq_iff (hϖ : Irreducible ϖ)
    (hπ : algebraMap R K ϖ = π) {a : Fin n → ℤ} (ha : Monotone a)
    (hu : u ∈ upperUnitriangularGroup (Fin n) K) :
    (GeneralLinearGroup.diagonal (fun i ↦ π ^ a i) * u).cartanExponents R = a ↔
      u ∈ (map (n := Fin n) (algebraMap R K)).range := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hint (i j : Fin n) :
        (IsDiscreteValuationRing.maximalIdeal R).valuation K (u i j) ≤ 1 := by
      have := valuation_apply_le_of_isUpperTriangular
        (UpperTriangularGroup.mem_iff.1 (mul_mem (diagGL_mem_upperTriangularGroup _)
          (UpperTriangularGroup.upperUnitriangularGroup_le_upperTriangularGroup hu)))
        (fun k _ ↦ by rw [h, valuation_diagGL_zpow_mul_apply_self hϖ hπ a
          (UpperUnitriangularGroup.apply_diag ⟨u, hu⟩ k)]) (i := i) j
      rw [h, valuation_diagGL_zpow_mul_apply hϖ hπ] at this
      exact le_of_mul_le_mul_left (this.trans_eq (mul_one _).symm)
        (pos_iff_ne_zero.2 WithZero.exp_ne_zero)
    exact (IsDiscreteValuationRing.integers_valuation_maximalIdeal K).mem_range_map_algebraMap_iff.2
      ⟨hint, by rw [(UpperUnitriangularGroup.mem_iff.1 hu).det_eq_one, map_one]⟩
  · rintro ⟨x, rfl⟩
    rw [cartanExponents_mul_map_right, cartanExponents_diagGL_zpow hϖ hπ ha]

end Unitriangular

end Matrix.GeneralLinearGroup
