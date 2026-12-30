/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tiling.Lozenge.Torus.Boltzmann
public import TauCeti.Combinatorics.Tiling.Lozenge.Torus.PartitionFunction
import Mathlib.Algebra.BigOperators.Field

/-!
# Correlations of torus tilings from the four Kasteleyn matrices

Let `ℓ₁, …, ℓ_k` be pairwise distinct lozenges of the `n₁ × n₂` torus, given by plane edges `e i`
that are pairwise distinct modulo `L = n₁ℤ × n₂ℤ`. The lozenge of `e i` joins the white face at the
class `u i` of `(e i).whiteFace` to the black face at the class `v i` of `(e i).blackFace`, and its
signed weight in the twisted Kasteleyn matrix `K_{ab}` is
`κ_{ab}(ℓ_i) = torusTwist a b (u i) (e i).k * w (e i)`. For an `L`-periodic nonnegative weight `w`
the Boltzmann probability that all the lozenges occur in a torus tiling is

`(2Z)⁻¹ ∑_{ab} ε_{ab} (∏ i, κ_{ab}(ℓ_i)) c_{ab}`,

with `Z` the torus partition function, `ε_{ab}` the signs `torusDetSign n₁ n₂ a b` and `c_{ab}` the
restricted Leibniz sum `Matrix.restrictedLeibnizSum` of `K_{ab}` at the rows `u i` and the columns
`v i`. This is a signed complementary minor of `K_{ab}`, and `0` when two of the lozenges share a
white or a black face. When `det K_{ab} ≠ 0` it is `det K_{ab} * det [K_{ab}⁻¹ (v i) (u j)]`.

The complementary minors are needed because `K_{ab}` can be singular, as `K₀₀` is for uniform
weights on the `3 × 3` torus, while the probability involves all four of them. The signed weights
`κ_{ab}(ℓ_i)` are needed because on a torus with `n₁ = 1` or `n₂ = 1` several lozenges join the same
two faces and the entry of `K_{ab}` is the sum of their signed weights.

Half of the sum over `a, b` is the total weight of the torus tilings through the lozenges
(`TauCeti.sum_isTorusTiling_forall_mem_eq`).

## Main statements

* `TauCeti.torusBoltzmannMeasure_real_setOf_forall_eq`: **torus correlations**, the probability that
  prescribed lozenges occur.
* `TauCeti.torusBoltzmannMeasure_real_setOf_forall_eq_sum_det_inv`: **torus correlations from the
  inverse Kasteleyn matrices**, when all four determinants are nonzero.
* `TauCeti.torusBoltzmannMeasure_real_setOf_forall_eq_sum_det_inv_of_mem_torusDomain`: the same for
  edges of the fundamental domain that do not cross its seams, without twist signs.

## References

* V. Gorin, *Lectures on random lozenge tilings*, Cambridge Stud. Adv. Math. 193 (2021),
  Theorem 4.10.
* R. Kenyon, *Local statistics of lattice dimers*, Ann. Inst. H. Poincaré Probab. Statist. 33
  (1997), Lemma 8.
* R. Kenyon, A. Okounkov, S. Sheffield, *Dimers and amoebae*, Ann. of Math. 163 (2006),
  Theorem 4.2.
-/

public section

open MeasureTheory

namespace TauCeti

variable {n₁ n₂ : ℕ} [NeZero n₁] [NeZero n₂] {ι : Type*} [Fintype ι] {w : TriEdge → ℝ}

/-- **Torus correlations.** For an `L`-periodic nonnegative weight `w` and edges `e i` pairwise
distinct modulo `L`, the Boltzmann probability that a random torus tiling contains every `e i` is
`(2Z)⁻¹ ∑_{ab} ε_{ab} (∏ i, κ_{ab}(e i)) c_{ab}`: here `Z` is the torus partition function,
`κ_{ab}(e i)` is the signed weight of `e i` in `K_{ab}`, and `c_{ab}` is the restricted Leibniz sum
of `K_{ab}` at the classes of the white faces and of the black faces of the edges, which is `0` when
two of the edges share a face modulo `L`. No determinant has to be nonzero. For `Z = 0`, when the
Boltzmann measure is `0`, both sides are `0`. -/
theorem torusBoltzmannMeasure_real_setOf_forall_eq
    (hw : ∀ (m₁ m₂ : ℤ) (e : TriEdge), w ((m₁ * n₁, m₂ * n₂) +ᵥ e) = w e) (hw₀ : ∀ e, 0 ≤ w e)
    (e : ι → TriEdge)
    (he : Function.Injective fun i => (torusIndex n₁ n₂ (e i).whiteFace.v, (e i).k)) :
    (torusBoltzmannMeasure n₁ n₂ w).real {ω | ∀ i, ω (e i) = true} =
      (∑ a, ∑ b, torusDetSign n₁ n₂ a b *
        ((∏ i, torusTwist a b (torusIndex n₁ n₂ (e i).whiteFace.v) (e i).k * w (e i)) *
          (twistedKasteleyn n₁ n₂ w a b).restrictedLeibnizSum
            (fun i => torusIndex n₁ n₂ (e i).whiteFace.v)
            (fun i => torusIndex n₁ n₂ (e i).blackFace.v))) /
        (2 * torusPartitionFunction n₁ n₂ w) := by
  classical
  rw [← div_div, ← sum_isTorusTiling_forall_mem_eq hw e he, torusBoltzmannMeasure_real_apply hw₀,
    sum_filter_toFinset_eq_sum_filter_setOf_eq_true]
  congr 1
  refine Finset.sum_congr (by ext ω; simp) fun ω _ => ?_
  rw [torusTilingWeight_def, ← finprod_mem_inter_torusDomain_eq_prod]

/-- **Torus correlations from the inverse Kasteleyn matrices.** When the four determinants
`det K_{ab}` are nonzero, the probability in
`TauCeti.torusBoltzmannMeasure_real_setOf_forall_eq` is the combination of the four products
`(∏ i, κ_{ab}(e i)) * det [K_{ab}⁻¹ (v i) (u j)]`, with `u i` and `v i` the classes of the white
face and of the black face of `e i`, with the coefficients `ε_{ab} det K_{ab} / (2Z)`. These
coefficients sum to `1` (`TauCeti.sum_torusDetSign_mul_det_div_eq_one`) and are at most `1/2` in
absolute value (`TauCeti.abs_torusDetSign_mul_det_div_le`). -/
theorem torusBoltzmannMeasure_real_setOf_forall_eq_sum_det_inv [DecidableEq ι]
    (hw : ∀ (m₁ m₂ : ℤ) (e : TriEdge), w ((m₁ * n₁, m₂ * n₂) +ᵥ e) = w e) (hw₀ : ∀ e, 0 ≤ w e)
    (hdet : ∀ a b, (twistedKasteleyn n₁ n₂ w a b).det ≠ 0) (e : ι → TriEdge)
    (he : Function.Injective fun i => (torusIndex n₁ n₂ (e i).whiteFace.v, (e i).k)) :
    (torusBoltzmannMeasure n₁ n₂ w).real {ω | ∀ i, ω (e i) = true} =
      ∑ a, ∑ b, torusDetSign n₁ n₂ a b * (twistedKasteleyn n₁ n₂ w a b).det /
          (2 * torusPartitionFunction n₁ n₂ w) *
        ((∏ i, torusTwist a b (torusIndex n₁ n₂ (e i).whiteFace.v) (e i).k * w (e i)) *
          ((twistedKasteleyn n₁ n₂ w a b)⁻¹.submatrix
            (fun i => torusIndex n₁ n₂ (e i).blackFace.v)
            (fun i => torusIndex n₁ n₂ (e i).whiteFace.v)).det) := by
  rw [torusBoltzmannMeasure_real_setOf_forall_eq hw hw₀ e he]
  simp_rw [Finset.sum_div, Matrix.restrictedLeibnizSum_eq_det_mul_det_submatrix_nonsing_inv _
    (isUnit_iff_ne_zero.2 (hdet _ _))]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

/-- **Torus correlations off the seams.** Let the white faces of the pairwise distinct edges `e i`
lie in the fundamental domain, outside its first row for the edges of direction `0` and outside its
last column for those of direction `1`. Then the lozenges cross no seam and no twist sign enters
`TauCeti.torusBoltzmannMeasure_real_setOf_forall_eq_sum_det_inv`: the products `∏ i, κ_{ab}(e i)`
are all equal to `∏ i, w (e i)`. -/
theorem torusBoltzmannMeasure_real_setOf_forall_eq_sum_det_inv_of_mem_torusDomain [DecidableEq ι]
    (hw : ∀ (m₁ m₂ : ℤ) (e : TriEdge), w ((m₁ * n₁, m₂ * n₂) +ᵥ e) = w e) (hw₀ : ∀ e, 0 ≤ w e)
    (hdet : ∀ a b, (twistedKasteleyn n₁ n₂ w a b).det ≠ 0) {e : ι → TriEdge}
    (he : Function.Injective e) (hdom : ∀ i, (e i).whiteFace.v ∈ torusDomain n₁ n₂)
    (hrow : ∀ i, (e i).k = 0 → (e i).whiteFace.v.2 ≠ 0)
    (hcol : ∀ i, (e i).k = 1 → (e i).whiteFace.v.1 + 1 ≠ n₁) :
    (torusBoltzmannMeasure n₁ n₂ w).real {ω | ∀ i, ω (e i) = true} =
      ∑ a, ∑ b, torusDetSign n₁ n₂ a b * (twistedKasteleyn n₁ n₂ w a b).det /
          (2 * torusPartitionFunction n₁ n₂ w) *
        ((∏ i, w (e i)) * ((twistedKasteleyn n₁ n₂ w a b)⁻¹.submatrix
          (fun i => torusIndex n₁ n₂ (e i).blackFace.v)
          (fun i => torusIndex n₁ n₂ (e i).whiteFace.v)).det) := by
  have hinj : Function.Injective fun i => (torusIndex n₁ n₂ (e i).whiteFace.v, (e i).k) :=
    fun i j hij => by
      obtain ⟨hv, hk⟩ := Prod.mk.inj hij
      have hv' := congrArg torusPoint hv
      rw [torusPoint_torusIndex_of_mem (hdom i), torusPoint_torusIndex_of_mem (hdom j)] at hv'
      exact he (TriEdge.eq_of_whiteFace_v_eq_of_k_eq hv' hk)
  have htw (a b : Fin 2) (i : ι) :
      torusTwist a b (torusIndex n₁ n₂ (e i).whiteFace.v) (e i).k = 1 := by
    have h := torusPoint_torusIndex_of_mem (hdom i)
    rw [torusPoint_def, Prod.ext_iff] at h
    dsimp only at h
    have h₁ := hrow i
    have h₂ := hcol i
    exact torusTwist_eq_one a b (by omega) (by omega)
  simp only [torusBoltzmannMeasure_real_setOf_forall_eq_sum_det_inv hw hw₀ hdet e hinj, htw,
    one_mul]

end TauCeti
