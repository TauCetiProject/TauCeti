/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tiling.Lozenge.Torus.Boltzmann
public import TauCeti.Combinatorics.Tiling.Lozenge.Torus.PartitionFunction
public import TauCeti.LinearAlgebra.Matrix.Determinant.RestrictedLeibniz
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

## Main statements

* `TauCeti.prod_mul_restrictedLeibnizSum_twistedKasteleyn`: the terms of the torus tilings through
  prescribed lozenges in the Leibniz expansion of `det K_{ab}`, for any weight.
* `TauCeti.sum_isTorusTiling_forall_mem_eq`: the total weight of the torus tilings through
  prescribed lozenges, for a periodic weight of any signs.
* `TauCeti.torusBoltzmannMeasure_real_forall_eq`: **torus correlations**, the probability that
  prescribed lozenges occur.
* `TauCeti.torusBoltzmannMeasure_real_forall_eq_sum_det_inv`: **torus correlations from the inverse
  Kasteleyn matrices**, when all four determinants are nonzero.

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

variable {n₁ n₂ : ℕ} [NeZero n₁] [NeZero n₂] {ι : Type*} [Fintype ι]

/-- **The tilings through prescribed lozenges in the Leibniz expansion of `det K_{ab}`.** Prescribe
pairwise distinct directions `k i` at the white faces of classes `u i`. The terms of the torus
tilings `M` picking these directions add up to the product of the signed weights of the prescribed
lozenges times the restricted Leibniz sum of `K_{ab}` at the rows `u i` and the columns
`torusColumn (u i) (k i)`. The weight need not be periodic; the edges at the white faces of the
fundamental domain are used. -/
theorem prod_mul_restrictedLeibnizSum_twistedKasteleyn (w : TriEdge → ℝ) (a b : Fin 2)
    (u : ι → Fin n₁ × Fin n₂) (k : ι → Fin 3) (huk : Function.Injective fun i => (u i, k i)) :
    (∏ i, torusTwist a b (u i) (k i) *
        w ((⟨torusPoint (u i), true⟩ : TriFace).edge (k i))) *
        (twistedKasteleyn n₁ n₂ w a b).restrictedLeibnizSum u
          (fun i => torusColumn (u i) (k i)) =
      ∑ M ∈ (finite_setOf_isTorusTiling (NeZero.pos n₁) (NeZero.pos n₂)).toFinset with
          ∀ i, torusChoice n₁ n₂ M (u i) = k i,
        torusTilingSign n₁ n₂ a b M *
          ∏ x, w ((⟨torusPoint x, true⟩ : TriFace).edge (torusChoice n₁ n₂ M x)) := by
  classical
  rw [twistedKasteleyn_eq_of_sum, Matrix.prod_mul_restrictedLeibnizSum_of_sum_ite torusColumn
    (fun u k => torusTwist a b u k * w ((⟨torusPoint u, true⟩ : TriFace).edge k)) u k huk,
    Finset.sum_filter, ← Finset.sum_filter_of_ne (p := fun f =>
      Function.Bijective (fun u => torusColumn u (f u))) (fun f _ hf => by
        by_contra h
        exact hf (by rw [dite_eq_right h, ite_self])), ← sum_torusChoice_eq_sum_choice,
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun M hM => ?_
  have hb := ((Set.Finite.mem_toFinset _).1 hM).bijective_torusColumn_torusChoice
  rw [dite_eq_left hb, torusTilingSign_of_bijective a b hb, mul_assoc, Finset.prod_mul_distrib]

variable {w : TriEdge → ℝ}

open Classical in
/-- **The total weight of the torus tilings through prescribed lozenges.** For an `L`-periodic
weight `w`, of any signs, and edges `e i` pairwise distinct modulo `L`, the torus tilings containing
every `e i` have total weight `(∑_{ab} ε_{ab} (∏ i, κ_{ab}(e i)) c_{ab}) / 2`, with `κ_{ab}(e i)`
the signed weight of `e i` and `c_{ab}` the restricted Leibniz sum of `K_{ab}` at the classes of the
white faces and of the black faces of the edges. For no prescribed edge this is
`TauCeti.torusPartitionFunction_eq_sum_torusDetSign_mul_det`. -/
theorem sum_isTorusTiling_forall_mem_eq
    (hw : ∀ (m₁ m₂ : ℤ) (e : TriEdge), w ((m₁ * n₁, m₂ * n₂) +ᵥ e) = w e) (e : ι → TriEdge)
    (he : Function.Injective fun i => (torusIndex n₁ n₂ (e i).whiteFace.v, (e i).k)) :
    ∑ M ∈ (finite_setOf_isTorusTiling (NeZero.pos n₁) (NeZero.pos n₂)).toFinset with ∀ i, e i ∈ M,
        ∏ e' ∈ (finite_setOf_v_mem_torusDomain n₁ n₂).toFinset.filter (· ∈ M), w e' =
      (∑ a, ∑ b, torusDetSign n₁ n₂ a b *
        ((∏ i, torusTwist a b (torusIndex n₁ n₂ (e i).whiteFace.v) (e i).k * w (e i)) *
          (twistedKasteleyn n₁ n₂ w a b).restrictedLeibnizSum
            (fun i => torusIndex n₁ n₂ (e i).whiteFace.v)
            (fun i => torusIndex n₁ n₂ (e i).blackFace.v))) / 2 := by
  have key (a b : Fin 2) := prod_mul_restrictedLeibnizSum_twistedKasteleyn w a b _ _ he
  simp only [torusColumn_torusIndex_whiteFace, apply_edge_torusPoint_torusIndex_whiteFace hw] at key
  simp_rw [key, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_congr rfl fun a _ => Finset.sum_comm, Finset.sum_comm, eq_div_iff two_ne_zero,
    Finset.sum_mul]
  refine Finset.sum_congr (Finset.filter_congr fun M hM => forall_congr' fun i => ?_)
    fun M hM => ?_
  · rw [((Set.Finite.mem_toFinset _).1 hM).mem_iff_k_eq_torusChoice, eq_comm]
  · have hM := (Set.Finite.mem_toFinset _).1 (Finset.mem_filter.1 hM).1
    simp_rw [← Finset.sum_mul]
    rw [hM.sum_torusDetSign_mul_torusTilingSign, prod_edge_torusChoice_eq_prod hM hw, mul_comm]

/-- **Torus correlations.** For an `L`-periodic nonnegative weight `w` and edges `e i` pairwise
distinct modulo `L`, the Boltzmann probability that a random torus tiling contains every `e i` is
`(2Z)⁻¹ ∑_{ab} ε_{ab} (∏ i, κ_{ab}(e i)) c_{ab}`: here `Z` is the torus partition function,
`κ_{ab}(e i)` is the signed weight of `e i` in `K_{ab}`, and `c_{ab}` is the restricted Leibniz sum
of `K_{ab}` at the classes of the white faces and of the black faces of the edges, which is `0` when
two of the edges share a face modulo `L`. No determinant has to be nonzero. For `Z = 0`, when the
Boltzmann measure is `0`, both sides are `0`. -/
theorem torusBoltzmannMeasure_real_forall_eq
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
  rw [← div_div, ← sum_isTorusTiling_forall_mem_eq hw e he, torusBoltzmannMeasure_real_apply hw₀]
  congr 1
  -- Configurations of torus tilings are torus tilings, via `ω ↦ {e | ω e = true}`.
  exact Finset.sum_nbij (fun ω => {e' | ω e' = true}) (fun ω hω => by simpa using hω)
    setOf_eq_true_injective.injOn
    (fun M hM => ⟨fun e' => decide (e' ∈ M), by simpa using hM, setOf_decide_mem_eq M⟩)
    fun ω _ => by convert torusTilingWeight_eq_prod n₁ n₂ w ω

/-- **Torus correlations from the inverse Kasteleyn matrices.** When the four determinants
`det K_{ab}` are nonzero, the probability in `TauCeti.torusBoltzmannMeasure_real_forall_eq` is the
combination of the four products `(∏ i, κ_{ab}(e i)) * det [K_{ab}⁻¹ (v i) (u j)]`, with `u i` and
`v i` the classes of the white face and of the black face of `e i`, with the coefficients
`ε_{ab} det K_{ab} / (2Z)`. These coefficients sum to `1`
(`TauCeti.sum_torusDetSign_mul_det_div_eq_one`) and are at most `1/2` in absolute value
(`TauCeti.abs_torusDetSign_mul_det_div_le`). -/
theorem torusBoltzmannMeasure_real_forall_eq_sum_det_inv [DecidableEq ι]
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
  rw [torusBoltzmannMeasure_real_forall_eq hw hw₀ e he]
  simp_rw [Finset.sum_div, Matrix.restrictedLeibnizSum_eq_det_mul_det_submatrix_nonsing_inv _
    (isUnit_iff_ne_zero.2 (hdet _ _))]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

end TauCeti
