/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Independence.Conditional
public import TauCeti.LinearAlgebra.Matrix.Cholesky.Basic
public import TauCeti.Probability.Distributions.Gaussian.Coordinate.Basic

import TauCeti.LinearAlgebra.Matrix.Triangular
import TauCeti.Probability.Distributions.Gaussian.Conditional.Precision
import TauCeti.Probability.Independence.Conditional
import TauCeti.Probability.Independence.Map

/-!
# Zeros of a triangular factor of the precision

Let `x ~ N(μ, Q⁻¹)` on `ι → ℝ`, where the sites `ι` are linearly ordered and the precision factors
as `Q = L Lᵀ` with `L` lower triangular and invertible, for instance the Cholesky factor of `Q`.
For sites `i < j`, write `F(i, j)` for the sites `k > i` other than `j`. Then `L_{ji} = 0` exactly
when `x_i` and `x_j` are conditionally independent given `x_{F(i, j)}`.

The coordinates `x_k`, `k ≥ i`, have precision `L' L'ᵀ`, where `L'` is the trailing block of `L`
on those sites. The entry of `L' L'ᵀ` at `(i, j)` is `L_{ii} L_{ji}`, since row `i` of `L'` is zero
off the diagonal, and `L_{ii} ≠ 0`. Applied to the law of these coordinates, the zero-precision
criterion `TauCeti.Probability.condIndepFun_iff_precision_eq_zero` conditions on the sites `k ≥ i`
other than `i` and `j`, which are those of `F(i, j)`.

In a sparse Cholesky factorization of the precision of a Gaussian Markov random field, the zeros
of the factor are thus the conditional independences of each site and a later one given the
other later sites; they do not depend on the earlier ones.

## Main results

* `TauCeti.Probability.map_restrict_gaussianLaw_inv_mul_transpose`: for `L` lower triangular and
  invertible, the coordinates of `N(μ, (L Lᵀ)⁻¹)` in an upper set `U` of sites have the precision
  `L_{UU} L_{UU}ᵀ`.
* `TauCeti.Probability.apply_eq_zero_iff_condIndepFun_gaussianLaw`: for `Q = L Lᵀ` with `L`
  lower triangular and invertible, `L_{ji} = 0` exactly when `x_i` and `x_j` are conditionally
  independent given `x_{F(i, j)}`.
* `TauCeti.Probability.cholesky_eq_zero_iff_condIndepFun`: the same for the Cholesky factor
  `TauCeti.cholesky` of a positive definite precision (Rue–Held, Theorem 2.8).

## References

* H. Rue and L. Held, *Gaussian Markov Random Fields: Theory and Applications*, Chapman &
  Hall/CRC, 2005, Theorem 2.8, (2.35), p. 42.
* H. Rue and L. Held, Discrete spatial variation, chapter 12 of A. E. Gelfand, P. J. Diggle,
  M. Fuentes and P. Guttorp (eds.), *Handbook of Spatial Statistics*, CRC Press, 2010,
  Theorem 12.5, p. 186.
-/

public section

open Finset MeasureTheory ProbabilityTheory
open scoped Matrix

namespace TauCeti.Probability

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- **Trailing coordinates of a Gaussian vector with precision `L Lᵀ`.** Let `L` be lower
triangular and invertible and `U` an upper set of sites. The coordinates of `N(μ, (L Lᵀ)⁻¹)` in
`U` have the Gaussian law with precision `L_{UU} L_{UU}ᵀ`. -/
theorem map_restrict_gaussianLaw_inv_mul_transpose {L : Matrix ι ι ℝ} (hL : L.IsLowerTriangular)
    (hdet : IsUnit L.det) (μ : ι → ℝ) {U : Finset ι} (hU : IsUpperSet (U : Set ι)) :
    (gaussianLaw μ (L * Lᵀ)⁻¹).map U.restrict = gaussianLaw (U.restrict μ)
      (L.submatrix ((↑) : U → ι) (↑) * (L.submatrix ((↑) : U → ι) (↑))ᵀ)⁻¹ := by
  have hS : (L * Lᵀ)⁻¹.PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.posSemidef_self_mul_conjTranspose L).inv
  rw [map_restrict_gaussianLaw μ hS U, hL.submatrix_inv_mul_transpose_of_isUpperSet hdet
    Subtype.val_injective (by rwa [Subtype.range_coe_subtype])]

/-- **Zeros of a triangular factor of the precision are conditional independences.** Let the
sites be linearly ordered and let `Q = L Lᵀ` with `L` lower triangular and invertible. Under
`N(μ, Q⁻¹)`, for sites `i < j`, `L_{ji} = 0` exactly when `x_i` and `x_j` are conditionally
independent given the coordinates `x_k` with `i < k` and `k ≠ j`. -/
theorem apply_eq_zero_iff_condIndepFun_gaussianLaw {L Q : Matrix ι ι ℝ}
    (hL : L.IsLowerTriangular) (hdet : IsUnit L.det) (hLQ : L * Lᵀ = Q) (μ : ι → ℝ) {i j : ι}
    (hij : i < j) :
    L j i = 0 ↔ (fun x : ι → ℝ ↦ x i) ⟂ᵢ[({k | i < k ∧ k ≠ j} : Finset ι).restrict,
      Finset.measurable_restrict _; gaussianLaw μ Q⁻¹] (fun x : ι → ℝ ↦ x j) := by
  -- the sites `k ≥ i`, the trailing block `L'` of `L` on them, and the sites `i` and `j` there
  set U : Finset ι := {k | i ≤ k}
  set F : Finset ι := {k | i < k ∧ k ≠ j}
  let a : U := ⟨i, by simp [U]⟩
  let b : U := ⟨j, by simp [U, hij.le]⟩
  set L' : Matrix U U ℝ := L.submatrix (↑) (↑)
  have hdiag : ∀ k, L k k ≠ 0 := hL.det_ne_zero_iff.1 hdet.ne_zero
  have hL' : L'.IsLowerTriangular := fun _ _ h ↦ hL h
  have hQ' : (L' * L'ᵀ).PosDef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.PosDef.mul_conjTranspose_self L' (Matrix.vecMul_injective_iff_isUnit.2
        ((Matrix.isUnit_iff_isUnit_det L').2 (hL'.det_ne_zero_iff.2 fun k ↦ hdiag k).isUnit))
  -- row `i` of `L'` vanishes off the diagonal, so the entry `(i, j)` of `L' L'ᵀ` is `L_{ii} L_{ji}`
  have hentry : (L' * L'ᵀ) a b = L i i * L j i := by
    rw [Matrix.mul_apply, Finset.sum_eq_single a (fun k _ hk ↦ ?_) (by simp)]
    · simp [L', a, b]
    · have hik : i < k := lt_of_le_of_ne (mem_filter.1 k.property).2
        fun h ↦ hk (Subtype.ext h.symm)
      simp [L', a, hL hik]
  -- the coordinates of `U` other than `i` and `j` are those of `F`
  have hF {c : U} (hc : c ∈ (univ \ {a, b} : Finset U)) : c.val ∈ F := by
    have hci : c.val ≠ i := fun h ↦ (mem_sdiff.1 hc).2 (by simp [← Subtype.val_inj, h, a])
    have hcj : c.val ≠ j := fun h ↦ (mem_sdiff.1 hc).2 (by simp [← Subtype.val_inj, h, b])
    simpa [F, hcj] using lt_of_le_of_ne (mem_filter.1 c.property).2 hci.symm
  have hU {k : ι} (hk : k ∈ F) : ⟨k, by simpa [U] using (mem_filter.1 hk).2.1.le⟩ ∈
      (univ \ {a, b} : Finset U) := by
    have hk := (mem_filter.1 hk).2
    simp [a, b, ← Subtype.val_inj, hk.1.ne', hk.2]
  -- so they generate the same σ-algebra
  have hσ : MeasurableSpace.comap (((univ \ {a, b} : Finset U).restrict ∘ U.restrict) :
        (ι → ℝ) → _) MeasurableSpace.pi =
      MeasurableSpace.comap (F.restrict (π := fun _ ↦ ℝ)) MeasurableSpace.pi :=
    le_antisymm
      (MeasurableSpace.comap_le_comap_of_eq_comp (fun y c ↦ y ⟨c.val.val, hF c.property⟩)
        (by fun_prop) rfl)
      (MeasurableSpace.comap_le_comap_of_eq_comp (fun y k ↦ y ⟨_, hU k.property⟩)
        (by fun_prop) rfl)
  -- by the zero-precision criterion for the coordinates in `U`, of precision `L' L'ᵀ`
  rw [← mul_eq_zero_iff_left (hdiag i), ← hentry,
    ← condIndepFun_iff_precision_eq_zero (U.restrict μ) hQ' a b]
  have hmarg : (gaussianLaw μ Q⁻¹).map U.restrict = gaussianLaw (U.restrict μ) (L' * L'ᵀ)⁻¹ :=
    hLQ ▸ map_restrict_gaussianLaw_inv_mul_transpose hL hdet μ
      fun k l hkl hk ↦ by simpa [U] using (mem_filter.1 (mem_coe.1 hk)).2.trans hkl
  simp only [← hmarg]
  -- the coordinates `a` and `b` of the restriction to `U` are `x_i` and `x_j`
  exact (condIndepFun_map_iff_comp (Finset.measurable_restrict U) (measurable_pi_apply a)
    (measurable_pi_apply b) (Finset.measurable_restrict _)).trans
    (condIndepFun_iff_of_comap_eq ((Finset.measurable_restrict _).comp
      (Finset.measurable_restrict U)) (Finset.measurable_restrict F) hσ)

/-- **Zeros of the Cholesky factor of the precision are conditional independences** (Rue–Held,
Theorem 2.8). Let `L` be the lower Cholesky factor of a positive definite precision `Q` on
`Fin n`. Under `N(μ, Q⁻¹)`, for `i < j`, `L_{ji} = 0` exactly when `x_i` and `x_j` are
conditionally independent given the coordinates `x_k` with `i < k` and `k ≠ j`. -/
theorem cholesky_eq_zero_iff_condIndepFun {n : ℕ} (Q : PosDefMatrix n) (μ : Fin n → ℝ)
    {i j : Fin n} (hij : i < j) :
    (cholesky Q).val j i = 0 ↔ (fun x : Fin n → ℝ ↦ x i) ⟂ᵢ[({k | i < k ∧ k ≠ j} : Finset
      (Fin n)).restrict, Finset.measurable_restrict _;
        gaussianLaw μ (Q.val : Matrix (Fin n) (Fin n) ℝ)⁻¹] (fun x : Fin n → ℝ ↦ x j) := by
  have hL := (cholesky Q).property
  refine apply_eq_zero_iff_condIndepFun_gaussianLaw hL.1 ?_ (cholesky_mul_transpose Q) μ hij
  rw [Matrix.det_of_isLowerTriangular _ hL.1]
  exact (Finset.prod_ne_zero_iff.2 fun k _ ↦ (hL.2 k).ne').isUnit

end TauCeti.Probability
