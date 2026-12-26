/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Meromorphic.Rescale
public import TauCeti.RingTheory.LaurentSeries.DifferenceEquation.Horizontal.Basic

/-!
# Analytic and formal horizontal maps between diagonal monomial systems

For each pair of monomials with unequal exponents, assume the coefficient at the smaller
exponent is nonzero. For equal exponents, assume at least one coefficient is nonzero.
Then, for an infinite-order dilation, every formal horizontal matrix between the two
diagonal systems lifts uniquely to meromorphic germs. Each entry is a single Laurent
monomial, so the lift works over any nontrivially normed field.

## References

* J.-P. Ramis, J. Sauloy and C. Zhang, *Local analytic classification of q-difference
  equations*, Astérisque **355** (2013), §§2.2.2–2.3.
-/

public section

open scoped LaurentSeries
open Matrix HahnSeries

namespace TauCeti.meromorphicGerms

variable {K ι κ : Type*} [NontriviallyNormedField K] [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]

local notation "F" => meromorphicGerms K 0

/-- Laurent expansion induces a bijection on horizontal maps between diagonal monomial
systems for an infinite-order dilation. For unequal exponents only the coefficient at
the smaller exponent must be nonzero. For equal exponents either coefficient suffices. -/
theorem bijOn_map_laurentSeries_horizontal_diagonal
    (q : Kˣ) (hq : ¬ IsOfFinOrder q) (u : ι → ℤ) (v : κ → ℤ)
    (A : ι → K) (B : κ → K)
    (hA : ∀ i j, u i < v j → A i ≠ 0) (hB : ∀ i j, v j < u i → B j ≠ 0)
    (hne : ∀ i j, u i = v j → A i ≠ 0 ∨ B j ≠ 0) :
    Set.BijOn (fun Y : Matrix ι κ F ↦ Y.map (laurentSeries (0 : K)))
      {Y | Y.map (rescale q) * diagonal (fun j ↦ B j • coordinate (0 : K) ^ v j) =
        diagonal (fun i ↦ A i • coordinate (0 : K) ^ u i) * Y}
      {Z | Z.map (LaurentSeries.rescale q) * diagonal (fun j ↦ HahnSeries.single (v j) (B j)) =
        diagonal (fun i ↦ HahnSeries.single (u i) (A i)) * Z} := by
  have he (Y : Matrix ι κ F) :
      Y.map (rescale q) * diagonal (fun j ↦ B j • coordinate (0 : K) ^ v j) =
        diagonal (fun i ↦ A i • coordinate (0 : K) ^ u i) * Y ↔
      (Y.map (laurentSeries (0 : K))).map (LaurentSeries.rescale q) *
        diagonal (fun j ↦ HahnSeries.single (v j) (B j)) =
        diagonal (fun i ↦ HahnSeries.single (u i) (A i)) * Y.map (laurentSeries (0 : K)) := by
    rw [← (Matrix.map_injective (laurentSeries_injective (a := (0 : K)))).eq_iff]
    simp only [Matrix.map_mul, map_laurentSeries_map_rescale, Matrix.diagonal_map (map_zero _),
      laurentSeries_smul_coordinate_zpow]
  refine ⟨fun Y ↦ (he Y).mp, (Matrix.map_injective laurentSeries_injective).injOn, ?_⟩
  intro Z hZ
  obtain ⟨d, hd⟩ := LaurentSeries.exists_map_rescale_mul_diagonal_single_eq_iff hq hA hB hne
  obtain ⟨D, hD⟩ := (hd Z).mp hZ
  let Y : Matrix ι κ F := Matrix.of fun i j ↦ D i j • coordinate (0 : K) ^ d i j
  have hY : Y.map (laurentSeries (0 : K)) = Z := by
    apply Matrix.ext
    intro i j
    unfold Y
    rw [Matrix.map_apply, Matrix.of_apply, laurentSeries_smul_coordinate_zpow, ← (hD i j).1]
  exact ⟨Y, (he Y).mpr (by rw [hY]; exact hZ), hY⟩

end TauCeti.meromorphicGerms
