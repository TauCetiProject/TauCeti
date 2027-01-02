/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HeckeRing.GLn.DiscreteValuationRing.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Cartan.Transvection
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.Transvection
import TauCeti.RingTheory.DiscreteValuationRing.FractionRing

/-!
# The Iwasawa decomposition relative to a pair of indices

Let `R` be a discrete valuation ring with fraction field `K` and uniformizer `ϖ`. For indices
`i ≠ j` let `u(x)` be the transvection with entry `x` at `(i, j)` and `v(x)` the one with entry `x`
at `(j, i)`. In the Iwasawa decomposition `y = n ϖ ^ μ κ` of an element of `GL_m(K)`, with `n` upper
unitriangular and `κ` in `GL_m(R)`, the entry of `n` at `(i, j)` is arbitrary if `i < j`. This file
moves it into a transvection with entry in `R`: every `y` is a product `n z κ`, where `n` has the
entry `0` at `(i, j)` and `z` is `u(c) ϖ ^ μ` or `v(ϖ c) ϖ ^ μ` with `c ∈ R`.

## Main results

* `HeckeRing.GLn.exists_eq_mul_transvectionUnit_mul_diagonal_mul`: the decomposition above.
-/

public section

open Matrix TauCeti

namespace HeckeRing.GLn

/-- **The Iwasawa decomposition relative to a pair `i ≠ j`.** Every matrix is a product `n * z * κ`,
where `n` is upper unitriangular with vanishing entry at `(i, j)`, `κ` lies in `GL_m(R)`, and `z` is
`u(c) ϖ ^ μ` or `v(ϖ c) ϖ ^ μ` with `c ∈ R`. Here `u` and `v` are the transvections at `(i, j)` and
at `(j, i)`. For `j < i` this is the Iwasawa decomposition itself, with `c = 0`. -/
theorem exists_eq_mul_transvectionUnit_mul_diagonal_mul {R K m : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K] [Fintype m]
    [LinearOrder m] {ϖ : R} {π : Kˣ} {i j : m} (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ = π)
    (hij : i ≠ j) (y : GL m K) :
    ∃ n ∈ upperUnitriangularGroup m K, (n : Matrix m m K) i j = 0 ∧ ∃ μ : m → ℤ,
      ∃ κ ∈ integralGL R K m, ∃ c : R,
        y = n * (transvectionUnit hij (algebraMap R K c) *
            GeneralLinearGroup.diagonal (fun l ↦ π ^ μ l)) * κ ∨
          y = n * (transvectionUnit hij.symm (algebraMap R K (ϖ * c)) *
            GeneralLinearGroup.diagonal (fun l ↦ π ^ μ l)) * κ := by
  obtain ⟨u, hu, μ, κ, hκ, rfl⟩ := exists_eq_mul_diagonal_zpow_mul hϖ hπ y
  rcases hij.lt_or_gt with hlt | hlt
  swap
  · exact ⟨u, hu, (UpperUnitriangularGroup.mem_iff.1 hu).isUpperTriangular hlt, μ, κ, hκ, 0,
      .inl (by simp)⟩
  obtain ⟨n, hn, hn0, hun⟩ := UpperUnitriangularGroup.exists_eq_mul_transvectionUnit hlt hu
  refine ⟨n, hn, hn0, ?_⟩
  set z := (u : Matrix m m K) i j
  rw [hun]
  rcases eq_or_ne z 0 with hz | hz
  · exact ⟨μ, κ, hκ, 0, .inl (by simp [hz])⟩
  obtain ⟨k, v, hk⟩ := IsDiscreteValuationRing.exists_eq_zpow_mul_unitsMap_algebraMap hϖ
    hπ.symm (Units.mk0 z hz)
  replace hk : z = ((π ^ k : Kˣ) : K) * algebraMap R K v := by
    simpa only [Units.val_mk0, Units.val_mul, Units.coe_map, MonoidHom.coe_ofClass] using
      congrArg Units.val hk
  by_cases h₀ : 0 ≤ k
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le h₀
    refine ⟨μ, κ, hκ, ϖ ^ k * v, .inl ?_⟩
    rw [hk]
    simp [hπ, mul_assoc]
  obtain ⟨ν, κ', hκ', c, h⟩ :=
    exists_transvectionUnit_mul_diagonal_eq_transvectionUnit_symm_mul hπ hij μ (not_le.1 h₀) v
  refine ⟨ν, κ' * κ, mul_mem hκ' hκ, c, .inr ?_⟩
  rw [hk, mul_assoc n, h]
  simp only [mul_assoc]

end HeckeRing.GLn
