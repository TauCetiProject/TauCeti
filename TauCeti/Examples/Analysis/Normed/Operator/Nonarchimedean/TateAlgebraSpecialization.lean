/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.PadicNumbers
public import TauCeti.Analysis.Matrix.CharPowerSeries.Diagonal
public import TauCeti.Analysis.Normed.Operator.Nonarchimedean.BaseChange
public import TauCeti.Analysis.Normed.Operator.RowCompact.Diagonal
public import TauCeti.RingTheory.PowerSeries.TateAlgebra.PseudoUniformizer

/-!
# Specialising a diagonal operator over the Tate algebra

Let `K` be a complete nontrivially normed ultrametric field, `K⟨X⟩` its Tate algebra of power
series restricted at radius one, with the Gauss norm, and `ϖ ∈ K` with `‖ϖ‖ < 1`. The diagonal
operator `u = diag (ϖ ^ i X ^ i)` on `C₀(ℕ, K⟨X⟩)` has entries of norm `‖ϖ‖ ^ i`, so it is row
compact, and its Fredholm series over the coefficient ring `K⟨X⟩` is the infinite product

`det (1 - T u) = ∏ i, (1 - ϖ ^ i X ^ i T)`,

converging in every Gauss norm in `T`. Setting `X = 0` is a bounded ring homomorphism
`K⟨X⟩ → K`. Extending the coefficients of `u` along it gives `diag (1, 0, 0, …)`, whose Fredholm
series is `1 - T`. This agrees with the image of `det (1 - T u)` under `X ↦ 0`, as coefficientwise
base change of Fredholm series requires: only the factor `i = 0` survives the specialisation.
The coefficient ring `K⟨X⟩` is not a field, so the infinite product and the base change are
statements over a Banach–Tate ring, not over its points.

For `K = ℚ_[p]` and `ϖ = p` this is the operator `diag (p ^ i X ^ i)` over `ℚ_p⟨X⟩`; the last
section checks this case.

## Main results

* `TauCeti.TateSpecializationExample.isRowCompact_diagonalCLM_diagonalEntries`: `u` is row
  compact.
* `TauCeti.TateSpecializationExample.hasProd_charPowerSeries`: the Fredholm series of `u` is
  `∏ i, (1 - ϖ ^ i X ^ i T)`.
* `TauCeti.TateSpecializationExample.mapCoeffs_constantCoeffHom`: setting `X = 0` in the
  coefficients of `u` gives `diag (1, 0, 0, …)`.
* `TauCeti.TateSpecializationExample.charPowerSeries_mapCoeffs_constantCoeffHom` and
  `TauCeti.TateSpecializationExample.map_charPowerSeries`: the specialised operator has Fredholm
  series `1 - T`, which is the specialisation of the Fredholm series of `u`.

## References

* J.-P. Serre, *Endomorphismes complètement continus des espaces de Banach p-adiques*,
  Publ. Math. IHÉS **12** (1962), 69–85, §5.
* R. Coleman, *p-adic Banach spaces and families of modular forms*, Invent. Math. **127** (1997),
  417–479, Appendix A.
-/

public section

open Filter Topology Polynomial ContinuousLinearMap ZeroAtInftyContinuousMap
open PowerSeries (IsEntire)
open scoped ZeroAtInfty BoundedContinuousFunction PowerSeries NNReal

namespace TauCeti.TateSpecializationExample

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]

local notation "K⟨X⟩" => PowerSeries.IsRestricted.subring (R := K) (1 : ℝ)

/-- The monomial `ϖ ^ i X ^ i` of the Tate algebra `K⟨X⟩`. -/
noncomputable def diagonalEntry (ϖ : K) (i : ℕ) : K⟨X⟩ :=
  ⟨PowerSeries.monomial i (ϖ ^ i), PowerSeries.isRestricted_monomial 1 i _⟩

@[simp]
theorem coe_diagonalEntry (ϖ : K) (i : ℕ) :
    (diagonalEntry ϖ i : K⟦X⟧) = PowerSeries.monomial i (ϖ ^ i) := (rfl)

@[simp]
theorem norm_diagonalEntry (ϖ : K) (i : ℕ) : ‖diagonalEntry ϖ i‖ = ‖ϖ‖ ^ i := by
  simp [diagonalEntry, TauCeti.PowerSeries.norm_monomial]

/-- The family `(ϖ ^ i X ^ i)ᵢ` of entries of the diagonal operator, bounded by one when
`‖ϖ‖ ≤ 1`. -/
noncomputable def diagonalEntries {ϖ : K} (hϖ : ‖ϖ‖ ≤ 1) : ℕ →ᵇ K⟨X⟩ :=
  BoundedContinuousFunction.ofNormedAddCommGroupDiscrete (diagonalEntry ϖ) 1 fun i ↦ by
    simpa using pow_le_one₀ (norm_nonneg ϖ) hϖ

@[simp]
theorem diagonalEntries_apply {ϖ : K} (hϖ : ‖ϖ‖ ≤ 1) (i : ℕ) :
    diagonalEntries hϖ i = diagonalEntry ϖ i := (rfl)

/-- The entries `ϖ ^ i X ^ i` tend to zero when `‖ϖ‖ < 1`. -/
theorem tendsto_diagonalEntries {ϖ : K} (hϖ : ‖ϖ‖ < 1) :
    Tendsto (diagonalEntries hϖ.le) cofinite (𝓝 0) := by
  rw [Nat.cofinite_eq_atTop, tendsto_zero_iff_norm_tendsto_zero]
  simpa using tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg ϖ) hϖ

/-- `diag (ϖ ^ i X ^ i)` is row compact: its row norms `‖ϖ‖ ^ i` tend to zero. -/
theorem isRowCompact_diagonalCLM_diagonalEntries {ϖ : K} (hϖ : ‖ϖ‖ < 1) :
    (diagonalCLM (diagonalEntries hϖ.le)).IsRowCompact :=
  isRowCompact_diagonalCLM (tendsto_diagonalEntries hϖ)

/-- Setting the variable of the Tate algebra to zero, `f ↦ f(0)`. -/
noncomputable def constantCoeffHom : K⟨X⟩ →+* K :=
  PowerSeries.constantCoeff.comp (PowerSeries.IsRestricted.subring (R := K) (1 : ℝ)).subtype

@[simp]
theorem constantCoeffHom_apply (f : K⟨X⟩) :
    constantCoeffHom f = PowerSeries.constantCoeff (f : K⟦X⟧) := (rfl)

/-- Setting the variable to zero does not increase the Gauss norm. -/
theorem norm_constantCoeffHom_le (f : K⟨X⟩) : ‖constantCoeffHom f‖ ≤ ‖f‖ := by
  simpa [PowerSeries.coeff_zero_eq_constantCoeff_apply] using
    TauCeti.PowerSeries.norm_coeff_mul_pow_le f 0

/-- Setting the variable to zero is a bounded ring homomorphism, as coefficient extension of
operators requires. -/
theorem exists_norm_constantCoeffHom_le :
    ∃ C : ℝ≥0, ∀ f : K⟨X⟩, ‖constantCoeffHom f‖ ≤ C * ‖f‖ :=
  ⟨1, fun f ↦ by simpa using norm_constantCoeffHom_le f⟩

/-- Setting `X = 0` sends `ϖ ^ i X ^ i` to `1` if `i = 0` and to `0` otherwise. -/
theorem constantCoeffHom_diagonalEntry (ϖ : K) (i : ℕ) :
    constantCoeffHom (diagonalEntry ϖ i) = if i = 0 then 1 else 0 := by
  rcases eq_or_ne i 0 with rfl | hi
  · simp
  · simp [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_monomial, hi.symm, hi]

variable [CompleteSpace K]

/-- **The Fredholm series of `diag (ϖ ^ i X ^ i)` over `K⟨X⟩`** is the infinite product
`∏ i, (1 - ϖ ^ i X ^ i T)` of entire series over `K⟨X⟩`, converging in every Gauss norm. -/
theorem hasProd_charPowerSeries {ϖ : K} (hϖ : ‖ϖ‖ < 1) :
    HasProd (fun i ↦ IsEntire.polynomialHom (1 - C (diagonalEntry ϖ i) * X))
      (⟨(diagonalCLM (diagonalEntries hϖ.le)).matrixCoeff.charPowerSeries, IsEntire.mem_subring.2
        (isRowCompact_diagonalCLM_diagonalEntries hϖ).isEntire_charPowerSeries⟩ :
        IsEntire.subring K⟨X⟩) := by
  convert Matrix.hasProd_charPowerSeries_diagonal (tendsto_diagonalEntries hϖ) using 2
  · simp
  · rw [matrixCoeff_diagonalCLM]

/-- **Specialisation at `X = 0`.** Extending the coefficients of `diag (ϖ ^ i X ^ i)` along
`X ↦ 0` gives `diag (1, 0, 0, …)`, the diagonal operator of the unit vector `e₀`. -/
theorem mapCoeffs_constantCoeffHom {ϖ : K} (hϖ : ‖ϖ‖ < 1) :
    (diagonalCLM (diagonalEntries hϖ.le)).mapCoeffs constantCoeffHom
        exists_norm_constantCoeffHom_le =
      diagonalCLM (single 0 (1 : K)).toBCF := by
  rw [eq_comm, eq_mapCoeffs_iff, matrixCoeff_diagonalCLM, matrixCoeff_diagonalCLM,
    Matrix.diagonal_map (map_zero _)]
  congr 1
  ext i
  rw [diagonalEntries_apply, constantCoeffHom_diagonalEntry]
  rcases eq_or_ne i 0 with rfl | hi <;> simp [*]

/-- The specialised operator `diag (1, 0, 0, …)` has Fredholm series `1 - T`. -/
theorem charPowerSeries_mapCoeffs_constantCoeffHom {ϖ : K} (hϖ : ‖ϖ‖ < 1) :
    ((diagonalCLM (diagonalEntries hϖ.le)).mapCoeffs constantCoeffHom
        exists_norm_constantCoeffHom_le).matrixCoeff.charPowerSeries = 1 - PowerSeries.X := by
  rw [mapCoeffs_constantCoeffHom hϖ, matrixCoeff_diagonalCLM,
    Matrix.charPowerSeries_diagonal_of_support_subset {0} fun i hi ↦ ?_]
  · simp
  · by_contra h
    exact hi (by simp [show i ≠ 0 by simpa using h])

/-- **Fredholm series commute with specialisation.** The image of the Fredholm series
`∏ i, (1 - ϖ ^ i X ^ i T)` of `diag (ϖ ^ i X ^ i)` under `X ↦ 0` is `1 - T`, the Fredholm series
of the specialised operator `diag (1, 0, 0, …)`. -/
theorem map_charPowerSeries {ϖ : K} (hϖ : ‖ϖ‖ < 1) :
    PowerSeries.map constantCoeffHom
        (diagonalCLM (diagonalEntries hϖ.le)).matrixCoeff.charPowerSeries = 1 - PowerSeries.X := by
  rw [← (isRowCompact_diagonalCLM_diagonalEntries hϖ).charPowerSeries_map constantCoeffHom
    exists_norm_constantCoeffHom_le]
  exact charPowerSeries_mapCoeffs_constantCoeffHom hϖ

/-! ### The case `K = ℚ_[p]`, `ϖ = p` -/

section Padic

variable (p : ℕ) [Fact p.Prime]

/-- Over `ℚ_p⟨X⟩`, the Fredholm series of `diag (p ^ i X ^ i)` is `∏ i, (1 - p ^ i X ^ i T)`. -/
example :
    HasProd (fun i ↦ IsEntire.polynomialHom (1 - C (diagonalEntry (p : ℚ_[p]) i) * X))
      (⟨Matrix.charPowerSeries
          (diagonalCLM (diagonalEntries (Padic.norm_p_lt_one (p := p)).le)).matrixCoeff,
        IsEntire.mem_subring.2
        (isRowCompact_diagonalCLM_diagonalEntries Padic.norm_p_lt_one).isEntire_charPowerSeries⟩ :
        IsEntire.subring (PowerSeries.IsRestricted.subring (R := ℚ_[p]) (1 : ℝ))) :=
  hasProd_charPowerSeries Padic.norm_p_lt_one

/-- Over `ℚ_p⟨X⟩`, specialising the Fredholm series of `diag (p ^ i X ^ i)` at `X = 0` gives
`1 - T`, the Fredholm series of `diag (1, 0, 0, …)`. -/
example :
    PowerSeries.map constantCoeffHom (Matrix.charPowerSeries
        (diagonalCLM (diagonalEntries (Padic.norm_p_lt_one (p := p)).le)).matrixCoeff) =
      1 - PowerSeries.X :=
  map_charPowerSeries Padic.norm_p_lt_one

end Padic

end TauCeti.TateSpecializationExample
