/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import TauCeti.Analysis.Normed.Field.DiscreteNorm
import TauCeti.NumberTheory.LocalField.Padic
import TauCeti.Analysis.Normed.Unbundled.SpectralNorm.Basic

/-!
# Norms in finite extensions of `ℚ_p`

Let `K` be a normed field extension of `ℚ_[p]` of finite degree `n`. The `n`-th power
of the norm of every nonzero element is an integer power of `p`, by the discrete-norm
formula for the uniformizer of `ℚ_[p]`. An algebraic element of norm less than one also
satisfies a sharp bound in terms of its minimal-polynomial degree.

## Main results

* `TauCeti.exists_norm_pow_finrank_eq_zpow`: degree-th powers of nonzero norms lie in `p ^ ℤ`.
* `TauCeti.norm_pow_natDegree_minpoly_le`: a norm bound for algebraic elements of norm below one.

## Provenance

`TauCeti.norm_pow_natDegree_minpoly_le` is adapted from `New.Selmer.norm_pow_natDegree_minpoly_le`
in `grh/src/Lib/General/NumberTheory/LargeResidueField.lean` of `lsernau/grh-lean`
(https://github.com/lsernau/grh-lean, commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC), generalized from `PadicAlgCl p` to arbitrary normed
field extensions of `ℚ_[p]`.

## References

* J. Neukirch, *Algebraic Number Theory*, Grundlehren 322, Springer, 1999, Chapter II, §4.
-/

public section

namespace TauCeti

/-- **Norms in a finite extension of `ℚ_[p]`.** If `K` is a normed field extension of `ℚ_[p]` of
finite degree `n`, then the `n`-th power of the norm of every nonzero element of `K` is an integer
power of `p`. -/
theorem exists_norm_pow_finrank_eq_zpow {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K]
    [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K] {x : K} (hx : x ≠ 0) :
    ∃ m : ℤ, ‖x‖ ^ Module.finrank ℚ_[p] K = (p : ℝ) ^ m := by
  obtain ⟨m, hm⟩ :=
    (Padic.isUniformizer_p_normedFieldValuation p).exists_norm_pow_finrank_eq_zpow K hx
  exact ⟨-m, by simpa only [Padic.norm_p, inv_zpow'] using hm⟩

/-- **Norm bound for topologically nilpotent algebraic elements over `ℚ_[p]`.** If `K` is a normed
field extension of `ℚ_[p]` and `x : K` is algebraic over `ℚ_[p]` with `‖x‖ < 1`, then
`‖x‖ ^ (minpoly ℚ_[p] x).natDegree ≤ (p : ℝ)⁻¹`. -/
theorem norm_pow_natDegree_minpoly_le {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K]
    [NormedAlgebra ℚ_[p] K] {x : K} (hx : IsAlgebraic ℚ_[p] x) (hnorm : ‖x‖ < 1) :
    ‖x‖ ^ (minpoly ℚ_[p] x).natDegree ≤ (p : ℝ)⁻¹ := by
  have hpos : (minpoly ℚ_[p] x).natDegree ≠ 0 :=
    (minpoly.natDegree_pos hx.isIntegral).ne'
  have hcoeff : ‖x‖ ^ (minpoly ℚ_[p] x).natDegree = ‖(minpoly ℚ_[p] x).coeff 0‖ :=
    NormedAlgebra.norm_pow_natDegree_minpoly_eq_norm_coeff_zero ℚ_[p] hx
  have hlt : ‖(minpoly ℚ_[p] x).coeff 0‖ < (p : ℝ) ^ (0 : ℤ) := by
    simpa [← hcoeff] using pow_lt_one₀ (norm_nonneg x) hnorm hpos
  simpa [hcoeff] using (Padic.norm_lt_pow_iff_norm_le_pow_sub_one _ 0).mp hlt

end TauCeti
