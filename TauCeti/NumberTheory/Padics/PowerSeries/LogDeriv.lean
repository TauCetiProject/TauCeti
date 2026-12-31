/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.Measure.PhiPsi
public import TauCeti.RingTheory.PowerSeries.Frobenius.Norm
public import TauCeti.RingTheory.PowerSeries.MahlerDerivation
import TauCeti.NumberTheory.Padics.Measure.FrobeniusTrace
import TauCeti.RingTheory.PowerSeries.Frobenius.LogDeriv

/-!
# Logarithmic derivatives of norm-fixed units of `ℤ_p⟦T⟧`

Let `N` be Coleman's norm on `ℤ_p⟦T⟧`, the determinant norm of `ℤ_p⟦T⟧` as an algebra over itself
through `φ(F) = F((1 + T) ^ p - 1)`, let `ψ` be the bounded averaging operator `TauCeti.psiSeries`,
and let `Δ u = (1 + T) u' / u` be the Mahler logarithmic derivative of a unit `u`. Coleman's trace
is `p ψ`, and the trace of `Δ u` is `p Δ (N u)`, so cancelling `p` in the domain `ℤ_p⟦T⟧` gives

`Δ (N u) = ψ (Δ u)`.

Consequently the logarithmic derivative of a norm-fixed unit is fixed by `ψ`, and `Δ` restricts to
a continuous homomorphism from the norm-fixed units to the additive group of `ψ`-fixed series. This
is the first step of the Coleman map, from norm-compatible systems of local units, through their
Coleman power series, to measures. It holds for every prime `p`, including `p = 2`, where the
norm-fixed unit `-(1 + T)` has logarithmic derivative `1`.

## Main definitions

* `PowerSeries.frobeniusNormFixedLogDeriv p`: the logarithmic derivative as a homomorphism from
  the norm-fixed units to `Multiplicative` of the submodule of `ψ`-fixed series.

## Main results

* `PowerSeries.mahlerLogDeriv_map_norm_frobeniusAlgebra`: `Δ (N u) = ψ (Δ u)`.
* `PowerSeries.psiSeries_mahlerLogDeriv_of_mem`: `ψ (Δ u) = Δ u` for a norm-fixed unit `u`.
* `PowerSeries.continuous_frobeniusNormFixedLogDeriv`: the restricted logarithmic derivative is
  continuous for the coefficientwise topologies.

## References

* R. F. Coleman, *Division values in local fields*, Invent. Math. 53 (1979), 91–116, §2.
* J. Coates and R. Sujatha, *Cyclotomic Fields and Zeta Values*, Definition 2.4.4 and
  Lemma 2.4.5.
* J. Rodrigues Jacinto and C. Williams, *An introduction to p-adic L-functions*, Definition 12.8
  and Lemma 12.10.
-/

public section

open TauCeti

namespace PowerSeries

variable (p : ℕ) [Fact p.Prime]

-- Keep the Frobenius algebra explicit throughout, since the ordinary self-algebra has rank one.
local notation "N" => @Algebra.norm ℤ_[p]⟦X⟧ ℤ_[p]⟦X⟧ _ _ (frobeniusAlgebra ℤ_[p] p)

/-- **Coleman's norm and bounded averaging under logarithmic differentiation.** For every unit `u`
of `ℤ_p⟦T⟧`, the Mahler logarithmic derivative of Coleman's norm of `u` is `ψ (Δ u)`. -/
@[simp]
theorem mahlerLogDeriv_map_norm_frobeniusAlgebra (u : ℤ_[p]⟦X⟧ˣ) :
    mahlerLogDeriv (Units.map N u) = psiSeries p (mahlerLogDeriv u) := by
  -- Both sides times `p` are Coleman's trace of `Δ u`.
  have h := trace_frobeniusAlgebra_mahlerLogDeriv p u
  rw [trace_frobeniusAlgebra_eq_mul_psiSeries] at h
  refine (mul_left_cancel₀ ?_ h).symm
  rw [← map_natCast C, Ne, map_eq_zero_iff _ C_injective]
  exact_mod_cast (Fact.out : p.Prime).ne_zero

/-- **Norm-fixed units have `ψ`-fixed logarithmic derivatives.** If `N u = u`, then
`ψ (Δ u) = Δ u`. -/
theorem psiSeries_mahlerLogDeriv_of_mem {u : ℤ_[p]⟦X⟧ˣ}
    (hu : u ∈ frobeniusNormFixedUnits ℤ_[p] p) :
    psiSeries p (mahlerLogDeriv u) = mahlerLogDeriv u := by
  rw [← mahlerLogDeriv_map_norm_frobeniusAlgebra, show Units.map N u = u from Units.ext
    ((Units.coe_map N u).trans ((mem_frobeniusNormFixedUnits p).mp hu))]

/-- **The logarithmic derivative on norm-fixed units.** The homomorphism sending a norm-fixed unit
`u` of `ℤ_p⟦T⟧` to its Mahler logarithmic derivative `Δ u = (1 + T) u' / u`, which is fixed by
`ψ`. The codomain is the additive group of `ψ`-fixed series, written multiplicatively, so that
products of units go to sums of series. -/
noncomputable def frobeniusNormFixedLogDeriv :
    frobeniusNormFixedUnits ℤ_[p] p →* Multiplicative (LinearMap.ker (psiSeries p - .id)) where
  toFun u := .ofAdd ⟨mahlerLogDeriv (u : ℤ_[p]⟦X⟧ˣ), by
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero,
      psiSeries_mahlerLogDeriv_of_mem p u.property]⟩
  map_one' := by ext; simp
  map_mul' u v := by ext; simp

/-- The underlying series of `PowerSeries.frobeniusNormFixedLogDeriv p u` is the Mahler logarithmic
derivative of `u`. -/
@[simp]
theorem coe_toAdd_frobeniusNormFixedLogDeriv (u : frobeniusNormFixedUnits ℤ_[p] p) :
    ((frobeniusNormFixedLogDeriv p u).toAdd : ℤ_[p]⟦X⟧) = mahlerLogDeriv (u : ℤ_[p]⟦X⟧ˣ) :=
  (rfl)

open scoped WithPiTopology in
/-- **Continuity of the restricted logarithmic derivative**, for the topology of the norm-fixed
units as a subgroup of the units of `ℤ_p⟦T⟧` and the coefficientwise topology on `ψ`-fixed
series. -/
theorem continuous_frobeniusNormFixedLogDeriv : Continuous (frobeniusNormFixedLogDeriv p) :=
  continuous_ofAdd.comp ((continuous_mahlerLogDeriv.comp continuous_subtypeVal).subtype_mk _)

-- At `p = 2` the unit `-(1 + T)` is norm-fixed, with logarithmic derivative `1`; so the
-- restricted logarithmic derivative is nontrivial even though `N (1 + T) = -(1 + T)` there.
example (u : ℤ_[2]⟦X⟧ˣ) (hu : (u : ℤ_[2]⟦X⟧) = -(1 + X)) :
    u ∈ frobeniusNormFixedUnits ℤ_[2] 2 ∧ mahlerLogDeriv u = 1 := by
  have hp := (PadicInt.isRegular_natCast_p (p := 2)).left
  refine ⟨(mem_frobeniusNormFixedUnits 2).mpr ?_, ?_⟩
  · rw [hu, neg_eq_neg_one_mul, map_mul, norm_frobeniusAlgebra_neg_one 2 hp,
      norm_frobeniusAlgebra_one_add_X 2 hp]
    ring
  · rw [mahlerLogDeriv_eq_iff, hu]
    simp [mahlerDerivation_apply]

end PowerSeries
