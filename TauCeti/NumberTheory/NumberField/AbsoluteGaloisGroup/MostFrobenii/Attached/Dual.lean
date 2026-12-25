/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.MostFrobenii.Attached.Basic
import TauCeti.LinearAlgebra.Charpoly.Inverse

/-!
# Conjugate self-duality on traces from attachment

Let `F` be a field and `ρ`, `σ` finite-dimensional continuous representations over a Hausdorff
topological field `K`, read in `G_F` through `j` and `j'` and attached along most Frobenii to
systems `P` and `P'` of polynomials. If, along most Frobenius data `y`, the coefficients satisfy
`P(y)₀ · P'(y)ₖ = a(y.frob) · P(y)₁` for a function `a : G_F → K` continuous at `j x`, then the
characteristic polynomials of `ρ(x)` and `σ(x')` satisfy the same identity whenever `j x = j' x'`
and most Frobenii at `j x` is a proper filter. When `ρ` is a representation of a group and `k + 1`
is the common dimension, this reads `tr σ(x') = a(j x) · tr ρ(x⁻¹)`
(`TauCeti.ContinuousRep.IsAttached.trace_apply_eq_mul_trace_inv`).

For a representation `ρ` of `G_F` attached to the Hecke polynomials `P` of an eigenform on a
unitary group, take `σ = ρ` read through complex conjugation `c`, attached to `P'` with `P' w` the
Hecke polynomial at the conjugate place of `w`, `x = g` and `x' = c g`. The coefficient identity is
the duality of the Hecke operators at `w` and its conjugate place, with `a(g) = χ(g) ^ k` for the
inverse cyclotomic character `χ`, and the conclusion is conjugate self-duality on traces,
`tr ρ(c g) = χ(g) ^ k · tr ρ(g⁻¹)`.

## Main results

* `TauCeti.ContinuousRep.IsAttached.charpoly_coeff_mul_charpoly_coeff_eq`: the coefficient
  identity passes to the characteristic polynomials of `ρ(x)` and `σ(x')`.
* `TauCeti.ContinuousRep.IsAttached.trace_apply_eq_mul_trace_inv`: the trace relation.

## Provenance

Adapted from `New.Selmer.isConjSelfDual_of_attached` in
`src/New/Congruences/GaloisRepresentations/AttachedRepresentations.lean` of
https://github.com/leanprover-community/riemann-hypothesis (commit `bc0e48a9c6`, Apache 2.0,
Copyright 2026 Anthropic, PBC), there for the Hecke polynomials of an eigenform and complex
conjugation; here for any two attached systems with the coefficient identity along most Frobenii.
-/

public section

open Filter Topology Module Polynomial TauCeti.GaloisRep

namespace TauCeti.ContinuousRep.IsAttached

variable {F H H' K M N : Type*} [Field F] [TopologicalSpace H] [Monoid H'] [TopologicalSpace H']
  [Field K] [TopologicalSpace K] [IsTopologicalRing K] [T2Space K]
  [AddCommGroup M] [Module K M] [FiniteDimensional K M] [TopologicalSpace M] [IsModuleTopology K M]
  [AddCommGroup N] [Module K N] [FiniteDimensional K N] [TopologicalSpace N] [IsModuleTopology K N]
  {σ : ContinuousRep H' K N}
  {P P' : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F) → K[X]}
  {j : H → Field.absoluteGaloisGroup F} {j' : H' → Field.absoluteGaloisGroup F}
  {a : Field.absoluteGaloisGroup F → K} {k : ℕ}

/-- Let `ρ` be attached to `P` through `j` and `σ` to `P'` through `j'`. If
`P(y)₀ · P'(y)ₖ = a(y.frob) · P(y)₁` along most Frobenius data, with `a` continuous at `j x`, then
the characteristic polynomials of `ρ(x)` and `σ(x')` satisfy the same identity, with `a(j x)`,
whenever `j x = j' x'` and most Frobenii at `j x` is a proper filter. -/
theorem charpoly_coeff_mul_charpoly_coeff_eq [Monoid H] {ρ : ContinuousRep H K M}
    (hρ : ρ.IsAttached P j) (hσ : σ.IsAttached P' j') {x : H} {x' : H'} (hxx' : j x = j' x')
    (ha : ContinuousAt a (j x))
    (hP : ∀ᶠ y in mostFrobenii F,
      (P y.place).coeff 0 * (P' y.place).coeff k = a y.frob * (P y.place).coeff 1)
    [NeBot (mostFrobeniiAt F (j x))] :
    (ρ x).charpoly.coeff 0 * (σ x').charpoly.coeff k = a (j x) * (ρ x).charpoly.coeff 1 := by
  -- Along most Frobenii at `j x`, each side of the identity for `P`, `P'` tends to the same side
  -- for the characteristic polynomials.
  have h' := hσ.tendsto_charpoly_coeff x' k
  rw [← hxx'] at h'
  exact tendsto_nhds_unique_of_eventuallyEq ((hρ.tendsto_charpoly_coeff x 0).mul h')
    ((ha.tendsto.comp (tendsto_frob_mostFrobeniiAt (j x))).mul (hρ.tendsto_charpoly_coeff x 1))
    ((mostFrobeniiAt_le_mostFrobenii (j x)) hP)

/-- **Conjugate self-duality on traces from attachment.** Let `ρ`, a representation of a group of
dimension `k + 1`, be attached to `P` through `j`, and `σ`, of the same dimension, to `P'` through
`j'`. If `P(y)₀ · P'(y)ₖ = a(y.frob) · P(y)₁` along most Frobenius data, with `a` continuous at
`j x`, then `tr σ(x') = a(j x) · tr ρ(x⁻¹)` whenever `j x = j' x'` and most Frobenii at `j x` is a
proper filter. -/
theorem trace_apply_eq_mul_trace_inv [Group H] {ρ : ContinuousRep H K M}
    (hρ : ρ.IsAttached P j) (hσ : σ.IsAttached P' j') {x : H} {x' : H'} (hxx' : j x = j' x')
    (ha : ContinuousAt a (j x)) (hM : finrank K M = k + 1) (hN : finrank K N = finrank K M)
    (hP : ∀ᶠ y in mostFrobenii F,
      (P y.place).coeff 0 * (P' y.place).coeff k = a y.frob * (P y.place).coeff 1)
    [NeBot (mostFrobeniiAt F (j x))] :
    LinearMap.trace K N (σ x') = a (j x) * LinearMap.trace K M (ρ x⁻¹) :=
  LinearMap.trace_eq_mul_trace_of_coeff_mul_coeff_eq (by rw [← map_mul, mul_inv_cancel, map_one])
    hN (by simpa [hM] using charpoly_coeff_mul_charpoly_coeff_eq hρ hσ hxx' ha hP)

end TauCeti.ContinuousRep.IsAttached
