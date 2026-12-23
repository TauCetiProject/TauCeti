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

Let `F` be a field and `ρ` a finite-dimensional continuous representation of `G_F` over a Hausdorff
topological field `K`, attached to a system `P` of polynomials along most Frobenii, and also,
read through an involution `c` of `G_F`, attached to a second system `P'`. If, along most
Frobenius data `y`, the coefficients satisfy
`P(y)₀ · P'(y)ₖ = χ(y.frob) ^ k · P(y)₁` for a continuous `χ : G_F → K`, where `k + 1` is the
dimension, then `tr ρ(c g) = χ(g) ^ k · tr ρ(g⁻¹)` at every `g` where most Frobenii at `g` is a
proper filter (`TauCeti.ContinuousRep.IsAttached.trace_apply_eq_mul_trace_inv`).

For a representation attached to the Hecke polynomials of an eigenform on a unitary group, `c` is
complex conjugation, `P' w` is `P` at the conjugate place of `w`, and the coefficient identity is
the duality of the Hecke operators at `w` and its conjugate place, with `χ` the inverse cyclotomic
character.

## Main results

* `TauCeti.ContinuousRep.IsAttached.charpoly_coeff_mul_charpoly_coeff_eq`: the coefficient
  identity passes to the characteristic polynomials of `ρ(g)` and `ρ(c g)`.
* `TauCeti.ContinuousRep.IsAttached.trace_apply_eq_mul_trace_inv`: conjugate self-duality on
  traces.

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

variable {F K M : Type*} [Field F] [Field K] [TopologicalSpace K] [IsTopologicalRing K]
  [T2Space K] [AddCommGroup M] [Module K M] [FiniteDimensional K M] [TopologicalSpace M]
  [IsModuleTopology K M]
  {ρ : ContinuousRep (Field.absoluteGaloisGroup F) K M}
  {P P' : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F) → K[X]}
  {c : Field.absoluteGaloisGroup F → Field.absoluteGaloisGroup F}
  {χ : Field.absoluteGaloisGroup F → K} {k : ℕ}

/-- Let `ρ` be attached to `P`, and, read through `c` with `c (c g) = g`, to `P'`. If
`P(y)₀ · P'(y)ₖ = χ(y.frob) ^ k · P(y)₁` along most Frobenius data, with `χ` continuous, then the
characteristic polynomials of `ρ(g)` and `ρ(c g)` satisfy the same identity at every `g` where
most Frobenii is a proper filter. -/
theorem charpoly_coeff_mul_charpoly_coeff_eq (hρ : ρ.IsAttached P id) (hρc : ρ.IsAttached P' c)
    (hc : ∀ g, c (c g) = g) (hχ : Continuous χ)
    (hP : ∀ᶠ y in mostFrobenii F,
      (P y.place).coeff 0 * (P' y.place).coeff k = χ y.frob ^ k * (P y.place).coeff 1)
    (g : Field.absoluteGaloisGroup F) [NeBot (mostFrobeniiAt F g)] :
    (ρ g).charpoly.coeff 0 * (ρ (c g)).charpoly.coeff k =
      χ g ^ k * (ρ g).charpoly.coeff 1 := by
  -- Along most Frobenii at `g`, each side of the identity for `P`, `P'` tends to the same side
  -- for the characteristic polynomials.
  have h₀ : Tendsto (fun y ↦ (P y.place).coeff 0) (mostFrobeniiAt F g)
      (𝓝 ((ρ g).charpoly.coeff 0)) := hρ.tendsto_charpoly_coeff g 0
  have h₁ : Tendsto (fun y ↦ (P y.place).coeff 1) (mostFrobeniiAt F g)
      (𝓝 ((ρ g).charpoly.coeff 1)) := hρ.tendsto_charpoly_coeff g 1
  have h' := hρc.tendsto_charpoly_coeff (c g) k
  rw [hc] at h'
  exact tendsto_nhds_unique_of_eventuallyEq (h₀.mul h')
    ((((hχ.tendsto g).comp (tendsto_frob_mostFrobeniiAt g)).pow k).mul h₁)
    ((mostFrobeniiAt_le_mostFrobenii g) hP)

/-- **Conjugate self-duality on traces from attachment.** Let `ρ` of dimension `k + 1` be attached
to `P`, and, read through `c` with `c (c g) = g`, to `P'`. If
`P(y)₀ · P'(y)ₖ = χ(y.frob) ^ k · P(y)₁` along most Frobenius data, with `χ` continuous, then
`tr ρ(c g) = χ(g) ^ k · tr ρ(g⁻¹)` at every `g` where most Frobenii is a proper filter. -/
theorem trace_apply_eq_mul_trace_inv (hρ : ρ.IsAttached P id) (hρc : ρ.IsAttached P' c)
    (hc : ∀ g, c (c g) = g) (hχ : Continuous χ) (hk : finrank K M = k + 1)
    (hP : ∀ᶠ y in mostFrobenii F,
      (P y.place).coeff 0 * (P' y.place).coeff k = χ y.frob ^ k * (P y.place).coeff 1)
    (g : Field.absoluteGaloisGroup F) [NeBot (mostFrobeniiAt F g)] :
    LinearMap.trace K M (ρ (c g)) = χ g ^ k * LinearMap.trace K M (ρ g⁻¹) :=
  LinearMap.trace_eq_mul_trace_of_coeff_mul_coeff_eq (by rw [← map_mul, mul_inv_cancel, map_one])
    rfl (by simpa [hk] using charpoly_coeff_mul_charpoly_coeff_eq hρ hρc hc hχ hP g)

end TauCeti.ContinuousRep.IsAttached
