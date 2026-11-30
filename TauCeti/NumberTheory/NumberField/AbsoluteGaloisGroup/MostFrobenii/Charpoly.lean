/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.MostFrobenii.Basic
public import TauCeti.Topology.Instances.Matrix
import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.MostFrobenii.Density

/-!
# Characteristic polynomial and trace limits along most Frobenii

Let `F` be a field, `G_F = Field.absoluteGaloisGroup F`, and `K` a topological commutative ring.
Suppose `j : H → G_F` maps neighborhoods of `x` to neighborhoods of `j x`, `ρ : H → Matrix n n K`
is continuous at `x`, and `P : HeightOneSpectrum (𝓞 F) → K[X]` approximates `(ρ ·).charpoly` at a
given coefficient index `i` in every neighborhood of `0` along `TauCeti.GaloisRep.mostFrobenii F`.
Then `y ↦ (P y.place).coeff i` tends to `(ρ x).charpoly.coeff i` along `mostFrobeniiAt F (j x)`
(`TauCeti.GaloisRep.tendsto_charpoly_coeff_mostFrobeniiAt`).

Over a number field `F` and a Hausdorff topological commutative ring `K`, properness of
`mostFrobeniiAt F (j x)` (`TauCeti.GaloisRep.instNeBotMostFrobeniiAt`) implies that two matrix
maps `ρ`, `σ` continuous at `x`, `x'` that approximate the same polynomial system `P` separately
at each coefficient index `i` along `mostFrobenii F` have equal characteristic polynomials and
equal traces whenever `j x = j' x'` (`TauCeti.GaloisRep.charpoly_eq_of_mostFrobenii`,
`TauCeti.GaloisRep.trace_eq_of_mostFrobenii`).

## Main results

* `TauCeti.GaloisRep.tendsto_charpoly_coeff_mostFrobeniiAt`: convergence of Frobenius polynomial
  coefficients at a fixed index `i` to `(ρ x).charpoly.coeff i` along `mostFrobeniiAt F (j x)`.
* `TauCeti.GaloisRep.charpoly_eq_of_mostFrobenii`, `TauCeti.GaloisRep.trace_eq_of_mostFrobenii`:
  two locally continuous matrix maps approximating the same polynomial system coefficientwise along
  `mostFrobenii F` have equal characteristic polynomials and equal traces at matching elements.

## Provenance

Adapted and generalized (from ultrametric `ℚ̄_ℓ`-valued group homomorphisms to arbitrary
topological commutative rings and local continuity/openness) from
`New.GaloisRep.Attached.tendsto_charpoly_coeff` and `New.GaloisRep.Attached.trace_eq` in
`grh/src/Lib/GaloisRep/Main/AttachedRepresentations.lean` of `grh-lean`
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open Filter Topology NumberField IsDedekindDomain
open scoped Polynomial

namespace TauCeti.GaloisRep

variable {F : Type*} [Field F]

/-- If `j : H → G_F` maps neighborhoods of `x` to neighborhoods of `j x`, `ρ : H → Matrix n n K` is
continuous at `x` over a topological commutative ring `K`, and for a fixed index `i` the difference
`((ρ z).charpoly - P y.place).coeff i` eventually lies in every neighborhood of `0` along
`mostFrobenii F` for all `z` with `j z = y.frob`, then `(P y.place).coeff i` tends to
`(ρ x).charpoly.coeff i` along `mostFrobeniiAt F (j x)`. -/
theorem tendsto_charpoly_coeff_mostFrobeniiAt {H K n : Type*} [TopologicalSpace H]
    [CommRing K] [TopologicalSpace K] [IsTopologicalRing K] [Fintype n] [DecidableEq n]
    {j : H → Field.absoluteGaloisGroup F} {x : H} (hj : ∀ s ∈ 𝓝 x, j '' s ∈ 𝓝 (j x))
    {ρ : H → Matrix n n K} (hρ : ContinuousAt ρ x)
    {P : HeightOneSpectrum (𝓞 F) → K[X]} (i : ℕ)
    (h_approx : ∀ U ∈ 𝓝 (0 : K), ∀ᶠ y : FrobeniusDatum F in mostFrobenii F,
      ∀ z : H, j z = y.frob → ((ρ z).charpoly - P y.place).coeff i ∈ U) :
    Tendsto (fun y : FrobeniusDatum F ↦ (P y.place).coeff i) (mostFrobeniiAt F (j x))
      (𝓝 ((ρ x).charpoly.coeff i)) := by
  refine tendsto_mostFrobeniiAt_of_approx hj
    ((Matrix.continuous_charpoly_coeff i).continuousAt.comp hρ)
    (a := fun w ↦ (P w).coeff i) (fun U hU ↦ ?_)
  filter_upwards [h_approx U hU] with y hy z hzy
  simpa [Polynomial.coeff_sub] using hy z hzy

/-- Over a number field `F` and a Hausdorff topological commutative ring `K`, two matrix-valued
maps continuous at `x` and `x'` that approximate the same polynomial system `P` separately at each
coefficient index `i` in every neighborhood of `0` along `mostFrobenii F` have equal characteristic
polynomials whenever `j x = j' x'` and `j`, `j'` send neighborhoods of `x`, `x'` to neighborhoods
of `j x`, `j' x'`. -/
theorem charpoly_eq_of_mostFrobenii [NumberField F] {H H' K n n' : Type*} [TopologicalSpace H]
    [TopologicalSpace H'] [CommRing K] [TopologicalSpace K] [IsTopologicalRing K] [T2Space K]
    [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
    {j : H → Field.absoluteGaloisGroup F} {j' : H' → Field.absoluteGaloisGroup F}
    {x : H} {x' : H'} (hj : ∀ s ∈ 𝓝 x, j '' s ∈ 𝓝 (j x))
    (hj' : ∀ s ∈ 𝓝 x', j' '' s ∈ 𝓝 (j' x'))
    {ρ : H → Matrix n n K} (hρ : ContinuousAt ρ x)
    {σ : H' → Matrix n' n' K} (hσ : ContinuousAt σ x')
    {P : HeightOneSpectrum (𝓞 F) → K[X]}
    (hρ_approx : ∀ i : ℕ, ∀ U ∈ 𝓝 (0 : K), ∀ᶠ y : FrobeniusDatum F in mostFrobenii F,
      ∀ z : H, j z = y.frob → ((ρ z).charpoly - P y.place).coeff i ∈ U)
    (hσ_approx : ∀ i : ℕ, ∀ U ∈ 𝓝 (0 : K), ∀ᶠ y : FrobeniusDatum F in mostFrobenii F,
      ∀ z : H', j' z = y.frob → ((σ z).charpoly - P y.place).coeff i ∈ U)
    (hxx' : j x = j' x') :
    (ρ x).charpoly = (σ x').charpoly :=
  AddMonoidAlgebra.ext <| Finsupp.ext fun i ↦
    tendsto_nhds_unique (tendsto_charpoly_coeff_mostFrobeniiAt hj hρ i (hρ_approx i))
      (hxx' ▸ tendsto_charpoly_coeff_mostFrobeniiAt hj' hσ i (hσ_approx i))

/-- Over a number field `F` and a Hausdorff topological commutative ring `K`, two matrix-valued
maps continuous at `x` and `x'` that approximate the same polynomial system `P` separately at each
coefficient index `i` in every neighborhood of `0` along `mostFrobenii F` have equal traces
whenever `j x = j' x'` and `j`, `j'` send neighborhoods of `x`, `x'` to neighborhoods of `j x`,
`j' x'`. -/
theorem trace_eq_of_mostFrobenii [NumberField F] {H H' K n n' : Type*} [TopologicalSpace H]
    [TopologicalSpace H'] [CommRing K] [TopologicalSpace K] [IsTopologicalRing K] [T2Space K]
    [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
    {j : H → Field.absoluteGaloisGroup F} {j' : H' → Field.absoluteGaloisGroup F}
    {x : H} {x' : H'} (hj : ∀ s ∈ 𝓝 x, j '' s ∈ 𝓝 (j x))
    (hj' : ∀ s ∈ 𝓝 x', j' '' s ∈ 𝓝 (j' x'))
    {ρ : H → Matrix n n K} (hρ : ContinuousAt ρ x)
    {σ : H' → Matrix n' n' K} (hσ : ContinuousAt σ x')
    {P : HeightOneSpectrum (𝓞 F) → K[X]}
    (hρ_approx : ∀ i : ℕ, ∀ U ∈ 𝓝 (0 : K), ∀ᶠ y : FrobeniusDatum F in mostFrobenii F,
      ∀ z : H, j z = y.frob → ((ρ z).charpoly - P y.place).coeff i ∈ U)
    (hσ_approx : ∀ i : ℕ, ∀ U ∈ 𝓝 (0 : K), ∀ᶠ y : FrobeniusDatum F in mostFrobenii F,
      ∀ z : H', j' z = y.frob → ((σ z).charpoly - P y.place).coeff i ∈ U)
    (hxx' : j x = j' x') :
    (ρ x).trace = (σ x').trace := by
  have hcp := charpoly_eq_of_mostFrobenii hj hj' hρ hσ hρ_approx hσ_approx hxx'
  rw [Matrix.trace_eq_neg_charpoly_nextCoeff, Matrix.trace_eq_neg_charpoly_nextCoeff, hcp]

end TauCeti.GaloisRep
