/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Normalization.ProjectiveLine.Basic
public import TauCeti.RingTheory.IntegralClosure.MvPolynomial
import TauCeti.FieldTheory.IntermediateField.Adjoin.Inv

/-!
# Finiteness of the normalized projective line over its charts

Let `R` be a Noetherian domain with fraction field `K`, let `B` be a field containing `K`, and let
`u ∈ B` be transcendental over `R`. The normalization `projectiveLineNormalization R u` of `ℙ¹_R`
in `B` is glued from the spectra of the integral closures `A₀` of `R[u]` and `A∞` of `R[u⁻¹]` in
`B`. Its normalization map to `ℙ¹_R` is finite exactly when `A₀` is a finite `R[u]`-module and `A∞`
is a finite `R[u⁻¹]`-module. This file proves both finiteness statements in the two classical
cases:

* `R` is Japanese and `B` is a finite (or just finitely generated) extension of `K(u) = K⟮u⟯`,
  with no separability assumed. Nagata domains, in particular excellent ones such as `ℤ`, rings of
  integers of number fields and their localizations, are Noetherian and Japanese; so are fields.
* `R` is integrally closed and `B` is a finite separable extension of `K(u)`.

For a one-variable function field `B = F` over `K` and a transcendental `u = t ∈ F`, this is the
finiteness of the normalization map of the model `X_{F,t}` over `Spec R`, the input from which
its properness over `Spec R` follows. The chart at infinity reduces to the finite chart for
`u⁻¹`, which is transcendental as well and generates the same field `K(u⁻¹) = K(u)`.

## Main results

* `TauCeti.AlgebraicGeometry.projectiveLineNormalization.finite_finiteChart_of_isJapanese` and
  `TauCeti.AlgebraicGeometry.projectiveLineNormalization.finite_infinityChart_of_isJapanese`: over
  a Noetherian Japanese domain, `A₀` is finite over `R[u]` and `A∞` over `R[u⁻¹]`.
* `TauCeti.AlgebraicGeometry.projectiveLineNormalization.finite_finiteChart_of_isSeparable` and
  `TauCeti.AlgebraicGeometry.projectiveLineNormalization.finite_infinityChart_of_isSeparable`: the
  same over a Noetherian integrally closed domain when `B / K(u)` is finite separable.

## References

* The Stacks Project, Section 29.54 (0BAK), in particular Lemma 29.54.14 (0AVK): finiteness of
  normalization over a Nagata base.
* The Stacks Project, Lemma 10.161.8 (032L): the integral closure of a Noetherian normal domain in
  a finite separable extension of its fraction field is finite.
-/

public section

open scoped _root_.IntermediateField
open Algebra

namespace TauCeti.AlgebraicGeometry.projectiveLineNormalization

universe u v

variable {R : Type u} {B : Type u} [CommRing R] [Field B] [Algebra R B] (K : Type v) [Field K]
  [Algebra K B] {u : Bˣ}

/-- The inverse of a transcendental unit is transcendental. -/
private theorem transcendental_inv (hu : Transcendental R (u : B)) :
    Transcendental R ((u⁻¹ : Bˣ) : B) := by
  rw [Units.val_inv_eq_inv_val]
  exact fun h ↦ hu (IsAlgebraic.inv_iff.mp h)

/-- The inverse of a unit generates the same field over `K`. -/
private theorem adjoin_inv_eq (u : Bˣ) : K⟮((u⁻¹ : Bˣ) : B)⟯ = K⟮(u : B)⟯ := by
  rw [Units.val_inv_eq_inv_val, IntermediateField.adjoin_simple_inv]

variable [IsDomain R] [IsNoetherianRing R] [Algebra R K] [IsFractionRing R K]
  [IsScalarTower R K B]

/-- **The normalization of `ℙ¹_R` is finite over the finite chart** when `R` is a Noetherian
Japanese domain (for instance a Nagata domain) with fraction field `K`, `u` is transcendental over
`R` and `B` is finitely generated over `K(u)`: the chart ring `A₀` is a finite `R[u]`-module. -/
theorem finite_finiteChart_of_isJapanese [Ring.IsJapanese R] (hu : Transcendental R (u : B))
    [EssFiniteType K⟮(u : B)⟯ B] : Module.Finite (adjoin R {(u : B)}) (finiteChart R u) :=
  IsIntegralClosure.finite_adjoin_of_isJapanese K hu _

/-- **The normalization of `ℙ¹_R` is finite over the chart at infinity** when `R` is a Noetherian
Japanese domain (for instance a Nagata domain) with fraction field `K`, `u` is transcendental over
`R` and `B` is finitely generated over `K(u)`: the chart ring `A∞` is a finite `R[u⁻¹]`-module. -/
theorem finite_infinityChart_of_isJapanese [Ring.IsJapanese R] (hu : Transcendental R (u : B))
    [EssFiniteType K⟮(u : B)⟯ B] :
    Module.Finite (adjoin R {((u⁻¹ : Bˣ) : B)}) (infinityChart R u) :=
  have : EssFiniteType K⟮((u⁻¹ : Bˣ) : B)⟯ B := adjoin_inv_eq K u ▸ ‹_›
  IsIntegralClosure.finite_adjoin_of_isJapanese K (transcendental_inv hu) _

/-- **The normalization of `ℙ¹_R` is finite over the finite chart** when `R` is a Noetherian
integrally closed domain with fraction field `K`, `u` is transcendental over `R` and `B` is a
finite separable extension of `K(u)`: the chart ring `A₀` is a finite `R[u]`-module. -/
theorem finite_finiteChart_of_isSeparable [IsIntegrallyClosed R] (hu : Transcendental R (u : B))
    [FiniteDimensional K⟮(u : B)⟯ B] [Algebra.IsSeparable K⟮(u : B)⟯ B] :
    Module.Finite (adjoin R {(u : B)}) (finiteChart R u) :=
  IsIntegralClosure.finite_adjoin_of_isSeparable K hu _

/-- **The normalization of `ℙ¹_R` is finite over the chart at infinity** when `R` is a Noetherian
integrally closed domain with fraction field `K`, `u` is transcendental over `R` and `B` is a
finite separable extension of `K(u)`: the chart ring `A∞` is a finite `R[u⁻¹]`-module. -/
theorem finite_infinityChart_of_isSeparable [IsIntegrallyClosed R]
    (hu : Transcendental R (u : B)) [FiniteDimensional K⟮(u : B)⟯ B]
    [Algebra.IsSeparable K⟮(u : B)⟯ B] :
    Module.Finite (adjoin R {((u⁻¹ : Bˣ) : B)}) (infinityChart R u) :=
  have : FiniteDimensional K⟮((u⁻¹ : Bˣ) : B)⟯ B := adjoin_inv_eq K u ▸ ‹_›
  have : Algebra.IsSeparable K⟮((u⁻¹ : Bˣ) : B)⟯ B := adjoin_inv_eq K u ▸ ‹_›
  IsIntegralClosure.finite_adjoin_of_isSeparable K (transcendental_inv hu) _

end TauCeti.AlgebraicGeometry.projectiveLineNormalization
