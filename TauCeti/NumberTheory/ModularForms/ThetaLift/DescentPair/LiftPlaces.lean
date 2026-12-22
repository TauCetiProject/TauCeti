/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.ThetaLift.DescentPair.Basic
import TauCeti.NumberTheory.ArithmeticDirichletSeries.DirichletDensity.PrimeDensity

/-!
# Infinitely many places off the level of a descent pair

For a descent pair `O`, infinitely many finite places `w` of the CM field are split,
`conj w ≠ w`, and lie with their conjugates off the level places of `O`
(`TauCeti.ThetaLift.DescentPair.infinite_liftPlaces`): the places of prime norm are infinite in
number, and only finitely many of them are fixed by conjugation.

## Attribution

Adapted from `New.Selmer.frequently_isSplit_notMem_places`
(`src/New/Congruences/GaloisRepresentations/SelmerHypotheses.lean`) of
leanprover-community/riemann-hypothesis
(https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6`, Apache 2.0,
descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC).
-/

public section

open IsDedekindDomain NumberField

namespace TauCeti.ThetaLift.DescentPair

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} {r : Type*}
  [Fintype r] [DecidableEq r] {n : ℕ} (O : DescentPair Φ r n)

/-- Infinitely many finite places are split and lie, together with their conjugates, off the
level places of a descent pair. -/
theorem infinite_liftPlaces : O.liftPlaces.Infinite := by
  have hfin : ({w | (Ideal.absNorm w.asIdeal).Prime ∧ w.conjPlace = w} ∪
      ((O.levelPlaces : Set (HeightOneSpectrum (𝓞 E))) ∪
        HeightOneSpectrum.conjPlace ⁻¹' O.levelPlaces)).Finite :=
    (TauCeti.NumberField.IsCMField.finite_prime_absNorm_and_conjPlace_eq E).union <|
      O.levelPlaces.finite_toSet.union <|
      O.levelPlaces.finite_toSet.preimage
        (Function.Involutive.injective HeightOneSpectrum.conjPlace_conjPlace).injOn
  refine ((TauCeti.infinite_setOf_prime_absNorm (K := E)).sdiff hfin).mono fun w hw ↦ ?_
  simp only [Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_union, Set.mem_preimage, Finset.mem_coe,
    not_or, not_and] at hw
  exact O.mem_liftPlaces.2 ⟨hw.2.1 hw.1, hw.2.2.1, hw.2.2.2⟩

end TauCeti.ThetaLift.DescentPair
