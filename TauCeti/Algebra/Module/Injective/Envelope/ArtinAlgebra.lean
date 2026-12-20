/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.FiniteLength
public import TauCeti.Algebra.Module.Injective.Envelope.Basic
import TauCeti.RingTheory.Artinian.FiniteLength
import TauCeti.RingTheory.MatlisDuality.ArtinAlgebra

/-!
# Finite length of essential extensions over Artin algebras

A finite module over an Artin algebra admits a finite injective envelope by Matlis duality.
Every essential extension of that module embeds into this envelope and hence has finite length.
-/

public section

namespace TauCeti

universe u v w

variable (R : Type u) [CommRing R] [IsArtinianRing R] {A : Type v} [Ring A] [Algebra R A]
  [Module.Finite R A]

include R in
/-- An essential extension of a finitely generated module over an Artin algebra has finite
length. The extension itself need not be injective. -/
theorem IsEssential.isFiniteLength_of_finite {N : Type w} [AddCommGroup N] [Module A N]
    {p : Submodule A N} [Module.Finite A p] (h : IsEssential p) : IsFiniteLength A N := by
  let := Module.restrictScalars R A p
  have := IsScalarTower.restrictScalars R A p
  obtain ⟨J, _, _, _, g, hg⟩ := exists_isInjectiveEnvelope_finite R (A := A) p
  have : Small.{max u v} A := small_max A
  have := hg.moduleInjective
  have hp : IsEssential (LinearMap.range p.subtype) := by rwa [Submodule.range_subtype]
  obtain ⟨a, -, ha⟩ := hp.exists_injective p.subtype_injective hg.injective
  have := IsArtinianRing.of_finite R A
  exact (TauCeti.isFiniteLength_of_finite A J).of_injective ha

end TauCeti
