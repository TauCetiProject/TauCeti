/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FormalScheme.Dimension
public import TauCeti.AlgebraicGeometry.FormalScheme.Regular
public import TauCeti.RingTheory.AdicRing.Quotient
public import TauCeti.RingTheory.Huber.Padic.Basic

import Mathlib.RingTheory.DiscreteValuationRing.TFAE

/-!
# Examples of the dimension and regularity of formal schemes

The formal spectrum of `ℤ_[p]`, with its `p`-adic topology, has a single point, the maximal
ideal `(p)`. Its underlying space therefore has Krull dimension `0`, while the formal scheme has
dimension `1`, the dimension of its local ring `ℤ_[p]`, and it has pure dimension `1` but not
pure dimension `0`. It is regular, as `ℤ_[p]` is a discrete valuation ring, and its unique point
is closed.
-/

public section

open AlgebraicGeometry IsLocalRing
open TauCeti TauCeti.FormalScheme

namespace TauCeti.Examples.FormalScheme

-- The dimension of `Spf (A ⧸ 𝔞)` is that of `A ⧸ 𝔞`, with the quotient topology.
example (A : Type*) [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsAdicRing A]
    [IsNoetherianRing A] (𝔞 : Ideal A) : (ofSpf (A ⧸ 𝔞)).dim = ringKrullDim (A ⧸ 𝔞) :=
  dim_ofSpf _

variable (p : ℕ) [Fact p.Prime]

-- The one-point formal spectrum `Spf ℤ_[p]` has dimension `1`, not `0`.
example : (ofSpf ℤ_[p]).dim = 1 := by
  rw [dim_ofSpf, IsDiscreteValuationRing.ringKrullDim_eq_one]

-- `Spf ℤ_[p]` has pure dimension `1`: its local ring at its closed point has dimension `1`.
example : (ofSpf ℤ_[p]).HasPureDim 1 :=
  hasPureDim_ofSpf_iff_of_isLocalRing.mpr (IsDiscreteValuationRing.ringKrullDim_eq_one ℤ_[p])

-- Purity recovers the dimension of the nonempty noetherian formal scheme `Spf ℤ_[p]`.
example : (ofSpf ℤ_[p]).dim = 1 :=
  have : Nonempty (ofSpf ℤ_[p]) := ⟨Spf.pointOfIsMaximal (maximalIdeal ℤ_[p])⟩
  (hasPureDim_ofSpf_iff_of_isLocalRing.mpr
    (IsDiscreteValuationRing.ringKrullDim_eq_one ℤ_[p])).dim_eq

-- `Spf ℤ_[p]` does not have pure dimension `0`, although its underlying space is a point.
example : ¬ (ofSpf ℤ_[p]).HasPureDim 0 := by
  rw [hasPureDim_ofSpf_iff_of_isLocalRing, IsDiscreteValuationRing.ringKrullDim_eq_one]
  decide

-- `Spf ℤ_[p]` is regular and hence Cohen–Macaulay.
example : (ofSpf ℤ_[p]).IsRegular := inferInstance

example : (ofSpf ℤ_[p]).IsCohenMacaulay := inferInstance

/-- Every point of `Spf ℤ_[p]` is the maximal ideal `(p)`. -/
theorem asIdeal_eq_maximalIdeal (x : Spf.carrier ℤ_[p]) :
    (x : PrimeSpectrum ℤ_[p]).asIdeal = maximalIdeal ℤ_[p] :=
  ((maximalIdeal.isMaximal _).eq_of_le (x : PrimeSpectrum ℤ_[p]).isPrime.ne_top
    ((Spf.mem_carrier_iff_le (IsLocalRing.isAdic_maximalIdeal ℤ_[p])).mp x.property)).symm

-- The maximal ideal `(p)` is a point of `Spf ℤ_[p]`, since `ℤ_[p]` is `p`-adically complete.
example : (Spf.pointOfIsMaximal (maximalIdeal ℤ_[p]) : PrimeSpectrum ℤ_[p]).asIdeal =
    maximalIdeal ℤ_[p] :=
  Spf.pointOfIsMaximal_asIdeal _

-- Hence the underlying space of `Spf ℤ_[p]` is a single point, of Krull dimension `0`.
example : topologicalKrullDim (Spf.carrier ℤ_[p]) = 0 :=
  have : Subsingleton (Spf.carrier ℤ_[p]) := ⟨fun x y ↦ Subtype.ext <| PrimeSpectrum.ext <|
    (asIdeal_eq_maximalIdeal p x).trans (asIdeal_eq_maximalIdeal p y).symm⟩
  have : Nonempty (TopologicalSpace.IrreducibleCloseds (Spf.carrier ℤ_[p])) :=
    ⟨⟨{Spf.pointOfIsMaximal (maximalIdeal ℤ_[p])}, isIrreducible_singleton, isClosed_discrete _⟩⟩
  (topologicalKrullDim_zero_of_discreteTopology _).antisymm Order.krullDim_nonneg

-- The point of `Spf ℤ_[p]` is closed.
example (x : Spf.carrier ℤ_[p]) : IsClosed ({x} : Set (Spf.carrier ℤ_[p])) :=
  (Spf.isClosed_singleton_iff_isMaximal (IsLocalRing.isAdic_maximalIdeal ℤ_[p])).mpr
    (asIdeal_eq_maximalIdeal p x ▸ maximalIdeal.isMaximal _)

end TauCeti.Examples.FormalScheme
