/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LocalField.Basic
public import TauCeti.RingTheory.AdicCompletion.Pow
public import TauCeti.RingTheory.Henselian.Basic
import TauCeti.NumberTheory.LocalField.AlgebraicExtension.Basic
import TauCeti.RingTheory.Henselian.Integral
import TauCeti.RingTheory.Valuation.ValuativeRel.Henselian

/-!
# Henselianity of nonarchimedean local fields

The integer ring of a nonarchimedean local field is complete for the topology of its maximal
ideal, and is therefore a Henselian local ring. It is also complete for the adic topology of every
positive power `𝓂[K] ^ (n + 1)` of the maximal ideal, which defines the same topology, and is
therefore Henselian at each of them: a simple approximate root modulo `𝓂[K] ^ (n + 1)` lifts to a
root congruent to it modulo `𝓂[K] ^ (n + 1)`.

The integer ring of an infinite algebraic extension need not be complete, but it is still Henselian,
because it is integral over the integer ring of the local field.

## Main results

* `TauCeti.isAdicComplete_maximalIdeal_integer`: the integer ring is complete for the topology of
  its maximal ideal.
* `TauCeti.henselianLocalRing_integer`: the integer ring of a nonarchimedean local field is a
  Henselian local ring.
* `TauCeti.henselianLocalRing_integer_of_isAlgebraic`: the integer ring of an algebraic extension of
  a nonarchimedean local field is a Henselian local ring.
* `TauCeti.henselianLocalRing_valuationSubring`: the same Henselian structure for the valuation
  subring used by valuation-based reduction APIs.
* `TauCeti.isAdicComplete_maximalIdeal_pow_succ`: the integer ring is complete for the adic
  topology of each positive power of its maximal ideal, hence Henselian at it through Mathlib's
  `IsAdicComplete.henselianRing`.
* `ValuativeExtension.of_isNonarchimedeanLocalField`: the valuations in any extension of
  nonarchimedean local fields are compatible.
-/

public section

open IsLocalRing ValuativeRel

namespace TauCeti

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- The integer ring of a nonarchimedean local field is complete for the topology of its maximal
ideal. Mathlib records this for the uniformity attached to the topological additive group `K`. -/
instance isAdicComplete_maximalIdeal_integer : IsAdicComplete 𝓂[K] 𝒪[K] := by
  let _ := IsTopologicalAddGroup.rightUniformSpace K
  let _ := isUniformAddGroup_of_addCommGroup (G := K)
  infer_instance

/-- The integer ring of a nonarchimedean local field is a Henselian local ring: it is local and
complete for the topology of its maximal ideal. -/
instance henselianLocalRing_integer : HenselianLocalRing 𝒪[K] where
  is_henselian := (IsAdicComplete.henselianLocalRing 𝒪[K]).is_henselian

/-- The integer ring of an algebraic extension `M` of a nonarchimedean local field `K` is a
Henselian local ring, since it is integral over the integer ring of `K`. The extension may be
infinite, and then the integer ring need not be complete. -/
theorem henselianLocalRing_integer_of_isAlgebraic (M : Type*) [Field M] [Algebra K M]
    [Algebra.IsAlgebraic K M] [ValuativeRel M] [ValuativeExtension K M] :
    HenselianLocalRing 𝒪[M] :=
  have : Algebra.IsIntegral 𝒪[K] 𝒪[M] :=
    .of_surjective (integerRingEquivIntegralClosure K M).symm.toAlgHom
      (integerRingEquivIntegralClosure K M).symm.surjective
  TauCeti.HenselianLocalRing.of_isDomain_of_isIntegral 𝒪[K] 𝒪[M]

/-- The valuation subring of a nonarchimedean local field is Henselian. -/
instance henselianLocalRing_valuationSubring : HenselianLocalRing (valuation K).valuationSubring :=
  -- Mathlib defines `Valuation.valuationSubring` by extending `Valuation.integer`, so both
  -- presentations inherit the same ring structure on the same subtype.
  inferInstanceAs (HenselianLocalRing 𝒪[K])

/-- The integer ring of a nonarchimedean local field is complete for the adic topology of every
positive power of its maximal ideal, because the `𝓂[K] ^ (n + 1)`-adic filtration is cofinal in the
`𝓂[K]`-adic one. -/
instance isAdicComplete_maximalIdeal_pow_succ (n : ℕ) :
    IsAdicComplete (𝓂[K] ^ (n + 1)) 𝒪[K] :=
  IsAdicComplete.pow n.succ_ne_zero

/-- The valuations in any extension `L/K` of nonarchimedean local fields are compatible. -/
theorem _root_.ValuativeExtension.of_isNonarchimedeanLocalField (L : Type*) [Field L]
    [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra K L] :
    ValuativeExtension K L :=
  .of_finite_residueField K L

end TauCeti
