/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.UniformTilt.Pair.IntegralElements
public import TauCeti.RingTheory.Perfectoid.UniformTilt.OfHom
public import TauCeti.RingTheory.Perfectoid.Padic
public import TauCeti.NumberTheory.Padics.Complex.Basic

/-!
# Checks for rings of integral elements under tilting

On `ℂ_p`, the ring of integral elements whose integral tilt is `ℂ_p♭°` is `ℂ_p°`, and every ring of
integral elements recovered from the tilt contains `p`, which is congruent to `0♯` modulo a
topologically nilpotent element. The isomorphism of canonical reductions kills exactly the classes
of the topologically nilpotent elements of `ℂ_p♭°`.
-/

public section

open TauCeti.Huber TauCeti.Perfectoid

namespace TauCeti.Examples.UniformTiltIntegralElements

variable (p : ℕ) [Fact p.Prime]

local instance : Fact (IsTopologicallyNilpotent (p : ℂ_[p])) :=
  ⟨tendsto_pow_atTop_nhds_zero_of_norm_lt_one (PadicComplex.norm_p_lt_one p)⟩

local instance : IsTateRing (uniformTilt p ℂ_[p]) :=
  (RingHom.id ℂ_[p]).isTateRing_uniformTilt (p := p) continuous_id

-- The ring of integral elements of `ℂ_p` with integral tilt `ℂ_p♭°` is `ℂ_p°`.
example : (uniformTilt.plusSubringOrderIso p).symm
      ⟨powerBoundedSubring (uniformTilt p ℂ_[p]), isRingOfIntegralElements_powerBoundedSubring _⟩ =
    ⟨powerBoundedSubring ℂ_[p], isRingOfIntegralElements_powerBoundedSubring _⟩ := by
  rw [OrderIso.symm_apply_eq, Subtype.ext_iff, uniformTilt.coe_plusSubringOrderIso_apply,
    uniformTilt.plusSubring_powerBoundedSubring]

-- `p = 0♯ + p` with `p` topologically nilpotent, so `p` lies in the ring of integral elements
-- attached to any ring of integral elements of the tilt.
example (C : {C : Subring (uniformTilt p ℂ_[p]) // IsRingOfIntegralElements C}) :
    (p : ℂ_[p]) ∈ ((uniformTilt.plusSubringOrderIso p).symm C).val := by
  have hp : IsTopologicallyNilpotent (p : ℂ_[p]) := Fact.out
  rw [uniformTilt.mem_plusSubringOrderIso_symm_iff]
  exact ⟨mem_powerBoundedSubring.mpr (IsPowerBounded.of_isTopologicallyNilpotent hp), 0,
    C.val.zero_mem, by simpa [uniformTilt.coeff_zero] using hp⟩

-- The isomorphism of canonical reductions kills exactly the topologically nilpotent elements.
example (x : powerBoundedSubring (uniformTilt p ℂ_[p])) :
    uniformTilt.canonicalReductionEquiv p (Ideal.Quotient.mk _ x) = 0 ↔
      IsTopologicallyNilpotent (x : uniformTilt p ℂ_[p]) := by
  rw [map_eq_zero_iff _ (uniformTilt.canonicalReductionEquiv p).injective,
    Ideal.Quotient.eq_zero_iff_mem, mem_topologicallyNilpotentIdeal]

end TauCeti.Examples.UniformTiltIntegralElements
