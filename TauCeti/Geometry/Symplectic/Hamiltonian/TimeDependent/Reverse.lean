/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Ring.Periodic
public import TauCeti.Geometry.Symplectic.Hamiltonian.TimeDependent

/-!
# The time reversal of one-periodic orbits

Let `H : ℝ → V → ℝ` be a time-dependent Hamiltonian on a symplectic vector space. Reversing time,
`t ↦ x(-t)`, turns an orbit `x` of `H_t` into an orbit of the reversed Hamiltonian `-H_{-t}`
(`TauCeti.SymplecticForm.hasDerivAt_comp_neg_reverse_of_hasDerivAt_hamiltonianVectorField`). This
file records the corresponding map `TauCeti.SymplecticForm.periodicOrbitsIn.reverse` between the
sets of one-periodic orbits with values in a set `C`, which is injective
(`TauCeti.SymplecticForm.periodicOrbitsIn.reverse_injective`).
-/

public section

open Function

namespace TauCeti.SymplecticForm

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {omega : SymplecticForm V} {H : ℝ → V → ℝ} {C : Set V}

namespace periodicOrbitsIn

/-- The **time reversal** `t ↦ x(-t)` of a one-periodic orbit `x` of `H` with values in `C`, as a
one-periodic orbit of the reversed Hamiltonian `-H_{-t}` with values in `C`. -/
@[expose] def reverse (x : omega.periodicOrbitsIn H C) :
    omega.periodicOrbitsIn (fun t y ↦ -H (-t) y) C :=
  ⟨fun t ↦ x.val (-t), mem_periodicOrbitsIn.2 ⟨Periodic.comp_neg (periodic x),
    omega.hasDerivAt_comp_neg_reverse_of_hasDerivAt_hamiltonianVectorField (hasDerivAt x),
    fun t ↦ apply_mem x (-t)⟩⟩

@[simp]
theorem coe_reverse (x : omega.periodicOrbitsIn H C) : (reverse x).val = fun t ↦ x.val (-t) :=
  rfl

/-- Different orbits have different time reversals. -/
theorem reverse_injective : Injective (reverse : omega.periodicOrbitsIn H C → _) :=
  fun x y h ↦ Subtype.ext <| funext fun t ↦ by
    simpa using congrFun (congrArg Subtype.val h) (-t)

end periodicOrbitsIn

end TauCeti.SymplecticForm
