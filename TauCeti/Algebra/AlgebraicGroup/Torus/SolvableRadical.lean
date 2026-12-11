/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Solvable.Radical.Construction
public import TauCeti.Algebra.AlgebraicGroup.Torus.Basic
import TauCeti.Algebra.AlgebraicGroup.Solvable.Radical.Characteristic
import TauCeti.Algebra.AlgebraicGroup.Torus.SmoothConnected

/-!
# The solvable radical of a torus

A torus over a field is smooth, geometrically connected and commutative, hence geometrically
solvable. So its solvable radical is the whole torus: the defining Hopf ideal of the solvable
radical is zero.

## Main declarations

* `TauCeti.torusCommHopfAlgProperty.solvableRadicalDefiningIdeal_eq_bot`: the solvable radical of
  a torus is the whole torus.
-/

public section

namespace TauCeti

universe u

namespace torusCommHopfAlgProperty

variable {k : Type u} [Field k] {G : FiniteTypeCommHopfAlgCat.{u, u} k}

/-- **The solvable radical of a torus is the whole torus.** A torus is smooth, geometrically
connected and commutative, hence geometrically solvable. Consequently, over an algebraically
closed field a torus is its own unique Borel subgroup and its only parabolic subgroup, and its only
proper homogeneous quotient is the point (see
`HopfIdeal.isParabolicOverAlgClosed_iff_eq_bot_of_solvableRadicalDefiningIdeal_eq_bot` and
`HopfIdeal.isProper_projectiveOrbitToSpec_iff_eq_bot_of_solvableRadicalDefiningIdeal_eq_bot`). -/
@[grind →]
theorem solvableRadicalDefiningIdeal_eq_bot (hG : torusCommHopfAlgProperty k G) :
    FiniteTypeCommHopfAlgCat.solvableRadicalDefiningIdeal G = ⊥ := by
  have := hG.isCocomm
  exact (FiniteTypeCommHopfAlgCat.solvableRadicalDefiningIdeal_eq_bot_iff G).mpr
    ⟨hG.geometricallyConnected, (smoothCommHopfAlgProperty_iff _).mp hG.smooth,
      geometricallySolvablePointsCommHopfAlgProperty_of_isCocomm k G.obj⟩

end torusCommHopfAlgProperty

end TauCeti
