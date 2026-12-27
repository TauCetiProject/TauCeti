/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.One.Cubical
public import TauCeti.AlgebraicTopology.Singular.AddCircle
import TauCeti.Topology.Homotopy.GenLoop.Homeomorph

/-!
# The cubical class of the circuit of `ℝ / pℤ`

The circuit `t ↦ [t p]` of the circle `ℝ / pℤ`, read as a singular `1`-cube
(`AddCircle.circuitGenLoop`), is a cycle of the normalized cubical chains. The cubical–simplicial
comparison carries its class to **minus** the circuit class `AddCircle.fundamentalClass p`
(`AddCircle.singularCubicalHomologyIso_inv_cubicalHurewicz_circuitGenLoop`): the comparison sends
the cubical Hurewicz class of a loop to its Hurewicz class, which is minus the class of the
singular `1`-simplex it traces. The sign comes from the two boundary conventions: the cubical
boundary of a `1`-cube `c` is `c(0) - c(1)`, while the simplicial boundary of a `1`-simplex `σ` is
`σ(1) - σ(0)`. This is the analogue for `AddCircle p` of
`TauCeti.singularCubicalHomologyIso_inv_cubicalHurewicz_circleGenLoop`.

## Main definitions

* `AddCircle.circuitGenLoop p`: the circuit `t ↦ [t p]` as a generalized loop of `ℝ / pℤ`.

## Main results

* `AddCircle.singularCubicalHomologyIso_inv_cubicalHurewicz_circuitGenLoop`: the cubical circuit is
  minus the singular circuit class.

## References

* W. S. Massey, *Singular Homology Theory*, GTM 70, Springer, 1980, Chapter II (the cubical
  boundary).
-/

public section

noncomputable section

open CategoryTheory TauCeti unitInterval
open scoped Topology.Homotopy

namespace AddCircle

variable (p : ℝ)

/-- The circuit `t ↦ [t p]` of `AddCircle p` as a generalized loop at `0`, that is, as a singular
`1`-cube whose boundary is the base point. -/
def circuitGenLoop : Ω^ (Fin 1) (AddCircle p) ((0 : ℝ) : AddCircle p) :=
  (genLoopEquivOfUnique (Fin 1)).symm (zsmulLoop p 0 1)

/-- The circuit is the generalized loop of the loop `AddCircle.zsmulLoop p 0 1`. -/
theorem circuitGenLoop_def :
    circuitGenLoop p = (genLoopEquivOfUnique (Fin 1)).symm (zsmulLoop p 0 1) :=
  (rfl)

/-- The circuit sends `y` to the class of `y 0 * p`. -/
@[simp]
theorem circuitGenLoop_apply (y : Fin 1 → I) :
    circuitGenLoop p y = (((y 0 : ℝ) * p : ℝ) : AddCircle p) := by
  rw [circuitGenLoop_def, GenLoop.genLoopEquivOfUnique_symm_apply, zsmulLoop_zero_apply_eq_coe,
    Int.cast_one, one_mul, mul_comm, Fin.default_eq_zero]

/-- **The cubical circuit is minus the singular circuit class.** The cubical–simplicial comparison
carries the class of the circuit `t ↦ [t p]`, read as a cubical cycle, to minus the circuit class
of `AddCircle p`: the cubical boundary of a `1`-cube `c` is `c(0) - c(1)`, while the simplicial
boundary of a `1`-simplex `σ` is `σ(1) - σ(0)`. -/
theorem singularCubicalHomologyIso_inv_cubicalHurewicz_circuitGenLoop :
    (singularCubicalHomologyIso ℤ (TopCat.of (AddCircle p)) 1).inv
      (GenLoop.cubicalHurewicz ℤ (circuitGenLoop p)) = -fundamentalClass p := by
  have h := (GenLoop.singularCubicalHomologyIso_inv_cubicalHurewicz ℤ (circuitGenLoop p)).trans
    (GenLoop.hurewicz_hom_one_eq_neg_loopClass (circuitGenLoop p))
  rwa [circuitGenLoop, Equiv.apply_symm_apply, ← fundamentalClass_def] at h

end AddCircle
