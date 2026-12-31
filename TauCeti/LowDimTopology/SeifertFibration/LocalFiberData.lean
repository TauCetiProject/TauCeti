/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.LowDimTopology.SeifertFibration

import TauCeti.Analysis.Complex.RootsOfUnity.Circle
import TauCeti.Algebra.Group.Coprime

/-!
# Local fibre data for a fibred solid torus

This file computes the stabilizers of the native model `V(p, q)`, whose circle action on
`D² × S¹` is `t • (z, w) = (t ^ p * z, t ^ q * w)`.

For coprime `p, q`, the core stabilizer is the kernel of the `q`-th power map and has exactly
`|q|` elements, while every off-core stabilizer is trivial. The boundary orbit and the Seifert
pairs of the core are in `TauCeti/LowDimTopology/SeifertFibration/SeifertPair.lean`.

## Main results

* `TauCeti.SolidTorus.fiberStabilizer_eq_ker_zpowGroupHom_of_fst_eq_zero`: the core stabilizer
  is the kernel of the `q`-th power map.
* `TauCeti.SolidTorus.natCard_fiberStabilizer_of_fst_eq_zero`: the core stabilizer
  has `Nat.card = |q|`.
* `TauCeti.SolidTorus.fiberStabilizer_eq_bot_of_fst_ne_zero`: the action is free off the core.

## Reference

P. Orlik, *Seifert Manifolds*, Lecture Notes in Mathematics 291 (1972), §1.7,
printed pp. 11–13.
-/

public noncomputable section

open Set Metric Topology

namespace TauCeti.SolidTorus

/-- The stabilizer of a point of the model fibred solid torus under its defining circle action. -/
def fiberStabilizer (p q : ℤ) (x : SolidTorus) : Subgroup Circle :=
  letI := fiberMulAction p q
  MulAction.stabilizer Circle x

/-- The stabilizer is Mathlib's stabilizer for the bundled defining action. -/
theorem fiberStabilizer_def (p q : ℤ) (x : SolidTorus) :
    letI := fiberMulAction p q
    fiberStabilizer p q x = MulAction.stabilizer Circle x :=
  (rfl)

@[simp]
theorem mem_fiberStabilizer_iff {p q : ℤ} {x : SolidTorus} {t : Circle} :
    t ∈ fiberStabilizer p q x ↔
      ((t ^ p : Circle) : ℂ) * x.1 = x.1 ∧ t ^ q * x.2 = x.2 := by
  let _ := fiberMulAction p q
  rw [fiberStabilizer_def, MulAction.mem_stabilizer_iff, fiberMulAction_smul, Prod.ext_iff]
  simp only [Subtype.ext_iff, coe_fiberAction_fst, fiberAction_snd]

/-- At a core point, the stabilizer is exactly the kernel of the `q`-th power map. -/
theorem fiberStabilizer_eq_ker_zpowGroupHom_of_fst_eq_zero {p q : ℤ} {x : SolidTorus}
    (hx : (x.1 : ℂ) = 0) :
    fiberStabilizer p q x = (zpowGroupHom q).ker := by
  ext t
  simp [mem_fiberStabilizer_iff, hx, MonoidHom.mem_ker]

/-- The `Nat.card` of a core stabilizer of `V(p, q)` is `|q|`. For `q ≠ 0` this is
the finite cardinality; for `q = 0` both sides are zero because the stabilizer is infinite. -/
theorem natCard_fiberStabilizer_of_fst_eq_zero {p q : ℤ} {x : SolidTorus}
    (hx : (x.1 : ℂ) = 0) :
    Nat.card (fiberStabilizer p q x) = q.natAbs := by
  rw [fiberStabilizer_eq_ker_zpowGroupHom_of_fst_eq_zero hx, Circle.natCard_ker_zpowGroupHom]

/-- Away from the core, coprime exponents make the defining circle action free. -/
theorem fiberStabilizer_eq_bot_of_fst_ne_zero {p q : ℤ} (hpq : IsCoprime p q)
    {x : SolidTorus} (hx : (x.1 : ℂ) ≠ 0) :
    fiberStabilizer p q x = ⊥ := by
  refine (Subgroup.eq_bot_iff_forall _).2 fun t ht ↦ ?_
  rw [mem_fiberStabilizer_iff] at ht
  have hp : t ^ p = 1 := Circle.coe_eq_one.mp ((mul_eq_right₀ hx).mp ht.1)
  have hq : t ^ q = 1 := mul_eq_right.mp ht.2
  exact hpq.eq_of_zpow_eq_zpow (by simpa using hp) (by simpa using hq)

end TauCeti.SolidTorus
