/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.GroupTheory.Torsion
import Mathlib.Analysis.Normed.Ring.Finite

/-!
# Circle-valued homomorphisms from torsion monoids

Every element of the image has finite order, hence complex norm one.
-/

public noncomputable section

namespace MonoidHom

variable {G : Type*} [Monoid G]

/-- A complex unit character of a torsion monoid takes values in the unit circle. -/
def restrictToCircle (f : G →* ℂˣ) (h : IsMulTorsion G) : G →* Circle :=
  let g := (Units.coeHom ℂ).comp f
  g.codRestrict (Submonoid.unitSphere ℂ) fun x ↦
    mem_sphere_zero_iff_norm.2 (g.isOfFinOrder (h x)).norm_eq_one

/-- Restricting the codomain preserves the underlying complex value. -/
@[simp] theorem coe_restrictToCircle_apply (f : G →* ℂˣ) (h : IsMulTorsion G) (x : G) :
    (f.restrictToCircle h x : ℂ) = (f x : ℂ) := (rfl)

end MonoidHom
