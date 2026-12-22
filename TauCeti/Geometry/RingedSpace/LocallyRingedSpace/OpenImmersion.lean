/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.RingedSpace.OpenImmersion

/-!
# The image of an open immersion of locally ringed spaces

An open immersion `j : X ⟶ Y` of locally ringed spaces identifies `X` with an open subspace of `Y`.
We define this open subset, `AlgebraicGeometry.LocallyRingedSpace.IsOpenImmersion.opensRange j`,
bundled as a term of `TopologicalSpace.Opens Y`, so that constructions on open subspaces can be
applied to it. It is the analogue for locally ringed spaces of Mathlib's
`AlgebraicGeometry.Scheme.Hom.opensRange`.
-/

public section

open CategoryTheory TopologicalSpace

namespace AlgebraicGeometry

namespace LocallyRingedSpace

namespace IsOpenImmersion

universe u

variable {X Y : LocallyRingedSpace.{u}} (j : X ⟶ Y) [LocallyRingedSpace.IsOpenImmersion j]

/-- The image of an open immersion of locally ringed spaces, as an open subset of the target. -/
def opensRange : Opens Y :=
  ⟨Set.range j.base, (PresheafedSpace.IsOpenImmersion.base_open (f := j.toHom)).isOpen_range⟩

/-- The underlying set of `opensRange j` is the range of `j` on points. -/
@[simp]
theorem coe_opensRange : (opensRange j : Set Y) = Set.range j.base :=
  (rfl)

variable {j} in
/-- A point lies in `opensRange j` exactly when it is the image under `j` of a point. -/
@[simp]
theorem mem_opensRange {y : Y} : y ∈ opensRange j ↔ ∃ x, j.base x = y :=
  Iff.rfl

end IsOpenImmersion

end LocallyRingedSpace

end AlgebraicGeometry
