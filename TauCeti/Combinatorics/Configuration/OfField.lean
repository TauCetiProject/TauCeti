/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Configuration
public import Mathlib.LinearAlgebra.Projectivization.Collinear
public import TauCeti.Combinatorics.Configuration.Collinear
import TauCeti.LinearAlgebra.Projectivization.Constructions
import TauCeti.LinearAlgebra.Projectivization.Desargues
import TauCeti.LinearAlgebra.Projectivization.Pappus

/-!
# The projective plane over a field is Desarguesian and Pappian

Mathlib makes `ℙ K (Fin 3 → K)`, for a field `K`, a projective plane
(`Configuration.ProjectivePlane`) whose points and lines are both points of `ℙ K (Fin 3 → K)`: a
line is represented by its normal, and a point `v` lies on the line `w` when
`Projectivization.orthogonal v w` (`Configuration.ofField.mem_iff`).

For this plane, a set of points lies on one line exactly when it is collinear in the sense of
`Projectivization.IsCollinear` (`Configuration.ofField.planeCollinear_iff_isCollinear`), by
`Projectivization.isCollinear_iff_exists_orthogonal`. So Desargues' theorem
(`Projectivization.desargues`) and Pappus' theorem over a field (`Projectivization.isPappian`)
in the projective space `ℙ K (Fin 3 → K)` give the corresponding properties of the abstract
plane.

## Main statements

* `Configuration.ofField.planeCollinear_iff_isCollinear`: collinearity in the plane over a field
  is collinearity in `ℙ K (Fin 3 → K)`.
* `Configuration.ofField.isDesarguesianPlane`: the plane over a field is Desarguesian.
* `Configuration.ofField.isPappianPlane`: the plane over a field is Pappian.

## References

* R. Hartshorne, *Foundations of Projective Geometry*, Theorems 6.1 and 6.9.
* R. Schultz, *Essential Concepts of Projective Geometry*, Theorems V.18 and V.19.
-/

public section

open scoped LinearAlgebra.Projectivization

open Projectivization

namespace Configuration.ofField

variable {K : Type*} [Field K]

/-- In the projective plane over a field, a set of points lies on one line exactly when it is
collinear in the projective space `ℙ K (Fin 3 → K)`. -/
@[simp]
theorem planeCollinear_iff_isCollinear (s : Set (ℙ K (Fin 3 → K))) :
    PlaneCollinear (ℙ K (Fin 3 → K)) (ℙ K (Fin 3 → K)) s ↔ IsCollinear s := by
  simp only [planeCollinear_def, mem_iff, isCollinear_iff_exists_orthogonal]

variable (K) in
/-- **Desargues' theorem** in the projective plane over a field: the plane
`ℙ K (Fin 3 → K)` with incidence `Projectivization.orthogonal` is Desarguesian. -/
theorem isDesarguesianPlane : IsDesarguesianPlane (ℙ K (Fin 3 → K)) (ℙ K (Fin 3 → K)) := by
  simp only [isDesarguesianPlane_def, planeCollinear_iff_isCollinear]
  exact fun _ _ _ _ _ _ _ _ _ _ => desargues

variable (K) in
/-- **Pappus' theorem** in the projective plane over a field: the plane `ℙ K (Fin 3 → K)` with
incidence `Projectivization.orthogonal` is Pappian. -/
theorem isPappianPlane : IsPappianPlane (ℙ K (Fin 3 → K)) (ℙ K (Fin 3 → K)) := by
  simp only [isPappianPlane_def, planeCollinear_iff_isCollinear]
  exact isPappian_def.1 (isPappian K (Fin 3 → K))

end Configuration.ofField
