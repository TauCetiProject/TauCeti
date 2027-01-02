/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Projectivization.Collinear
import TauCeti.LinearAlgebra.LinearIndependent.Triple
import TauCeti.LinearAlgebra.Projectivization.Collinear

/-!
# The coordinate triangle of the projective plane

The points `[1:0:0]`, `[0:1:0]` and `[0:0:1]` of the projective plane over a division ring are not
collinear, and neither is any set that contains them. The examples on the theorems of Desargues and
Pascal use these points.
-/

open Projectivization
open scoped LinearAlgebra.Projectivization

public section

namespace TauCeti.Examples.CoordinateTriangle

variable {K : Type*} [DivisionRing K]

variable (K) in
/-- The point `[1:0:0]`. -/
abbrev e₀ : ℙ K (Fin 3 → K) :=
  mk K ![1, 0, 0] (by simp [funext_iff, Fin.forall_fin_succ])

variable (K) in
/-- The point `[0:1:0]`. -/
abbrev e₁ : ℙ K (Fin 3 → K) :=
  mk K ![0, 1, 0] (by simp [funext_iff, Fin.forall_fin_succ])

variable (K) in
/-- The point `[0:0:1]`. -/
abbrev e₂ : ℙ K (Fin 3 → K) :=
  mk K ![0, 0, 1] (by simp [funext_iff, Fin.forall_fin_succ])

/-- The coordinate points are not collinear. -/
theorem not_isCollinear_e₀_e₁_e₂ : ¬ IsCollinear {e₀ K, e₁ K, e₂ K} :=
  (linearIndependent_iff_not_isCollinear_mk _ _ _).1 <| LinearIndependent.triple_iff.2
    fun a b c habc => ⟨by simpa using congrFun habc 0, by simpa using congrFun habc 1,
      by simpa using congrFun habc 2⟩

/-- A set containing the three coordinate points is not collinear. -/
theorem not_isCollinear_of_coordinate_subset {s : Set (ℙ K (Fin 3 → K))}
    (h₀ : e₀ K ∈ s) (h₁ : e₁ K ∈ s) (h₂ : e₂ K ∈ s) : ¬ IsCollinear s := fun hs =>
  not_isCollinear_e₀_e₁_e₂ <| isCollinear_subset _ _ (by simp [Set.insert_subset_iff, *]) hs

end TauCeti.Examples.CoordinateTriangle
