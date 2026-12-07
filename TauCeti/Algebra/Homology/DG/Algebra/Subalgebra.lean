/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Algebra.Hom.Basic
public import TauCeti.RingTheory.GradedAlgebra.Subalgebra

/-!
# Differential graded subalgebras

A graded subalgebra preserved by the differential inherits the differential graded algebra
structure. The inclusion is a differential graded algebra map. This lets Sullivan filtration
stages be treated as differential graded algebras when constructing relative extensions.
We use the existing subalgebra grading and Mathlib's restriction of a linear map.
-/

public section

namespace Subalgebra

open TauCeti

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
  {𝒜 : ℤ → Submodule R A} {d : A →ₗ[R] A} [GradedAlgebra 𝒜]
  (T : Subalgebra R A) [GradedAlgebra (T.grading 𝒜)]

/-- An invariant graded subalgebra inherits the differential graded algebra axioms. -/
theorem isDGAlgebra_restrict (hA : IsDGAlgebra 𝒜 d) (hd : ∀ a ∈ T, d a ∈ T) :
    IsDGAlgebra (T.grading 𝒜)
      (d.restrict (p := T.toSubmodule) (q := T.toSubmodule) hd) where
  map_mem ha := (T.mem_grading_iff 𝒜).2 (hA.map_mem ((T.mem_grading_iff 𝒜).1 ha))
  sq_zero a := Subtype.ext (hA.sq_zero a)
  leibniz ha b := Subtype.ext (hA.leibniz ((T.mem_grading_iff 𝒜).1 ha) (b : A))

/-- The inclusion of an invariant graded subalgebra is a differential graded algebra map. -/
def dgVal (hA : IsDGAlgebra 𝒜 d) (hd : ∀ a ∈ T, d a ∈ T) :
    DGAlgHom (T.isDGAlgebra_restrict hA hd) hA where
  toGradedAlgHom := T.gradedVal 𝒜
  map_d' a := by
    simp only [coe_gradedVal]
    exact (LinearMap.coe_restrict_apply (f := d) (p := T.toSubmodule)
      (q := T.toSubmodule) hd a).symm

/-- The underlying function of the DG inclusion is the subtype inclusion. -/
@[simp]
theorem coe_dgVal (hA : IsDGAlgebra 𝒜 d) (hd : ∀ a ∈ T, d a ∈ T) :
    ⇑(T.dgVal hA hd) = Subtype.val := by
  simp only [dgVal, DGAlgHom.coe_mk, coe_gradedVal]

end Subalgebra
