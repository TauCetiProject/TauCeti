/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Algebra.SheafAlgebra.Azumaya
import TauCeti.Algebra.Azumaya.Fibre

/-!
# Examples and non-examples of Azumaya sheaves of algebras

Matrix algebras of positive size are Azumaya. The dual numbers over a field and the Lipschitz order
of integer quaternions do not give Azumaya sheaves of algebras on `Spec k` and `Spec ℤ`, although
both have locally free underlying modules of positive rank.
-/

open AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.SheafAlgebra
open scoped Quaternion

universe u

/-- The sheaf of algebras of `2 × 2` matrices is Azumaya on every scheme. -/
example (X : Scheme.{u}) : (matrix X (Fin 2)).IsAzumaya :=
  .matrix X (Fin 2)

/-- The dual numbers over a field `k` do not give an Azumaya sheaf of algebras on `Spec k`. -/
example (k : Type u) [Field k] : ¬ (ofAlgebra k (DualNumber k)).IsAzumaya :=
  isAzumaya_ofAlgebra_iff.not.mpr (TauCeti.Brauer.not_isAzumaya_dualNumber k)

/-- The Lipschitz order of integer quaternions does not give an Azumaya sheaf of algebras on
`Spec ℤ`. -/
example : ¬ (ofAlgebra ℤ ℍ[ℤ]).IsAzumaya :=
  isAzumaya_ofAlgebra_iff.not.mpr TauCeti.Brauer.not_isAzumaya_quaternion_int
