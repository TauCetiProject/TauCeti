/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Free
public import TauCeti.Algebra.Algebra.Tower
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# The dimension of an acting division algebra divides the dimension of the module

A representation `ρ : D →ₐ[K] Module.End K V` of a division `K`-algebra `D` makes `V` a
`D`-module (`Module.compHom`), compatibly with `K` (`AlgHom.isScalarTower_compHom`). Every module
over a division ring is free, so the tower law `Module.finrank_mul_finrank` for `K → D → V` shows
that `dim_K D` divides `dim_K V` (`AlgHom.finrank_dvd_finrank`).

This is the linear algebra behind the classical fact that the degree of a division algebra acting
on an abelian variety divides its dimension, applied to the tangent space at the identity.
-/

public section

/-- **The dimension of an acting division algebra divides the dimension of the module.** If a
division `K`-algebra `D` acts `K`-linearly and unitally on `V` through `ρ`, then `dim_K D` divides
`dim_K V`. -/
theorem AlgHom.finrank_dvd_finrank {K D V : Type*} [CommSemiring K] [StrongRankCondition K]
    [DivisionRing D] [Algebra K D] [Module.Free K D] [AddCommGroup V] [Module K V]
    (ρ : D →ₐ[K] Module.End K V) :
    Module.finrank K D ∣ Module.finrank K V := by
  let : Module D V := Module.compHom V ρ.toRingHom
  have := ρ.isScalarTower_compHom (M := V)
  exact Module.finrank_dvd_finrank_right K D V
