/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Free
public import TauCeti.Algebra.Algebra.Tower
public import Mathlib.Algebra.Module.Submodule.Invariant
import TauCeti.LinearAlgebra.End.Restrict
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# The dimension of an acting division algebra divides the dimension of the module

A representation `ρ : D →ₐ[K] Module.End K V` of a division `K`-algebra `D` makes `V` a
`D`-module (`Module.compHom`), compatibly with `K` (`AlgHom.isScalarTower_compHom`). Every module
over a division ring is free, so the tower law `Module.finrank_mul_finrank` for `K → D → V` shows
that `dim_K D` divides `dim_K V` (`AlgHom.finrank_dvd_finrank`). A subspace invariant under the
action is again a representation of `D`, so `dim_K D` divides its dimension too
(`AlgHom.finrank_dvd_finrank_of_mem_invtSubmodule`). Consequently, if a division algebra `E` maps
into `D` and `dim_K E` is at least the dimension of a nonzero finite-dimensional `V`, then the map
`E → D` is bijective (`AlgHom.bijective_of_finrank_le`).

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

/-- If a division `K`-algebra `D` acts `K`-linearly and unitally on `V` through `ρ`, then `dim_K D`
divides the dimension of every subspace `W` invariant under the action. -/
theorem AlgHom.finrank_dvd_finrank_of_mem_invtSubmodule {K D V : Type*} [CommRing K]
    [StrongRankCondition K] [DivisionRing D] [Algebra K D] [Module.Free K D] [AddCommGroup V]
    [Module K V] (ρ : D →ₐ[K] Module.End K V) {W : Submodule K V}
    (hW : ∀ x, W ∈ (ρ x).invtSubmodule) :
    Module.finrank K D ∣ Module.finrank K W :=
  AlgHom.finrank_dvd_finrank <| ρ.restrictEnd W fun x ↦
    (Module.End.mem_invtSubmodule_iff_forall_mem_of_mem _).1 (hW x)

/-- **A division algebra of large degree is all of an acting division algebra.** Let a division
`K`-algebra `D` act `K`-linearly and unitally on a nonzero finite-dimensional space `V` through
`ρ`, and let `φ : E →ₐ[K] D` be a map from a division `K`-algebra `E` with `dim_K V ≤ dim_K E`.
Then `φ` is bijective: `dim_K D` divides `dim_K V`, so `dim_K E ≤ dim_K D ≤ dim_K V ≤ dim_K E`. -/
theorem AlgHom.bijective_of_finrank_le {K D E V : Type*} [Field K] [DivisionRing D] [Algebra K D]
    [DivisionRing E] [Algebra K E] [AddCommGroup V] [Module K V]
    (φ : E →ₐ[K] D) (ρ : D →ₐ[K] Module.End K V) (hV : 0 < Module.finrank K V)
    (hle : Module.finrank K V ≤ Module.finrank K E) : Function.Bijective φ := by
  have hE : Module.Finite K E := Module.finite_of_finrank_pos (hV.trans_le hle)
  have hdvd := ρ.finrank_dvd_finrank
  have hD : Module.Finite K D :=
    Module.finite_of_finrank_pos (Nat.pos_of_ne_zero fun h ↦ hV.ne' (zero_dvd_iff.mp (h ▸ hdvd)))
  have hinj : Function.Injective φ.toLinearMap := φ.toRingHom.injective
  have hDE := LinearMap.finrank_le_finrank_of_injective hinj
  have hDV := Nat.le_of_dvd hV hdvd
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by omega)).mp hinj⟩
