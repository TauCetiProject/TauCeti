/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Pullback.MayerVietoris.Basic
import TauCeti.Analysis.CStarAlgebra.Projection.KZero.IndexMap.Exact
import TauCeti.Analysis.CStarAlgebra.Pullback.Unitization

/-!
# The Mayer–Vietoris boundary maps on representatives

Let `D = A ×_C B` be the pullback of a surjective star homomorphism `φ : A → C` and a star
homomorphism `ψ : B → C` of C⋆-algebras. Matrices over the unitization `D⁺` are pairs of matrices
over `A⁺` and `B⁺` with the same image over `C⁺`
(`TauCeti.CStarPullback.exists_matrix_unitization_map_eq`). In these terms the boundary maps of the
Mayer–Vietoris sequence are given by the following formulas.

* `∂₀ : K₀(C) → K₁(D)` sends `[e] - [q]`, for a projection `e` over `C⁺` and a scalar projection
  `q`, to the class of the invertible matrix `(exp (2πi x), 1)`, where `x` is any matrix over `A⁺`
  which lifts `e`.
* `∂₁ : K₁(C) → K₀(D)` sends the class of a unitary `u` over `C⁺` to `[P] - [1]` for the projection
  `P = (W diag(1, 0) W⋆, diag(1, 0))`, where `W` is any unitary over `A⁺` which lifts `diag(u, v)`
  for some `v`.

The second formula is the one which defines the boundary map of a Milnor square in algebraic
`K`-theory.

## Main results

* `TauCeti.CStarPullback.coe_toMul_exponentialBoundary_of_coe_eq_sub`: the formula for `∂₀`.
* `TauCeti.CStarPullback.coe_indexBoundary`: the formula for `∂₁`.

## References

* B. Blackadar, *K-Theory for Operator Algebras*, second edition, Cambridge University Press
  (1998), Definition 8.3.1 and 9.3.2 (the two boundary maps of an extension).
* J. Milnor, *Introduction to Algebraic K-Theory*, Annals of Mathematics Studies 72 (1971), §3.
-/

public section

open Matrix Algebra NormedSpace
open Unitization (starMap)

namespace TauCeti.CStarPullback

variable {A B C : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
  [NonUnitalCStarAlgebra C] {φ : A →⋆ₙₐ[ℂ] C} {ψ : B →⋆ₙₐ[ℂ] C}

/-- **The boundary map `∂₀` on representatives.** Let `e` be a projection over `C⁺`, let `x` be a
matrix over `A⁺` which lifts `e`, and let `u` be the invertible matrix over the unitization of
`A ×_C B` with image `exp (2πi x)` over `A⁺` and `1` over `B⁺`. Then `∂₀ : K₀(C) → K₁(A ×_C B)`
sends a class `[e] - [q]`, with `q` scalar, to the class of `u`. -/
theorem coe_toMul_exponentialBoundary_of_coe_eq_sub (hφ : Function.Surjective φ)
    {y : UnitizationKZero ℂ C} {k : ℕ} {e : Matrix (Fin k) (Fin k) (Unitization ℂ C)}
    (he : IsStarProjection e) {q : ProjectionKZero ℂ}
    (hy : (y : ProjectionKZero (Unitization ℂ C)) =
      GrothendieckAddGroup.of (ProjectionMonoid.mk e he) - UnitizationKZero.inl ℂ C q)
    {x : Matrix (Fin k) (Fin k) (Unitization ℂ A)} (hx : x.map (starMap φ) = e)
    {u : GL (Fin k) (Unitization ℂ (CStarPullback φ ψ))}
    (hu₁ : (u : Matrix (Fin k) (Fin k) (Unitization ℂ (CStarPullback φ ψ))).map
      (starMap (fstHom φ ψ)) = exp ((2 * Real.pi * Complex.I) • x))
    (hu₂ : (u : Matrix (Fin k) (Fin k) (Unitization ℂ (CStarPullback φ ψ))).map
      (starMap (sndHom φ ψ)) = 1) :
    ((exponentialBoundary φ ψ hφ y).toMul :
        StableComponentGroup (Unitization ℂ (CStarPullback φ ψ))) =
      StableComponentGroup.mk _ k u := by
  have hι := TwoSidedIdeal.starAlgHom_injective (TwoSidedIdeal.ker φ)
  have h := φ.exact_starAlgHom_ker
  obtain ⟨w, hw⟩ := UnitizationKZero.exists_units_map_starMap_eq_exp hι (fun a ↦ (h a).1)
    (x := x) (by rw [hx]; exact he.isIdempotentElem)
  have hwu := map_starMap_inl_eq (NonUnitalStarAlgHom.ext h.apply_apply_eq_zero) (N := 1)
    (hu₁.trans hw.symm) (by rw [hu₂, Matrix.map_one _ (map_zero _) (map_one _)])
  rw [exponentialBoundary_eq hι hφ h, AddMonoidHom.comp_apply, MonoidHom.toAdditive_apply_apply,
    toMul_ofMul, UnitizationKOne.coe_map_of_mk_eq _
      (UnitizationKZero.coe_toMul_exponentialMap_of_coe_eq_sub hι hφ h he hy hx hw).symm]
  exact congrArg _ (Units.ext hwu)

/-- The matrix `diag(1, 0)` over a unitization is a scalar matrix. -/
private theorem map_algebraMap_fromBlocks_one {m n : Type*} [DecidableEq m] :
    (fromBlocks (1 : Matrix m m ℂ) 0 0 (0 : Matrix n n ℂ)).map (algebraMap ℂ (Unitization ℂ A)) =
      fromBlocks 1 0 0 0 := by
  simp [fromBlocks_map, Matrix.map_one]

/-- **The boundary map `∂₁` on representatives.** Let `W` be a unitary over `A⁺` which lifts
`diag(u, v)` for some matrices `u` and `v` over `C⁺`, so that `u` is unitary, and let `P` be the
projection over the unitization of `A ×_C B` with image `W diag(1, 0) W⋆` over `A⁺` and `diag(1, 0)`
over `B⁺`. Then `∂₁ : K₁(C) → K₀(A ×_C B)` sends the class of `u` to `[P] - [1]`. -/
theorem coe_indexBoundary (hφ : Function.Surjective φ) {y : Additive (UnitizationKOne ℂ C)} {k : ℕ}
    {u : GL (Fin k) (Unitization ℂ C)}
    (hy : (y.toMul : StableComponentGroup (Unitization ℂ C)) = StableComponentGroup.mk _ k u)
    {m : Type*} [Fintype m] [DecidableEq m] {v : Matrix m m (Unitization ℂ C)}
    {W : Matrix (Fin k ⊕ m) (Fin k ⊕ m) (Unitization ℂ A)} (hW : W ∈ unitary _)
    (hWu : W.map (starMap φ) = fromBlocks (u : Matrix (Fin k) (Fin k) (Unitization ℂ C)) 0 0 v)
    {P : Matrix (Fin k ⊕ m) (Fin k ⊕ m) (Unitization ℂ (CStarPullback φ ψ))}
    (hP : IsStarProjection P)
    (hP₁ : P.map (starMap (fstHom φ ψ)) = W * fromBlocks 1 0 0 0 * star W)
    (hP₂ : P.map (starMap (sndHom φ ψ)) = fromBlocks 1 0 0 0) :
    (indexBoundary φ ψ hφ y : ProjectionKZero (Unitization ℂ (CStarPullback φ ψ))) =
      GrothendieckAddGroup.of (ProjectionMonoid.mk P hP) -
        GrothendieckAddGroup.of (ProjectionMonoid.mk
          (1 : Matrix (Fin k) (Fin k) (Unitization ℂ (CStarPullback φ ψ))) (.one _)) := by
  have hι := TwoSidedIdeal.starAlgHom_injective (TwoSidedIdeal.ker φ)
  have h := φ.exact_starAlgHom_ker
  have hu : (u : Matrix (Fin k) (Fin k) (Unitization ℂ C)) ∈ unitary _ := by
    have hd := Matrix.map_mem_unitary (starMap φ : Unitization ℂ A →+* Unitization ℂ C)
      (map_star (starMap φ)) hW
    rw [RingHom.coe_coe, hWu, Unitary.mem_iff] at hd
    simp only [star_eq_conjTranspose, fromBlocks_conjTranspose, fromBlocks_multiply,
      conjTranspose_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero, ← fromBlocks_one,
      fromBlocks_inj] at hd
    exact Unitary.mem_iff.2 ⟨hd.1.1, hd.2.1⟩
  -- `W diag(1, 0) W⋆` is scalar modulo `ker φ`, so it is the image of a projection `E`.
  obtain ⟨E, hE, hEW⟩ := UnitizationKOne.exists_isStarProjection_map_eq_of_map_eq_map_algebraMap
    hι h (hP.matrix_map (starMap (fstHom φ ψ))) (N := fromBlocks 1 0 0 0)
    (by rw [matrix_map_starMap_fstHom_map_starMap, hP₂, map_algebraMap_fromBlocks_one]
        simp [fromBlocks_map, Matrix.map_one])
  have hEP := map_starMap_inl_eq (NonUnitalStarAlgHom.ext h.apply_apply_eq_zero) hEW.symm
    (hP₂.trans map_algebraMap_fromBlocks_one.symm)
  rw [indexBoundary_eq hι hφ h, AddMonoidHom.comp_apply, UnitizationKZero.coe_map,
    UnitizationKOne.indexMap_eq hι hφ h hu hy,
    UnitizationKOne.coe_unitaryIndex_eq_of_map_eq_fromBlocks hι hφ h hu hW hWu hE
      (hEW.trans hP₁), map_sub, ProjectionKZero.map_of_mk, ProjectionKZero.map_of_mk]
  simp only [NonUnitalStarRingHom.coe_ofClass, hEP, Matrix.map_one _ (map_zero _) (map_one _)]

end TauCeti.CStarPullback
