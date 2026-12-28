/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Cone.KOneSuspension
import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.BlockRotation

/-!
# A unitary lift of `diag(u, u⋆)` over the cone

Let `u = 1 + b` be a unitary matrix over the unitization `A⁺` of a C⋆-algebra `A`, where `b` is a
matrix over `A`. The index of `u` for the cone extension `0 → SA → CA → A → 0` is computed from a
unitary lift of `diag(u, u⋆)` over `(CA)⁺`. This file gives an explicit one, the **rotation lift**
`W = TauCeti.CStarCone.rotationLift b`. Its value at `s ∈ (0, 1]` is

`W(s) = [[1 + S² b, -SC b⋆], [SC b, 1 + S² b⋆]]`

with `S = sin (πs/2)` and `C = cos (πs/2)`. It is unitary at every `s`, tends to `1` as `s → 0`,
and equals `diag(u, u⋆)` at `s = 1`. Conjugating `diag(1, 0)` by `W` therefore gives a projection
over `(SA)⁺` whose class, minus that of the identity, is the image of `[u]` under the isomorphism
`K₁(A) ≃ K₀(SA)` (`TauCeti.UnitizationKOne.coe_suspensionEquiv_eq`).

The projection `W diag(1, 0) W⋆` is the product of the first column `(1 + S² b, SC b)` of `W` with
its adjoint (`TauCeti.CStarCone.rotationLift_conj_map_eval`), which makes this class computable.

## Main definitions

* `TauCeti.CStarCone.rotationLift`: the rotation lift.

## Main statements

* `TauCeti.CStarCone.rotationLift_mem_unitary`: the rotation lift is unitary when `1 + b` is.
* `TauCeti.CStarCone.rotationLift_map_evalOne`: it lifts `diag(1 + b, 1 + b⋆)`.
* `TauCeti.UnitizationKOne.coe_suspensionEquiv_eq`: the isomorphism `K₁(A) ≃ K₀(SA)` computed
  with the rotation lift.

## References

* M. Rørdam, F. Larsen and N. Laustsen, *An Introduction to K-Theory for C⋆-Algebras*, London
  Mathematical Society Student Texts 49, Cambridge University Press (2000), Sections 9.1 and 10.1.
* B. Blackadar, *K-Theory for Operator Algebras*, second edition, Mathematical Sciences Research
  Institute Publications 5, Cambridge University Press (1998), Theorem 8.2.2.
-/

public section

noncomputable section

open Matrix Real Set
open Algebra (GrothendieckAddGroup)

namespace TauCeti

variable {A : Type*} [NonUnitalCStarAlgebra A] {n : Type*} [DecidableEq n]

namespace CStarCone

/-- The function `s ↦ sin² (πs/2)`, as an element of the cone over `ℂ`. -/
private def sinSq : CStarCone ℂ :=
  ofUnitIntervalMap ⟨fun s ↦ ((sin (π * s / 2) ^ 2 : ℝ) : ℂ), by fun_prop⟩ (by simp)

private theorem sinSq_apply (s : Ioc (0 : ℝ) 1) :
    sinSq s = ((sin (π * s / 2) ^ 2 : ℝ) : ℂ) := by
  simp [sinSq]

/-- The function `s ↦ sin (πs/2) cos (πs/2)`, as an element of the cone over `ℂ`. -/
private def sinMulCos : CStarCone ℂ :=
  ofUnitIntervalMap ⟨fun s ↦ ((sin (π * s / 2) * cos (π * s / 2) : ℝ) : ℂ), by fun_prop⟩ (by simp)

private theorem sinMulCos_apply (s : Ioc (0 : ℝ) 1) :
    sinMulCos s = ((sin (π * s / 2) * cos (π * s / 2) : ℝ) : ℂ) := by
  simp [sinMulCos]

/-- **The rotation lift** of a matrix `b` over `A`: the matrix over `(CA)⁺` with scalar part `1`
whose value at `s ∈ (0, 1]` is `[[1 + S² b, -SC b⋆], [SC b, 1 + S² b⋆]]`, where `S = sin (πs/2)` and
`C = cos (πs/2)` (`TauCeti.CStarCone.rotationLift_map_eval`). When `u = 1 + b` is unitary, it is a
unitary lift of `diag(u, u⋆)`. -/
def rotationLift (b : Matrix n n A) : Matrix (n ⊕ n) (n ⊕ n) (Unitization ℂ (CStarCone A)) :=
  1 + (fromBlocks (b.map sinSq.smulConst) (-(star b).map sinMulCos.smulConst)
    (b.map sinMulCos.smulConst) ((star b).map sinSq.smulConst)).map (↑)

/-- The scalar part of the rotation lift is `1`. -/
@[simp]
theorem rotationLift_map_fst (b : Matrix n n A) : (rotationLift b).map (fun a ↦ a.fst) = 1 :=
  map_fst_one_add_map_inr _

/-- **Values of the rotation lift.** -/
theorem rotationLift_map_eval (b : Matrix n n A) (s : Ioc (0 : ℝ) 1) :
    (rotationLift b).map
        (Unitization.starMap (ZeroAtInftyContinuousMap.evalNonUnitalStarAlgHom ℂ A s)) =
      fromBlocks (1 + ((sin (π * s / 2) ^ 2 : ℝ) : ℂ) • b.map (↑))
        (-(((sin (π * s / 2) * cos (π * s / 2) : ℝ) : ℂ) • star (b.map (↑))))
        (((sin (π * s / 2) * cos (π * s / 2) : ℝ) : ℂ) • b.map (↑))
        (1 + ((sin (π * s / 2) ^ 2 : ℝ) : ℂ) • star (b.map (↑))) := by
  rw [rotationLift, ← fromBlocks_one]
  ext (i | i) (j | j) <;>
    simp [sinSq_apply, sinMulCos_apply, Matrix.one_apply, apply_ite,
      star_eq_conjTranspose]

/-- **The rotation lift is a lift of `diag(u, u⋆)`** for `u = 1 + b`: this is its value at `1`. -/
theorem rotationLift_map_evalOne (b : Matrix n n A) :
    (rotationLift b).map (Unitization.starMap evalOne) =
      fromBlocks (1 + b.map (↑)) 0 0 (star (1 + b.map (↑))) := by
  rw [rotationLift_map_eval]
  simp [star_eq_conjTranspose]

variable [Fintype n]

/-- **The rotation lift is unitary** when `1 + b` is. -/
theorem rotationLift_mem_unitary {b : Matrix n n A}
    (hb : 1 + b.map (↑) ∈ unitary (Matrix n n (Unitization ℂ A))) :
    rotationLift b ∈ unitary (Matrix (n ⊕ n) (n ⊕ n) (Unitization ℂ (CStarCone A))) := by
  have key (s : Ioc (0 : ℝ) 1) : (rotationLift b).map (Unitization.starMap
      (ZeroAtInftyContinuousMap.evalNonUnitalStarAlgHom ℂ A s)) ∈ unitary _ := by
    rw [rotationLift_map_eval, Complex.ofReal_pow, Complex.ofReal_mul]
    exact fromBlocks_rotation_mem_unitary (Complex.conj_ofReal _) (Complex.conj_ofReal _)
      (mod_cast sin_sq_add_cos_sq (π * s / 2)) hb
  have : Nonempty (Ioc (0 : ℝ) 1) := ⟨1⟩
  rw [Unitary.mem_iff]
  constructor <;> refine ZeroAtInftyContinuousMap.matrix_unitization_ext fun s ↦ ?_ <;>
    rw [Matrix.map_mul, Matrix.star_map, Matrix.map_one _ (map_zero _) (map_one _)]
  exacts [Unitary.star_mul_self_of_mem (key s), Unitary.mul_star_self_of_mem (key s)]

/-- **The projection of the rotation lift.** At `s ∈ (0, 1]`, the matrix `W diag(1, 0) W⋆` for the
rotation lift `W` of `b` is the product `v v⋆` of the first column `v = (a, c)` of `W(s)`, where
`a = 1 + sin² (πs/2) b` and `c = sin (πs/2) cos (πs/2) b`, with its adjoint. -/
theorem rotationLift_conj_map_eval (b : Matrix n n A) (s : Ioc (0 : ℝ) 1) :
    (rotationLift b * fromBlocks 1 0 0 0 * star (rotationLift b)).map
        (Unitization.starMap (ZeroAtInftyContinuousMap.evalNonUnitalStarAlgHom ℂ A s)) =
      let a := 1 + ((sin (π * s / 2) ^ 2 : ℝ) : ℂ) • b.map (↑)
      let c := ((sin (π * s / 2) * cos (π * s / 2) : ℝ) : ℂ) • b.map (↑)
      fromBlocks (a * star a) (a * star c) (c * star a) (c * star c) := by
  rw [Matrix.map_mul, Matrix.map_mul, Matrix.star_map, rotationLift_map_eval, fromBlocks_map,
    star_eq_conjTranspose (fromBlocks _ _ _ _), fromBlocks_conjTranspose,
    Matrix.map_one _ (map_zero _) (map_one _), fromBlocks_multiply, fromBlocks_multiply]
  simp [star_eq_conjTranspose]

end CStarCone

open CStarCone CStarSuspension

/-- **The isomorphism `K₁(A) ≃ K₀(SA)` on a unitary representative.** Let `u = 1 + b` be a unitary
matrix over `A⁺`, with `b` a matrix over `A`, and let `W` be the rotation lift of `b`. If `e` is the
projection over `(SA)⁺` with image `W diag(1, 0) W⋆` over `(CA)⁺`, then `[u]` is sent to
`[e] - [1]`. -/
theorem UnitizationKOne.coe_suspensionEquiv_eq {x : Additive (UnitizationKOne ℂ A)} {k : ℕ}
    {b : Matrix (Fin k) (Fin k) A}
    (hb : 1 + b.map (↑) ∈ unitary (Matrix (Fin k) (Fin k) (Unitization ℂ A)))
    (hx : (x.toMul : StableComponentGroup (Unitization ℂ A)) =
      StableComponentGroup.mk _ k (Unitary.toUnits ⟨_, hb⟩))
    {e : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) (Unitization ℂ (CStarSuspension A))}
    (he : IsStarProjection e)
    (heb : e.map (Unitization.starMap toCone) =
      rotationLift b * fromBlocks 1 0 0 0 * star (rotationLift b)) :
    (suspensionEquiv A x : ProjectionKZero (Unitization ℂ (CStarSuspension A))) =
      GrothendieckAddGroup.of (ProjectionMonoid.mk e he) -
        GrothendieckAddGroup.of (ProjectionMonoid.mk
          (1 : Matrix (Fin k) (Fin k) (Unitization ℂ (CStarSuspension A))) (.one _)) := by
  rw [suspensionEquiv_apply, indexMap_eq _ _ _ (u := Unitary.toUnits ⟨_, hb⟩) hb hx]
  exact coe_unitaryIndex_eq _ _ _ hb (rotationLift_mem_unitary hb) (rotationLift_map_evalOne b)
    he heb

end TauCeti
