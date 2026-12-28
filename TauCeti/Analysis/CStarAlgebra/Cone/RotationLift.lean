/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Cone.KOneSuspension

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

/-- The value `W(s)` of the rotation lift is unitary: for `S² + C² = 1` and a matrix `b` with
`1 + b` unitary, the block matrix `[[1 + S² b, -SC b⋆], [SC b, 1 + S² b⋆]]` is unitary. -/
private theorem fromBlocks_rotation_mem_unitary {R n : Type*} [Ring R] [StarRing R] [Algebra ℂ R]
    [StarModule ℂ R] [Fintype n] [DecidableEq n] {S C : ℝ} (h : S ^ 2 + C ^ 2 = 1)
    {b : Matrix n n R} (hb : 1 + b ∈ unitary (Matrix n n R)) :
    fromBlocks (1 + ((S ^ 2 : ℝ) : ℂ) • b) (-(((S * C : ℝ) : ℂ) • star b))
        (((S * C : ℝ) : ℂ) • b) (1 + ((S ^ 2 : ℝ) : ℂ) • star b) ∈
      unitary (Matrix (n ⊕ n) (n ⊕ n) R) := by
  have h1 : (S ^ 2 + C ^ 2 : ℂ) = 1 := mod_cast h
  obtain ⟨h2, h3⟩ := Unitary.mem_iff.1 hb
  simp only [star_eq_conjTranspose, conjTranspose_add, conjTranspose_one, add_mul, mul_add,
    one_mul, mul_one] at h2 h3
  -- Unitarity of `1 + b` says that `b + b⋆ + b b⋆ = 0` and that `b` is normal.
  have h2' : b + bᴴ + bᴴ * b = 0 := by rw [← sub_eq_zero.2 h2]; abel
  have h3' : b + bᴴ + b * bᴴ = 0 := by rw [← sub_eq_zero.2 h3]; abel
  have h4 : bᴴ * b = b * bᴴ := add_left_cancel (h2'.trans h3'.symm)
  rw [Unitary.mem_iff]
  constructor <;>
    rw [star_eq_conjTranspose (fromBlocks _ _ _ _), fromBlocks_conjTranspose, fromBlocks_multiply,
      ← fromBlocks_one] <;>
    congr 1 <;>
    simp only [star_eq_conjTranspose, conjTranspose_add, conjTranspose_one, conjTranspose_smul,
      conjTranspose_neg, conjTranspose_conjTranspose, Complex.star_def, Complex.conj_ofReal,
      add_mul, mul_add, neg_mul, mul_neg, one_mul, mul_one, h4, smul_mul_assoc, mul_smul_comm,
      smul_smul] <;>
    push_cast <;>
    -- The off-diagonal blocks cancel; the diagonal ones use unitarity and `S² + C² = 1`.
    first
    | module
    | linear_combination (norm := module)
        (S ^ 2 : ℂ) • h3' + h1 • ((S ^ 2 : ℂ) • (b * bᴴ))

variable {A : Type*} [NonUnitalCStarAlgebra A] {n : Type*} [DecidableEq n]

namespace CStarCone

/-- The element `s ↦ f(s) a` of the cone, for a scalar function `f` with `f(0) = 0`. -/
private def smulConst (f : C(ℝ, ℝ)) (hf : f 0 = 0) (a : A) : CStarCone A :=
  ofUnitIntervalMap ⟨fun s ↦ (f s : ℂ) • a, by fun_prop⟩ (by simp [hf])

private theorem smulConst_apply (f : C(ℝ, ℝ)) (hf : f 0 = 0) (a : A) (s : Ioc (0 : ℝ) 1) :
    smulConst f hf a s = (f s : ℂ) • a := by
  simp [smulConst]

/-- The function `s ↦ sin² (πs/2)`. -/
private def sinSq : C(ℝ, ℝ) := ⟨fun s ↦ sin (π * s / 2) ^ 2, by fun_prop⟩

private theorem sinSq_apply (s : ℝ) : sinSq s = sin (π * s / 2) ^ 2 := rfl

/-- The function `s ↦ sin (πs/2) cos (πs/2)`. -/
private def sinMulCos : C(ℝ, ℝ) := ⟨fun s ↦ sin (π * s / 2) * cos (π * s / 2), by fun_prop⟩

private theorem sinMulCos_apply (s : ℝ) : sinMulCos s = sin (π * s / 2) * cos (π * s / 2) := rfl

/-- **The rotation lift** of a matrix `b` over `A`: the matrix over `(CA)⁺` with scalar part `1`
whose value at `s ∈ (0, 1]` is `[[1 + S² b, -SC b⋆], [SC b, 1 + S² b⋆]]`, where `S = sin (πs/2)` and
`C = cos (πs/2)` (`TauCeti.CStarCone.rotationLift_map_eval`). When `u = 1 + b` is unitary, it is a
unitary lift of `diag(u, u⋆)`. -/
def rotationLift (b : Matrix n n A) : Matrix (n ⊕ n) (n ⊕ n) (Unitization ℂ (CStarCone A)) :=
  1 + (fromBlocks (b.map (smulConst sinSq (by simp [sinSq_apply])))
    (-(star b).map (smulConst sinMulCos (by simp [sinMulCos_apply])))
    (b.map (smulConst sinMulCos (by simp [sinMulCos_apply])))
    ((star b).map (smulConst sinSq (by simp [sinSq_apply])))).map (↑)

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
    simp [smulConst_apply, sinSq_apply, sinMulCos_apply, Matrix.one_apply, apply_ite,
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
    rw [rotationLift_map_eval]
    exact fromBlocks_rotation_mem_unitary (sin_sq_add_cos_sq (π * s / 2)) hb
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
