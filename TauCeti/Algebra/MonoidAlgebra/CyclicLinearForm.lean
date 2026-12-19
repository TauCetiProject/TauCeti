/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Cyclic linear forms on a monoid algebra

A linear map `T : R[M] →ₗ[R] N` satisfies `T (a * b) = T (b * a)` for all `a b` exactly when
`g ↦ T (single g 1)` satisfies the same identity on `M`. Linear extension along the standard
basis then identifies such maps with the functions `τ : M → N` with `τ (x * y) = τ (y * x)`.

## Main results

* `LinearMap.forall_map_mul_comm_monoidAlgebra_iff`: cyclic symmetry of a linear map on `R[M]`
  can be checked on the monoid elements.
* `MonoidAlgebra.cyclicLinearMapEquiv`: the bijection between cyclic linear maps on `R[M]` and
  cyclic functions on `M`, given by restriction and linear extension.
* `MonoidAlgebra.basis_constr_single`: the value of a linear extension on `single g r`.
* `MonoidAlgebra.basis_constr_trace`: the linear extension of the traces of a matrix
  representation of `M` is the trace of the induced algebra map, and it is cyclic.

## References

* V. Lafforgue, *Chtoucas pour les groupes réductifs et paramétrisation de Langlands globale*,
  J. Amer. Math. Soc. 31 (2018), Remark 11.8.
-/

public section

noncomputable section

/-- A linear map on a monoid algebra takes `single g r` to `r` times its value on `single g 1`. -/
theorem LinearMap.map_monoidAlgebra_single {R M N : Type*} [Semiring R] [AddCommMonoid N]
    [Module R N] (T : MonoidAlgebra R M →ₗ[R] N) (g : M) (r : R) :
    T (MonoidAlgebra.single g r) = r • T (MonoidAlgebra.single g 1) := by
  rw [← T.map_smul, MonoidAlgebra.smul_single', mul_one]

variable {R M N : Type*} [CommSemiring R] [Monoid M] [AddCommMonoid N] [Module R N]

/-- **Cyclic symmetry of a linear map on a monoid algebra is checked on the monoid.** -/
theorem LinearMap.forall_map_mul_comm_monoidAlgebra_iff (T : MonoidAlgebra R M →ₗ[R] N) :
    (∀ a b : MonoidAlgebra R M, T (a * b) = T (b * a)) ↔
      ∀ x y : M, T (MonoidAlgebra.single (x * y) 1) = T (MonoidAlgebra.single (y * x) 1) := by
  refine ⟨fun h x y => ?_, fun h a b => ?_⟩
  · have := h (MonoidAlgebra.single x 1) (MonoidAlgebra.single y 1)
    rwa [MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single, mul_one] at this
  · induction a using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a a' ha ha' => simp only [add_mul, mul_add, map_add, ha, ha']
    | single g r =>
      induction b using MonoidAlgebra.induction_linear with
      | zero => simp
      | add b b' hb hb' => simp only [mul_add, add_mul, map_add, hb, hb']
      | single k s =>
        rw [MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single,
          T.map_monoidAlgebra_single (g * k), T.map_monoidAlgebra_single (k * g), h g k,
          mul_comm r s]

namespace MonoidAlgebra

omit [Monoid M] in
/-- The linear extension of a function `τ : M → N` to `R[M]` along the standard basis takes
`single g r` to `r • τ g`. -/
theorem basis_constr_single (τ : M → N) (g : M) (r : R) :
    (basis M R).constr R τ (single g r) = r • τ g := by
  rw [LinearMap.map_monoidAlgebra_single, ← basis_apply R g, Module.Basis.constr_basis]

/-- The linear extension of a function `τ : M → N` takes the identity of `R[M]` to `τ 1`. -/
theorem basis_constr_one (τ : M → N) : (basis M R).constr R τ 1 = τ 1 := by
  rw [one_def, basis_constr_single, one_smul]

variable (R M N) in
/-- **Cyclic linear maps on a monoid algebra are the cyclic functions on the monoid.**
Restriction `T ↦ (g ↦ T (single g 1))` and linear extension along the standard basis are inverse
bijections between the linear maps `R[M] →ₗ[R] N` with `T (a * b) = T (b * a)` and the functions
`τ : M → N` with `τ (x * y) = τ (y * x)`. -/
def cyclicLinearMapEquiv :
    {T : MonoidAlgebra R M →ₗ[R] N // ∀ a b, T (a * b) = T (b * a)} ≃
      {τ : M → N // ∀ x y, τ (x * y) = τ (y * x)} where
  toFun T := ⟨fun g => T.val (single g 1),
    fun x y => (LinearMap.forall_map_mul_comm_monoidAlgebra_iff T.val).1 T.property x y⟩
  invFun τ := ⟨(basis M R).constr R τ.val,
    (LinearMap.forall_map_mul_comm_monoidAlgebra_iff _).2 fun x y => by
      rw [basis_constr_single, basis_constr_single, one_smul, one_smul]
      exact τ.property x y⟩
  left_inv T := Subtype.ext ((basis M R).constr_eq R fun g => by rw [basis_apply])
  right_inv τ := Subtype.ext (funext fun g => (basis_constr_single (R := R) τ.val g 1).trans
    (one_smul R _))

@[simp]
theorem cyclicLinearMapEquiv_apply_val (T : {T : MonoidAlgebra R M →ₗ[R] N //
    ∀ a b, T (a * b) = T (b * a)}) (g : M) :
    (cyclicLinearMapEquiv R M N T).val g = T.val (single g 1) :=
  (rfl)

/-- The linear extension of a cyclic function evaluates on `single g r` as `r • τ g`. -/
@[simp]
theorem cyclicLinearMapEquiv_symm_apply_single
    (τ : {τ : M → N // ∀ x y, τ (x * y) = τ (y * x)}) (g : M) (r : R) :
    ((cyclicLinearMapEquiv R M N).symm τ).val (single g r) = r • τ.val g :=
  (basis_constr_single τ.val g r)

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **The linear extension of the traces of a matrix representation** of `M` is the matrix trace
of the induced algebra map `R[M] →ₐ[R] Matrix n n R`. -/
theorem basis_constr_trace (ρ : M →* Matrix n n R) :
    (basis M R).constr R (fun g => (ρ g).trace) =
      Matrix.traceLinearMap n R R ∘ₗ (lift R (Matrix n n R) M ρ).toLinearMap := by
  refine (basis M R).ext fun g => ?_
  rw [Module.Basis.constr_basis, basis_apply]
  simp

/-- The linear extension of the traces of a matrix representation of `M` is cyclic. -/
theorem basis_constr_trace_mul_comm (ρ : M →* Matrix n n R) (a b : MonoidAlgebra R M) :
    (basis M R).constr R (fun g => (ρ g).trace) (a * b) =
      (basis M R).constr R (fun g => (ρ g).trace) (b * a) :=
  (LinearMap.forall_map_mul_comm_monoidAlgebra_iff _).2 (fun x y => by
    rw [basis_constr_single, basis_constr_single, one_smul, one_smul, map_mul, map_mul,
      Matrix.trace_mul_comm]) a b

end MonoidAlgebra
