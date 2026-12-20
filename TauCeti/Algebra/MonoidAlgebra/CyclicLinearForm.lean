/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import TauCeti.Algebra.MonoidAlgebra.Basis

/-!
# Cyclic linear forms on a monoid algebra

A linear map `T : R[M] →ₗ[R] N`, for a type `M` with a multiplication, satisfies `T (a * b) = T (b *
a)` for all `a b` exactly when `g ↦ T (single g 1)` satisfies the same identity on `M`. Linear
extension along the standard basis then identifies such maps with the functions `τ : M → N` with `τ
(x * y) = τ (y * x)`.

## Main results

* `LinearMap.forall_map_mul_comm_monoidAlgebra_iff`: cyclic symmetry of a linear map on `R[M]`
  can be checked on the monoid elements.
* `MonoidAlgebra.cyclicLinearMapEquiv`: the bijection between cyclic linear maps on `R[M]` and
  cyclic functions on `M`, given by restriction and linear extension.
* `MonoidAlgebra.basis_constr_comp_lift`: for a monoid homomorphism `ρ : M → A` to an algebra and a
  linear map `t` on `A`, the linear extension of `t ∘ ρ` is `t` after the induced algebra map.
* `MonoidAlgebra.basis_constr_comp_mul_comm`: this extension is cyclic if `t` is cyclic.
* `MonoidAlgebra.basis_constr_trace`: the linear extension of the traces of a matrix
  representation of `M` is the trace of the induced algebra map.
* `MonoidAlgebra.basis_constr_trace_mul_comm`: this extension is cyclic.

## References

* V. Lafforgue, *Chtoucas pour les groupes réductifs et paramétrisation de Langlands globale*,
  J. Amer. Math. Soc. 31 (2018), Remark 11.8.
-/

public section

noncomputable section

variable {R M N : Type*} [CommSemiring R] [Mul M] [AddCommMonoid N] [Module R N]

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

variable (R M N) in
/-- **Cyclic linear maps on a monoid algebra are the cyclic functions on the monoid.**
Restriction `T ↦ (g ↦ T (single g 1))` and linear extension along the standard basis are inverse
bijections between the linear maps `R[M] →ₗ[R] N` with `T (a * b) = T (b * a)` and the functions
`τ : M → N` with `τ (x * y) = τ (y * x)`. -/
def cyclicLinearMapEquiv :
    {T : MonoidAlgebra R M →ₗ[R] N // ∀ a b, T (a * b) = T (b * a)} ≃
      {τ : M → N // ∀ x y, τ (x * y) = τ (y * x)} :=
  ((basis M R).constr R).symm.toEquiv.subtypeEquiv fun T =>
    T.forall_map_mul_comm_monoidAlgebra_iff.trans (by simp)

@[simp]
theorem cyclicLinearMapEquiv_apply_val (T : {T : MonoidAlgebra R M →ₗ[R] N //
    ∀ a b, T (a * b) = T (b * a)}) (g : M) :
    (cyclicLinearMapEquiv R M N T).val g = T.val (single g 1) := by
  simp [cyclicLinearMapEquiv]

/-- The inverse of `cyclicLinearMapEquiv` is the linear extension along the standard basis. -/
@[simp]
theorem cyclicLinearMapEquiv_symm_apply_val (τ : {τ : M → N // ∀ x y, τ (x * y) = τ (y * x)}) :
    ((cyclicLinearMapEquiv R M N).symm τ).val = (basis M R).constr R τ.val :=
  (rfl)

section Lift

variable {M : Type*} [Monoid M] {A : Type*} [Semiring A] [Algebra R A]

/-- **Linear extension and the induced algebra map.** Let `ρ` be a monoid homomorphism from `M` to
an `R`-algebra `A`, and `t` a linear map on `A`. The linear extension of `g ↦ t (ρ g)` to `R[M]` is
`t` after the algebra map `R[M] →ₐ[R] A` induced by `ρ`. -/
theorem basis_constr_comp_lift (ρ : M →* A) (t : A →ₗ[R] N) :
    (basis M R).constr R (fun g => t (ρ g)) = t ∘ₗ (lift R A M ρ).toLinearMap := by
  refine (basis M R).ext fun g => ?_
  rw [Module.Basis.constr_basis, basis_apply]
  simp

/-- If `t (x * y) = t (y * x)` on `A`, the linear extension of `g ↦ t (ρ g)` to `R[M]` is cyclic
for each monoid homomorphism `ρ : M →* A`. -/
theorem basis_constr_comp_mul_comm (ρ : M →* A) {t : A →ₗ[R] N}
    (ht : ∀ x y, t (x * y) = t (y * x)) (a b : MonoidAlgebra R M) :
    (basis M R).constr R (fun g => t (ρ g)) (a * b) =
      (basis M R).constr R (fun g => t (ρ g)) (b * a) := by
  simp only [basis_constr_comp_lift, LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_mul, ht]

end Lift

section Trace

variable {M : Type*} [Monoid M]
  {n : Type*} [Fintype n] [DecidableEq n]

/-- **The linear extension of the traces of a matrix representation** of `M` is the matrix trace
of the induced algebra map `R[M] →ₐ[R] Matrix n n R`. -/
theorem basis_constr_trace (ρ : M →* Matrix n n R) :
    (basis M R).constr R (fun g => (ρ g).trace) =
      Matrix.traceLinearMap n R R ∘ₗ (lift R (Matrix n n R) M ρ).toLinearMap := by
  simpa only [Matrix.traceLinearMap_apply] using
    basis_constr_comp_lift ρ (Matrix.traceLinearMap n R R)

/-- The linear extension of the traces of a matrix representation of `M` is cyclic. -/
theorem basis_constr_trace_mul_comm (ρ : M →* Matrix n n R) (a b : MonoidAlgebra R M) :
    (basis M R).constr R (fun g => (ρ g).trace) (a * b) =
      (basis M R).constr R (fun g => (ρ g).trace) (b * a) := by
  simpa only [Matrix.traceLinearMap_apply] using
    basis_constr_comp_mul_comm ρ (t := Matrix.traceLinearMap n R R) Matrix.trace_mul_comm a b

end Trace

end MonoidAlgebra
