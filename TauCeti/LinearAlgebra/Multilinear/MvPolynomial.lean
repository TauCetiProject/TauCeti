/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Multilinear.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Basic

/-!
# Multilinear forms on linear combinations are homogeneous polynomials

Let `φ` be a multilinear form in the variables `ι` over a commutative semiring `R`, and let
`v i k`, for `k` in a finite type `κ`, be vectors in the `i`-th argument. As a function of the
coefficients `x : κ → R`, the value of `φ` at the linear combinations `∑ k, x k • v i k` is a
homogeneous polynomial of degree the number of variables
(`MultilinearMap.exists_isHomogeneous_eval_eq_apply_sum_smul`). In particular, on a module with a
finite basis the diagonal `y ↦ φ (y, …, y)` is a homogeneous polynomial in the coordinates of `y`
(`MultilinearMap.exists_isHomogeneous_eval_repr_eq_apply_const`).

More generally, let `q j`, for `j` in a finite type `κ`, be homogeneous polynomials of degree `d` in
variables `σ`, and `v j` vectors in a module `M`. Feeding `∑ j, q j (n) • v j` into every argument
of a multilinear form in the variables `ι` on `M` gives a homogeneous polynomial function of `n` of
degree `d * |ι|` (`MultilinearMap.exists_isHomogeneous_eval_eq`).
-/

public section

open MvPolynomial

namespace MultilinearMap

variable {R ι κ : Type*} [CommSemiring R] [Fintype ι]

/-- **A multilinear form on linear combinations is a homogeneous polynomial in the coefficients.**
For a multilinear form `φ` in the variables `ι` and finite families of vectors `v i : κ → M i`,
there is a homogeneous polynomial of degree `|ι|` whose value at `x : κ → R` is
`φ (fun i ↦ ∑ k, x k • v i k)`. -/
theorem exists_isHomogeneous_eval_eq_apply_sum_smul {M : ι → Type*} [Fintype κ]
    [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)] (φ : MultilinearMap (.id R) M R)
    (v : ∀ i, κ → M i) :
    ∃ P : MvPolynomial κ R, P.IsHomogeneous (Fintype.card ι) ∧
      ∀ x : κ → R, P.eval x = φ fun i ↦ ∑ k, x k • v i k := by
  classical
  exact ⟨∑ a : ι → κ, C (φ fun i ↦ v i (a i)) * ∏ i, X (a i),
    .sum _ _ _ fun a _ ↦ (isHomogeneous_prod_X a).C_mul _,
    fun x ↦ by simp [φ.map_sum, φ.map_smul_univ, mul_comm]⟩

/-- **The diagonal of a multilinear form is a homogeneous polynomial in the coordinates.** For a
multilinear form `φ` in the variables `ι` on a module `M` with a finite basis `b`, there is a
homogeneous polynomial of degree `|ι|` whose value at the coordinates of `y : M` is
`φ (y, …, y)`. -/
theorem exists_isHomogeneous_eval_repr_eq_apply_const {M : Type*} [Finite κ] [AddCommMonoid M]
    [Module R M] (φ : MultilinearMap (.id R) (fun _ : ι ↦ M) R) (b : Module.Basis κ R M) :
    ∃ P : MvPolynomial κ R, P.IsHomogeneous (Fintype.card ι) ∧
      ∀ y : M, P.eval (fun k ↦ b.repr y k) = φ fun _ ↦ y := by
  have := Fintype.ofFinite κ
  obtain ⟨P, hP, h⟩ := φ.exists_isHomogeneous_eval_eq_apply_sum_smul fun _ ↦ b
  exact ⟨P, hP, fun y ↦ by rw [h, b.sum_repr]⟩

/-- **A multilinear form along a homogeneous polynomial family.** Let `F` be an `R`-multilinear
form in the arguments indexed by `ι`, and `v : κ → M` a finite family of vectors. If each `q j` is
a homogeneous polynomial of degree `d`, then `n ↦ F(∑ⱼ qⱼ(n) vⱼ, …, ∑ⱼ qⱼ(n) vⱼ)` is the
evaluation of a homogeneous polynomial of degree `d |ι|` with coefficients in `R`. -/
theorem exists_isHomogeneous_eval_eq {M σ : Type*} [Fintype κ] [AddCommMonoid M] [Module R M]
    (F : MultilinearMap (.id R) (fun _ : ι ↦ M) R) {d : ℕ} (q : κ → MvPolynomial σ R)
    (hq : ∀ j, (q j).IsHomogeneous d) (v : κ → M) :
    ∃ Q : MvPolynomial σ R, Q.IsHomogeneous (d * Fintype.card ι) ∧
      ∀ n : σ → R, Q.eval n = F fun _ ↦ ∑ j, (q j).eval n • v j := by
  obtain ⟨P, hP, hPx⟩ := F.exists_isHomogeneous_eval_eq_apply_sum_smul fun _ ↦ v
  refine ⟨aeval q P, hP.aeval _ hq, fun n ↦ ?_⟩
  rw [← hPx, ← aeval_eq_eval, comp_aeval_apply, aeval_eq_eval]

end MultilinearMap
