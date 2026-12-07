/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Polynomial
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.SetTheory.Cardinal.Defs
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.SimpleRing.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Span.Basic

/-!
# Invertible members of a determinant pencil

For square matrices `A` and `B` of size `n` over an integral domain, `t ↦ det (A + t • B)` is a
polynomial in `t` of degree at most `n`, with constant coefficient `det A` and `n`-th coefficient
`det B`. When `det A ≠ 0` it therefore vanishes at no more than `n` values of `t`, and at no more
than `n - 1` values when moreover `det B = 0`.

In particular, only finitely many parameters from a subfield make `1 + t • g`
singular. Over a finite product of fields, one can choose a parameter in any infinite
subset of the source field so that all components are invertible simultaneously.

Over a field with more than `n` elements this shows that invertible matrices are spread through
every subspace of matrices containing one: if a subspace `V` contains an invertible `X`, and
every invertible element of `V` is a scalar multiple of `X`, then `V` is the line through `X`.
Projectively, the line through `X` and any other point `Y` of `V` contains at most `n` singular
points, while it has at least `n + 2` points when the field has more than `n` elements, so it
contains an invertible point other than `X`. When the equations defining `V` are reductions of
integral equations modulo a prime, this one-dimensionality is what makes the solution liftable to
a small integral matrix (`TauCeti.LinearAlgebra.Matrix.ReductionKernel`).

## Main results

* `Matrix.finite_setOf_det_smul_add_eq_zero`: if some member of a pencil `t • A + B` over a
  domain has nonzero determinant, then only finitely many parameters `t` give zero determinant.
* `Polynomial.eval_det_X_add_C`: `det (X • A + B)`, evaluated at `t`, is `det (t • A + B)`.
* `Submodule.eq_span_singleton_of_mem_of_det_ne_zero`: over a field with more than `n` elements,
  a subspace of `n × n` matrices whose invertible elements are the nonzero multiples of one
  invertible matrix is spanned by it.
-/

public section

open Polynomial

namespace Polynomial

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]

/-- Evaluating the determinant of the polynomial pencil `X • A + B` at `t` gives
`det (t • A + B)`. -/
theorem eval_det_X_add_C (A B : Matrix n n R) (t : R) :
    (Matrix.det ((X : R[X]) • A.map C + B.map C)).eval t = (t • A + B).det := by
  rw [← coe_evalRingHom, RingHom.map_det]
  congr 1
  ext i j
  simp [mul_comm (A i j)]

/-- The linear coefficient of `det (X • A + B)` is the sum of the determinants obtained by
replacing one column of `B` with the corresponding column of `A`. -/
theorem coeff_det_X_add_C_one (A B : Matrix n n R) :
    (Matrix.det ((X : R[X]) • A.map C + B.map C)).coeff 1 =
      ∑ j : n, Matrix.det (B.updateCol j fun i ↦ A i j) := by
  have hcoeff : (Matrix.det ((X : R[X]) • A.map C + B.map C)).coeff 1 =
      evalRingHom 0 (derivative (Matrix.det ((X : R[X]) • A.map C + B.map C))) := by
    rw [coe_evalRingHom, ← coeff_zero_eq_eval_zero, coeff_derivative]; simp
  rw [hcoeff, Matrix.det_apply, map_sum, map_sum]
  simp_rw [Units.smul_def, map_zsmul, derivative_prod_finset, map_sum, map_mul, map_prod,
    Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
    derivative_add, derivative_mul, derivative_X, derivative_C, mul_zero, add_zero, one_mul,
    map_add, map_mul, coe_evalRingHom, eval_X, zero_mul, eval_C, zero_add, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.det_apply]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  simp only [Units.smul_def]
  congr 2
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), mul_comm _ (A (σ j) j)]
  simp only [Matrix.updateCol_self]
  congr 1
  refine Finset.prod_congr rfl fun k hk ↦ ?_
  rw [Matrix.updateCol_ne (Finset.ne_of_mem_erase hk)]

end Polynomial

namespace Matrix

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R] [IsDomain R]

/-- If some member `t₀ • A + B` of a matrix pencil over a domain has nonzero determinant, then the
parameters `t` with `det (t • A + B) = 0` form a finite set. -/
theorem finite_setOf_det_smul_add_eq_zero (A B : Matrix n n R)
    (h : ∃ t₀ : R, (t₀ • A + B).det ≠ 0) :
    {t : R | (t • A + B).det = 0}.Finite := by
  let q : Polynomial R := ((X : R[X]) • A.map C + B.map C).det
  have hq (t : R) : q.eval t = (t • A + B).det := eval_det_X_add_C A B t
  have hq0 : q ≠ 0 := by
    obtain ⟨t₀, ht₀⟩ := h
    intro hzero
    exact ht₀ (by rw [← hq, hzero, eval_zero])
  simpa only [Polynomial.IsRoot.def, hq] using finite_setOfPred_isRoot hq0

end Matrix

namespace Submodule

variable {n K : Type*} [Fintype n] [DecidableEq n] [Field K]

/-- **A subspace with a unique invertible line is that line.** Let `V` be a subspace of `n × n`
matrices over a field with more than `n` elements. If `V` contains an invertible matrix `X`, and
every invertible element of `V` is a scalar multiple of `X`, then `V` is spanned by `X`. -/
theorem eq_span_singleton_of_mem_of_det_ne_zero (V : Submodule K (Matrix n n K))
    (hK : Fintype.card n < Cardinal.mk K) {X : Matrix n n K} (hXV : X ∈ V) (hX : X.det ≠ 0)
    (h : ∀ Y ∈ V, Y.det ≠ 0 → ∃ c : K, Y = c • X) : V = K ∙ X := by
  refine le_antisymm (fun Y hYV ↦ ?_) ((span_singleton_le_iff_mem X V).2 hXV)
  rw [mem_span_singleton]
  by_cases hY : Y.det = 0
  · -- `P t = det (X + t • Y)` has degree less than `n`, so `t * P t` does not vanish everywhere;
    -- at such a `t`, `X + t • Y` is an invertible element of `V`, hence a multiple of `X`.
    set P := Matrix.det ((Polynomial.X : K[X]) • Y.map C + X.map C) with hPdef
    have hP0 : P ≠ 0 := fun hP ↦ hX (by rw [← coeff_det_X_add_C_zero Y X, ← hPdef, hP, coeff_zero])
    have hPdeg : P.natDegree < Fintype.card n := by
      refine (natDegree_det_X_add_C_le Y X).lt_of_ne fun hdeg ↦ hP0 ?_
      rw [← leadingCoeff_eq_zero, leadingCoeff, hdeg, coeff_det_X_add_C_card, hY]
    obtain ⟨t, ht⟩ : ∃ t, (Polynomial.X * P).eval t ≠ 0 := by
      by_contra! hzero
      refine mul_ne_zero X_ne_zero hP0
        (eq_zero_of_forall_eval_zero_of_natDegree_lt_card _ hzero ?_)
      refine lt_of_le_of_lt ?_ hK
      exact_mod_cast (natDegree_mul_le.trans (by simp; omega))
    rw [eval_mul, eval_X, hPdef, eval_det_X_add_C, add_comm] at ht
    obtain ⟨c, hc⟩ := h _ (V.add_mem hXV (V.smul_mem t hYV)) (right_ne_zero_of_mul ht)
    refine ⟨t⁻¹ * (c - 1), ?_⟩
    rw [mul_smul, sub_smul, one_smul, ← hc, add_sub_cancel_left, inv_smul_smul₀
      (left_ne_zero_of_mul ht)]
  · obtain ⟨c, rfl⟩ := h Y hYV hY
    exact ⟨c, rfl⟩

end Submodule

namespace Matrix

variable {n K L : Type*} [Fintype n] [DecidableEq n] [Field K] [Field L]

/-- Only finitely many scalars from a subfield make `1 + a • g` singular. -/
theorem finite_setOf_not_isUnit_one_add_smul (f : K →+* L) (g : Matrix n n L) :
    Set.Finite {a : K | ¬IsUnit (1 + f a • g)} := by
  refine ((finite_setOf_det_smul_add_eq_zero g 1 ⟨0, by simp⟩).preimage
    f.injective.injOn).subset fun a ha ↦ ?_
  simpa only [Set.mem_preimage, Set.mem_ofPred_eq, add_comm, isUnit_iff_isUnit_det,
    isUnit_iff_ne_zero, not_not] using ha

/-- Over a finite product of fields, a matrix has a nonsingular scalar
translate `1 + a • g` with `a` in any infinite subset of a common subfield. The
identification with the product is algebraic; no topology is required. -/
theorem exists_isUnit_one_add_smul {S I : Type*} [CommRing S] [Finite I]
    {L : I → Type*} [∀ i, Field (L i)] (f : K →+* S)
    (e : S ≃+* ∀ i, L i) {s : Set K} (hs : s.Infinite) (g : Matrix n n S) :
    ∃ a ∈ s, IsUnit (1 + f a • g) := by
  classical
  let fi (i : I) : K →+* L i := (Pi.evalRingHom L i).comp (e.toRingHom.comp f)
  let gi (i : I) : Matrix n n (L i) :=
    g.map ((Pi.evalRingHom L i).comp e.toRingHom)
  have hbad : (⋃ i, {a : K | ¬IsUnit (1 + fi i a • gi i)}).Finite :=
    Set.finite_iUnion fun i ↦ finite_setOf_not_isUnit_one_add_smul (fi i) (gi i)
  obtain ⟨a, ha, hgood⟩ := hs.exists_notMem_finite hbad
  refine ⟨a, ha, (MulEquiv.isUnit_map (e.mapMatrix.trans (Matrix.piRingEquiv (n := n)))).1 ?_⟩
  rw [Pi.isUnit_iff]
  intro i
  have hi : IsUnit (1 + fi i a • gi i) :=
    not_not.mp (fun hi ↦ hgood (Set.mem_iUnion.2 ⟨i, hi⟩))
  let ei : S →+* L i := (Pi.evalRingHom L i).comp e.toRingHom
  have heval : (e.mapMatrix.trans Matrix.piRingEquiv) (1 + f a • g) i =
      (1 + f a • g).map ei := rfl
  rw [heval, Matrix.map_add ei ei.map_add, Matrix.map_one ei ei.map_zero ei.map_one,
    Matrix.map_smul' ei _ _ ei.map_mul]
  exact hi

end Matrix
