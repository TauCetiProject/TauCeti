/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Trace
public import TauCeti.NumberTheory.LucasSequence.Basic
import TauCeti.LinearAlgebra.GeneralLinearGroup.Center
import TauCeti.LinearAlgebra.Matrix.Determinant.FinTwo
import TauCeti.LinearAlgebra.Matrix.Trace.FinTwo

/-!
# Powers of a `2 × 2` matrix through Lucas sequences

Let `A` be a `2 × 2` matrix over a commutative ring, and write `Uₙ` for the Lucas sequence
`TauCeti.lucasU (tr A) (det A) n` of the first kind. By the Cayley–Hamilton recurrence
(`Matrix.pow_add_two_fin_two`) the powers of `A` are `A ^ (n + 1) = Uₙ₊₁ • A - (det A * Uₙ) • 1`. So
`A ^ m` is a scalar matrix when `Uₘ = 0`, and the determinants of two points `A ^ i v`, `A ^ j v` of
an orbit are multiples of the determinant of `A v` and `v`.

The same formula holds for an endomorphism of a free module of rank two. For a nonscalar
automorphism `g` of a plane `V` over a field it gives the converse: `g ^ n` is scalar exactly when
`Uₙ = 0`. So the order of the image of `g` in `PGL(V)` is the rank of apparition of the Lucas
sequence at the trace and the determinant of `g`, and it exceeds `N` when `U₁, …, U_N` are nonzero.

## Main results

* `Matrix.pow_add_one_eq_lucasU_smul_sub_fin_two`:
  `A ^ (n + 1) = Uₙ₊₁ • A - (det A * Uₙ) • 1`.
* `Matrix.pow_eq_lucasU_smul_one_fin_two`: if `Uₘ = 0`, then `A ^ m = Uₘ₊₁ • 1`.
* `Matrix.det_of_pow_mulVec_pow_mulVec_eq_lucasU`: the determinants of two points of an orbit.
* `LinearMap.pow_add_one_eq_lucasU_smul_sub_of_finrank_eq_two`: the powers of an endomorphism of a
  free module of rank two.
* `LinearMap.GeneralLinearGroup.pow_mem_center_iff_lucasU_eq_zero`: for a noncentral `g ∈ GL(V)`,
  `V` a plane over a field, `g ^ n` is central if and only if `Uₙ = 0`.
* `LinearMap.GeneralLinearGroup.lt_orderOf_mk_center_of_forall_lucasU_ne_zero`: a lower bound for
  the order of the image of `g` in `PGL(V)`.
-/

public section

open TauCeti Module

namespace Matrix

variable {R : Type*} [CommRing R] (A : Matrix (Fin 2) (Fin 2) R)

/-- The positive powers of a `2 × 2` matrix `A` are the combinations
`A ^ (n + 1) = Uₙ₊₁ • A - (det A * Uₙ) • 1`, with the Lucas sequence `Uₙ` at the trace and the
determinant of `A`. -/
theorem pow_add_one_eq_lucasU_smul_sub_fin_two (n : ℕ) :
    A ^ (n + 1) = lucasU A.trace A.det (n + 1) • A - (A.det * lucasU A.trace A.det n) • 1 := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simpa using pow_add_two_fin_two A 0
  | more n h₀ h₁ =>
    rw [pow_add_two_fin_two, h₀, h₁, lucasU_add_two _ _ (n + 1), lucasU_add_two _ _ n]
    module

variable {A} in
/-- If the Lucas sequence `Uₙ` at the trace and the determinant of a `2 × 2` matrix `A` vanishes at
`m`, then `A ^ m` is the scalar matrix `Uₘ₊₁ • 1`. -/
theorem pow_eq_lucasU_smul_one_fin_two {m : ℕ} (hm : lucasU A.trace A.det m = 0) :
    A ^ m = lucasU A.trace A.det (m + 1) • 1 := by
  cases m with
  | zero => simp
  | succ k => simp [pow_add_one_eq_lucasU_smul_sub_fin_two, lucasU_add_two, hm]

/-- For a `2 × 2` matrix `A` and a vector `v`, the determinant with rows `A ^ (a + b) v` and
`A ^ b v` is `(det A) ^ b * Uₐ` times the determinant with rows `A v` and `v`, with the Lucas
sequence `Uₙ` at the trace and the determinant of `A`. -/
theorem det_of_pow_mulVec_pow_mulVec_eq_lucasU (v : Fin 2 → R) (a b : ℕ) :
    (of ![A ^ (a + b) *ᵥ v, A ^ b *ᵥ v]).det =
      A.det ^ b * lucasU A.trace A.det a * (of ![A *ᵥ v, v]).det := by
  rw [add_comm a b, pow_add, ← mulVec_mulVec, det_of_mulVec_mulVec, det_pow, mul_assoc]
  congr 1
  cases a with
  | zero => simp [det_fin_two, mul_comm]
  | succ k =>
    rw [pow_add_one_eq_lucasU_smul_sub_fin_two]
    simp only [sub_mulVec, smul_mulVec, one_mulVec, det_fin_two, of_apply, cons_val_zero,
      cons_val_one, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring

end Matrix

namespace LinearMap

section CommRing

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V] [Module.Free R V]
  [Module.Finite R V]

/-- The positive powers of an endomorphism `f` of a free module of rank two are the combinations
`f ^ (n + 1) = Uₙ₊₁ • f - (det f * Uₙ) • 1`, with the Lucas sequence `Uₙ` at the trace and the
determinant of `f`. -/
theorem pow_add_one_eq_lucasU_smul_sub_of_finrank_eq_two (hV : finrank R V = 2)
    (f : V →ₗ[R] V) (n : ℕ) :
    f ^ (n + 1) = lucasU (trace R V f) (LinearMap.det f) (n + 1) • f -
      (LinearMap.det f * lucasU (trace R V f) (LinearMap.det f) n) • 1 := by
  cases subsingleton_or_nontrivial R
  · have := Module.subsingleton R V
    exact Subsingleton.elim _ _
  let b := finBasisOfFinrankEq R V hV
  apply (toMatrix b b).injective
  rw [← toMatrix_pow, Matrix.pow_add_one_eq_lucasU_smul_sub_fin_two, map_sub, map_smul, map_smul,
    toMatrix_one, trace_eq_matrix_trace R b, det_toMatrix]

end CommRing

end LinearMap

namespace LinearMap.GeneralLinearGroup

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- **Powers of a nonscalar automorphism of a plane that are scalar**: for `g ∈ GL(V)` with `V` of
dimension two and `g` not central, `g ^ n` is central exactly when the Lucas sequence at the trace
and the determinant of `g` vanishes at `n`. -/
theorem pow_mem_center_iff_lucasU_eq_zero (hV : finrank K V = 2) {g : GeneralLinearGroup K V}
    (hg : g ∉ Subgroup.center (GeneralLinearGroup K V)) (n : ℕ) :
    g ^ n ∈ Subgroup.center (GeneralLinearGroup K V) ↔
      lucasU (trace K V g.val) (LinearMap.det g.val) n = 0 := by
  have := Module.finite_of_finrank_eq_succ hV
  cases n with
  | zero => simp [one_mem]
  | succ n =>
    rw [mem_center_iff_exists_eq_smul_one] at hg ⊢
    rw [Units.val_pow_eq_pow_val, pow_add_one_eq_lucasU_smul_sub_of_finrank_eq_two hV]
    refine ⟨fun ⟨a, ha⟩ ↦ by_contra fun hU ↦ hg ?_,
      fun hU ↦ ⟨-(LinearMap.det g.val * lucasU (trace K V g.val) (LinearMap.det g.val) n), ?_⟩⟩
    · rw [sub_eq_iff_eq_add, ← add_smul] at ha
      exact ⟨_, by rw [← inv_smul_smul₀ hU g.val, ha, smul_smul]⟩
    · rw [hU, zero_smul, zero_sub, ← neg_smul]

/-- A central element `g` of `GL(V)`, for `V` of dimension two, has `(tr g)² = 4 det g`. -/
theorem trace_sq_eq_four_mul_det_of_mem_center (hV : finrank K V = 2)
    {g : GeneralLinearGroup K V} (hg : g ∈ Subgroup.center (GeneralLinearGroup K V)) :
    trace K V g.val ^ 2 = 4 * LinearMap.det g.val := by
  have := Module.finite_of_finrank_eq_succ hV
  obtain ⟨a, ha⟩ := mem_center_iff_exists_eq_smul_one.mp hg
  rw [ha, map_smul, trace_one, hV, LinearMap.det_smul, hV, map_one, smul_eq_mul]
  push_cast
  ring

/-- **A lower bound for the projective order on a plane.** Let `V` have dimension two and let
`g ∈ GL(V)` have image of finite order in `PGL(V)`. If `(tr g)² ≠ 4 det g` and the Lucas sequence at
the trace and the determinant of `g` has no zero at `1, …, N`, then that order exceeds `N`. -/
theorem lt_orderOf_mk_center_of_forall_lucasU_ne_zero (hV : finrank K V = 2)
    {g : GeneralLinearGroup K V}
    (hfin : IsOfFinOrder (QuotientGroup.mk' (Subgroup.center (GeneralLinearGroup K V)) g))
    (hdisc : trace K V g.val ^ 2 ≠ 4 * LinearMap.det g.val) {N : ℕ}
    (hU : ∀ n, 0 < n → n ≤ N → lucasU (trace K V g.val) (LinearMap.det g.val) n ≠ 0) :
    N < orderOf (QuotientGroup.mk' (Subgroup.center (GeneralLinearGroup K V)) g) := by
  by_contra! h
  refine hU _ hfin.orderOf_pos h ((pow_mem_center_iff_lucasU_eq_zero hV
    (mt (trace_sq_eq_four_mul_det_of_mem_center hV) hdisc) _).mp ?_)
  rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow]
  exact pow_orderOf_eq_one _

end LinearMap.GeneralLinearGroup
