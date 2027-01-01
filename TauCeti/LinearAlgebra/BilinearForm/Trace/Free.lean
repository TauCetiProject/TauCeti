/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.BilinearForm.Trace.Basic

/-!
# The trace-free part of a bilinear form with respect to a nondegenerate form

Let `B` be a nondegenerate bilinear form on a finite-dimensional space `V` of dimension `n`. The
trace-free part of a bilinear form `C` is `C - (tr_B C / n) B`, for the trace `tr_B` of
`LinearMap.BilinForm.traceOf`. In characteristic zero it has trace zero, and taking it is the
projection onto the trace-free forms along the multiples of `B`. Neither symmetry nor
positivity of `B` is assumed. For endomorphisms of an inner product space see
`TauCeti.traceFreePart`.

## Main definitions and results

* `LinearMap.BilinForm.traceFreePartOf`: the trace-free part, as a linear map.
* `LinearMap.BilinForm.traceOf_traceFreePartOf`: its trace is zero.
* `LinearMap.BilinForm.traceFreePartOf_eq_zero_iff`: it vanishes exactly on the multiples of `B`.
-/

public section

open Module

namespace LinearMap.BilinForm

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  (B : LinearMap.BilinForm K V) (hB : B.Nondegenerate)

/-- The **trace-free part** `C - (tr_B C / n) B` of a bilinear form `C` with respect to a
nondegenerate form `B` on a space of dimension `n`. -/
noncomputable def traceFreePartOf : LinearMap.BilinForm K V →ₗ[K] LinearMap.BilinForm K V where
  toFun C := C - (B.traceOf hB C / finrank K V) • B
  map_add' C D := by
    ext v w
    simp only [map_add, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
    ring
  map_smul' c C := by
    ext v w
    simp only [map_smul, RingHom.id_apply, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
    ring

theorem traceFreePartOf_apply (C : LinearMap.BilinForm K V) :
    B.traceFreePartOf hB C = C - (B.traceOf hB C / finrank K V) • B := (rfl)

@[simp]
theorem traceFreePartOf_apply_apply (C : LinearMap.BilinForm K V) (v w : V) :
    B.traceFreePartOf hB C v w = C v w - B.traceOf hB C / finrank K V * B v w := by
  simp [traceFreePartOf_apply]

/-- The trace-free part of a symmetric form with respect to a symmetric form is symmetric. -/
theorem IsSymm.traceFreePartOf {C : LinearMap.BilinForm K V} (hC : C.IsSymm) (hBs : B.IsSymm) :
    (B.traceFreePartOf hB C).IsSymm :=
  ⟨fun v w ↦ by
    have h1 : C v w = C w v := hC.eq v w
    have h2 : B v w = B w v := hBs.eq v w
    simp [h1, h2]⟩

/-- The trace-free part fixes the forms of trace zero. -/
@[simp]
theorem traceFreePartOf_of_traceOf_eq_zero {C : LinearMap.BilinForm K V}
    (hC : B.traceOf hB C = 0) : B.traceFreePartOf hB C = C := by
  ext v w
  rw [traceFreePartOf_apply_apply, hC, zero_div, zero_mul, sub_zero]

section CharZero

variable [CharZero K]

/-- The trace-free part has trace zero. -/
@[simp]
theorem traceOf_traceFreePartOf (C : LinearMap.BilinForm K V) :
    B.traceOf hB (B.traceFreePartOf hB C) = 0 := by
  rcases eq_or_ne (finrank K V) 0 with h | h
  · have : Subsingleton V := finrank_zero_iff.mp h
    have h0 : B.traceFreePartOf hB C = 0 := LinearMap.ext fun v ↦ by
      rw [Subsingleton.elim v 0, map_zero, map_zero]
    rw [h0, map_zero]
  · rw [traceFreePartOf_apply, traceOf_sub, map_smul, traceOf_self, smul_eq_mul,
      div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr h), sub_self]

/-- The trace-free part of a form vanishes exactly when the form is a multiple of `B`. -/
theorem traceFreePartOf_eq_zero_iff {C : LinearMap.BilinForm K V} :
    B.traceFreePartOf hB C = 0 ↔ ∃ c : K, C = c • B := by
  refine ⟨fun h ↦ ⟨_, sub_eq_zero.mp ((B.traceFreePartOf_apply hB C).symm.trans h)⟩, ?_⟩
  rintro ⟨c, rfl⟩
  rcases eq_or_ne (finrank K V) 0 with h | h
  · have : Subsingleton V := finrank_zero_iff.mp h
    exact LinearMap.ext fun v ↦ by rw [Subsingleton.elim v 0, map_zero, map_zero]
  · ext v w
    rw [traceFreePartOf_apply_apply, map_smul, traceOf_self, smul_eq_mul,
      mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr h), LinearMap.smul_apply, LinearMap.smul_apply,
      smul_eq_mul, sub_self, LinearMap.zero_apply, LinearMap.zero_apply]

/-- The trace-free part of `B` itself is zero. -/
@[simp]
theorem traceFreePartOf_self : B.traceFreePartOf hB B = 0 :=
  (B.traceFreePartOf_eq_zero_iff hB).mpr ⟨1, (one_smul K B).symm⟩

end CharZero

end LinearMap.BilinForm
