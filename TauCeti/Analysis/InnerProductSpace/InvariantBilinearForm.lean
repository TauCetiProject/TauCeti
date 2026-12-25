/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import TauCeti.Analysis.InnerProductSpace.SesquilinearForm
import TauCeti.LinearAlgebra.Complex.LeviForm

/-!
# Real bilinear forms on a complex vector space invariant under `i`

Let `B` be a real bilinear form on a complex vector space with `B(i u, i v) = B(u, v)`. Then
`(u, v) ↦ B(u, v) + i B(i u, v)` is the Levi form of `2 B`, a sesquilinear form that is conjugate
linear in the first slot. If `B` is symmetric and positive definite and the space is
finite-dimensional, this form has an orthonormal complex basis.

## Main results

* `LinearMap.BilinForm.apply_I_smul_right`: `B(u, i v) = -B(i u, v)`.
* `LinearMap.BilinForm.eq_of_forall_apply_eq_of_pos`: a positive definite form separates points.
* `LinearMap.BilinForm.IsSymm.exists_basis_hermitian_orthonormal`: a complex basis orthonormal for
  the Hermitian form of `B`.
-/

public section

open Complex

namespace LinearMap.BilinForm

/-- A positive definite form separates points. -/
theorem eq_of_forall_apply_eq_of_pos {V : Type*} [AddCommGroup V] [Module ℝ V]
    {B : LinearMap.BilinForm ℝ V} (hpos : ∀ v, v ≠ 0 → 0 < B v v) {a b : V}
    (h : ∀ u, B u a = B u b) : a = b := by
  by_contra hab
  have := hpos (a - b) (sub_ne_zero.2 hab)
  rw [map_sub, h, sub_self] at this
  exact this.false

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [Module ℂ V] {B : LinearMap.BilinForm ℝ V}

/-- For a real bilinear form invariant under `i`, multiplication by `i` moves from the second slot
to the first with a sign. -/
theorem apply_I_smul_right (hI : ∀ u v, B (I • u) (I • v) = B u v) (u v : V) :
    B u (I • v) = -B (I • u) v := by
  have h := hI (I • u) v
  rw [smul_smul, I_mul_I, neg_one_smul, map_neg, LinearMap.neg_apply] at h
  rw [← h, neg_neg]

/-- A positive definite symmetric real bilinear form `B` invariant under `i` has a complex basis
which is orthonormal for the Hermitian form `B(u, v) + i B(i u, v)`. -/
theorem IsSymm.exists_basis_hermitian_orthonormal [IsScalarTower ℝ ℂ V] [FiniteDimensional ℂ V]
    (hB : B.IsSymm) (hpos : ∀ v, v ≠ 0 → 0 < B v v) (hI : ∀ u v, B (I • u) (I • v) = B u v) :
    ∃ b : Module.Basis (Fin (Module.finrank ℂ V)) ℂ V, ∀ i j,
      (⟨B (b i) (b j), B (I • b i) (b j)⟩ : ℂ) = if i = j then 1 else 0 := by
  -- For an invariant form, the Levi form of `2 B` is `B(u, v) + i B(i u, v)`.
  have h (u v : V) : ((2 : ℝ) • B).leviForm u v = ⟨B u v, B (I • u) v⟩ := by
    apply Complex.ext
    · simp [hI]; ring
    · simp [apply_I_smul_right hI]; ring
  have hs : ((2 : ℝ) • B).IsSymm := ⟨fun u v ↦ by simp [hB.eq u v]⟩
  obtain ⟨b, hb⟩ := (isSymm_leviForm hs).exists_basis_orthonormal fun v hv ↦ by
    rw [h]; exact hpos v hv
  exact ⟨b, fun i j ↦ (h _ _).symm.trans (hb i j)⟩

end LinearMap.BilinForm
