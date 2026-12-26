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

* `LinearMap.BilinForm.IsSymm.exists_basis_hermitian_orthonormal`: a complex basis orthonormal for
  the Hermitian form of `B`.
-/

public section

open Complex

namespace LinearMap.BilinForm

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [Module ℂ V] {B : LinearMap.BilinForm ℝ V}

/-- A positive definite symmetric real bilinear form `B` invariant under `i` has a complex basis
which is orthonormal for the Hermitian form `B(u, v) + i B(i u, v)`. -/
theorem IsSymm.exists_basis_hermitian_orthonormal [IsScalarTower ℝ ℂ V] [FiniteDimensional ℂ V]
    (hB : B.IsSymm) (hpos : ∀ v, v ≠ 0 → 0 < B v v) (hI : ∀ u v, B (I • u) (I • v) = B u v) :
    ∃ b : Module.Basis (Fin (Module.finrank ℂ V)) ℂ V, ∀ i j,
      (⟨B (b i) (b j), B (I • b i) (b j)⟩ : ℂ) = if i = j then 1 else 0 := by
  have hs : ((2 : ℝ) • B).IsSymm := ⟨fun u v ↦ by simp [hB.eq u v]⟩
  obtain ⟨b, hb⟩ := (isSymm_leviForm hs).exists_basis_orthonormal fun v hv ↦ by
    rw [leviForm_two_smul_apply hI]; exact hpos v hv
  exact ⟨b, fun i j ↦ (leviForm_two_smul_apply hI _ _).symm.trans (hb i j)⟩

end LinearMap.BilinForm
