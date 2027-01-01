/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Span.Defs
import TauCeti.LinearAlgebra.Eigenspace.Matrix
import TauCeti.LinearAlgebra.Matrix.Commute
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Conjugation

/-!
# Eigenlines of matrices

A nonzero vector `v` is an eigenvector of a square matrix `M` exactly when `M *ᵥ v` lies on the
line `R ∙ v`. This file records how such lines move under matrices, and that a `2 × 2` matrix over
a field which is not scalar has at most two eigenlines.

## Main results

* `Matrix.mulVec_mem_span_singleton_of_span_singleton_eq`: being an eigenvector depends only on
  the line spanned.
* `Matrix.GeneralLinearGroup.mulVec_mem_span_singleton_mulVec_iff`: an invertible matrix `g`
  sends `x` onto the line of `g w` exactly when `x` lies on the line of `w`.
* `Matrix.mem_span_singleton_of_mulVec_eq_smul_fin_two`: the eigenvectors of a non-scalar
  `2 × 2` matrix for one eigenvalue are proportional.
* `Matrix.mem_span_singleton_or_mem_span_singleton_of_mulVec_mem_fin_two`: a non-scalar `2 × 2`
  matrix has at most two eigenlines.
-/

public section

open Submodule

namespace Matrix

section CommSemiring

variable {n R : Type*} [Fintype n] [CommSemiring R]

/-- A matrix maps the line of a vector `q` into the line of `M *ᵥ q`. -/
theorem mulVec_mem_span_singleton_mulVec (M : Matrix n n R) {p q : n → R} (h : p ∈ R ∙ q) :
    M *ᵥ p ∈ R ∙ (M *ᵥ q) := by
  obtain ⟨t, rfl⟩ := mem_span_singleton.1 h
  rw [mulVec_smul]
  exact smul_mem _ t (mem_span_singleton_self _)

/-- Being an eigenvector depends only on the line spanned: if `M *ᵥ x` lies on the line of `x`
and `y` spans the same line as `x`, then `M *ᵥ y` lies on the line of `y`. -/
theorem mulVec_mem_span_singleton_of_span_singleton_eq {M : Matrix n n R} {x y : n → R}
    (hMx : M *ᵥ x ∈ R ∙ x) (hxy : R ∙ x = R ∙ y) : M *ᵥ y ∈ R ∙ y := by
  obtain ⟨c, hc⟩ := mem_span_singleton.1 hMx
  obtain ⟨t, rfl⟩ := mem_span_singleton.1 (hxy ▸ mem_span_singleton_self y : y ∈ R ∙ x)
  exact mem_span_singleton.2 ⟨c, by rw [mulVec_smul, ← hc, smul_comm]⟩

variable [DecidableEq n]

/-- An invertible matrix `g` sends `x` onto the line of `g *ᵥ w` exactly when `x` lies on the
line of `w`. -/
theorem GeneralLinearGroup.mulVec_mem_span_singleton_mulVec_iff (g : GL n R) {x w : n → R} :
    (g : Matrix n n R) *ᵥ x ∈ R ∙ ((g : Matrix n n R) *ᵥ w) ↔ x ∈ R ∙ w := by
  refine ⟨fun h ↦ ?_, mulVec_mem_span_singleton_mulVec _⟩
  have := mulVec_mem_span_singleton_mulVec ((g⁻¹ : GL n R) : Matrix n n R) h
  rwa [inv_mulVec_mulVec, inv_mulVec_mulVec] at this

end CommSemiring

variable {K : Type*} [Field K]

/-- The eigenvectors of a `2 × 2` matrix `M` for one eigenvalue are proportional, provided `M`
moves the line of some vector `d`, that is, `M` is not scalar. -/
theorem mem_span_singleton_of_mulVec_eq_smul_fin_two {M : Matrix (Fin 2) (Fin 2) K}
    {d : Fin 2 → K} (hd : M *ᵥ d ∉ K ∙ d) {x y : Fin 2 → K} {c : K} (hx : x ≠ 0)
    (hMx : M *ᵥ x = c • x) (hMy : M *ᵥ y = c • y) : y ∈ K ∙ x := by
  refine mem_span_singleton_of_mulVec_eq_zero_fin_two (N := M - c • 1) (fun h ↦ hd ?_) hx
    (by simp [sub_mulVec, smul_mulVec, hMx]) (by simp [sub_mulVec, smul_mulVec, hMy])
  rw [sub_eq_zero.1 h, smul_mulVec, one_mulVec]
  exact smul_mem _ c (mem_span_singleton_self d)

/-- A `2 × 2` matrix `M` that moves the line of some vector `d` has at most two eigenlines: if
`u` and `v` are eigenvectors of `M` on different lines, every eigenvector `w` of `M` lies on the
line of `u` or on that of `v`. -/
theorem mem_span_singleton_or_mem_span_singleton_of_mulVec_mem_fin_two
    {M : Matrix (Fin 2) (Fin 2) K} {d : Fin 2 → K} (hd : M *ᵥ d ∉ K ∙ d) {u v w : Fin 2 → K}
    (hu : u ≠ 0) (hvu : v ∉ K ∙ u) (hMu : M *ᵥ u ∈ K ∙ u) (hMv : M *ᵥ v ∈ K ∙ v) (hw : w ≠ 0)
    (hMw : M *ᵥ w ∈ K ∙ w) : w ∈ K ∙ u ∨ w ∈ K ∙ v := by
  have hv : v ≠ 0 := by rintro rfl; exact hvu (zero_mem _)
  obtain ⟨α, hα⟩ := mem_span_singleton.1 hMu
  obtain ⟨β, hβ⟩ := mem_span_singleton.1 hMv
  obtain ⟨γ, hγ⟩ := mem_span_singleton.1 hMw
  by_cases hαγ : γ = α
  · exact Or.inl (mem_span_singleton_of_mulVec_eq_smul_fin_two hd hu hα.symm (hαγ ▸ hγ.symm))
  by_cases hβγ : γ = β
  · exact Or.inr (mem_span_singleton_of_mulVec_eq_smul_fin_two hd hv hβ.symm (hβγ ▸ hγ.symm))
  -- Three distinct eigenvalues are impossible: `α + γ` and `β + γ` both equal the trace.
  have hroot {c : K} {x : Fin 2 → K} (hx : x ≠ 0) (hc : c • x = M *ᵥ x) :
      c ^ 2 - M.trace * c + M.det = 0 :=
    exists_mulVec_eq_smul_iff_fin_two.1 ⟨x, hx, hc.symm⟩
  have hsum {c : K} (hc : c ^ 2 - M.trace * c + M.det = 0) (hcγ : γ ≠ c) : c + γ = M.trace :=
    mul_left_cancel₀ (sub_ne_zero.2 hcγ.symm) (by linear_combination hc - hroot hw hγ)
  have hαβ : α = β := by
    linear_combination hsum (hroot hu hα) hαγ - hsum (hroot hv hβ) hβγ
  exact absurd (mem_span_singleton_of_mulVec_eq_smul_fin_two hd hu hα.symm (hαβ ▸ hβ.symm)) hvu

end Matrix
