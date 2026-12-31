/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ZLattice.TopForm
public import TauCeti.Algebra.Module.ZLattice.PeriodMatrix

/-!
# Tests for the hermitian form of a lattice on top-degree forms

* On `ℂ¹` with the lattice `ℤ + iℤ`, the form `dz` has squared norm `1`, and with the lattice
  `ℤ + 2iℤ` it has squared norm `2`, so the form is the covolume and not its inverse.
* The hermitian form is conjugate-linear in the first variable and linear in the second one:
  `⟨i α, α⟩ = -i ⟨α, α⟩` and `⟨α, i α⟩ = i ⟨α, α⟩`.
* On `ℂ¹`, the form `dz ∧ conj dz` takes the value `-2i` on `(1, i)`.
-/

public section

open Module Matrix ZLattice

namespace TauCeti.Examples.ZLattice

/-- For a normalised period matrix `(1 | τ)`, the determinant form has squared norm
`|det (Im τ)|`. -/
theorem topFormInner_det (τ : Matrix (Fin 1) (Fin 1) ℂ) (hτ : (τ.map Complex.im).det ≠ 0) :
    topFormInner (Fin 1) (Submodule.span ℤ (Set.range (normalizedPeriodBasis τ hτ)))
      (Pi.basisFun ℂ (Fin 1)).det (Pi.basisFun ℂ (Fin 1)).det =
        ((|(τ.map Complex.im).det| : ℝ) : ℂ) := by
  rw [topFormInner_self _ (Pi.basisFun ℂ (Fin 1)), basisCovolume_basisFun,
    covolume_span_normalizedPeriodBasis, Basis.det_self, map_one, one_mul]

/-- For the lattice `ℤ + iℤ`, the form `dz` has squared norm `1`. -/
example (hτ : ((!![Complex.I] : Matrix (Fin 1) (Fin 1) ℂ).map Complex.im).det ≠ 0) :
    topFormInner (Fin 1) (Submodule.span ℤ (Set.range (normalizedPeriodBasis !![Complex.I] hτ)))
      (Pi.basisFun ℂ (Fin 1)).det (Pi.basisFun ℂ (Fin 1)).det = 1 := by
  rw [topFormInner_det]
  simp

/-- For the lattice `ℤ + 2iℤ`, the form `dz` has squared norm `2`. -/
example (hτ : ((!![2 * Complex.I] : Matrix (Fin 1) (Fin 1) ℂ).map Complex.im).det ≠ 0) :
    topFormInner (Fin 1) (Submodule.span ℤ (Set.range (normalizedPeriodBasis !![2 * Complex.I] hτ)))
      (Pi.basisFun ℂ (Fin 1)).det (Pi.basisFun ℂ (Fin 1)).det = 2 := by
  rw [topFormInner_det]
  simp

variable {V ι : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [Fintype ι] (Λ : Submodule ℤ V)

/-- The hermitian form is conjugate-linear in the first variable. -/
example (α : V [⋀^ι]→ₗ[ℂ] ℂ) :
    topFormInner ι Λ (Complex.I • α) α = -Complex.I * topFormInner ι Λ α α := by
  simp

/-- The hermitian form is linear in the second variable. -/
example (α : V [⋀^ι]→ₗ[ℂ] ℂ) :
    topFormInner ι Λ α (Complex.I • α) = Complex.I * topFormInner ι Λ α α := by
  simp

/-- The form `dz ∧ conj dz` takes the value `-2i` on `(1, i)`. -/
example (α : (Fin 1 → ℂ) [⋀^Fin 1]→ₗ[ℂ] ℂ) (hα : α (Pi.basisFun ℂ (Fin 1)) = 1) :
    α.wedgeConj α (Sum.elim (Pi.basisFun ℂ (Fin 1)) fun i ↦ Complex.I • Pi.basisFun ℂ (Fin 1) i) =
      -2 * Complex.I := by
  rw [AlternatingMap.wedgeConj_apply_basis, hα]
  simp

end TauCeti.Examples.ZLattice
