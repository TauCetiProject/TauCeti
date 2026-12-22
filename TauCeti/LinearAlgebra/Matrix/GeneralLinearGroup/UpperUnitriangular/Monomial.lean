/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Normalizer
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.Basic

/-!
# Monomial matrices in the upper-unitriangular group

The monomial matrix `P_σ diag(v)`, the product of the permutation matrix
`TauCeti.permutationGL σ` and the invertible diagonal matrix
`Matrix.GeneralLinearGroup.diagonal v`, has diagonal entry `v i` at `i` when `σ` fixes `i`, and
`0` otherwise. Over a nontrivial ring it is therefore
upper unitriangular only when it is the identity: the monomial matrices meet `Uₙ(R)` trivially.

## Main results

* `TauCeti.permutationGL_mul_diagGL_mem_upperUnitriangularGroup_iff`: `P_σ diag(v)` is upper
  unitriangular if and only if `σ = 1` and `v = 1`.
* `TauCeti.permutationGL_mem_upperUnitriangularGroup_iff`: a permutation matrix `P_σ` is upper
  unitriangular if and only if `σ = 1`.
* `TauCeti.diagGL_mem_upperUnitriangularGroup_iff`: an invertible diagonal matrix `diag(v)` is
  upper unitriangular if and only if `v = 1`, over every ring.

The three are simp lemmas of priority `high`. At the default priority the general simp lemma
`TauCeti.UpperUnitriangularGroup.mem_iff` would rewrite their left-hand sides first, to a statement
about the underlying matrix, and they would never apply.
-/

public section

namespace TauCeti

variable {ι R : Type*} [Fintype ι] [LinearOrder ι] [Ring R]

/-- An invertible diagonal matrix `diag(v)` is upper unitriangular if and only if `v = 1`. -/
@[simp high]
theorem diagGL_mem_upperUnitriangularGroup_iff {v : ι → Rˣ} :
    Matrix.GeneralLinearGroup.diagonal v ∈ upperUnitriangularGroup ι R ↔ v = 1 := by
  refine ⟨fun h ↦ funext fun i ↦ Units.ext ?_, ?_⟩
  · simpa [Matrix.GeneralLinearGroup.coe_diagonal_apply_apply]
      using (UpperUnitriangularGroup.mem_iff.1 h).apply_diag i
  · rintro rfl
    rw [map_one]
    exact one_mem _

variable [Nontrivial R]

/-- Over a nontrivial ring, the monomial matrix `P_σ diag(v)` is upper unitriangular if and only
if it is the identity, that is, `σ = 1` and `v = 1`. -/
@[simp high]
theorem permutationGL_mul_diagGL_mem_upperUnitriangularGroup_iff {σ : Equiv.Perm ι}
    {v : ι → Rˣ} :
    permutationGL σ * Matrix.GeneralLinearGroup.diagonal v ∈ upperUnitriangularGroup ι R ↔
      σ = 1 ∧ v = 1 := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · -- The diagonal entry at `i` is `v i` if `σ` fixes `i` and `0` otherwise, and it is `1`.
    have hdiag (i : ι) : (if σ.symm i = i then (v i : R) else 0) = 1 := by
      simpa [Matrix.mul_diagonal, PEquiv.toMatrix_apply, eq_comm]
        using (UpperUnitriangularGroup.mem_iff.1 h).apply_diag i
    have hσ (i : ι) : σ.symm i = i := by
      by_contra hi
      simpa [hi] using hdiag i
    exact ⟨Equiv.ext fun i ↦ by simpa using (hσ (σ i)).symm,
      funext fun i ↦ Units.ext (by simpa [hσ i] using hdiag i)⟩
  · rintro ⟨rfl, rfl⟩
    rw [map_one, map_one, mul_one]
    exact one_mem _

/-- Over a nontrivial ring, the permutation matrix `P_σ` is upper unitriangular if and only if
`σ = 1`. -/
@[simp high]
theorem permutationGL_mem_upperUnitriangularGroup_iff {σ : Equiv.Perm ι} :
    permutationGL σ ∈ upperUnitriangularGroup ι R ↔ σ = 1 := by
  simpa using permutationGL_mul_diagGL_mem_upperUnitriangularGroup_iff (σ := σ) (v := 1)

end TauCeti
