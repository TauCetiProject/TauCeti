/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Fin.VecNotation
public import TauCeti.LinearAlgebra.Eigenspace.Dominant
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Checks for dominant and subdominant subspaces

Two `2 × 2` complex operators illustrate the basic properties of `Module.End.dominantSubspace`
and `Module.End.subdominantSubspace`:

* **The upper-triangular shear `[[2, 1], [0, 1]]` at level `2`** (`shearOp`): the dominant
  subspace is the line of `e₀` and the subdominant subspace is the line of `e₀ - e₁`. By
  `Module.End.isCompl_dominantSubspace_subdominantSubspace` the two lines are complementary, but
  they are not orthogonal: `⟪e₀, e₀ - e₁⟫ = 1 ≠ 0`, so the dominant subspace is not the
  orthogonal complement of the subdominant one.
* **The Jordan block `[[1, 1], [0, 1]]` at level `1`** (`jordanOp`): the dominant subspace is the
  whole space `⊤` and the subdominant subspace is `⊥`. Replacing generalized eigenspaces by
  ordinary eigenspaces gives only the line of `e₀`, which is not complementary to `⊥`.

## Main definitions

* `TauCeti.Examples.DominantSubspace.shearOp`: the endomorphism `[[2, 1], [0, 1]]` of
  `EuclideanSpace ℂ (Fin 2)`.
* `TauCeti.Examples.DominantSubspace.jordanOp`: the Jordan block `[[1, 1], [0, 1]]` on
  `EuclideanSpace ℂ (Fin 2)`.

## Main statements

* `TauCeti.Examples.DominantSubspace.dominantSubspace_shearOp_two`,
  `TauCeti.Examples.DominantSubspace.subdominantSubspace_shearOp_two`: the dominant and
  subdominant subspaces of `shearOp` at level `2`.
* `TauCeti.Examples.DominantSubspace.dominantSubspace_shearOp_two_ne_orthogonal_subdominantSubspace`
  shows the two complementary subspaces of `shearOp` are not orthogonal.
* `TauCeti.Examples.DominantSubspace.dominantSubspace_jordanOp_one`,
  `TauCeti.Examples.DominantSubspace.subdominantSubspace_jordanOp_one`: the dominant and
  subdominant subspaces of `jordanOp` at level `1`.
* `TauCeti.Examples.DominantSubspace.not_isCompl_iSup_eigenspace_subdominantSubspace_jordanOp_one`:
  the eigenspaces of `jordanOp` for eigenvalues of modulus at least `1` do not complement the
  subdominant subspace.
-/

public section

open Module Module.End Polynomial
open scoped InnerProductSpace

namespace TauCeti.Examples.DominantSubspace

/-! ### The shear `[[2, 1], [0, 1]]` -/

/-- The complex operator `[[2, 1], [0, 1]]` on `EuclideanSpace ℂ (Fin 2)`. -/
noncomputable def shearOp : End ℂ (EuclideanSpace ℂ (Fin 2)) :=
  !![(2 : ℂ), 1; 0, 1].toEuclideanLin

/-- Matrix representation of `shearOp`. -/
theorem shearOp_def : shearOp = !![(2 : ℂ), 1; 0, 1].toEuclideanLin :=
  (rfl)

@[simp]
theorem shearOp_apply_zero (x : EuclideanSpace ℂ (Fin 2)) : shearOp x 0 = 2 * x 0 + x 1 := by
  simp [shearOp_def, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_two]

@[simp]
theorem shearOp_apply_one (x : EuclideanSpace ℂ (Fin 2)) : shearOp x 1 = x 1 := by
  simp [shearOp_def, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_two]

/-- The characteristic polynomial of `shearOp` is `(X - 2) (X - 1)`. -/
theorem charpoly_shearOp : shearOp.charpoly = (X - C 2) * (X - C 1) := by
  rw [shearOp_def, Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.charpoly_toLin,
    Matrix.charpoly_fin_two]
  simp [Matrix.trace_fin_two, Matrix.det_fin_two]
  ring

/-- The eigenvalues of `shearOp` are `2` and `1`. -/
theorem hasEigenvalue_shearOp_iff (μ : ℂ) : shearOp.HasEigenvalue μ ↔ μ = 2 ∨ μ = 1 := by
  rw [hasEigenvalue_iff_isRoot_charpoly, charpoly_shearOp, IsRoot.def]
  simp [sub_eq_zero]

private theorem span_shearOp_eigenbasis :
    Submodule.span ℂ (Set.range ![EuclideanSpace.single (0 : Fin 2) (1 : ℂ),
      EuclideanSpace.single (0 : Fin 2) (1 : ℂ) - EuclideanSpace.single (1 : Fin 2) (1 : ℂ)]) =
      ⊤ := by
  refine eq_top_iff.2 fun x _ ↦ ?_
  have hx : x = (x 0 + x 1) • EuclideanSpace.single (0 : Fin 2) (1 : ℂ) +
      (-x 1) • (EuclideanSpace.single (0 : Fin 2) (1 : ℂ) -
        EuclideanSpace.single (1 : Fin 2) (1 : ℂ)) := by
    ext i
    fin_cases i <;> simp
  rw [hx]
  exact Submodule.add_mem _
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))

private theorem mem_maxGenEigenspace_shearOp_eigenbasis (i : Fin 2) :
    ![EuclideanSpace.single (0 : Fin 2) (1 : ℂ),
      EuclideanSpace.single (0 : Fin 2) (1 : ℂ) - EuclideanSpace.single (1 : Fin 2) (1 : ℂ)] i ∈
      shearOp.maxGenEigenspace (![(2 : ℂ), 1] i) := by
  refine eigenspace_le_maxGenEigenspace (mem_eigenspace_iff.2 ?_)
  fin_cases i <;> ext j <;> fin_cases j <;> simp
  norm_num

/-- The dominant subspace of `shearOp` at level `2` is the line of `e₀`. -/
theorem dominantSubspace_shearOp_two :
    shearOp.dominantSubspace 2 = ℂ ∙ EuclideanSpace.single (0 : Fin 2) (1 : ℂ) := by
  rw [shearOp.dominantSubspace_eq_span_image span_shearOp_eigenbasis
    mem_maxGenEigenspace_shearOp_eigenbasis 2]
  congr 1
  ext x
  simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_singleton_iff, Fin.exists_fin_two]
  norm_num [eq_comm]

/-- The subdominant subspace of `shearOp` at level `2` is the line of `e₀ - e₁`. -/
theorem subdominantSubspace_shearOp_two :
    shearOp.subdominantSubspace 2 =
      ℂ ∙ (EuclideanSpace.single (0 : Fin 2) (1 : ℂ) -
        EuclideanSpace.single (1 : Fin 2) (1 : ℂ)) := by
  rw [shearOp.subdominantSubspace_eq_span_image span_shearOp_eigenbasis
    mem_maxGenEigenspace_shearOp_eigenbasis 2]
  congr 1
  ext x
  simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_singleton_iff, Fin.exists_fin_two]
  norm_num [eq_comm]

/-- The dominant and subdominant lines of `shearOp` at level `2` are complementary. -/
example : IsCompl (ℂ ∙ EuclideanSpace.single (0 : Fin 2) (1 : ℂ))
    (ℂ ∙ (EuclideanSpace.single (0 : Fin 2) (1 : ℂ) -
      EuclideanSpace.single (1 : Fin 2) (1 : ℂ))) := by
  rw [← dominantSubspace_shearOp_two, ← subdominantSubspace_shearOp_two]
  exact shearOp.isCompl_dominantSubspace_subdominantSubspace 2

/-- The dominant subspace of `shearOp` at level `2` is not the orthogonal complement of its
subdominant subspace: `⟪e₀, e₀ - e₁⟫ = 1 ≠ 0`. -/
theorem dominantSubspace_shearOp_two_ne_orthogonal_subdominantSubspace :
    shearOp.dominantSubspace 2 ≠ (shearOp.subdominantSubspace 2)ᗮ := by
  rw [dominantSubspace_shearOp_two, subdominantSubspace_shearOp_two]
  intro h
  have hmem : EuclideanSpace.single (0 : Fin 2) (1 : ℂ) ∈
      (ℂ ∙ (EuclideanSpace.single (0 : Fin 2) (1 : ℂ) -
        EuclideanSpace.single (1 : Fin 2) (1 : ℂ)))ᗮ :=
    h ▸ Submodule.mem_span_singleton_self _
  have h0 := (Submodule.mem_orthogonal_singleton_iff_inner_right.1 hmem)
  simp [inner_sub_left, EuclideanSpace.inner_single_left] at h0

/-! ### The Jordan block `[[1, 1], [0, 1]]` -/

/-- The `2 × 2` Jordan block `[[1, 1], [0, 1]]` on `EuclideanSpace ℂ (Fin 2)`. -/
noncomputable def jordanOp : End ℂ (EuclideanSpace ℂ (Fin 2)) :=
  !![(1 : ℂ), 1; 0, 1].toEuclideanLin

/-- Matrix representation of `jordanOp`. -/
theorem jordanOp_def : jordanOp = !![(1 : ℂ), 1; 0, 1].toEuclideanLin :=
  (rfl)

@[simp]
theorem jordanOp_apply_zero (x : EuclideanSpace ℂ (Fin 2)) : jordanOp x 0 = x 0 + x 1 := by
  simp [jordanOp_def, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_two]

@[simp]
theorem jordanOp_apply_one (x : EuclideanSpace ℂ (Fin 2)) : jordanOp x 1 = x 1 := by
  simp [jordanOp_def, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_two]

/-- The characteristic polynomial of `jordanOp` is `(X - 1) ^ 2`. -/
theorem charpoly_jordanOp : jordanOp.charpoly = (X - C 1) ^ 2 := by
  rw [jordanOp_def, Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.charpoly_toLin,
    Matrix.charpoly_fin_two]
  simp [Matrix.trace_fin_two, Matrix.det_fin_two]
  ring

/-- The only eigenvalue of `jordanOp` is `1`. -/
theorem hasEigenvalue_jordanOp_iff (μ : ℂ) : jordanOp.HasEigenvalue μ ↔ μ = 1 := by
  rw [hasEigenvalue_iff_isRoot_charpoly, charpoly_jordanOp, IsRoot.def]
  simp [sub_eq_zero]

/-- The `1`-eigenspace of `jordanOp` is the line of `e₀`. -/
theorem eigenspace_jordanOp_one :
    jordanOp.eigenspace 1 = ℂ ∙ EuclideanSpace.single (0 : Fin 2) (1 : ℂ) := by
  ext x
  rw [mem_eigenspace_iff, Submodule.mem_span_singleton]
  constructor
  · intro hx
    have h0 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 0) hx
    simp only [jordanOp_apply_zero, one_smul, add_eq_left] at h0
    refine ⟨x 0, ?_⟩
    ext i
    fin_cases i <;> simp [h0]
  · rintro ⟨c, rfl⟩
    ext i
    fin_cases i <;> simp

/-- The generalized `1`-eigenspace of `jordanOp` is the whole space. -/
theorem maxGenEigenspace_jordanOp_one : jordanOp.maxGenEigenspace 1 = ⊤ := by
  refine eq_top_iff.2 fun x _ ↦ (mem_maxGenEigenspace jordanOp 1 x).2 ⟨2, ?_⟩
  ext i
  fin_cases i <;> simp [sq]

/-- The dominant subspace of `jordanOp` at level `1` is the whole space. -/
theorem dominantSubspace_jordanOp_one : jordanOp.dominantSubspace 1 = ⊤ :=
  top_unique <| maxGenEigenspace_jordanOp_one ▸
    jordanOp.maxGenEigenspace_le_dominantSubspace (by norm_num)

/-- The subdominant subspace of `jordanOp` at level `1` is `⊥`. -/
theorem subdominantSubspace_jordanOp_one : jordanOp.subdominantSubspace 1 = ⊥ := by
  have hdisj := jordanOp.disjoint_dominantSubspace_subdominantSubspace 1
  rw [dominantSubspace_jordanOp_one] at hdisj
  exact hdisj.eq_bot_of_ge le_top

/-- Taking eigenspaces instead of generalized eigenspaces of `jordanOp` for eigenvalues of modulus
at least `1` gives only the line of `e₀`. -/
theorem iSup_eigenspace_jordanOp_one :
    (⨆ (μ : ℂ) (_ : 1 ≤ ‖μ‖), jordanOp.eigenspace μ) =
      ℂ ∙ EuclideanSpace.single (0 : Fin 2) (1 : ℂ) := by
  refine le_antisymm (iSup₂_le fun μ _ ↦ ?_) ?_
  · by_cases hμ : μ = 1
    · rw [hμ, eigenspace_jordanOp_one]
    · have hbot : jordanOp.eigenspace μ = ⊥ :=
        not_not.1 (hasEigenvalue_iff.not.1 fun h ↦ hμ ((hasEigenvalue_jordanOp_iff μ).1 h))
      simp [hbot]
  · rw [← eigenspace_jordanOp_one]
    exact le_iSup₂ (f := fun μ (_ : 1 ≤ ‖μ‖) ↦ jordanOp.eigenspace μ) 1 (by norm_num)

/-- The sum of the eigenspaces of `jordanOp` for eigenvalues of modulus at least `1` is not
complementary to the subdominant subspace `⊥`. -/
theorem not_isCompl_iSup_eigenspace_subdominantSubspace_jordanOp_one :
    ¬ IsCompl (⨆ (μ : ℂ) (_ : 1 ≤ ‖μ‖), jordanOp.eigenspace μ)
      (jordanOp.subdominantSubspace 1) := by
  rw [iSup_eigenspace_jordanOp_one, subdominantSubspace_jordanOp_one]
  intro h
  have htop : ℂ ∙ EuclideanSpace.single (0 : Fin 2) (1 : ℂ) = ⊤ := by
    simpa using h.sup_eq_top
  have hmem : EuclideanSpace.single (1 : Fin 2) (1 : ℂ) ∈
      ℂ ∙ EuclideanSpace.single (0 : Fin 2) (1 : ℂ) := htop ▸ Submodule.mem_top
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hmem
  have h1 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 1) hc
  simp at h1

end TauCeti.Examples.DominantSubspace
