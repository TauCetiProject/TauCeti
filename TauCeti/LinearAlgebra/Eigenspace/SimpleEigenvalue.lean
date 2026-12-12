/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# Left and right eigenvectors of a simple eigenvalue

Let `φ` be an endomorphism of a finite-dimensional vector space `V` over a field `K`, and let `μ`
be an eigenvalue of `φ` with root multiplicity at most `1` in the characteristic polynomial. Then
an eigenvector `x` of `φ` for `μ` does not lie in the range of `φ - μ`, this range and the
eigenspace of `μ` are complements in `V`, and the eigenspace is the line `K ∙ x`.

For a square matrix `A` over `K` with a simple eigenvalue `λ`, a right eigenvector `x ≠ 0`
(`A x = λ x`) and a left eigenvector `w ≠ 0` (`w A = λ w`) satisfy `w ⬝ᵥ x ≠ 0`.

## Main statements

* `Module.End.notMem_range_sub_smul_one_of_rootMultiplicity_le_one`: an eigenvector of an
  eigenvalue of root multiplicity at most `1` is not in the range of `φ - μ • 1`.
* `Module.End.isCompl_range_sub_smul_one_eigenspace_of_rootMultiplicity_le_one`: the range of
  `φ - μ • 1` and the eigenspace of such an eigenvalue are complements.
* `Module.End.eigenspace_eq_span_singleton_of_rootMultiplicity_le_one`: the eigenspace of such an
  eigenvalue is the line through an eigenvector.
* `Matrix.dotProduct_ne_zero_of_rootMultiplicity_eq_one`: left and right eigenvectors of a simple
  eigenvalue of a matrix are not orthogonal under `⬝ᵥ`.

## References

* Yousef Saad, *Numerical Methods for Large Eigenvalue Problems*, 2nd edition, SIAM (2011),
  section 3.3.1, p. 71.
-/

public section

namespace Module.End

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  {φ : End K V} {μ : K}

/-- An eigenvector `x` of `φ` for an eigenvalue `μ` of root multiplicity at most `1` in the
characteristic polynomial does not lie in the range of `φ - μ • 1`. -/
theorem notMem_range_sub_smul_one_of_rootMultiplicity_le_one {x : V}
    (hμ : φ.charpoly.rootMultiplicity μ ≤ 1) (hx : φ.HasEigenvector μ x) :
    x ∉ LinearMap.range (φ - μ • 1) := by
  rintro ⟨z, hz⟩
  obtain ⟨hxμ, hx0⟩ := hasEigenvector_iff.1 hx
  have hx1 : (φ - μ • 1) x = 0 := by
    rw [← LinearMap.mem_ker, ← eigenspace_def]
    exact hxμ
  have h2 (y : V) :
      y ∈ φ.genEigenspace μ (2 : ℕ) ↔ (φ - μ • 1) ((φ - μ • 1) y) = 0 := by
    rw [mem_genEigenspace_nat, LinearMap.mem_ker, pow_two, mul_apply_eq_comp]
  -- The generalized eigenspace of order `2` is the line through `x`.
  have hS : K ∙ x = φ.genEigenspace μ (2 : ℕ) := by
    refine Submodule.eq_of_le_of_finrank_le ?_ ?_
    · rw [Submodule.span_singleton_le_iff_mem, h2, hx1, map_zero]
    · rw [finrank_span_singleton hx0]
      exact (φ.finrank_genEigenspace_le μ 2).trans hμ
  have hz2 : z ∈ φ.genEigenspace μ (2 : ℕ) := by
    rw [h2, hz, hx1]
  rw [← hS] at hz2
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz2
  rw [map_smul, hx1, smul_zero] at hz
  exact hx0 hz.symm

/-- For an eigenvalue `μ` of root multiplicity at most `1` in the characteristic polynomial, the
range of `φ - μ • 1` and the eigenspace of `μ` are complements. -/
theorem isCompl_range_sub_smul_one_eigenspace_of_rootMultiplicity_le_one
    (hμ : φ.charpoly.rootMultiplicity μ ≤ 1) :
    IsCompl (LinearMap.range (φ - μ • 1)) (φ.eigenspace μ) := by
  refine (Submodule.isCompl_iff_disjoint _ _ ?_).2 (Submodule.disjoint_def.2 fun v hv hvμ => ?_)
  · rw [eigenspace_def]
    exact (LinearMap.finrank_range_add_finrank_ker _).ge
  · by_contra hv0
    exact notMem_range_sub_smul_one_of_rootMultiplicity_le_one hμ
      (hasEigenvector_iff.2 ⟨hvμ, hv0⟩) hv

/-- For an eigenvalue `μ` of root multiplicity at most `1` in the characteristic polynomial and
an eigenvector `x` for `μ`, the eigenspace of `μ` is the line `K ∙ x`. -/
theorem eigenspace_eq_span_singleton_of_rootMultiplicity_le_one {x : V}
    (hμ : φ.charpoly.rootMultiplicity μ ≤ 1) (hx : φ.HasEigenvector μ x) :
    φ.eigenspace μ = K ∙ x := by
  obtain ⟨hxμ, hx0⟩ := hasEigenvector_iff.1 hx
  refine (Submodule.eq_of_le_of_finrank_le
    ((Submodule.span_singleton_le_iff_mem _ _).2 hxμ) ?_).symm
  rw [finrank_span_singleton hx0]
  exact (φ.finrank_eigenspace_le μ).trans hμ

end Module.End

namespace Matrix

/-- A right eigenvector `x` and a left eigenvector `w` of a simple eigenvalue `l` of a square
matrix `A` satisfy `w ⬝ᵥ x ≠ 0`. -/
theorem dotProduct_ne_zero_of_rootMultiplicity_eq_one {K n : Type*} [Field K] [Fintype n]
    [DecidableEq n] {A : Matrix n n K} {l : K} (hl : A.charpoly.rootMultiplicity l = 1)
    {x w : n → K} (hx : A *ᵥ x = l • x) (hx0 : x ≠ 0) (hw : w ᵥ* A = l • w)
    (hw0 : w ≠ 0) : w ⬝ᵥ x ≠ 0 := by
  intro hwx
  have hμ : A.mulVecLin.charpoly.rootMultiplicity l ≤ 1 := by
    rw [charpoly_mulVecLin, hl]
  have hxA : Module.End.HasEigenvector A.mulVecLin l x :=
    Module.End.hasEigenvector_iff.2
      ⟨Module.End.mem_eigenspace_iff.2 (by rwa [mulVecLin_apply]), hx0⟩
  have htop :=
    (Module.End.isCompl_range_sub_smul_one_eigenspace_of_rootMultiplicity_le_one hμ).sup_eq_top
  rw [Module.End.eigenspace_eq_span_singleton_of_rootMultiplicity_le_one hμ hxA] at htop
  refine hw0 (dotProduct_eq_zero w fun v => ?_)
  obtain ⟨_, ⟨z, rfl⟩, _, hy, rfl⟩ :=
    Submodule.mem_sup.1 (Submodule.eq_top_iff'.1 htop v)
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hy
  simp [LinearMap.sub_apply, dotProduct_add, dotProduct_sub, dotProduct_mulVec, hw,
    dotProduct_smul, smul_dotProduct, hwx]

end Matrix
