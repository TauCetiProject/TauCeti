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
an eigenvector `x` of `φ` for `μ` does not lie in the range of `φ - μ`, and this range and the
line `K ∙ x` are complements in `V`.

For a square matrix `A` over `K` with a simple eigenvalue `λ`, a right eigenvector `x ≠ 0`
(`A x = λ x`) and a left eigenvector `w ≠ 0` (`w A = λ w`) satisfy `w ⬝ᵥ x ≠ 0`.

## Main statements

* `Module.End.notMem_range_sub_smul_one_of_rootMultiplicity_le_one`: an eigenvector of an
  eigenvalue of root multiplicity at most `1` is not in the range of `φ - μ • 1`.
* `Module.End.isCompl_range_sub_smul_one_of_rootMultiplicity_le_one`: the range of `φ - μ • 1`
  and the line through such an eigenvector are complements.
* `Matrix.dotProduct_ne_zero_of_rootMultiplicity_eq_one`: left and right eigenvectors of a simple
  eigenvalue of a matrix are not orthogonal under `⬝ᵥ`.

## References

* Yousef Saad, *Numerical Methods for Large Eigenvalue Problems*, 2nd edition, SIAM (2011),
  section 3.3.1, p. 71.
-/

public section

namespace Module.End

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  {φ : End K V} {μ : K} {x : V}

/-- An eigenvector `x` of `φ` for an eigenvalue `μ` of root multiplicity at most `1` in the
characteristic polynomial does not lie in the range of `φ - μ • 1`. -/
theorem notMem_range_sub_smul_one_of_rootMultiplicity_le_one
    (hμ : φ.charpoly.rootMultiplicity μ ≤ 1) (hx : φ.HasEigenvector μ x) :
    x ∉ LinearMap.range (φ - μ • 1) := by
  rintro ⟨z, hz⟩
  obtain ⟨hxμ, hx0⟩ := hasEigenvector_iff.1 hx
  have hx1 : (φ - μ • 1) x = 0 := by
    rw [← LinearMap.mem_ker, ← eigenspace_def]
    exact hxμ
  -- The generalized eigenspace of order `2` is the line through `x`.
  have hS : K ∙ x = φ.genEigenspace μ (2 : ℕ) := by
    refine Submodule.eq_of_le_of_finrank_le ?_ ?_
    · rw [Submodule.span_singleton_le_iff_mem, mem_genEigenspace_nat, LinearMap.mem_ker, pow_two,
        mul_apply_eq_comp, hx1, map_zero]
    · rw [finrank_span_singleton hx0]
      exact (φ.finrank_genEigenspace_le μ 2).trans hμ
  have hz2 : z ∈ φ.genEigenspace μ (2 : ℕ) := by
    rw [mem_genEigenspace_nat, LinearMap.mem_ker, pow_two, mul_apply_eq_comp, hz, hx1]
  rw [← hS] at hz2
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz2
  rw [map_smul, hx1, smul_zero] at hz
  exact hx0 hz.symm

/-- For an eigenvalue `μ` of root multiplicity at most `1` in the characteristic polynomial and
an eigenvector `x` for `μ`, the range of `φ - μ • 1` and the line `K ∙ x` are complements. -/
theorem isCompl_range_sub_smul_one_of_rootMultiplicity_le_one
    (hμ : φ.charpoly.rootMultiplicity μ ≤ 1) (hx : φ.HasEigenvector μ x) :
    IsCompl (LinearMap.range (φ - μ • 1)) (K ∙ x) := by
  have hx0 : x ≠ 0 := (hasEigenvector_iff.1 hx).2
  have hd : Disjoint (LinearMap.range (φ - μ • 1)) (K ∙ x) :=
    (Submodule.disjoint_span_singleton' hx0).2
      (notMem_range_sub_smul_one_of_rootMultiplicity_le_one hμ hx)
  refine ⟨hd, codisjoint_iff.2 (Submodule.eq_top_of_finrank_eq ?_)⟩
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range (φ - μ • 1)) (K ∙ x)
  have h2 := LinearMap.finrank_range_add_finrank_ker (φ - μ • 1)
  have h3 : finrank K (LinearMap.ker (φ - μ • 1)) ≤ 1 := by
    rw [← eigenspace_def]
    exact (φ.finrank_eigenspace_le μ).trans hμ
  have h4 := Submodule.finrank_le (LinearMap.range (φ - μ • 1) ⊔ K ∙ x)
  rw [hd.eq_bot, finrank_bot, finrank_span_singleton hx0] at h1
  omega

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
    (Module.End.isCompl_range_sub_smul_one_of_rootMultiplicity_le_one hμ hxA).sup_eq_top
  refine hw0 (dotProduct_eq_zero w fun v => ?_)
  obtain ⟨_, ⟨z, rfl⟩, _, hy, rfl⟩ :=
    Submodule.mem_sup.1 (htop ▸ Submodule.mem_top : v ∈ _ ⊔ _)
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hy
  rw [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self, mulVecLin_apply,
    dotProduct_add, dotProduct_sub, dotProduct_mulVec, hw, dotProduct_smul, dotProduct_smul,
    smul_dotProduct, hwx, smul_zero, sub_self, zero_add]

end Matrix
