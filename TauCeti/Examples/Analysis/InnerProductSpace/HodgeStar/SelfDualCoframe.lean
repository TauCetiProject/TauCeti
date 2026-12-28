/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.HodgeStar.ComplexStructure
public import TauCeti.Analysis.InnerProductSpace.HodgeStar.Isometry

/-!
# Checks: self-dual two-forms in an oriented orthonormal coframe

Let `V` be a four-dimensional real inner product space with an orientation `o`, and let `e` be a
positively oriented orthonormal basis. In the coframe dual to `e`, a self-dual two-form is

`ω = a (e¹² + e³⁴) + b (e¹³ - e²⁴) + c (e¹⁴ + e²³)`,

represented here by the two-vector `coframeForm e a b c` (with the indices of `e` counted from
`0`). This file checks the explicit values of the four-dimensional characterization of the metrics
compatible with a symplectic form (`TauCeti.exists_almostComplexStructure_inner_eq_iff_of_pos`) on
this family:

* `coframeForm e a b c` is self-dual (`hodgeStar_coframeForm`), and every self-dual two-vector is
  of this form, with `a`, `b`, `c` its coordinates along `e₀ ∧ e₁`, `e₀ ∧ e₂`, `e₀ ∧ e₃`
  (`eq_coframeForm_of_hodgeStar_eq_self`);
* the Gram matrix `ω(eᵢ, eⱼ)` is the antisymmetric matrix `coframeGram a b c`
  (`inner_coframeForm_ιMulti`):

  `[[0, a, b, c], [-a, 0, c, -b], [-b, -c, 0, a], [-c, b, -a, 0]]`;
* the operator `A` with `g(A u, v) = ω(u, v)`, the contraction `u ↦ u ⌟ ω`, has matrix the
  transpose of the Gram matrix in the basis `e` (`toMatrix_twoVectorContraction_coframeForm`),
  which is minus the Gram matrix (`coframeGram_transpose`);
* the Gram matrix squares to `-(a² + b² + c²)` times the identity (`coframeGram_mul_self`), and
  correspondingly `A² = -(a² + b² + c²)` (`twoVectorContraction_coframeForm_comp_self`), in
  agreement with the coordinate-free formula `A² = -(‖ω‖² / 2)` of
  `TauCeti.twoVectorContraction_comp_self`;
* the norm is `‖ω‖² = 2 (a² + b² + c²)` (`norm_coframeForm_sq`).

Hence `ω` has a compatible almost complex structure, namely `A`, exactly when
`a² + b² + c² = 1` (`exists_almostComplexStructure_inner_coframeForm_iff`). For
`(a, b, c) = (1, 0, 0)` the form `e¹² + e³⁴` has `‖ω‖² = 2` and `A² = -1`, and its complex
structure is the standard one `e₀ ↦ e₁`, `e₂ ↦ e₃`
(`apply_basis_of_inner_eq_coframeForm_one_zero_zero`).
For `(a, b, c) = (1, 1, 0)` the norm condition fails, `‖ω‖² = 4` and `A² = -2`, so no
compatible structure exists although `ω` is self-dual
(`not_exists_almostComplexStructure_inner_coframeForm_one_one_zero`).

## References

* D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, 3rd ed., Oxford (2017).
* S. K. Donaldson and P. B. Kronheimer, *The Geometry of Four-Manifolds*, Oxford (1990), §1.1.
-/

public section

noncomputable section

open Module exteriorPower
open scoped RealInnerProductSpace Matrix

namespace TauCeti.Examples.SelfDualCoframe

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The two-vector `a (e₀ ∧ e₁ + e₂ ∧ e₃) + b (e₀ ∧ e₂ - e₁ ∧ e₃) + c (e₀ ∧ e₃ + e₁ ∧ e₂)` of a
basis `e`, representing the two-form `a (e¹² + e³⁴) + b (e¹³ - e²⁴) + c (e¹⁴ + e²³)` in the dual
coframe. -/
def coframeForm (e : OrthonormalBasis (Fin 4) ℝ V) (a b c : ℝ) : ⋀[ℝ]^2 V :=
  a • (ιMulti ℝ 2 ![e 0, e 1] + ιMulti ℝ 2 ![e 2, e 3]) +
    b • (ιMulti ℝ 2 ![e 0, e 2] - ιMulti ℝ 2 ![e 1, e 3]) +
      c • (ιMulti ℝ 2 ![e 0, e 3] + ιMulti ℝ 2 ![e 1, e 2])

/-- The Gram matrix `ω(eᵢ, eⱼ)` of the coframe form `coframeForm e a b c`. -/
def coframeGram (a b c : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, a, b, c; -a, 0, c, -b; -b, -c, 0, a; -c, b, -a, 0]

/-- The Gram matrix is antisymmetric. -/
theorem coframeGram_transpose (a b c : ℝ) : (coframeGram a b c)ᵀ = -coframeGram a b c := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [coframeGram]

/-- The Gram matrix squares to `-(a² + b² + c²)` times the identity. -/
theorem coframeGram_mul_self (a b c : ℝ) :
    coframeGram a b c * coframeGram a b c = -(a ^ 2 + b ^ 2 + c ^ 2) • (1 : Matrix _ _ ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [coframeGram, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

variable (e : OrthonormalBasis (Fin 4) ℝ V)

/-- **The Gram matrix of the coframe form**: `ω(eᵢ, eⱼ) = ⟪ω, eᵢ ∧ eⱼ⟫` is the entry `(i, j)` of
`coframeGram a b c`. -/
theorem inner_coframeForm_ιMulti (a b c : ℝ) (i j : Fin 4) :
    ⟪coframeForm e a b c, ιMulti ℝ 2 ![e i, e j]⟫ = coframeGram a b c i j := by
  fin_cases i <;> fin_cases j <;>
    simp [coframeForm, coframeGram, inner_add_left, inner_sub_left, real_inner_smul_left,
      inner_ιMulti_two, e.inner_eq_ite]

/-- **The matrix of `A`**: the contraction `u ↦ u ⌟ ω`, the operator with `g(A u, v) = ω(u, v)`,
has the transposed Gram matrix as its matrix in the basis `e`. -/
theorem toMatrix_twoVectorContraction_coframeForm (a b c : ℝ) :
    LinearMap.toMatrix e.toBasis e.toBasis (twoVectorContraction (coframeForm e a b c)) =
      (coframeGram a b c)ᵀ := by
  ext i j
  rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
    OrthonormalBasis.coe_toBasis_repr_apply, e.repr_apply_apply, real_inner_comm,
    inner_twoVectorContraction_apply, inner_coframeForm_ιMulti, Matrix.transpose_apply]

omit [FiniteDimensional ℝ V] in
/-- The contraction by the coframe form squares to `-(a² + b² + c²)`, computed from its matrix. -/
theorem twoVectorContraction_coframeForm_comp_self (a b c : ℝ) :
    twoVectorContraction (coframeForm e a b c) ∘ₗ twoVectorContraction (coframeForm e a b c) =
      -(a ^ 2 + b ^ 2 + c ^ 2) • LinearMap.id := by
  have := Module.Finite.of_basis e.toBasis
  apply (LinearMap.toMatrix e.toBasis e.toBasis).injective
  rw [LinearMap.toMatrix_comp e.toBasis e.toBasis e.toBasis,
    toMatrix_twoVectorContraction_coframeForm, coframeGram_transpose, neg_mul_neg,
    coframeGram_mul_self, map_smul, LinearMap.toMatrix_id]

/-- The norm of the coframe form: `‖ω‖² = 2 (a² + b² + c²)`. -/
theorem norm_coframeForm_sq (a b c : ℝ) :
    ‖coframeForm e a b c‖ ^ 2 = 2 * (a ^ 2 + b ^ 2 + c ^ 2) := by
  rw [e.norm_sq_eq_sum_sq_inner_ιMulti_two]
  simp only [inner_coframeForm_ιMulti]
  simp [coframeGram]
  ring

/-- For `(a, b, c) = (1, 0, 0)`, the form `e¹² + e³⁴` has `‖ω‖² = 2`. -/
theorem norm_coframeForm_one_zero_zero_sq : ‖coframeForm e 1 0 0‖ ^ 2 = 2 := by
  rw [norm_coframeForm_sq]
  norm_num

omit [FiniteDimensional ℝ V] in
/-- For `(a, b, c) = (1, 0, 0)`, the contraction by `e¹² + e³⁴` squares to `-1`. -/
theorem twoVectorContraction_coframeForm_one_zero_zero_comp_self :
    twoVectorContraction (coframeForm e 1 0 0) ∘ₗ twoVectorContraction (coframeForm e 1 0 0) =
      -LinearMap.id := by
  rw [twoVectorContraction_coframeForm_comp_self]
  norm_num

section Oriented

variable [Fact (finrank ℝ V = 4)] {o : Orientation ℝ V (Fin 4)}
  (hkl : 2 + 2 = finrank ℝ V) {e} (he : e.toBasis.orientation = o)
include hkl he

/-- **The coframe form is self-dual** for the orientation of `e`. -/
theorem hodgeStar_coframeForm (a b c : ℝ) :
    o.hodgeStar hkl (coframeForm e a b c) = coframeForm e a b c := by
  simp only [coframeForm, map_add, map_sub, map_smul, o.hodgeStar_ιMulti_zero_one hkl he,
    o.hodgeStar_ιMulti_two_three hkl he, o.hodgeStar_ιMulti_zero_two hkl he,
    o.hodgeStar_ιMulti_one_three hkl he, o.hodgeStar_ιMulti_zero_three hkl he,
    o.hodgeStar_ιMulti_one_two hkl he]
  module

/-- **Every self-dual two-vector is a coframe form**: a two-vector with `⋆F = F` is
`coframeForm e a b c` for its coordinates `a`, `b`, `c` along `e₀ ∧ e₁`, `e₀ ∧ e₂`, `e₀ ∧ e₃`. -/
theorem eq_coframeForm_of_hodgeStar_eq_self {F : ⋀[ℝ]^2 V} (hF : o.hodgeStar hkl F = F) :
    F = coframeForm e ⟪F, ιMulti ℝ 2 ![e 0, e 1]⟫ ⟪F, ιMulti ℝ 2 ![e 0, e 2]⟫
      ⟪F, ιMulti ℝ 2 ![e 0, e 3]⟫ := by
  unfold coframeForm
  exact o.eq_inner_smul_add_of_hodgeStar_eq_self hkl he hF

end Oriented

/-- **The compatible complex structure of a coframe form**: `ω` has an almost complex structure
`J` with `g(u, v) = ω(u, J v)` exactly when `a² + b² + c² = 1`. -/
theorem exists_almostComplexStructure_inner_coframeForm_iff (a b c : ℝ) :
    (∃ J : AlmostComplexStructure V,
        ∀ u v, ⟪u, v⟫ = ⟪coframeForm e a b c, ιMulti ℝ 2 ![u, J v]⟫) ↔
      a ^ 2 + b ^ 2 + c ^ 2 = 1 := by
  have h4 : finrank ℝ V = 4 := by simpa using Module.finrank_eq_card_basis e.toBasis
  have : Fact (finrank ℝ V = 4) := ⟨h4⟩
  have hkl : 2 + 2 = finrank ℝ V := by rw [h4]
  rw [exists_almostComplexStructure_inner_eq_iff e.toBasis.orientation hkl, norm_coframeForm_sq]
  constructor
  · rintro ⟨-, h⟩
    linarith
  · intro h
    exact ⟨.inl (hodgeStar_coframeForm hkl rfl a b c), by rw [h]; norm_num⟩

/-- For `(a, b, c) = (1, 0, 0)`, the almost complex structure compatible with `e¹² + e³⁴` (which
exists by `exists_almostComplexStructure_inner_coframeForm_iff`) is the standard one:
`e₀ ↦ e₁`, `e₂ ↦ e₃`, `e₁ ↦ -e₀` and `e₃ ↦ -e₂`. -/
theorem apply_basis_of_inner_eq_coframeForm_one_zero_zero {J : AlmostComplexStructure V}
    (hJ : ∀ u v, ⟪u, v⟫ = ⟪coframeForm e 1 0 0, ιMulti ℝ 2 ![u, J v]⟫) :
    J (e 0) = e 1 ∧ J (e 2) = e 3 ∧ J (e 1) = -e 0 ∧ J (e 3) = -e 2 := by
  have hA (u : V) : J u = twoVectorContraction (coframeForm e 1 0 0) u :=
    LinearMap.congr_fun (AlmostComplexStructure.toLinearMap_eq_twoVectorContraction hJ) u
  simp only [hA, coframeForm]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [e.inner_eq_ite]

/-- For `(a, b, c) = (1, 1, 0)`, the self-dual form `e¹² + e³⁴ + e¹³ - e²⁴` has `‖ω‖² = 4`, so it
has no compatible almost complex structure. -/
theorem not_exists_almostComplexStructure_inner_coframeForm_one_one_zero :
    ¬∃ J : AlmostComplexStructure V,
        ∀ u v, ⟪u, v⟫ = ⟪coframeForm e 1 1 0, ιMulti ℝ 2 ![u, J v]⟫ := by
  rw [exists_almostComplexStructure_inner_coframeForm_iff]
  norm_num

end TauCeti.Examples.SelfDualCoframe
