/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.ExteriorPower.ComplexContraction
public import TauCeti.LinearAlgebra.BilinearForm.Complexification
public import TauCeti.LinearAlgebra.ExteriorPower.AlmostComplexType
public import TauCeti.RingTheory.KoszulComplex.LieMap

/-!
# Complex wedge and contraction shift the exterior type

Let `V` be a real inner product space and `f` an endomorphism of `V`, such as an orthogonal
complex structure `J`. Its complexified derivation action on `ℂ ⊗[ℝ] ⋀[ℝ]^n V` satisfies Leibniz
rules with exterior multiplication `e_θ` (`TauCeti.complexWedgeLeft`) and, for skew-adjoint `f`,
with contraction `i_θ` (`TauCeti.complexContraction`):

* `TauCeti.lieMap_baseChange_complexWedgeLeft`: `D (θ ∧ x) = f θ ∧ x + θ ∧ D x`;
* `TauCeti.lieMap_baseChange_complexContraction`: `D (i_θ y) = i_θ (D y) + i_{f θ} y`.

They come from the real Leibniz rules `exteriorPower.lieMap_wedgeLeft` and
`exteriorPower.lieMap_koszulDifferential`. Hence wedge and contraction by an eigenvector of `f`
shift eigenvalues (`TauCeti.complexWedgeLeft_mem_eigenspace_lieMap`,
`TauCeti.complexContraction_mem_eigenspace_lieMap`; contraction shifts by the conjugate
eigenvalue, being conjugate-linear in `θ`). For the type decomposition
(`exteriorPower.typeSubmodule`): exterior multiplication by a vector of type `(1,0)` raises the
type `(p,q)` to `(p + 1, q)`, and by a vector of type `(0,1)` to `(p, q + 1)`; contraction lowers
it correspondingly (`TauCeti.complexWedgeLeft_mem_typeSubmodule_add_one_left` and its
companions).

Eigenvectors of a skew-adjoint `f` for eigenvalues `z`, `w` with `conj z + w ≠ 0` are Gram
orthogonal, so the corresponding wedge-contraction anticommutator vanishes
(`TauCeti.complexWedgeLeft_comp_complexContraction_add_eq_zero`). For `J` this covers the
mixed-type anticommutators.

## References

* D. Huybrechts, *Complex Geometry: An Introduction*, Section 1.2.
* J.-P. Demailly, *Complex Analytic and Differential Geometry*, Chapter VI, §5.
-/

public section

noncomputable section

open Module exteriorPower
open scoped TensorProduct RealInnerProductSpace

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- **Mixed-type anticommutators vanish.** Let `f` be a skew-adjoint endomorphism of `V`, such as
an orthogonal complex structure `J`. If `η` and `θ` are eigenvectors of the complexification of
`f` for eigenvalues `z` and `w` with `conj z + w ≠ 0`, they are Gram orthogonal, so
`e_θ i_η + i_η e_θ = 0`. For `J` this applies to `θ` of type `(1,0)` and `η` of type `(0,1)`
(`z = -I`, `w = I`), and to the reverse types. -/
theorem complexWedgeLeft_comp_complexContraction_add_eq_zero {f : V →ₗ[ℝ] V}
    (hf : ∀ v w, ⟪f v, w⟫ = -⟪v, f w⟫) (n : ℕ) {θ η : ℂ ⊗[ℝ] V} {z w : ℂ}
    (hzw : starRingEnd ℂ z + w ≠ 0) (hη : η ∈ Module.End.eigenspace (f.baseChange ℂ) z)
    (hθ : θ ∈ Module.End.eigenspace (f.baseChange ℂ) w) :
    complexWedgeLeft n θ ∘ₗ complexContraction n η +
        complexContraction (n + 1) η ∘ₗ complexWedgeLeft (n + 1) θ = 0 := by
  rw [complexWedgeLeft_comp_complexContraction_add,
    LinearMap.BilinForm.sesqComplexification_eq_zero_of_mem_eigenspace_of_skewAdjoint
      (B := innerₗ V) hf hzw hη hθ, zero_smul]

/-- **The Leibniz rule for complex exterior multiplication**: the complexified derivation action
`D` of an endomorphism `f` satisfies `D (θ ∧ x) = f θ ∧ x + θ ∧ D x`. -/
theorem lieMap_baseChange_complexWedgeLeft (f : Module.End ℝ V) (n : ℕ) (θ : ℂ ⊗[ℝ] V)
    (x : ℂ ⊗[ℝ] ⋀[ℝ]^n V) :
    (lieMap (n + 1) f).baseChange ℂ (complexWedgeLeft n θ x) =
      complexWedgeLeft n (f.baseChange ℂ θ) x +
        complexWedgeLeft n θ ((lieMap n f).baseChange ℂ x) := by
  induction θ using TensorProduct.inductionOn with
  | add θ θ' h h' =>
    simp only [map_add, LinearMap.add_apply, h, h']
    abel
  | tmul c u =>
    induction x using TensorProduct.inductionOn with
    | add x x' h h' =>
      simp only [map_add, h, h']
      abel
    | tmul d x =>
      simp [lieMap_wedgeLeft, TensorProduct.tmul_add, TensorProduct.smul_tmul']

/-- If `θ` is a `w`-eigenvector of the complexification of an endomorphism `f` and `x` is a
`μ`-eigenvector of the complexified derivation action of `f`, then `θ ∧ x` is a
`(w + μ)`-eigenvector of that action. -/
theorem complexWedgeLeft_mem_eigenspace_lieMap {f : Module.End ℝ V} {n : ℕ} {θ : ℂ ⊗[ℝ] V}
    {x : ℂ ⊗[ℝ] ⋀[ℝ]^n V} {w μ : ℂ} (hθ : θ ∈ Module.End.eigenspace (f.baseChange ℂ) w)
    (hx : x ∈ Module.End.eigenspace ((lieMap n f).baseChange ℂ) μ) :
    complexWedgeLeft n θ x ∈ Module.End.eigenspace ((lieMap (n + 1) f).baseChange ℂ) (w + μ) := by
  rw [Module.End.mem_eigenspace_iff] at hθ hx ⊢
  rw [lieMap_baseChange_complexWedgeLeft, hθ, hx, map_smul, LinearMap.smul_apply, map_smul,
    add_smul]

/-- Exterior multiplication by a vector of type `(1,0)`, an `I`-eigenvector of the
complexification of `f`, sends the vectors of type `(p,q)` (`exteriorPower.typeSubmodule`) to
vectors of type `(p + 1, q)`. -/
theorem complexWedgeLeft_mem_typeSubmodule_add_one_left {f : Module.End ℝ V} {n p q : ℕ}
    {θ : ℂ ⊗[ℝ] V} (hθ : θ ∈ Module.End.eigenspace (f.baseChange ℂ) Complex.I)
    {x : ℂ ⊗[ℝ] ⋀[ℝ]^n V} (hx : x ∈ typeSubmodule n f p q) :
    complexWedgeLeft n θ x ∈ typeSubmodule (n + 1) f (p + 1) q := by
  by_cases h : p + q = n
  · rw [mem_typeSubmodule h, ← Module.End.mem_eigenspace_iff] at hx
    rw [mem_typeSubmodule (by omega), ← Module.End.mem_eigenspace_iff]
    convert complexWedgeLeft_mem_eigenspace_lieMap hθ hx using 2
    push_cast
    ring
  · rw [typeSubmodule_eq_bot h, Submodule.mem_bot] at hx
    simp [hx]

/-- Exterior multiplication by a vector of type `(0,1)`, a `-I`-eigenvector of the
complexification of `f`, sends the vectors of type `(p,q)` (`exteriorPower.typeSubmodule`) to
vectors of type `(p, q + 1)`. -/
theorem complexWedgeLeft_mem_typeSubmodule_add_one_right {f : Module.End ℝ V} {n p q : ℕ}
    {θ : ℂ ⊗[ℝ] V} (hθ : θ ∈ Module.End.eigenspace (f.baseChange ℂ) (-Complex.I))
    {x : ℂ ⊗[ℝ] ⋀[ℝ]^n V} (hx : x ∈ typeSubmodule n f p q) :
    complexWedgeLeft n θ x ∈ typeSubmodule (n + 1) f p (q + 1) := by
  by_cases h : p + q = n
  · rw [mem_typeSubmodule h, ← Module.End.mem_eigenspace_iff] at hx
    rw [mem_typeSubmodule (by omega), ← Module.End.mem_eigenspace_iff]
    convert complexWedgeLeft_mem_eigenspace_lieMap hθ hx using 2
    push_cast
    ring
  · rw [typeSubmodule_eq_bot h, Submodule.mem_bot] at hx
    simp [hx]

/-- **The Leibniz rule for complex contraction**: for a skew-adjoint endomorphism `f`, the
complexified derivation action `D` of `f` satisfies `D (i_θ y) = i_θ (D y) + i_{f θ} y`. -/
theorem lieMap_baseChange_complexContraction {f : V →ₗ[ℝ] V}
    (hf : ∀ v w, ⟪f v, w⟫ = -⟪v, f w⟫) (n : ℕ) (θ : ℂ ⊗[ℝ] V) (y : ℂ ⊗[ℝ] ⋀[ℝ]^(n + 1) V) :
    (lieMap n f).baseChange ℂ (complexContraction n θ y) =
      complexContraction n θ ((lieMap (n + 1) f).baseChange ℂ y) +
        complexContraction n (f.baseChange ℂ θ) y := by
  induction θ using TensorProduct.inductionOn with
  | add θ θ' h h' =>
    simp only [map_add, LinearMap.add_apply, h, h']
    abel
  | tmul c u =>
    induction y using TensorProduct.inductionOn with
    | add y y' h h' =>
      simp only [map_add, h, h']
      abel
    | tmul d y =>
      have hφ : innerₗ V u ∘ₗ f = -innerₗ V (f u) :=
        LinearMap.ext fun w ↦ by simp [hf]
      simp [lieMap_koszulDifferential, hφ, koszulDifferential_neg, TensorProduct.tmul_add,
        sub_eq_add_neg, TensorProduct.smul_tmul']

/-- If `θ` is a `w`-eigenvector of the complexification of a skew-adjoint endomorphism `f` and
`y` is a `μ`-eigenvector of the complexified derivation action of `f`, then `i_θ y` is a
`(μ + conj w)`-eigenvector of that action. -/
theorem complexContraction_mem_eigenspace_lieMap {f : V →ₗ[ℝ] V}
    (hf : ∀ v w, ⟪f v, w⟫ = -⟪v, f w⟫) {n : ℕ} {θ : ℂ ⊗[ℝ] V} {y : ℂ ⊗[ℝ] ⋀[ℝ]^(n + 1) V}
    {w μ : ℂ} (hθ : θ ∈ Module.End.eigenspace (f.baseChange ℂ) w)
    (hy : y ∈ Module.End.eigenspace ((lieMap (n + 1) f).baseChange ℂ) μ) :
    complexContraction n θ y ∈
      Module.End.eigenspace ((lieMap n f).baseChange ℂ) (μ + starRingEnd ℂ w) := by
  rw [Module.End.mem_eigenspace_iff] at hθ hy ⊢
  rw [lieMap_baseChange_complexContraction hf, hθ, hy, map_smul, map_smulₛₗ,
    LinearMap.smul_apply, add_smul]

/-- Contraction by a vector of type `(1,0)`, an `I`-eigenvector of the complexification of a
skew-adjoint `f`, sends the vectors of type `(p + 1, q)` (`exteriorPower.typeSubmodule`) to
vectors of type `(p, q)`. -/
theorem complexContraction_mem_typeSubmodule_of_add_one_left {f : V →ₗ[ℝ] V}
    (hf : ∀ v w, ⟪f v, w⟫ = -⟪v, f w⟫) {n p q : ℕ} {θ : ℂ ⊗[ℝ] V}
    (hθ : θ ∈ Module.End.eigenspace (f.baseChange ℂ) Complex.I)
    {y : ℂ ⊗[ℝ] ⋀[ℝ]^(n + 1) V} (hy : y ∈ typeSubmodule (n + 1) f (p + 1) q) :
    complexContraction n θ y ∈ typeSubmodule n f p q := by
  by_cases h : p + q = n
  · rw [mem_typeSubmodule (by omega), ← Module.End.mem_eigenspace_iff] at hy
    rw [mem_typeSubmodule h, ← Module.End.mem_eigenspace_iff]
    convert complexContraction_mem_eigenspace_lieMap hf hθ hy using 2
    simp only [Complex.conj_I]
    push_cast
    ring
  · rw [typeSubmodule_eq_bot (by omega), Submodule.mem_bot] at hy
    simp [hy]

/-- Contraction by a vector of type `(0,1)`, a `-I`-eigenvector of the complexification of a
skew-adjoint `f`, sends the vectors of type `(p, q + 1)` (`exteriorPower.typeSubmodule`) to
vectors of type `(p, q)`. -/
theorem complexContraction_mem_typeSubmodule_of_add_one_right {f : V →ₗ[ℝ] V}
    (hf : ∀ v w, ⟪f v, w⟫ = -⟪v, f w⟫) {n p q : ℕ} {θ : ℂ ⊗[ℝ] V}
    (hθ : θ ∈ Module.End.eigenspace (f.baseChange ℂ) (-Complex.I))
    {y : ℂ ⊗[ℝ] ⋀[ℝ]^(n + 1) V} (hy : y ∈ typeSubmodule (n + 1) f p (q + 1)) :
    complexContraction n θ y ∈ typeSubmodule n f p q := by
  by_cases h : p + q = n
  · rw [mem_typeSubmodule (by omega), ← Module.End.mem_eigenspace_iff] at hy
    rw [mem_typeSubmodule h, ← Module.End.mem_eigenspace_iff]
    convert complexContraction_mem_eigenspace_lieMap hf hθ hy using 2
    simp only [map_neg, Complex.conj_I]
    push_cast
    ring
  · rw [typeSubmodule_eq_bot (by omega), Submodule.mem_bot] at hy
    simp [hy]

end TauCeti
