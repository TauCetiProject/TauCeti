/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.ExteriorPower.ComplexContraction.Basic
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
companions, special cases of `TauCeti.complexWedgeLeft_mem_typeSubmodule` and
`TauCeti.complexContraction_mem_typeSubmodule`).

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

/-- Exterior multiplication by a `w`-eigenvector of the complexification of `f` sends the vectors
of type `(p,q)` (`exteriorPower.typeSubmodule`) to vectors of type `(p',q')`, provided the
eigenvalues and degrees match: `w + (p - q) i = (p' - q') i` and `p' + q' = p + q + 1`. -/
theorem complexWedgeLeft_mem_typeSubmodule {f : Module.End ℝ V} {n p q p' q' : ℕ}
    {θ : ℂ ⊗[ℝ] V} {w : ℂ} (hθ : θ ∈ Module.End.eigenspace (f.baseChange ℂ) w)
    (hw : w + ((p : ℂ) - q) * Complex.I = ((p' : ℂ) - q') * Complex.I)
    (hpq : p' + q' = p + q + 1) {x : ℂ ⊗[ℝ] ⋀[ℝ]^n V} (hx : x ∈ typeSubmodule n f p q) :
    complexWedgeLeft n θ x ∈ typeSubmodule (n + 1) f p' q' := by
  by_cases h : p + q = n
  · rw [typeSubmodule_eq_eigenspace h] at hx
    rw [typeSubmodule_eq_eigenspace (by omega), ← hw]
    exact complexWedgeLeft_mem_eigenspace_lieMap hθ hx
  · rw [typeSubmodule_eq_bot h, Submodule.mem_bot] at hx
    simp [hx]

/-- Exterior multiplication by a vector of type `(1,0)`, an `I`-eigenvector of the
complexification of `f`, sends the vectors of type `(p,q)` (`exteriorPower.typeSubmodule`) to
vectors of type `(p + 1, q)`. -/
theorem complexWedgeLeft_mem_typeSubmodule_add_one_left {f : Module.End ℝ V} {n p q : ℕ}
    {θ : ℂ ⊗[ℝ] V} (hθ : θ ∈ Module.End.eigenspace (f.baseChange ℂ) Complex.I)
    {x : ℂ ⊗[ℝ] ⋀[ℝ]^n V} (hx : x ∈ typeSubmodule n f p q) :
    complexWedgeLeft n θ x ∈ typeSubmodule (n + 1) f (p + 1) q :=
  complexWedgeLeft_mem_typeSubmodule hθ (by push_cast; ring) (by omega) hx

/-- Exterior multiplication by a vector of type `(0,1)`, a `-I`-eigenvector of the
complexification of `f`, sends the vectors of type `(p,q)` (`exteriorPower.typeSubmodule`) to
vectors of type `(p, q + 1)`. -/
theorem complexWedgeLeft_mem_typeSubmodule_add_one_right {f : Module.End ℝ V} {n p q : ℕ}
    {θ : ℂ ⊗[ℝ] V} (hθ : θ ∈ Module.End.eigenspace (f.baseChange ℂ) (-Complex.I))
    {x : ℂ ⊗[ℝ] ⋀[ℝ]^n V} (hx : x ∈ typeSubmodule n f p q) :
    complexWedgeLeft n θ x ∈ typeSubmodule (n + 1) f p (q + 1) :=
  complexWedgeLeft_mem_typeSubmodule hθ (by push_cast; ring) (by omega) hx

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
      simp [lieMap_koszulDifferential, hφ, TensorProduct.tmul_add,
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

/-- Contraction by a `w`-eigenvector of the complexification of a skew-adjoint `f` sends the
vectors of type `(p,q)` (`exteriorPower.typeSubmodule`) to vectors of type `(p',q')`, provided the
eigenvalues and degrees match: `(p - q) i + conj w = (p' - q') i` and `p + q = p' + q' + 1`. -/
theorem complexContraction_mem_typeSubmodule {f : V →ₗ[ℝ] V}
    (hf : ∀ v w, ⟪f v, w⟫ = -⟪v, f w⟫) {n p q p' q' : ℕ} {θ : ℂ ⊗[ℝ] V} {w : ℂ}
    (hθ : θ ∈ Module.End.eigenspace (f.baseChange ℂ) w)
    (hw : ((p : ℂ) - q) * Complex.I + starRingEnd ℂ w = ((p' : ℂ) - q') * Complex.I)
    (hpq : p + q = p' + q' + 1) {y : ℂ ⊗[ℝ] ⋀[ℝ]^(n + 1) V}
    (hy : y ∈ typeSubmodule (n + 1) f p q) :
    complexContraction n θ y ∈ typeSubmodule n f p' q' := by
  by_cases h : p' + q' = n
  · rw [typeSubmodule_eq_eigenspace (by omega)] at hy
    rw [typeSubmodule_eq_eigenspace h, ← hw]
    exact complexContraction_mem_eigenspace_lieMap hf hθ hy
  · rw [typeSubmodule_eq_bot (by omega), Submodule.mem_bot] at hy
    simp [hy]

/-- Contraction by a vector of type `(1,0)`, an `I`-eigenvector of the complexification of a
skew-adjoint `f`, sends the vectors of type `(p + 1, q)` (`exteriorPower.typeSubmodule`) to
vectors of type `(p, q)`. -/
theorem complexContraction_mem_typeSubmodule_of_add_one_left {f : V →ₗ[ℝ] V}
    (hf : ∀ v w, ⟪f v, w⟫ = -⟪v, f w⟫) {n p q : ℕ} {θ : ℂ ⊗[ℝ] V}
    (hθ : θ ∈ Module.End.eigenspace (f.baseChange ℂ) Complex.I)
    {y : ℂ ⊗[ℝ] ⋀[ℝ]^(n + 1) V} (hy : y ∈ typeSubmodule (n + 1) f (p + 1) q) :
    complexContraction n θ y ∈ typeSubmodule n f p q :=
  complexContraction_mem_typeSubmodule hf hθ (by rw [Complex.conj_I]; push_cast; ring)
    (by omega) hy

/-- Contraction by a vector of type `(0,1)`, a `-I`-eigenvector of the complexification of a
skew-adjoint `f`, sends the vectors of type `(p, q + 1)` (`exteriorPower.typeSubmodule`) to
vectors of type `(p, q)`. -/
theorem complexContraction_mem_typeSubmodule_of_add_one_right {f : V →ₗ[ℝ] V}
    (hf : ∀ v w, ⟪f v, w⟫ = -⟪v, f w⟫) {n p q : ℕ} {θ : ℂ ⊗[ℝ] V}
    (hθ : θ ∈ Module.End.eigenspace (f.baseChange ℂ) (-Complex.I))
    {y : ℂ ⊗[ℝ] ⋀[ℝ]^(n + 1) V} (hy : y ∈ typeSubmodule (n + 1) f p (q + 1)) :
    complexContraction n θ y ∈ typeSubmodule n f p q :=
  complexContraction_mem_typeSubmodule hf hθ (by rw [map_neg, Complex.conj_I]; push_cast; ring)
    (by omega) hy

end TauCeti
