/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.HodgeStar.Contraction
public import TauCeti.Geometry.Symplectic.Complex.Complexification
public import TauCeti.LinearAlgebra.BilinearForm.Complexification
public import TauCeti.LinearAlgebra.ExteriorPower.AlmostComplexType
import TauCeti.Analysis.InnerProductSpace.Nondegenerate

/-!
# Complex wedge and contraction, and the symbol of the Dolbeault Laplacian

Let `V` be a real inner product space. Complex-valued forms on `V` are modelled, as for the complex
Hodge star (`Orientation.complexHodgeStar`), by the complexified exterior powers
`ℂ ⊗[ℝ] ⋀[ℝ]^n V`, with the Hermitian Gram product
`h = LinearMap.BilinForm.sesqComplexification (innerₗ (⋀[ℝ]^n V))`, conjugate-linear in the first
slot. This file supplies the pointwise algebra of exterior multiplication and contraction on them.

For a complexified vector `θ ∈ ℂ ⊗[ℝ] V`:

* `e_θ x = θ ∧ x` (`TauCeti.complexWedgeLeft`) is the complex-bilinear extension of the real wedge
  `u ∧ x` (`TauCeti.ExteriorAlgebra.wedgeLeft`);
* `i_θ` (`TauCeti.complexContraction`) is the contraction by the Gram dual `θ♯ = h(θ, ·)`; it is
  conjugate-linear in `θ`, and on pure tensors `i_{c ⊗ u} (d ⊗ y) = (conj c * d) ⊗ ι_u y` for the
  real contraction `ι_u` by `⟪u, ·⟫` (`TauCeti.koszulDifferential`).

Then `i_θ` is the Gram adjoint of `e_θ`, `h(θ ∧ x, y) = h(x, i_θ y)`
(`TauCeti.sesqComplexification_complexWedgeLeft`), and the two satisfy the canonical
anticommutation relation

`e_θ i_η + i_η e_θ = h(η, θ)`

(`TauCeti.complexWedgeLeft_comp_complexContraction_add`, and
`TauCeti.complexContraction_comp_complexWedgeLeft_zero` on scalars, where only `i_η e_θ` occurs).
Both come from the real identities `TauCeti.inner_wedgeLeft_eq_inner_koszulDifferential` and the
Koszul homotopy `TauCeti.wedgeLeft_comp_koszulDifferential_add` by complexification. Conjugating
the coefficients conjugates `θ` in both operations (`TauCeti.tmulConj_complexWedgeLeft`,
`TauCeti.tmulConj_complexContraction`).

## Types

Let `J` be an orthogonal complex structure on `V`, or more generally a skew-adjoint endomorphism.
Vectors of type `(1,0)` and `(0,1)`, the `I`- and `-I`-eigenvectors of its complexification, are
Gram orthogonal
(`LinearMap.BilinForm.sesqComplexification_eq_zero_of_mem_eigenspace_of_skewAdjoint`), so the
mixed-type anticommutators vanish
(`TauCeti.complexWedgeLeft_comp_complexContraction_add_eq_zero`), while for a Gram-orthonormal
family of vectors of one type the anticommutators are `δⱼₖ`. Exterior multiplication by a vector
of type `(1,0)` raises the type `(p,q)` (`exteriorPower.typeSubmodule`) to `(p + 1, q)`, and by a
vector of type `(0,1)` to `(p, q + 1)`; contraction lowers it correspondingly
(`TauCeti.complexWedgeLeft_mem_typeSubmodule_add_one_left` and its companions). This rests on the
Leibniz rules for the derivation action of `J` (`exteriorPower.lieMap_wedgeLeft`,
`exteriorPower.lieMap_koszulDifferential`).

## The symbol of the Dolbeault Laplacian

A real vector `v` splits as `1 ⊗ v = v^(1,0) + v^(0,1)`, and for orthogonal `J` both parts have
Gram norm `‖v‖² / 2` (`TauCeti.AlmostComplexStructure.sesqComplexification_holomorphicPart_self`,
`TauCeti.AlmostComplexStructure.sesqComplexification_antiholomorphicPart_self`). Hence

`e_{v^(1,0)} i_{v^(1,0)} + i_{v^(1,0)} e_{v^(1,0)} = (‖v‖² / 2) Id`

(`TauCeti.AlmostComplexStructure.complexWedgeLeft_comp_complexContraction_add_holomorphicPart`),
and likewise for `v^(0,1)`. Under the complex-linear metric identification of vectors with forms,
which exchanges the types `(p,q)` and `(q,p)` (see `exteriorPower.typeSubmodule`), the vector
`v^(1,0)` represents the `(0,1)`-part `ξ^(0,1)` of the covector `ξ = ⟪v, ·⟫`. The principal symbol
of `∂bar` at `ξ` is `i e_{ξ^(0,1)}` and that of its formal adjoint `∂bar*` is `-i` times the
contraction, so this identity is the pointwise statement `σ(Δ_∂bar)(ξ) = ½ |ξ|² Id` for the
Dolbeault Laplacian `Δ_∂bar = ∂bar ∂bar* + ∂bar* ∂bar`: one half of the symbol `|ξ|² Id` of the
Hodge Laplacian, which the two identities for `v^(1,0)` and `v^(0,1)` add up to.

## References

* J.-P. Demailly, *Complex Analytic and Differential Geometry*, Chapter VI, §5 (the Hermitian
  pointwise identities) and §7 (the principal part of `Δ''` is one half of that of `Δ`).
* D. Huybrechts, *Complex Geometry: An Introduction*, Section 1.2.
-/

public section

noncomputable section

open Module exteriorPower
open scoped TensorProduct RealInnerProductSpace

/-- **The Leibniz rule for exterior multiplication by a vector**: the derivation action of an
endomorphism `f` on `m ∧ x` is `f m ∧ x + m ∧ f x`. This is the case of
`exteriorPower.lieMap_wedge` for `TauCeti.ExteriorAlgebra.wedgeLeft`, whose target degree is
`n + 1` rather than `1 + n`. -/
theorem exteriorPower.lieMap_wedgeLeft {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (f : Module.End R M) (m : M) (n : ℕ) (x : ⋀[R]^n M) :
    lieMap (n + 1) f (TauCeti.ExteriorAlgebra.wedgeLeft m n x) =
      TauCeti.ExteriorAlgebra.wedgeLeft (f m) n x +
        TauCeti.ExteriorAlgebra.wedgeLeft m n (lieMap n f x) :=
  Subtype.ext <| by
    simp only [← ExteriorAlgebra.derivationOfEnd_apply_coe,
      TauCeti.ExteriorAlgebra.coe_wedgeLeft_apply, Submodule.coe_add,
      TauCeti.derivationLieAlgebra.leibniz, ExteriorAlgebra.derivationOfEnd_ι]

/-- **The Leibniz rule for contraction**: the derivation action `D` of an endomorphism `f` and the
contraction `ι_φ` by a linear functional `φ` (`TauCeti.koszulDifferential`) satisfy
`D (ι_φ y) = ι_φ (D y) - ι_{φ ∘ f} y`. -/
theorem exteriorPower.lieMap_koszulDifferential {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] (f : Module.End R M) (φ : Module.Dual R M) (n : ℕ) (y : ⋀[R]^(n + 1) M) :
    lieMap n f (TauCeti.koszulDifferential φ n y) =
      TauCeti.koszulDifferential φ n (lieMap (n + 1) f y) -
        TauCeti.koszulDifferential (φ ∘ₗ f) n y := by
  refine Subtype.ext ?_
  simp only [← ExteriorAlgebra.derivationOfEnd_apply_coe,
    TauCeti.coe_koszulDifferential_apply, Submodule.coe_sub]
  -- the identity holds on the whole exterior algebra, by induction on `ι m * x`
  generalize (y : ExteriorAlgebra R M) = x
  induction x using CliffordAlgebra.left_induction with
  | algebraMap r => simp [CliffordAlgebra.contractLeft_algebraMap]
  | add x y hx hy =>
    simp only [map_add, hx, hy]
    abel
  | ι_mul x m hx =>
    simp only [CliffordAlgebra.contractLeft_ι_mul, map_sub, map_smul,
      TauCeti.derivationLieAlgebra.leibniz, ExteriorAlgebra.derivationOfEnd_ι, map_add, hx,
      LinearMap.comp_apply, mul_sub]
    abel

namespace TauCeti

section General

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The contraction `(u, y) ↦ ι_u y` by `⟪u, ·⟫`, bilinear in the vector `u` and in `y`. -/
private def innerContractionₗ (n : ℕ) : V →ₗ[ℝ] ⋀[ℝ]^(n + 1) V →ₗ[ℝ] ⋀[ℝ]^n V :=
  LinearMap.mk₂ ℝ (fun u y ↦ koszulDifferential (innerₗ V u) n y)
    (fun _ _ _ ↦ Subtype.ext <| by simp)
    (fun _ _ _ ↦ Subtype.ext <| by simp)
    (fun _ _ _ ↦ Subtype.ext <| by simp)
    (fun _ _ _ ↦ Subtype.ext <| by simp)

/-- **Complex exterior multiplication** `e_θ x = θ ∧ x` of a complexified vector
`θ ∈ ℂ ⊗[ℝ] V` with a complexified `n`-vector: the complex-bilinear extension of the real wedge
`(u, x) ↦ u ∧ x` (`TauCeti.ExteriorAlgebra.wedgeLeft`). -/
def complexWedgeLeft (n : ℕ) :
    ℂ ⊗[ℝ] V →ₗ[ℂ] ℂ ⊗[ℝ] ⋀[ℝ]^n V →ₗ[ℂ] ℂ ⊗[ℝ] ⋀[ℝ]^(n + 1) V :=
  TensorProduct.curry <|
    (TensorProduct.lift (ExteriorAlgebra.wedgeLeftₗ ℝ V n)).baseChange ℂ ∘ₗ
      (TensorProduct.AlgebraTensorModule.distribBaseChange ℝ ℂ _ _).symm.toLinearMap

/-- **Complex contraction** `i_θ` by a complexified vector `θ ∈ ℂ ⊗[ℝ] V`: on pure tensors
`i_{c ⊗ u} (d ⊗ y) = (conj c * d) ⊗ ι_u y`, where `ι_u` is the contraction by `⟪u, ·⟫`
(`TauCeti.koszulDifferential`). It is conjugate-linear in `θ`: it is the contraction by the Gram
dual `h(θ, ·)` of `θ`, the Gram adjoint of `e_θ`
(`TauCeti.sesqComplexification_complexWedgeLeft`). -/
def complexContraction (n : ℕ) :
    ℂ ⊗[ℝ] V →ₗ⋆[ℂ] ℂ ⊗[ℝ] ⋀[ℝ]^(n + 1) V →ₗ[ℂ] ℂ ⊗[ℝ] ⋀[ℝ]^n V :=
  (TensorProduct.curry <|
    (TensorProduct.lift (innerContractionₗ (V := V) n)).baseChange ℂ ∘ₗ
      (TensorProduct.AlgebraTensorModule.distribBaseChange ℝ ℂ _ _).symm.toLinearMap).comp
    (tmulConj V)

@[simp]
theorem complexWedgeLeft_tmul_tmul (n : ℕ) (c d : ℂ) (u : V) (x : ⋀[ℝ]^n V) :
    complexWedgeLeft n (c ⊗ₜ u) (d ⊗ₜ x) = (c * d) ⊗ₜ ExteriorAlgebra.wedgeLeft u n x := by
  simp [complexWedgeLeft]

@[simp]
theorem complexContraction_tmul_tmul (n : ℕ) (c d : ℂ) (u : V) (y : ⋀[ℝ]^(n + 1) V) :
    complexContraction n (c ⊗ₜ u) (d ⊗ₜ y) =
      (starRingEnd ℂ c * d) ⊗ₜ koszulDifferential (innerₗ V u) n y := by
  simp [complexContraction, innerContractionₗ]

/-- Exterior multiplication by `c ⊗ u` is `c` times the complexification of `u ∧ ·`. -/
theorem complexWedgeLeft_tmul (n : ℕ) (c : ℂ) (u : V) :
    complexWedgeLeft n (c ⊗ₜ u) = c • (ExteriorAlgebra.wedgeLeft u n).baseChange ℂ :=
  TensorProduct.AlgebraTensorModule.ext fun d x ↦ by
    simp [TensorProduct.smul_tmul']

/-- Contraction by `c ⊗ u` is `conj c` times the complexification of `ι_u`. -/
theorem complexContraction_tmul (n : ℕ) (c : ℂ) (u : V) :
    complexContraction n (c ⊗ₜ u) =
      starRingEnd ℂ c • (koszulDifferential (innerₗ V u) n).baseChange ℂ :=
  TensorProduct.AlgebraTensorModule.ext fun d y ↦ by
    simp [TensorProduct.smul_tmul']

/-- Conjugating the coefficients commutes with exterior multiplication:
`conj (θ ∧ x) = conj θ ∧ conj x`. -/
theorem tmulConj_complexWedgeLeft (n : ℕ) (θ : ℂ ⊗[ℝ] V) (x : ℂ ⊗[ℝ] ⋀[ℝ]^n V) :
    tmulConj _ (complexWedgeLeft n θ x) = complexWedgeLeft n (tmulConj V θ) (tmulConj _ x) := by
  induction θ using TensorProduct.inductionOn with
  | add θ θ' h h' => simp [h, h']
  | tmul c u =>
    induction x using TensorProduct.inductionOn with
    | add x x' h h' => simp [h, h']
    | tmul d x => simp

/-- Conjugating the coefficients commutes with contraction:
`conj (i_θ y) = i_{conj θ} (conj y)`. -/
theorem tmulConj_complexContraction (n : ℕ) (θ : ℂ ⊗[ℝ] V) (y : ℂ ⊗[ℝ] ⋀[ℝ]^(n + 1) V) :
    tmulConj _ (complexContraction n θ y) =
      complexContraction n (tmulConj V θ) (tmulConj _ y) := by
  induction θ using TensorProduct.inductionOn with
  | add θ θ' h h' => simp [h, h']
  | tmul c u =>
    induction y using TensorProduct.inductionOn with
    | add y y' h h' => simp [h, h']
    | tmul d y => simp

/-- **The canonical anticommutation relation**: on complexified `(n + 1)`-vectors, exterior
multiplication and contraction anticommute to the Gram product,
`e_θ i_η + i_η e_θ = h(η, θ)`. -/
theorem complexWedgeLeft_comp_complexContraction_add (n : ℕ) (θ η : ℂ ⊗[ℝ] V) :
    complexWedgeLeft n θ ∘ₗ complexContraction n η +
        complexContraction (n + 1) η ∘ₗ complexWedgeLeft (n + 1) θ =
      LinearMap.BilinForm.sesqComplexification (innerₗ V) η θ • LinearMap.id := by
  induction θ using TensorProduct.inductionOn with
  | add θ θ' h h' =>
    simp only [map_add, LinearMap.add_comp, LinearMap.comp_add, add_smul, ← h, ← h']
    abel
  | tmul c u =>
    induction η using TensorProduct.inductionOn with
    | add η η' h h' =>
      simp only [map_add, LinearMap.add_comp, LinearMap.comp_add, LinearMap.add_apply,
        add_smul, ← h, ← h']
      abel
    | tmul d v =>
      -- the complexification of the real Koszul homotopy `ε_u ι_v + ι_v ε_u = ⟪v, u⟫`
      have key := congrArg (LinearMap.baseChange ℂ)
        (wedgeLeft_comp_koszulDifferential_add (innerₗ V v) u n)
      rw [LinearMap.baseChange_add, LinearMap.baseChange_comp, LinearMap.baseChange_comp,
        LinearMap.baseChange_smul, LinearMap.baseChange_id] at key
      simp only [complexWedgeLeft_tmul, complexContraction_tmul, LinearMap.smul_comp,
        LinearMap.comp_smul, smul_smul, LinearMap.BilinForm.sesqComplexification_tmul_tmul,
        innerₗ_apply_apply]
      rw [mul_comm c, ← smul_add, key, innerₗ_apply_apply, ← algebraMap_smul ℂ ⟪v, u⟫,
        smul_smul, Complex.coe_algebraMap]

/-- **The canonical anticommutation relation on scalars**: on complexified `0`-vectors, where
`i_η` vanishes, contraction after exterior multiplication is the Gram product,
`i_η e_θ = h(η, θ)`. -/
theorem complexContraction_comp_complexWedgeLeft_zero (θ η : ℂ ⊗[ℝ] V) :
    complexContraction 0 η ∘ₗ complexWedgeLeft 0 θ =
      LinearMap.BilinForm.sesqComplexification (innerₗ V) η θ • LinearMap.id := by
  induction θ using TensorProduct.inductionOn with
  | add θ θ' h h' => simp only [map_add, LinearMap.comp_add, add_smul, h, h']
  | tmul c u =>
    induction η using TensorProduct.inductionOn with
    | add η η' h h' =>
      simp only [map_add, LinearMap.add_comp, LinearMap.add_apply, add_smul, h, h']
    | tmul d v =>
      have key := congrArg (LinearMap.baseChange ℂ)
        (koszulDifferential_comp_wedgeLeft_zero (innerₗ V v) u)
      rw [LinearMap.baseChange_comp, LinearMap.baseChange_smul, LinearMap.baseChange_id] at key
      simp only [complexWedgeLeft_tmul, complexContraction_tmul, LinearMap.smul_comp,
        LinearMap.comp_smul, smul_smul, LinearMap.BilinForm.sesqComplexification_tmul_tmul]
      rw [key, innerₗ_apply_apply, ← algebraMap_smul ℂ ⟪v, u⟫, smul_smul,
        Complex.coe_algebraMap, mul_comm c]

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
      simp [lieMap_wedgeLeft, TensorProduct.tmul_add]

/-- Exterior multiplication by a vector of type `(1,0)`, an `I`-eigenvector of the
complexification of `f`, sends the vectors of type `(p,q)` (`exteriorPower.typeSubmodule`) to
vectors of type `(p + 1, q)`. -/
theorem complexWedgeLeft_mem_typeSubmodule_add_one_left {f : Module.End ℝ V} {n p q : ℕ}
    {θ : ℂ ⊗[ℝ] V} (hθ : θ ∈ Module.End.eigenspace (f.baseChange ℂ) Complex.I)
    {x : ℂ ⊗[ℝ] ⋀[ℝ]^n V} (hx : x ∈ typeSubmodule n f p q) :
    complexWedgeLeft n θ x ∈ typeSubmodule (n + 1) f (p + 1) q := by
  by_cases h : p + q = n
  · rw [mem_typeSubmodule (by omega), lieMap_baseChange_complexWedgeLeft,
      Module.End.mem_eigenspace_iff.1 hθ, (mem_typeSubmodule h).1 hx, map_smul,
      LinearMap.smul_apply, map_smul, ← add_smul]
    congr 1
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
  · rw [mem_typeSubmodule (by omega), lieMap_baseChange_complexWedgeLeft,
      Module.End.mem_eigenspace_iff.1 hθ, (mem_typeSubmodule h).1 hx, map_smul,
      LinearMap.smul_apply, map_smul, ← add_smul]
    congr 1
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
      have hneg : koszulDifferential (-innerₗ V (f u)) n y =
          -koszulDifferential (innerₗ V (f u)) n y :=
        Subtype.ext <| by simp
      simp [lieMap_koszulDifferential, hφ, hneg, TensorProduct.tmul_add,
        sub_eq_add_neg]

/-- Contraction by a vector of type `(1,0)`, an `I`-eigenvector of the complexification of a
skew-adjoint `f`, sends the vectors of type `(p + 1, q)` (`exteriorPower.typeSubmodule`) to
vectors of type `(p, q)`. -/
theorem complexContraction_mem_typeSubmodule_of_add_one_left {f : V →ₗ[ℝ] V}
    (hf : ∀ v w, ⟪f v, w⟫ = -⟪v, f w⟫) {n p q : ℕ} {θ : ℂ ⊗[ℝ] V}
    (hθ : θ ∈ Module.End.eigenspace (f.baseChange ℂ) Complex.I)
    {y : ℂ ⊗[ℝ] ⋀[ℝ]^(n + 1) V} (hy : y ∈ typeSubmodule (n + 1) f (p + 1) q) :
    complexContraction n θ y ∈ typeSubmodule n f p q := by
  by_cases h : p + q = n
  · rw [mem_typeSubmodule h, lieMap_baseChange_complexContraction hf,
      Module.End.mem_eigenspace_iff.1 hθ, (mem_typeSubmodule (by omega)).1 hy, map_smul,
      map_smulₛₗ, LinearMap.smul_apply, ← add_smul]
    congr 1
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
  · rw [mem_typeSubmodule h, lieMap_baseChange_complexContraction hf,
      Module.End.mem_eigenspace_iff.1 hθ, (mem_typeSubmodule (by omega)).1 hy, map_smul,
      map_smulₛₗ, LinearMap.smul_apply, ← add_smul]
    congr 1
    simp only [map_neg, Complex.conj_I, neg_neg]
    push_cast
    ring
  · rw [typeSubmodule_eq_bot (by omega), Submodule.mem_bot] at hy
    simp [hy]


end General

section FiniteDimensional

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- **Contraction is the Gram adjoint of exterior multiplication**: for the Hermitian Gram
products `h` of the complexified exterior powers, `h(θ ∧ x, y) = h(x, i_θ y)`. -/
theorem sesqComplexification_complexWedgeLeft (n : ℕ) (θ : ℂ ⊗[ℝ] V)
    (x : ℂ ⊗[ℝ] ⋀[ℝ]^n V) (y : ℂ ⊗[ℝ] ⋀[ℝ]^(n + 1) V) :
    LinearMap.BilinForm.sesqComplexification (innerₗ (⋀[ℝ]^(n + 1) V))
        (complexWedgeLeft n θ x) y =
      LinearMap.BilinForm.sesqComplexification (innerₗ (⋀[ℝ]^n V)) x
        (complexContraction n θ y) := by
  induction θ using TensorProduct.inductionOn with
  | add θ θ' h h' => simp [h, h']
  | tmul c u =>
    induction x using TensorProduct.inductionOn with
    | add x x' h h' => simp [h, h']
    | tmul d x =>
      induction y using TensorProduct.inductionOn with
      | add y y' h h' => rw [map_add, map_add, map_add, h, h']
      | tmul f y =>
        simp only [complexWedgeLeft_tmul_tmul, complexContraction_tmul_tmul,
          LinearMap.BilinForm.sesqComplexification_tmul_tmul, innerₗ_apply_apply,
          inner_wedgeLeft_eq_inner_koszulDifferential, map_mul]
        ring

end FiniteDimensional

namespace AlmostComplexStructure

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (J : AlmostComplexStructure V)

/-- For an orthogonal complex structure `J`, the `(1,0)`-part `v^(1,0) = (v - i J v) / 2` of a
real vector has Gram norm `‖v^(1,0)‖² = ‖v‖² / 2`. -/
theorem sesqComplexification_holomorphicPart_self (hJ : ∀ v w, ⟪J v, w⟫ = -⟪v, J w⟫) (v : V) :
    LinearMap.BilinForm.sesqComplexification (innerₗ V) (J.holomorphicPart v)
        (J.holomorphicPart v) =
      ((‖v‖ ^ 2 / 2 : ℝ) : ℂ) := by
  have hx : J.holomorphicPart v = (2 : ℂ)⁻¹ • ((1 : ℂ) ⊗ₜ v + Complex.I ⊗ₜ (-J v)) := by
    rw [holomorphicPart_apply, TensorProduct.tmul_neg, TensorProduct.smul_tmul', smul_eq_mul,
      mul_one, sub_eq_add_neg]
  have hJJ : ⟪J v, J v⟫ = ⟪v, v⟫ := by rw [hJ, J.apply_apply, inner_neg_right, neg_neg]
  rw [hx, LinearMap.map_smulₛₗ₂, map_smul,
    LinearMap.BilinForm.sesqComplexification_one_tmul_add_I_tmul_self isSymm_innerₗ]
  simp only [innerₗ_apply_apply, inner_neg_neg, hJJ, real_inner_self_eq_norm_sq, smul_eq_mul,
    map_inv₀, map_ofNat]
  push_cast
  ring

/-- For an orthogonal complex structure `J`, the `(0,1)`-part `v^(0,1) = (v + i J v) / 2` of a
real vector has Gram norm `‖v^(0,1)‖² = ‖v‖² / 2`. -/
theorem sesqComplexification_antiholomorphicPart_self (hJ : ∀ v w, ⟪J v, w⟫ = -⟪v, J w⟫)
    (v : V) :
    LinearMap.BilinForm.sesqComplexification (innerₗ V) (J.antiholomorphicPart v)
        (J.antiholomorphicPart v) =
      ((‖v‖ ^ 2 / 2 : ℝ) : ℂ) := by
  have hx : J.antiholomorphicPart v = (2 : ℂ)⁻¹ • ((1 : ℂ) ⊗ₜ v + Complex.I ⊗ₜ J v) := by
    rw [antiholomorphicPart_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  have hJJ : ⟪J v, J v⟫ = ⟪v, v⟫ := by rw [hJ, J.apply_apply, inner_neg_right, neg_neg]
  rw [hx, LinearMap.map_smulₛₗ₂, map_smul,
    LinearMap.BilinForm.sesqComplexification_one_tmul_add_I_tmul_self isSymm_innerₗ]
  simp only [innerₗ_apply_apply, hJJ, real_inner_self_eq_norm_sq, smul_eq_mul, map_inv₀,
    map_ofNat]
  push_cast
  ring

/-- **The symbol of the Dolbeault Laplacian.** For an orthogonal complex structure `J` and a real
vector `v`, exterior multiplication and contraction by the `(1,0)`-part `v^(1,0)` anticommute to
`‖v‖² / 2` on complexified `(n + 1)`-vectors. Read through the metric identification of vectors
with forms, `v^(1,0)` represents the `(0,1)`-part of the covector `ξ = ⟪v, ·⟫`, and this is
`σ(Δ_∂bar)(ξ) = ½ |ξ|² Id`. -/
theorem complexWedgeLeft_comp_complexContraction_add_holomorphicPart
    (hJ : ∀ v w, ⟪J v, w⟫ = -⟪v, J w⟫) (n : ℕ) (v : V) :
    complexWedgeLeft n (J.holomorphicPart v) ∘ₗ complexContraction n (J.holomorphicPart v) +
        complexContraction (n + 1) (J.holomorphicPart v) ∘ₗ
          complexWedgeLeft (n + 1) (J.holomorphicPart v) =
      ((‖v‖ ^ 2 / 2 : ℝ) : ℂ) • LinearMap.id := by
  rw [complexWedgeLeft_comp_complexContraction_add,
    J.sesqComplexification_holomorphicPart_self hJ]

/-- **The symbol of the Dolbeault Laplacian on scalars**: for an orthogonal complex structure `J`
and a real vector `v`, `i_{v^(1,0)} e_{v^(1,0)} = ‖v‖² / 2` on complexified `0`-vectors. -/
theorem complexContraction_comp_complexWedgeLeft_zero_holomorphicPart
    (hJ : ∀ v w, ⟪J v, w⟫ = -⟪v, J w⟫) (v : V) :
    complexContraction 0 (J.holomorphicPart v) ∘ₗ complexWedgeLeft 0 (J.holomorphicPart v) =
      ((‖v‖ ^ 2 / 2 : ℝ) : ℂ) • LinearMap.id := by
  rw [complexContraction_comp_complexWedgeLeft_zero,
    J.sesqComplexification_holomorphicPart_self hJ]

/-- **The symbol of the conjugate Dolbeault Laplacian.** For an orthogonal complex structure `J`
and a real vector `v`, exterior multiplication and contraction by the `(0,1)`-part `v^(0,1)`
anticommute to `‖v‖² / 2` on complexified `(n + 1)`-vectors: this is `σ(Δ_∂)(ξ) = ½ |ξ|² Id` for
`ξ = ⟪v, ·⟫`. -/
theorem complexWedgeLeft_comp_complexContraction_add_antiholomorphicPart
    (hJ : ∀ v w, ⟪J v, w⟫ = -⟪v, J w⟫) (n : ℕ) (v : V) :
    complexWedgeLeft n (J.antiholomorphicPart v) ∘ₗ
          complexContraction n (J.antiholomorphicPart v) +
        complexContraction (n + 1) (J.antiholomorphicPart v) ∘ₗ
          complexWedgeLeft (n + 1) (J.antiholomorphicPart v) =
      ((‖v‖ ^ 2 / 2 : ℝ) : ℂ) • LinearMap.id := by
  rw [complexWedgeLeft_comp_complexContraction_add,
    J.sesqComplexification_antiholomorphicPart_self hJ]

/-- **The symbol of the conjugate Dolbeault Laplacian on scalars**: for an orthogonal complex
structure `J` and a real vector `v`, `i_{v^(0,1)} e_{v^(0,1)} = ‖v‖² / 2` on complexified
`0`-vectors. -/
theorem complexContraction_comp_complexWedgeLeft_zero_antiholomorphicPart
    (hJ : ∀ v w, ⟪J v, w⟫ = -⟪v, J w⟫) (v : V) :
    complexContraction 0 (J.antiholomorphicPart v) ∘ₗ
        complexWedgeLeft 0 (J.antiholomorphicPart v) =
      ((‖v‖ ^ 2 / 2 : ℝ) : ℂ) • LinearMap.id := by
  rw [complexContraction_comp_complexWedgeLeft_zero,
    J.sesqComplexification_antiholomorphicPart_self hJ]

end AlmostComplexStructure

end TauCeti
