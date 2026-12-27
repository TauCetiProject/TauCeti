/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.HodgeStar.Contraction
public import TauCeti.Geometry.Symplectic.Complex.HermitianForm

/-!
# Wedge and contraction by complex vectors

Let `V` be a real inner product space. On the complexified exterior powers `ℂ ⊗[ℝ] ⋀ᵏ V`, with
the Hermitian Gram metric `h = LinearMap.BilinForm.sesqComplexification (innerₗ (⋀ᵏ V))`,
conjugate-linear in the first slot, a complex vector `θ ∈ ℂ ⊗[ℝ] V` acts by

* exterior multiplication `e_θ x = θ ∧ x` (`TauCeti.complexWedgeLeft`), complex-linear in `θ`;
* contraction `i_θ` (`TauCeti.complexContraction`), conjugate-linear in `θ`: for `θ = c ⊗ u`
  it is `conj c` times the complexification of the contraction by `⟪u, ·⟫`.

The contraction is the Hermitian adjoint of the wedge, `h (e_θ x, y) = h (x, i_θ y)`
(`TauCeti.sesqComplexification_complexWedgeLeft`), and the two anticommute to the Gram product:

`e_θ i_η + i_η e_θ = h (η, θ) Id`

(`TauCeti.complexWedgeLeft_comp_complexContraction_add`, and
`TauCeti.complexContraction_comp_complexWedgeLeft_zero` in degree `0`, where `i_η e_θ` alone
is `h (η, θ)`). This is the complexification of the real identity `ε_u ι_w + ι_w ε_u = ⟪w, u⟫`
(`TauCeti.wedgeLeft_comp_koszulDifferential_add` with `TauCeti.adjoint_wedgeLeft`).

For an orthogonal almost complex structure `J`, a real vector `v` splits as
`1 ⊗ v = v^(1,0) + v^(0,1)` (`TauCeti.AlmostComplexStructure.holomorphicPart`,
`TauCeti.AlmostComplexStructure.antiholomorphicPart`). The two parts are `h`-orthogonal and each
has `h (v^(0,1), v^(0,1)) = h (v^(1,0), v^(1,0)) = ‖v‖² / 2`
(`sesqComplexification_innerₗ_antiholomorphicPart_self` and
`sesqComplexification_innerₗ_holomorphicPart_self`, in the namespace
`TauCeti.AlmostComplexStructure`). So the anticommutators of wedge and contraction by parts of the
same type are Gram products, the mixed ones vanish, and

`e_θ i_θ + i_θ e_θ = (‖v‖² / 2) Id` for `θ = v^(0,1)` and for `θ = v^(1,0)`

(`complexWedgeLeft_comp_complexContraction_add_antiholomorphicPart_self` and
`complexWedgeLeft_comp_complexContraction_add_holomorphicPart_self`, in the namespace
`TauCeti.AlmostComplexStructure`, with the degree-`0` forms
`complexContraction_comp_complexWedgeLeft_zero_antiholomorphicPart_self` and
`complexContraction_comp_complexWedgeLeft_zero_holomorphicPart_self`).
More generally, eigenvectors of the complexification of a skew-adjoint endomorphism `f` for
eigenvalues `z`, `w` with `conj z + w ≠ 0` are Gram orthogonal, so the corresponding
wedge-contraction anticommutator vanishes
(`TauCeti.complexWedgeLeft_comp_complexContraction_add_eq_zero`).
On forms, read through the metric, the principal symbols of `∂bar` and of its formal adjoint at a
real covector `ξ` are, up to the factors `i` and `-i`, wedge and contraction by a part of type
`(0,1)` or `(1,0)` of `ξ`, so this is the pointwise identity behind the principal symbol
`σ(Δ_∂bar)(ξ) = ½ |ξ|² Id` of the Dolbeault Laplacian, one half of that of the Hodge Laplacian.

## Main definitions

* `TauCeti.complexWedgeLeft n θ`: exterior multiplication `ℂ ⊗ ⋀ⁿ V → ℂ ⊗ ⋀ⁿ⁺¹ V` by `θ`.
* `TauCeti.complexContraction n θ`: its Hermitian adjoint `ℂ ⊗ ⋀ⁿ⁺¹ V → ℂ ⊗ ⋀ⁿ V`.

## Main results

* `TauCeti.sesqComplexification_complexWedgeLeft`: `h (e_θ x, y) = h (x, i_θ y)`.
* `TauCeti.tmulConj_complexWedgeLeft`, `TauCeti.tmulConj_complexContraction`: conjugating the
  coefficients conjugates `θ` in both operations.
* `TauCeti.complexWedgeLeft_comp_complexContraction_add`: `e_θ i_η + i_η e_θ = h (η, θ) Id`.
* `complexWedgeLeft_comp_complexContraction_add_antiholomorphicPart`,
  `complexWedgeLeft_comp_complexContraction_add_holomorphicPart`, in the namespace
  `TauCeti.AlmostComplexStructure`: the anticommutators for parts of the same type, with the
  `_self` forms `e_θ i_θ + i_θ e_θ = (‖v‖² / 2) Id`.
* `complexWedgeLeft_comp_complexContraction_add_holomorphicPart_antiholomorphicPart`,
  `complexWedgeLeft_comp_complexContraction_add_antiholomorphicPart_holomorphicPart`, in the
  namespace `TauCeti.AlmostComplexStructure`: the anticommutators for parts of different types
  vanish.
* `TauCeti.complexWedgeLeft_comp_complexContraction_add_eq_zero`: the anticommutator of wedge and
  contraction by eigenvectors of a skew-adjoint endomorphism with eigenvalues `w`, `z` such that
  `conj z + w ≠ 0` vanishes.

## References

* J.-P. Demailly, *Complex Analytic and Differential Geometry*, Chapter VI, §5 and §7 (the
  Hermitian adjoints of `∂bar` and the principal part of the Dolbeault Laplacian).
* F. W. Warner, *Foundations of Differentiable Manifolds and Lie Groups*, §6.1 (wedge and
  contraction on the exterior algebra of an inner product space).
-/

public section

noncomputable section

open Module
open scoped TensorProduct RealInnerProductSpace

namespace TauCeti

/-! ### Wedge by a complex vector -/

section Wedge

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- **Exterior multiplication by a complex vector** `e_θ x = θ ∧ x`, from `ℂ ⊗[ℝ] ⋀ⁿ V` to
`ℂ ⊗[ℝ] ⋀ⁿ⁺¹ V`, complex-linear in `θ ∈ ℂ ⊗[ℝ] V`: on `θ = c ⊗ u` it is `c` times the
complexification of `x ↦ u ∧ x` (`TauCeti.complexWedgeLeft_tmul`). -/
def complexWedgeLeft (n : ℕ) :
    ℂ ⊗[ℝ] V →ₗ[ℂ] ℂ ⊗[ℝ] ⋀[ℝ]^n V →ₗ[ℂ] ℂ ⊗[ℝ] ⋀[ℝ]^(n + 1) V :=
  TensorProduct.AlgebraTensorModule.lift <| LinearMap.toSpanSingleton ℂ _ <|
    LinearMap.baseChangeHom ℝ ℂ _ _ ∘ₗ ExteriorAlgebra.wedgeLeftₗ ℝ V n

/-- Wedge with `c ⊗ u` is `c` times the complexification of `x ↦ u ∧ x`. -/
@[simp]
theorem complexWedgeLeft_tmul (n : ℕ) (c : ℂ) (u : V) :
    complexWedgeLeft n (c ⊗ₜ u) = c • (ExteriorAlgebra.wedgeLeft u n).baseChange ℂ := by
  simp [complexWedgeLeft]

end Wedge

/-! ### Contraction by a complex vector -/

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Contraction by the complex-bilinear extension of the inner product: `c ⊗ u` acts as `c`
times the complexification of the contraction by `⟪u, ·⟫`. -/
private def complexKoszulDifferential (n : ℕ) :
    ℂ ⊗[ℝ] V →ₗ[ℂ] ℂ ⊗[ℝ] ⋀[ℝ]^(n + 1) V →ₗ[ℂ] ℂ ⊗[ℝ] ⋀[ℝ]^n V :=
  TensorProduct.AlgebraTensorModule.lift <| LinearMap.toSpanSingleton ℂ _ <|
    LinearMap.baseChangeHom ℝ ℂ _ _ ∘ₗ koszulDifferentialₗ ℝ V n ∘ₗ innerₗ V

/-- **Contraction by a complex vector** `i_θ`, from `ℂ ⊗[ℝ] ⋀ⁿ⁺¹ V` to `ℂ ⊗[ℝ] ⋀ⁿ V`,
conjugate-linear in `θ ∈ ℂ ⊗[ℝ] V`: on `θ = c ⊗ u` it is `conj c` times the complexification
of the contraction by `⟪u, ·⟫` (`TauCeti.complexContraction_tmul`). It is the adjoint of
`TauCeti.complexWedgeLeft n θ` for the Hermitian Gram metrics
(`TauCeti.sesqComplexification_complexWedgeLeft`). -/
def complexContraction (n : ℕ) :
    ℂ ⊗[ℝ] V →ₗ⋆[ℂ] ℂ ⊗[ℝ] ⋀[ℝ]^(n + 1) V →ₗ[ℂ] ℂ ⊗[ℝ] ⋀[ℝ]^n V :=
  (complexKoszulDifferential n).comp (tmulConj V)

/-- Contraction by `c ⊗ u` is `conj c` times the complexification of the contraction by
`⟪u, ·⟫`. -/
@[simp]
theorem complexContraction_tmul (n : ℕ) (c : ℂ) (u : V) :
    complexContraction n (c ⊗ₜ u) =
      starRingEnd ℂ c • (koszulDifferential (innerₗ V u) n).baseChange ℂ := by
  simp [complexContraction, complexKoszulDifferential, tmulConj_tmul]

/-- Conjugating the coefficients commutes with exterior multiplication:
`conj (θ ∧ x) = conj θ ∧ conj x`. -/
@[simp]
theorem tmulConj_complexWedgeLeft (n : ℕ) (θ : ℂ ⊗[ℝ] V) (x : ℂ ⊗[ℝ] ⋀[ℝ]^n V) :
    tmulConj _ (complexWedgeLeft n θ x) = complexWedgeLeft n (tmulConj V θ) (tmulConj _ x) := by
  induction θ using TensorProduct.inductionOn with
  | add θ θ' h h' => simp [h, h']
  | tmul c u => simp

/-- Conjugating the coefficients commutes with contraction:
`conj (i_θ y) = i_{conj θ} (conj y)`. -/
@[simp]
theorem tmulConj_complexContraction (n : ℕ) (θ : ℂ ⊗[ℝ] V) (y : ℂ ⊗[ℝ] ⋀[ℝ]^(n + 1) V) :
    tmulConj _ (complexContraction n θ y) =
      complexContraction n (tmulConj V θ) (tmulConj _ y) := by
  induction θ using TensorProduct.inductionOn with
  | add θ θ' h h' => simp [h, h']
  | tmul c u => simp

/-- **Contraction is adjoint to wedge** for the Hermitian Gram metrics:
`h (θ ∧ x, y) = h (x, i_θ y)` for `x ∈ ℂ ⊗[ℝ] ⋀ⁿ V` and `y ∈ ℂ ⊗[ℝ] ⋀ⁿ⁺¹ V`. -/
theorem sesqComplexification_complexWedgeLeft [FiniteDimensional ℝ V] (n : ℕ) (θ : ℂ ⊗[ℝ] V)
    (x : ℂ ⊗[ℝ] ⋀[ℝ]^n V) (y : ℂ ⊗[ℝ] ⋀[ℝ]^(n + 1) V) :
    LinearMap.BilinForm.sesqComplexification (innerₗ (⋀[ℝ]^(n + 1) V))
        (complexWedgeLeft n θ x) y =
      LinearMap.BilinForm.sesqComplexification (innerₗ (⋀[ℝ]^n V)) x
        (complexContraction n θ y) := by
  induction θ using TensorProduct.inductionOn with
  | add θ θ' h h' => simp only [map_add, LinearMap.add_apply, h, h']
  | tmul c u =>
    induction x using TensorProduct.inductionOn with
    | add x x' h h' => simp only [map_add, LinearMap.add_apply, h, h']
    | tmul d x =>
      induction y using TensorProduct.inductionOn with
      | add y y' h h' => simp only [map_add, h, h']
      | tmul e y =>
        simp only [complexWedgeLeft_tmul, complexContraction_tmul, LinearMap.smul_apply,
          LinearMap.baseChange_tmul, TensorProduct.smul_tmul', smul_eq_mul,
          LinearMap.BilinForm.sesqComplexification_tmul_tmul, innerₗ_apply_apply,
          inner_wedgeLeft_eq_inner_koszulDifferential, map_mul]
        ring

/-- **Wedge and contraction anticommute to the Gram product**: on `ℂ ⊗[ℝ] ⋀ⁿ⁺¹ V`,
`e_θ i_η + i_η e_θ = h (η, θ) Id`, where `e_θ` is exterior multiplication by `θ`, `i_η` the
contraction by `η` and `h` the Hermitian Gram metric of `V`. -/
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
      simp only [map_add, LinearMap.add_comp, LinearMap.comp_add, LinearMap.add_apply, add_smul,
        ← h, ← h']
      abel
    | tmul d w =>
      -- the complexification of the real identity `ε_u ι_w + ι_w ε_u = ⟪w, u⟫`
      have key := congrArg (LinearMap.baseChange ℂ)
        (wedgeLeft_comp_koszulDifferential_add (innerₗ V w) u n)
      simp only [LinearMap.baseChange_add, LinearMap.baseChange_comp, LinearMap.baseChange_smul,
        LinearMap.baseChange_id, innerₗ_apply_apply] at key
      simp only [complexWedgeLeft_tmul, complexContraction_tmul, LinearMap.smul_comp,
        LinearMap.comp_smul, LinearMap.BilinForm.sesqComplexification_tmul_tmul,
        innerₗ_apply_apply, smul_smul]
      rw [mul_comm c, ← smul_add, key]
      module

/-- In degree `0`, contracting after wedging is multiplication by the Gram product:
`i_η e_θ = h (η, θ) Id` on `ℂ ⊗[ℝ] ⋀⁰ V`. -/
theorem complexContraction_comp_complexWedgeLeft_zero (θ η : ℂ ⊗[ℝ] V) :
    complexContraction 0 η ∘ₗ complexWedgeLeft 0 θ =
      LinearMap.BilinForm.sesqComplexification (innerₗ V) η θ • LinearMap.id := by
  induction θ using TensorProduct.inductionOn with
  | add θ θ' h h' => simp only [map_add, LinearMap.comp_add, add_smul, h, h']
  | tmul c u =>
    induction η using TensorProduct.inductionOn with
    | add η η' h h' =>
      simp only [map_add, LinearMap.add_comp, LinearMap.add_apply, add_smul, h, h']
    | tmul d w =>
      have key := congrArg (LinearMap.baseChange ℂ)
        (koszulDifferential_comp_wedgeLeft_zero (innerₗ V w) u)
      simp only [LinearMap.baseChange_comp, LinearMap.baseChange_smul, LinearMap.baseChange_id,
        innerₗ_apply_apply] at key
      simp only [complexWedgeLeft_tmul, complexContraction_tmul, LinearMap.smul_comp,
        LinearMap.comp_smul, key, LinearMap.BilinForm.sesqComplexification_tmul_tmul,
        innerₗ_apply_apply]
      module

/-! ### Parts of type `(1,0)` and `(0,1)` -/

namespace AlmostComplexStructure

variable (J : AlmostComplexStructure V)

/-- For an orthogonal almost complex structure `J`, the Hermitian Gram square of the
`(0,1)`-part `v^(0,1)` of a real vector `v` is `‖v‖² / 2`. -/
theorem sesqComplexification_innerₗ_antiholomorphicPart_self
    (hJ : ∀ v w, ⟪J v, J w⟫ = ⟪v, w⟫) (v : V) :
    LinearMap.BilinForm.sesqComplexification (innerₗ V) (J.antiholomorphicPart v)
        (J.antiholomorphicPart v) = ((‖v‖ ^ 2 / 2 : ℝ) : ℂ) := by
  rw [J.sesqComplexification_antiholomorphicPart_self ⟨fun v w ↦ real_inner_comm w v⟩
      (g := innerₗ V) hJ, innerₗ_apply_apply, real_inner_self_eq_norm_sq]
  push_cast
  ring

/-- For an orthogonal almost complex structure `J`, the Hermitian Gram square of the
`(1,0)`-part `v^(1,0)` of a real vector `v` is `‖v‖² / 2`. -/
theorem sesqComplexification_innerₗ_holomorphicPart_self
    (hJ : ∀ v w, ⟪J v, J w⟫ = ⟪v, w⟫) (v : V) :
    LinearMap.BilinForm.sesqComplexification (innerₗ V) (J.holomorphicPart v)
        (J.holomorphicPart v) = ((‖v‖ ^ 2 / 2 : ℝ) : ℂ) := by
  rw [J.sesqComplexification_holomorphicPart_self ⟨fun v w ↦ real_inner_comm w v⟩
      (g := innerₗ V) hJ, innerₗ_apply_apply, real_inner_self_eq_norm_sq]
  push_cast
  ring

/-- **The anticommutator for `(0,1)`-parts**: for an orthogonal almost complex structure `J` and
real vectors `v`, `w`, wedge with `v^(0,1)` and contraction by `w^(0,1)` anticommute to
`h (w^(0,1), v^(0,1)) = (⟪w, v⟫ + i ⟪w, J v⟫) / 2`. -/
theorem complexWedgeLeft_comp_complexContraction_add_antiholomorphicPart
    (hJ : ∀ v w, ⟪J v, J w⟫ = ⟪v, w⟫) (n : ℕ) (v w : V) :
    complexWedgeLeft n (J.antiholomorphicPart v) ∘ₗ
          complexContraction n (J.antiholomorphicPart w) +
        complexContraction (n + 1) (J.antiholomorphicPart w) ∘ₗ
          complexWedgeLeft (n + 1) (J.antiholomorphicPart v) =
      (2⁻¹ * ((⟪w, v⟫ : ℂ) + Complex.I * (⟪w, J v⟫ : ℂ))) • LinearMap.id := by
  rw [complexWedgeLeft_comp_complexContraction_add,
    J.sesqComplexification_antiholomorphicPart_antiholomorphicPart (g := innerₗ V) hJ,
    innerₗ_apply_apply, innerₗ_apply_apply]

/-- **The anticommutator for `(1,0)`-parts**: for an orthogonal almost complex structure `J` and
real vectors `v`, `w`, wedge with `v^(1,0)` and contraction by `w^(1,0)` anticommute to
`h (w^(1,0), v^(1,0)) = (⟪w, v⟫ - i ⟪w, J v⟫) / 2`. -/
theorem complexWedgeLeft_comp_complexContraction_add_holomorphicPart
    (hJ : ∀ v w, ⟪J v, J w⟫ = ⟪v, w⟫) (n : ℕ) (v w : V) :
    complexWedgeLeft n (J.holomorphicPart v) ∘ₗ complexContraction n (J.holomorphicPart w) +
        complexContraction (n + 1) (J.holomorphicPart w) ∘ₗ
          complexWedgeLeft (n + 1) (J.holomorphicPart v) =
      (2⁻¹ * ((⟪w, v⟫ : ℂ) - Complex.I * (⟪w, J v⟫ : ℂ))) • LinearMap.id := by
  rw [complexWedgeLeft_comp_complexContraction_add,
    J.sesqComplexification_holomorphicPart_holomorphicPart (g := innerₗ V) hJ,
    innerₗ_apply_apply, innerₗ_apply_apply]

/-- **The pointwise Dolbeault symbol identity**: for an orthogonal almost complex structure `J`
and a real vector `v`, wedge and contraction by the `(0,1)`-part `v^(0,1)` anticommute to
`‖v‖² / 2`. -/
theorem complexWedgeLeft_comp_complexContraction_add_antiholomorphicPart_self
    (hJ : ∀ v w, ⟪J v, J w⟫ = ⟪v, w⟫) (n : ℕ) (v : V) :
    complexWedgeLeft n (J.antiholomorphicPart v) ∘ₗ
          complexContraction n (J.antiholomorphicPart v) +
        complexContraction (n + 1) (J.antiholomorphicPart v) ∘ₗ
          complexWedgeLeft (n + 1) (J.antiholomorphicPart v) =
      (‖v‖ ^ 2 / 2 : ℝ) • LinearMap.id := by
  rw [complexWedgeLeft_comp_complexContraction_add,
    J.sesqComplexification_innerₗ_antiholomorphicPart_self hJ]
  module

/-- For an orthogonal almost complex structure `J` and a real vector `v`, wedge and contraction by
the `(1,0)`-part `v^(1,0)` anticommute to `‖v‖² / 2`. -/
theorem complexWedgeLeft_comp_complexContraction_add_holomorphicPart_self
    (hJ : ∀ v w, ⟪J v, J w⟫ = ⟪v, w⟫) (n : ℕ) (v : V) :
    complexWedgeLeft n (J.holomorphicPart v) ∘ₗ complexContraction n (J.holomorphicPart v) +
        complexContraction (n + 1) (J.holomorphicPart v) ∘ₗ
          complexWedgeLeft (n + 1) (J.holomorphicPart v) =
      (‖v‖ ^ 2 / 2 : ℝ) • LinearMap.id := by
  rw [complexWedgeLeft_comp_complexContraction_add,
    J.sesqComplexification_innerₗ_holomorphicPart_self hJ]
  module

/-- In degree `0`, contraction after wedge by the `(0,1)`-part `v^(0,1)` of a real vector `v` is
multiplication by `‖v‖² / 2`, for an orthogonal almost complex structure `J`. -/
theorem complexContraction_comp_complexWedgeLeft_zero_antiholomorphicPart_self
    (hJ : ∀ v w, ⟪J v, J w⟫ = ⟪v, w⟫) (v : V) :
    complexContraction 0 (J.antiholomorphicPart v) ∘ₗ
        complexWedgeLeft 0 (J.antiholomorphicPart v) =
      (‖v‖ ^ 2 / 2 : ℝ) • LinearMap.id := by
  rw [complexContraction_comp_complexWedgeLeft_zero,
    J.sesqComplexification_innerₗ_antiholomorphicPart_self hJ]
  module

/-- In degree `0`, contraction after wedge by the `(1,0)`-part `v^(1,0)` of a real vector `v` is
multiplication by `‖v‖² / 2`, for an orthogonal almost complex structure `J`. -/
theorem complexContraction_comp_complexWedgeLeft_zero_holomorphicPart_self
    (hJ : ∀ v w, ⟪J v, J w⟫ = ⟪v, w⟫) (v : V) :
    complexContraction 0 (J.holomorphicPart v) ∘ₗ complexWedgeLeft 0 (J.holomorphicPart v) =
      (‖v‖ ^ 2 / 2 : ℝ) • LinearMap.id := by
  rw [complexContraction_comp_complexWedgeLeft_zero,
    J.sesqComplexification_innerₗ_holomorphicPart_self hJ]
  module

/-- **Mixed anticommutators vanish**: for an orthogonal almost complex structure `J`, wedge with a
`(1,0)`-part and contraction by a `(0,1)`-part anticommute. -/
theorem complexWedgeLeft_comp_complexContraction_add_holomorphicPart_antiholomorphicPart
    (hJ : ∀ v w, ⟪J v, J w⟫ = ⟪v, w⟫) (n : ℕ) (v w : V) :
    complexWedgeLeft n (J.holomorphicPart v) ∘ₗ complexContraction n (J.antiholomorphicPart w) +
        complexContraction (n + 1) (J.antiholomorphicPart w) ∘ₗ
          complexWedgeLeft (n + 1) (J.holomorphicPart v) = 0 := by
  rw [complexWedgeLeft_comp_complexContraction_add,
    J.sesqComplexification_antiholomorphicPart_holomorphicPart (g := innerₗ V) hJ, zero_smul]

/-- **Mixed anticommutators vanish**: for an orthogonal almost complex structure `J`, wedge with a
`(0,1)`-part and contraction by a `(1,0)`-part anticommute. -/
theorem complexWedgeLeft_comp_complexContraction_add_antiholomorphicPart_holomorphicPart
    (hJ : ∀ v w, ⟪J v, J w⟫ = ⟪v, w⟫) (n : ℕ) (v w : V) :
    complexWedgeLeft n (J.antiholomorphicPart v) ∘ₗ complexContraction n (J.holomorphicPart w) +
        complexContraction (n + 1) (J.holomorphicPart w) ∘ₗ
          complexWedgeLeft (n + 1) (J.antiholomorphicPart v) = 0 := by
  rw [complexWedgeLeft_comp_complexContraction_add,
    J.sesqComplexification_holomorphicPart_antiholomorphicPart (g := innerₗ V) hJ, zero_smul]

end AlmostComplexStructure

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

end TauCeti
