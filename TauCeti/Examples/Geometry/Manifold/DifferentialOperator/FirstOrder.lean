/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Symbol.Differential
public import TauCeti.Geometry.Manifold.DifferentialOperator.FirstOrder
import TauCeti.RingTheory.Derivation.Lie

/-!
# Checks for derivations, vector fields and first-order operators on the line

On the real line `ℝ`, with coordinate `x` and the derivation `∂ = d/dx` of `C^∞(ℝ)`, this file
computes small examples of the dictionary between derivations and vector fields
(`TauCeti.derivationEquivSmoothVectorField`), of its complexification
(`TauCeti.complexDerivationEquivComplexifiedVectorField`), and of the splitting of a first-order
operator into a vector field and its value on `1`
(`TauCeti.firstOrderOperatorsEquivSmoothVectorFieldProd`). Each pins down a convention or
separates two notions that are easy to conflate.

* **Inverse evaluation.** For `δ = ∂` and `f = x²`, both `(δ f)(3)` and `df₃(X₃)`, with `X` the
  vector field of `δ`, equal `6`.
* **Multiplying by a function.** The derivation `(2 + x) ∂` has vector field `5 ∂` at `x = 3`, and
  its value on `x²` there is `30 = 5 · 6`.
* **The bracket.** For `X = x ∂` and `Y = ∂`, the commutator is `⁅X, Y⁆ = -∂`, both as derivations
  and as the Lie bracket of vector fields; on the function `x` it gives `-1`, and the reversed
  bracket gives `+1`.
* **Complex derivations.** The complex derivation corresponding to `1 ⊗ ∂ + i ⊗ 2∂` acts on
  `u + i v` by `X u - Y v + i (Y u + X v)`; on `x² + i x` at `x = 3` this is
  `4 + 13 i = (1 + 2 i)(6 + i)`. Multiplying the function `1` twice by `i` gives `-1`, so `i`
  acts neither as the identity nor as zero. Complex conjugation of functions is real-linear but
  sends `i · 1` to `-i`, not to `i · conj 1 = i`, so it is not complex-linear, as the complex
  scalar splitting of first-order operators requires.
* **The first-order splitting.** The operator `D = ∂ + 3` has `D 1 = 3` and vector field `∂`; at
  `x = 2` it sends `x²` to `16 = 4 + 12`, the derivative along the field plus the multiplication
  term.
* **Symbol conventions.** At the covector `ξ = 2`, the principal symbol of `∂` is `2` in the
  geometric convention (`TauCeti.smoothPrincipalSymbol`) and `2 i` in the Fourier convention of
  pseudodifferential operators (`TauCeti.ClassicalSymbol.ofDifferentialOperator`), where `∂ⱼ` has
  symbol `i ξⱼ`.

## References

* I. Kolář, P. W. Michor, J. Slovák, *Natural Operations in Differential Geometry*, Springer,
  1993, §3 (derivations and vector fields) and §19 (linear differential operators).
-/

public section

open TauCeti
open scoped Manifold ContDiff TensorProduct

attribute [local instance] LieRing.ofAssociativeRing

namespace TauCeti.FirstOrderExample

/-- The coordinate function `x` on `ℝ`, the identity map `ContMDiffMap.id`. -/
noncomputable abbrev coord : C^∞⟮𝓘(ℝ), ℝ; ℝ⟯ := ContMDiffMap.id

/-- The coordinate function is `x ↦ x`. -/
@[simp]
theorem coe_coord : ⇑coord = fun x ↦ x :=
  rfl

/-- The function `x²` on `ℝ`. -/
def coordSq : C^∞⟮𝓘(ℝ), ℝ; ℝ⟯ := ⟨fun x ↦ x ^ 2, (contDiff_id.pow 2).contMDiff⟩

/-- The function `2 + x` on `ℝ`. -/
def twoAddCoord : C^∞⟮𝓘(ℝ), ℝ; ℝ⟯ :=
  ⟨fun x ↦ 2 + x, (contDiff_const.add contDiff_id).contMDiff⟩

/-- The derivation `∂ = d/dx` of `C^∞(ℝ)`. -/
noncomputable abbrev dx : Derivation ℝ C^∞⟮𝓘(ℝ), ℝ; ℝ⟯ C^∞⟮𝓘(ℝ), ℝ; ℝ⟯ :=
  lineDerivation ℝ (1 : ℝ)

/-- The derivation `∂` differentiates. -/
theorem dx_apply (f : C^∞⟮𝓘(ℝ), ℝ; ℝ⟯) (x : ℝ) : dx f x = deriv f x := by
  rw [lineDerivation_apply_apply, fderiv_apply_one_eq_deriv]

/-- `∂ x = 1`. -/
theorem dx_coord : dx coord = 1 := by
  ext x
  rw [dx_apply]
  simp [coord]

/-- `(∂ x²)(3) = 6`. -/
theorem dx_coordSq_three : dx coordSq 3 = 6 := by
  rw [dx_apply]
  simp [coordSq]
  norm_num

/-! ### Real derivations and vector fields -/

-- For `δ = ∂` and `f = x²`, the derivative `df₃` along the vector field of `δ` is also `6`.
example : mvfderiv 𝓘(ℝ) coordSq 3 (dx.vectorField 3) = 6 := by
  rw [Derivation.mvfderiv_vectorField, dx_coordSq_three]

-- The vector field of `(2 + x) ∂` at `x = 3` is `5 ∂`.
example : (twoAddCoord • dx).vectorField 3 = (5 : ℝ) • dx.vectorField 3 := by
  rw [Derivation.vectorField_smul]
  norm_num [twoAddCoord]

-- The value of `(2 + x) ∂` on `x²` at `x = 3` is `30 = 5 · 6`.
example : (twoAddCoord • dx) coordSq 3 = 30 := by
  rw [smul_apply, smul_eq_mul, ContMDiffMap.coe_mul, Pi.mul_apply, dx_coordSq_three]
  norm_num [twoAddCoord]

/-- The commutator `⁅x ∂, ∂⁆ = -∂`. -/
theorem lie_coord_smul_dx : ⁅coord • dx, dx⁆ = -dx := by
  have h := dx.lie_smul_smul coord 1
  rw [one_smul] at h
  ext f x
  simp [h, dx_coord]

-- The same bracket, as the Lie bracket of vector fields.
example (x : ℝ) :
    VectorField.mlieBracket 𝓘(ℝ) (coord • dx).vectorField dx.vectorField x = -dx.vectorField x := by
  rw [← Derivation.vectorField_lie, lie_coord_smul_dx, ← neg_one_smul ℝ dx,
    Derivation.vectorField_const_smul, neg_one_smul]

-- On the function `x`, the bracket `⁅x ∂, ∂⁆` gives `-1`.
example : ⁅coord • dx, dx⁆ coord = -1 := by
  rw [lie_coord_smul_dx, neg_apply, dx_coord]

-- The reversed bracket `⁅∂, x ∂⁆` gives `+1`.
example : ⁅dx, coord • dx⁆ coord = 1 := by
  rw [← lie_skew, lie_coord_smul_dx, neg_neg, dx_coord]

/-! ### Complex derivations and complexified vector fields -/

/-- The complex-valued function `x² + i x` on `ℝ`. -/
noncomputable def coordSqAddIMulCoord : C^∞⟮𝓘(ℝ), ℝ; 𝓘(ℝ, ℂ), ℂ⟯ :=
  ContMDiffMap.ofReal coordSq + Complex.I • ContMDiffMap.ofReal coord

/-- The complex derivation corresponding to `1 ⊗ X + i ⊗ Y` for `X = ∂` and `Y = 2∂`. -/
noncomputable def complexDx :
    Derivation ℂ C^∞⟮𝓘(ℝ), ℝ; 𝓘(ℝ, ℂ), ℂ⟯ C^∞⟮𝓘(ℝ), ℝ; 𝓘(ℝ, ℂ), ℂ⟯ :=
  complexDerivationEquivComplexifiedVectorField.symm
    (1 ⊗ₜ derivationEquivSmoothVectorField dx +
      Complex.I ⊗ₜ derivationEquivSmoothVectorField ((2 : ℝ) • dx))

-- The formula `X u - Y v + i (Y u + X v)` on `u + i v = x² + i x` at `x = 3` gives `4 + 13 i`.
example : complexDx coordSqAddIMulCoord 3 = 4 + 13 * Complex.I := by
  have hre : coordSqAddIMulCoord.re = coordSq := by
    ext x
    simp [coordSqAddIMulCoord]
  have him : coordSqAddIMulCoord.im = coord := by
    ext x
    simp [coordSqAddIMulCoord]
  have hY₁ : ((2 : ℝ) • dx) coord 3 = 2 := by
    rw [smul_apply, ContMDiffMap.coe_smul, Pi.smul_apply, dx_coord]
    norm_num
  have hY₂ : ((2 : ℝ) • dx) coordSq 3 = 12 := by
    rw [smul_apply, ContMDiffMap.coe_smul, Pi.smul_apply, dx_coordSq_three]
    norm_num
  rw [complexDx, complexDerivationEquivComplexifiedVectorField_symm_apply_apply, hre, him]
  simp only [Derivation.derivationEquivSmoothVectorField_apply_apply,
    Derivation.mvfderiv_vectorField, dx_coordSq_three, hY₁, hY₂, dx_coord, ContMDiffMap.coe_one,
    Pi.one_apply]
  push_cast
  ring

-- This value is `(1 + 2 i)(6 + i)`, the coefficient `1 + 2 i` times the derivative of `x² + i x`.
example : (4 + 13 * Complex.I : ℂ) = (1 + 2 * Complex.I) * (6 + Complex.I) := by
  linear_combination (-2 : ℂ) * Complex.I_mul_I

-- Multiplying the function `1` twice by `i` gives `-1`.
example : Complex.I • Complex.I • (1 : C^∞⟮𝓘(ℝ), ℝ; 𝓘(ℝ, ℂ), ℂ⟯) = -1 := by
  rw [smul_smul, Complex.I_mul_I, neg_one_smul]

-- So `i` does not act as the identity on `1`.
example : Complex.I • Complex.I • (1 : C^∞⟮𝓘(ℝ), ℝ; 𝓘(ℝ, ℂ), ℂ⟯) ≠ 1 := fun h ↦ by
  have := congr($h 0)
  norm_num [Complex.ext_iff] at this

/-- Complex conjugation sends `i · 1` to `-i`, not to `i · conj 1 = i`. -/
theorem conj_I_smul_one_ne :
    ContMDiffMap.conj (Complex.I • (1 : C^∞⟮𝓘(ℝ), ℝ; 𝓘(ℝ, ℂ), ℂ⟯)) ≠
      Complex.I • ContMDiffMap.conj 1 := fun h ↦ by
  have := congr($h 0)
  simp at this
  norm_num [Complex.ext_iff] at this

-- Hence conjugation, which is real-linear, is not complex-linear.
example : ¬∃ L : C^∞⟮𝓘(ℝ), ℝ; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ] C^∞⟮𝓘(ℝ), ℝ; 𝓘(ℝ, ℂ), ℂ⟯,
    ∀ f, L f = ContMDiffMap.conj f := by
  rintro ⟨L, hL⟩
  apply conj_I_smul_one_ne
  rw [← hL, ← hL, L.map_smul]

/-! ### The first-order splitting -/

/-- The first-order operator `∂ + 3` on `C^∞(ℝ)`. -/
noncomputable def dxAddThree : firstOrderOperators ℝ C^∞⟮𝓘(ℝ), ℝ; ℝ⟯ :=
  ⟨(dx : Module.End ℝ C^∞⟮𝓘(ℝ), ℝ; ℝ⟯) + LinearMap.mulLeft ℝ 3,
    dx.add_mulLeft_mem_firstOrderOperators 3⟩

/-- `(∂ + 3) f = f' + 3 f`. -/
theorem dxAddThree_apply (f : C^∞⟮𝓘(ℝ), ℝ; ℝ⟯) (x : ℝ) :
    dxAddThree.val f x = deriv f x + 3 * f x := by
  have h₃ : (3 : C^∞⟮𝓘(ℝ), ℝ; ℝ⟯) x = 3 := map_ofNat (ContMDiffMap.evalRingHom x) 3
  rw [dxAddThree, LinearMap.add_apply, Derivation.coeFn_coe, LinearMap.mulLeft_apply,
    ContMDiffMap.coe_add, Pi.add_apply, dx_apply, ContMDiffMap.coe_mul, Pi.mul_apply, h₃]

-- `D 1 = 3`.
example (x : ℝ) : dxAddThree.val 1 x = 3 := by
  rw [dxAddThree_apply]
  simp

/-- The algebraic splitting of `∂ + 3` is `(∂, 3)`. -/
theorem firstOrderOperatorsEquivDerivationProd_dxAddThree :
    firstOrderOperatorsEquivDerivationProd ℝ C^∞⟮𝓘(ℝ), ℝ; ℝ⟯ dxAddThree = (dx, 3) := by
  rw [← LinearEquiv.eq_symm_apply]
  exact Subtype.ext (firstOrderOperatorsEquivDerivationProd_symm_apply ℝ _ (dx, 3)).symm

/-- The vector field of `∂ + 3` is that of `∂`. -/
theorem fst_firstOrderOperatorsEquivSmoothVectorFieldProd_dxAddThree (x : ℝ) :
    (firstOrderOperatorsEquivSmoothVectorFieldProd dxAddThree).1 x = dx.vectorField x := by
  rw [firstOrderOperatorsEquivSmoothVectorFieldProd_fst_apply,
    firstOrderOperatorsEquivDerivationProd_dxAddThree]

-- At `x = 2`, `D x² = 16`.
example : dxAddThree.val coordSq 2 = 16 := by
  rw [dxAddThree_apply]
  simp [coordSq]
  norm_num

-- This is `4 + 12`: the derivative of `x²` along the vector field `∂`, plus `x² · D 1`.
example : mvfderiv 𝓘(ℝ) coordSq 2 ((firstOrderOperatorsEquivSmoothVectorFieldProd dxAddThree).1 2) =
      4 ∧ coordSq 2 * dxAddThree.val 1 2 = 12 := by
  rw [fst_firstOrderOperatorsEquivSmoothVectorFieldProd_dxAddThree,
    Derivation.mvfderiv_vectorField, dxAddThree_apply, dx_apply]
  norm_num [coordSq]

/-! ### Symbol conventions -/

-- At the covector `ξ = 2`, the geometric principal symbol `ξ(X)` of `∂` is `2`.
example (x : ℝ) :
    smoothPrincipalSymbol 𝓘(ℝ) (x := x) BoundarylessManifold.isInteriorPoint
      ⟨dx, dx.mem_differentialOperators_one⟩
      ((2 : ℝ) • ContinuousLinearMap.id ℝ ℝ : TangentSpace 𝓘(ℝ) x →L[ℝ] ℝ) = 2 :=
  -- `TangentSpace 𝓘(ℝ) x` is a type synonym of `ℝ`, on which the `simp` lemmas for `•` and `id`
  -- do not fire; the value `(2 • id) 1` of the covector on the field `1` is `2 * 1` by definition.
  (smoothPrincipalSymbol_lineDerivation (1 : ℝ) x _).trans (mul_one 2)

/-- The derivation `∂` of `C^∞(ℝ¹)`, along the unit vector of `ℝ¹ = CoordinateSpace 1`. -/
noncomputable abbrev dx₁ : Derivation ℝ C^∞⟮𝓘(ℝ, CoordinateSpace 1), CoordinateSpace 1; ℝ⟯
    C^∞⟮𝓘(ℝ, CoordinateSpace 1), CoordinateSpace 1; ℝ⟯ :=
  lineDerivation ℝ (EuclideanSpace.single 0 1)

-- At `ξ = 2`, the Fourier principal symbol `i ξ` of `∂` is `2 i`.
example (x : CoordinateSpace 1) :
    (ClassicalSymbol.ofDifferentialOperator ℂ
        ⟨dx₁, dx₁.mem_differentialOperators_one⟩).principal.coefficient
      (x, EuclideanSpace.single 0 2) = (2 * Complex.I) • ContinuousLinearMap.id ℂ ℂ := by
  have hinner : innerSL ℝ (EuclideanSpace.single 0 2 : CoordinateSpace 1)
      (EuclideanSpace.single 0 1) = 2 := by
    simp [EuclideanSpace.inner_single_left]
  have hσ : smoothPrincipalSymbol 𝓘(ℝ, CoordinateSpace 1) (x := x)
      BoundarylessManifold.isInteriorPoint ⟨dx₁, dx₁.mem_differentialOperators_one⟩
      (innerSL ℝ (EuclideanSpace.single 0 2)) = 2 :=
    -- The covector is evaluated on `TangentSpace 𝓘(ℝ, CoordinateSpace 1) x`, a type synonym of
    -- `CoordinateSpace 1`, so the value is `hinner`, computed on `CoordinateSpace 1` itself.
    (smoothPrincipalSymbol_lineDerivation _ x _).trans hinner
  rw [ClassicalSymbol.coefficient_principal_ofDifferentialOperator _ (by simp), hσ]
  simp [mul_comm]

end TauCeti.FirstOrderExample
