/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Determinant
public import TauCeti.LinearAlgebra.Alternating.RestrictScalars
public import Mathlib.LinearAlgebra.Alternating.DomCoprod
import TauCeti.LinearAlgebra.Alternating.DomCoprod
import TauCeti.LinearAlgebra.Matrix.Determinant.FromBlocks

/-!
# The form `α ∧ conj β` for top-degree complex forms

Let `V` be a complex vector space of dimension `g`, and `α`, `β` alternating `ℂ`-multilinear forms
of degree `g` on `V`, that is `α = a dz₁ ∧ ⋯ ∧ dz_g` in linear coordinates. The exterior product
`α ∧ conj β` with the complex conjugate of `β` is an `ℝ`-multilinear alternating form of degree `2g`
with complex values. For `β = b dz₁ ∧ ⋯ ∧ dz_g`, its value on `2g` vectors is `(-2i)^g a conj(b)`
times the determinant of their real coordinates `(x₁, …, x_g, y₁, …, y_g)`, that is

`α ∧ conj β = (-2i)^g a conj(b) dx₁ ∧ ⋯ ∧ dx_g ∧ dy₁ ∧ ⋯ ∧ dy_g`.

In the orientation `(x₁, y₁, …, x_g, y_g)` of a complex vector space, the sign is
`i^{g²}(α ∧ conj α) = 2^g |a|² dx₁ ∧ dy₁ ∧ ⋯ ∧ dx_g ∧ dy_g`, because the two orders of the
coordinates differ by `(-1)^{g(g-1)/2}`.

## Main definitions

* `AlternatingMap.wedgeConj`: the form `α ∧ conj β`.

## Main results

* `AlternatingMap.wedgeConj_add_left`, `AlternatingMap.wedgeConj_smul_left`,
  `AlternatingMap.wedgeConj_add_right`, `AlternatingMap.wedgeConj_smul_right`: the form
  `α ∧ conj β` is `ℂ`-linear in `α` and conjugate-linear in `β`.
* `AlternatingMap.wedgeConj_apply`: its value on `2g` vectors.
* `AlternatingMap.wedgeConj_apply_basis`: its value on a complex basis `eᵢ` followed by the `i eᵢ`.
-/

public section

open Module Matrix
open scoped ComplexConjugate

namespace AlternatingMap

variable {V ι : Type*} [AddCommGroup V] [Module ℂ V] [Fintype ι] [DecidableEq ι]

/-- **The form `α ∧ conj β`**: the exterior product, as an alternating `ℝ`-multilinear form with
complex values, of an alternating `ℂ`-multilinear form `α` and the complex conjugate of another
one. -/
noncomputable def wedgeConj (α β : V [⋀^ι]→ₗ[ℂ] ℂ) : V [⋀^ι ⊕ ι]→ₗ[ℝ] ℂ :=
  (LinearMap.mul' ℝ ℂ).compAlternatingMap <| (α.restrictScalars ℝ).domCoprod <|
    Complex.conjAe.toLinearMap.compAlternatingMap (β.restrictScalars ℝ)

/-- The form `α ∧ conj β` is Mathlib's exterior product `AlternatingMap.domCoprod` of `α` and the
conjugate of `β`, followed by the multiplication of `ℂ`. -/
theorem wedgeConj_def (α β : V [⋀^ι]→ₗ[ℂ] ℂ) :
    wedgeConj α β = (LinearMap.mul' ℝ ℂ).compAlternatingMap ((α.restrictScalars ℝ).domCoprod
      (Complex.conjAe.toLinearMap.compAlternatingMap (β.restrictScalars ℝ))) :=
  (rfl)

/-- The form `α ∧ conj β` is compatible with composition with a linear map. -/
theorem wedgeConj_compLinearMap {W : Type*} [AddCommGroup W] [Module ℂ W]
    (α β : V [⋀^ι]→ₗ[ℂ] ℂ) (F : W →ₗ[ℂ] V) (w : ι ⊕ ι → W) :
    wedgeConj (α.compLinearMap F) (β.compLinearMap F) w = wedgeConj α β (F ∘ w) := by
  simp only [wedgeConj_def, LinearMap.compAlternatingMap_apply, domCoprod_apply,
    _root_.sum_apply]
  refine congrArg _ (Finset.sum_congr rfl fun σ _ ↦ ?_)
  induction σ using Quotient.inductionOn with | h σ
  simp [domCoprod.summand_mk'', Function.comp_def]

/-- The value of `α ∧ conj β` as a sum over shuffles. -/
private theorem wedgeConj_apply_eq_sum (α β : V [⋀^ι]→ₗ[ℂ] ℂ) (w : ι ⊕ ι → V) :
    wedgeConj α β w = ∑ σ : Equiv.Perm.ModSumCongr ι ι, LinearMap.mul' ℝ ℂ
      (domCoprod.summand (α.restrictScalars ℝ)
        (Complex.conjAe.toLinearMap.compAlternatingMap (β.restrictScalars ℝ)) σ w) := by
  rw [wedgeConj_def, LinearMap.compAlternatingMap_apply, domCoprod_apply, _root_.sum_apply,
    map_sum]

/-- The form `α ∧ conj β` is additive in `α`. -/
@[simp]
theorem wedgeConj_add_left (α α' β : V [⋀^ι]→ₗ[ℂ] ℂ) :
    wedgeConj (α + α') β = wedgeConj α β + wedgeConj α' β := by
  ext w
  simp only [_root_.add_apply, wedgeConj_apply_eq_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  induction σ using Quotient.inductionOn with | h σ
  simp [domCoprod.summand_mk'', add_mul]

/-- The form `α ∧ conj β` is additive in `β`. -/
@[simp]
theorem wedgeConj_add_right (α β β' : V [⋀^ι]→ₗ[ℂ] ℂ) :
    wedgeConj α (β + β') = wedgeConj α β + wedgeConj α β' := by
  ext w
  simp only [_root_.add_apply, wedgeConj_apply_eq_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  induction σ using Quotient.inductionOn with | h σ
  simp [domCoprod.summand_mk'', mul_add]

/-- The form `α ∧ conj β` is `ℂ`-homogeneous in `α`. -/
@[simp]
theorem wedgeConj_smul_left (c : ℂ) (α β : V [⋀^ι]→ₗ[ℂ] ℂ) :
    wedgeConj (c • α) β = c • wedgeConj α β := by
  ext w
  simp only [_root_.smul_apply, wedgeConj_apply_eq_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  induction σ using Quotient.inductionOn with | h σ
  simp [domCoprod.summand_mk'', mul_assoc, mul_smul_comm]

/-- The form `α ∧ conj β` is conjugate-homogeneous in `β`. -/
@[simp]
theorem wedgeConj_smul_right (c : ℂ) (α β : V [⋀^ι]→ₗ[ℂ] ℂ) :
    wedgeConj α (c • β) = conj c • wedgeConj α β := by
  ext w
  simp only [_root_.smul_apply, wedgeConj_apply_eq_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  induction σ using Quotient.inductionOn with | h σ
  simp [domCoprod.summand_mk'', mul_left_comm, mul_smul_comm]

@[simp]
theorem wedgeConj_zero_left (β : V [⋀^ι]→ₗ[ℂ] ℂ) : wedgeConj 0 β = 0 := by
  simpa using wedgeConj_smul_left 0 0 β

@[simp]
theorem wedgeConj_zero_right (α : V [⋀^ι]→ₗ[ℂ] ℂ) : wedgeConj α 0 = 0 := by
  simpa using wedgeConj_smul_right 0 α 0

/-- **The form `α ∧ conj β` in coordinates.** For a basis `b` of `V`, with coordinates
`z = x + i y`, the form `α ∧ conj β` takes on the vectors `w k` the value
`(-2i)^g α(b) conj (β(b))` times the determinant of the matrix of the real coordinates `x` and `y`
of the `w k`. -/
theorem wedgeConj_apply (b : Basis ι ℂ V) (α β : V [⋀^ι]→ₗ[ℂ] ℂ) (w : ι ⊕ ι → V) :
    wedgeConj α β w = (-2 * Complex.I) ^ Fintype.card ι * (α b * conj (β b)) *
      ((fromRows (of fun i k ↦ (b.repr (w k) i).re) (of fun i k ↦ (b.repr (w k) i).im)).det :
        ℝ) := by
  let P : Matrix ι (ι ⊕ ι) ℂ := of fun i k ↦ b.repr (w k) i
  let X : Matrix ι (ι ⊕ ι) ℝ := of fun i k ↦ (b.repr (w k) i).re
  let Y : Matrix ι (ι ⊕ ι) ℝ := of fun i k ↦ (b.repr (w k) i).im
  have hα (γ : V [⋀^ι]→ₗ[ℂ] ℂ) (v : ι → V) :
      γ v = γ b * (Pi.basisFun ℂ ι).det fun i ↦ b.equivFun (v i) := by
    have hv : b.toMatrix v = (Pi.basisFun ℂ ι).toMatrix fun i ↦ b.equivFun (v i) := by
      ext i j
      simp [Basis.toMatrix_apply]
    conv_lhs => rw [γ.eq_smul_basis_det b]
    rw [smul_apply, smul_eq_mul, Basis.det_apply, Basis.det_apply, hv]
  -- Every shuffle summand is that of the determinants of the coordinates and their conjugates.
  have h1 : wedgeConj α β w = α b * conj (β b) * (fromRows P (P.map conj)).det := by
    rw [← mul'_domCoprod_det_fst_snd, wedgeConj_apply_eq_sum]
    simp only [domCoprod_apply, _root_.sum_apply, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    induction σ using Quotient.inductionOn with | h σ
    have hd (v : ι → V) : (Pi.basisFun ℂ ι).det (fun i j ↦ conj (b.repr (v i) j)) =
        conj ((Pi.basisFun ℂ ι).det fun i ↦ b.equivFun (v i)) := by
      rw [Basis.det_apply, Basis.det_apply, RingHom.map_det]
      refine congrArg Matrix.det (Matrix.ext fun i j ↦ ?_)
      simp [Basis.toMatrix_apply]
    have hσ : (Pi.basisFun ℂ ι).det (fun i ↦ (P.map conj).col (σ (Sum.inr i))) =
        conj ((Pi.basisFun ℂ ι).det fun i ↦ b.equivFun (w (σ (Sum.inr i)))) := by
      rw [← hd]
      refine congrArg _ (funext₂ fun i j ↦ ?_)
      simp only [P, col_apply, map_apply, of_apply]
    have hσ' : (Pi.basisFun ℂ ι).det (fun i ↦ P.col (σ (Sum.inl i))) =
        (Pi.basisFun ℂ ι).det fun i ↦ b.equivFun (w (σ (Sum.inl i))) := by
      refine congrArg _ (funext₂ fun i j ↦ ?_)
      simp only [P, col_apply, of_apply, Basis.equivFun_apply]
    simp only [domCoprod.summand_mk'', _root_.smul_apply, MultilinearMap.domDomCongr_apply,
      MultilinearMap.domCoprod_apply, coe_multilinearMap, LinearMap.compAlternatingMap_apply,
      restrictScalars_apply, Units.smul_def, map_zsmul, LinearMap.mul'_apply, compLinearMap_apply,
      LinearMap.fst_apply, LinearMap.snd_apply, AlgEquiv.toLinearMap_apply, Complex.conjAe_coe]
    rw [hσ, hσ', hα α, hα β, map_mul, mul_smul_comm]
    congr 1
    ring
  -- The rows `x + iy` and `x - iy` are combinations of the rows `x` and `y`.
  have h2 : fromRows P (P.map conj) =
      fromBlocks (1 : Matrix ι ι ℂ) (Complex.I • 1) 1 (-Complex.I • 1) *
        (fromRows X Y).map Complex.ofReal := by
    rw [fromRows_map, fromBlocks_mul_fromRows]
    ext (i | i) k <;> apply Complex.ext <;> simp [P, X, Y]
  have h3 : ((fromRows X Y).map Complex.ofReal).det = ((fromRows X Y).det : ℝ) :=
    (RingHom.map_det Complex.ofRealHom _).symm
  rw [h1, h2, det_mul, det_fromBlocks_one_smul_one_one_smul_one, h3,
    show -Complex.I - Complex.I = -2 * Complex.I by ring]
  dsimp only [X, Y]
  ring

/-- **The form `α ∧ conj β` on a complex basis**: on a basis `b` of `V` followed by its multiples by
`i`, the form `α ∧ conj β` takes the value `(-2i)^g α(b) conj (β(b))`. -/
theorem wedgeConj_apply_basis (b : Basis ι ℂ V) (α β : V [⋀^ι]→ₗ[ℂ] ℂ) :
    wedgeConj α β (Sum.elim b fun i ↦ Complex.I • b i) =
      (-2 * Complex.I) ^ Fintype.card ι * (α b * conj (β b)) := by
  have h : fromRows (of fun i k ↦ (b.repr ((Sum.elim b fun i ↦ Complex.I • b i) k) i).re)
      (of fun i k ↦ (b.repr ((Sum.elim b fun i ↦ Complex.I • b i) k) i).im) =
        (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) := by
    rw [← fromBlocks_one]
    ext (i | i) (j | j) <;> simp [Finsupp.single_apply, Matrix.one_apply, eq_comm (a := i),
      apply_ite Complex.re, apply_ite Complex.im]
  rw [wedgeConj_apply b, h, det_one, Complex.ofReal_one, mul_one]

end AlternatingMap
