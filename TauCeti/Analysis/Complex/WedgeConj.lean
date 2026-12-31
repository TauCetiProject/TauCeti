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
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import TauCeti.LinearAlgebra.Alternating.DomCoprod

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

/-- The exterior product of the determinants of the two blocks of rows of a square matrix, as a
function of its columns, is the determinant of the matrix. -/
private theorem mul'_domCoprod_det (P Q : Matrix ι (ι ⊕ ι) ℂ) :
    LinearMap.mul' ℂ ℂ
      (((Pi.basisFun ℂ ι).det.compLinearMap (LinearMap.fst ℂ (ι → ℂ) (ι → ℂ))).domCoprod
        ((Pi.basisFun ℂ ι).det.compLinearMap (LinearMap.snd ℂ (ι → ℂ) (ι → ℂ)))
        fun k ↦ (P.col k, Q.col k)) = (fromRows P Q).det := by
  let E := (Pi.basisFun ℂ ι).prod (Pi.basisFun ℂ ι)
  let D₁ := (Pi.basisFun ℂ ι).det.compLinearMap (LinearMap.fst ℂ (ι → ℂ) (ι → ℂ))
  let D₂ := (Pi.basisFun ℂ ι).det.compLinearMap (LinearMap.snd ℂ (ι → ℂ) (ι → ℂ))
  -- In top degree a form is its value on a basis times the determinant.
  have hE : (E : ι ⊕ ι → (ι → ℂ) × (ι → ℂ)) =
      Sum.elim (fun i ↦ (Pi.basisFun ℂ ι i, 0)) fun i ↦ (0, Pi.basisFun ℂ ι i) := by
    ext k <;> rcases k with k | k <;> simp [E]
  have h1 : (LinearMap.mul' ℂ ℂ).compAlternatingMap (D₁.domCoprod D₂) E = 1 := by
    rw [hE, LinearMap.compAlternatingMap_apply, domCoprod_apply_sumElim]
    · simp only [D₁, D₂, compLinearMap_apply, LinearMap.fst_apply, LinearMap.snd_apply,
        LinearMap.mul'_apply, Basis.det_self, mul_one]
    · intro w i j hw
      exact (Pi.basisFun ℂ ι).det.map_coord_zero i (by simp [hw])
  have hD := eq_smul_basis_det E ((LinearMap.mul' ℂ ℂ).compAlternatingMap (D₁.domCoprod D₂))
  rw [h1, one_smul] at hD
  refine (congrArg (· fun k ↦ (P.col k, Q.col k)) hD).trans ?_
  rw [Basis.det_apply]
  congr 1
  ext k l
  rcases k with k | k <;> simp [E, Basis.toMatrix_apply]

/-- The determinant of the change of coordinates from `(x, y)` to `(x + iy, x - iy)`. -/
private theorem det_fromBlocks_one_I :
    (fromBlocks (1 : Matrix ι ι ℂ) (Complex.I • 1 : Matrix ι ι ℂ) 1 (-(Complex.I • 1))).det =
      (-2 * Complex.I) ^ Fintype.card ι := by
  rw [det_fromBlocks_one₁₁, one_mul, ← neg_add', ← two_smul ℂ, smul_smul, ← neg_smul, det_smul,
    det_one, mul_one, neg_mul]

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
    conv_lhs => rw [γ.eq_smul_basis_det b]
    rw [smul_apply, smul_eq_mul, Basis.det_apply, Basis.det_apply]
    congr 2
  -- Every shuffle summand is that of the determinants of the coordinates and their conjugates.
  have h1 : wedgeConj α β w = α b * conj (β b) * (fromRows P (P.map conj)).det := by
    rw [← mul'_domCoprod_det, wedgeConj_def]
    simp only [LinearMap.compAlternatingMap_apply, domCoprod_apply, _root_.sum_apply, map_sum,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    induction σ using Quotient.inductionOn with | h σ
    have hd (v : ι → V) : (Pi.basisFun ℂ ι).det (fun i j ↦ conj (b.repr (v i) j)) =
        conj ((Pi.basisFun ℂ ι).det fun i ↦ b.equivFun (v i)) := by
      rw [Basis.det_apply, Basis.det_apply, RingHom.map_det]
      congr 1
    have hσ : (Pi.basisFun ℂ ι).det (fun i ↦ (P.map conj).col (σ (Sum.inr i))) =
        conj ((Pi.basisFun ℂ ι).det fun i ↦ b.equivFun (w (σ (Sum.inr i)))) :=
      hd fun i ↦ w (σ (Sum.inr i))
    have hσ' : (Pi.basisFun ℂ ι).det (fun i ↦ P.col (σ (Sum.inl i))) =
        (Pi.basisFun ℂ ι).det fun i ↦ b.equivFun (w (σ (Sum.inl i))) :=
      congrArg _ (funext fun i ↦ funext fun j ↦ (congrFun (b.equivFun_apply _) j).symm)
    simp only [domCoprod.summand_mk'', _root_.smul_apply, MultilinearMap.domDomCongr_apply,
      MultilinearMap.domCoprod_apply, coe_multilinearMap, LinearMap.compAlternatingMap_apply,
      restrictScalars_apply, Units.smul_def, map_zsmul, LinearMap.mul'_apply, compLinearMap_apply,
      LinearMap.fst_apply, LinearMap.snd_apply, AlgEquiv.toLinearMap_apply, Complex.conjAe_coe]
    rw [hσ, hσ', hα α, hα β, map_mul, mul_smul_comm]
    congr 1
    ring
  -- The rows `x + iy` and `x - iy` are combinations of the rows `x` and `y`.
  have h2 : fromRows P (P.map conj) =
      fromBlocks (1 : Matrix ι ι ℂ) (Complex.I • 1 : Matrix ι ι ℂ) 1 (-(Complex.I • 1)) *
        (fromRows X Y).map Complex.ofReal := by
    rw [fromRows_map, fromBlocks_mul_fromRows]
    ext (i | i) k <;> apply Complex.ext <;> simp [P, X, Y]
  have h3 : ((fromRows X Y).map Complex.ofReal).det = ((fromRows X Y).det : ℝ) :=
    (RingHom.map_det Complex.ofRealHom _).symm
  rw [h1, h2, det_mul, det_fromBlocks_one_I, h3]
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
