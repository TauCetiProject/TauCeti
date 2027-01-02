/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Alternating.DomCoprod
public import Mathlib.LinearAlgebra.Complex.Module
public import Mathlib.LinearAlgebra.Determinant
public import TauCeti.LinearAlgebra.Alternating.RestrictScalars
import TauCeti.LinearAlgebra.Alternating.DomCoprod
import TauCeti.LinearAlgebra.Matrix.Determinant.FromBlocks

/-!
# The form `α ∧ conj β` for complex alternating forms

Let `V` be a complex vector space, and `α`, `β` alternating `ℂ`-multilinear forms of degrees `p` and
`q` on `V`. The exterior product `α ∧ conj β` with the complex conjugate of `β` is an
`ℝ`-multilinear alternating form of degree `p + q` with complex values.

If `V` has dimension `g` and both degrees are `g`, then `α = a dz₁ ∧ ⋯ ∧ dz_g` and
`β = b dz₁ ∧ ⋯ ∧ dz_g` in linear coordinates. The value of `α ∧ conj β` on `2g` vectors is then
`(-2i)^g a conj(b)` times the determinant of their real coordinates `(x₁, …, x_g, y₁, …, y_g)`,
that is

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

section Mixed

variable {V ι κ : Type*} [AddCommGroup V] [Module ℂ V] [Fintype ι] [DecidableEq ι] [Fintype κ]
  [DecidableEq κ]

/-- **The form `α ∧ conj β`**: the exterior product, as an alternating `ℝ`-multilinear form with
complex values, of an alternating `ℂ`-multilinear form `α` and the complex conjugate of another
one. -/
noncomputable def wedgeConj (α : V [⋀^ι]→ₗ[ℂ] ℂ) (β : V [⋀^κ]→ₗ[ℂ] ℂ) : V [⋀^ι ⊕ κ]→ₗ[ℝ] ℂ :=
  (LinearMap.mul' ℝ ℂ).compAlternatingMap <| (α.restrictScalars ℝ).domCoprod <|
    Complex.conjAe.toLinearMap.compAlternatingMap (β.restrictScalars ℝ)

/-- The form `α ∧ conj β` is Mathlib's exterior product `AlternatingMap.domCoprod` of `α` and the
conjugate of `β`, followed by the multiplication of `ℂ`. -/
theorem wedgeConj_def (α : V [⋀^ι]→ₗ[ℂ] ℂ) (β : V [⋀^κ]→ₗ[ℂ] ℂ) :
    wedgeConj α β = (LinearMap.mul' ℝ ℂ).compAlternatingMap ((α.restrictScalars ℝ).domCoprod
      (Complex.conjAe.toLinearMap.compAlternatingMap (β.restrictScalars ℝ))) :=
  (rfl)

/-- If the products of the values of `α` and `conj β` on all shuffles of `w` are `c` times those of
`α'` and `conj β'` on the shuffles of `w'`, the same holds for `α ∧ conj β` and `α' ∧ conj β'`. -/
private theorem wedgeConj_apply_eq_mul {W : Type*} [AddCommGroup W] [Module ℂ W]
    {α : V [⋀^ι]→ₗ[ℂ] ℂ} {β : V [⋀^κ]→ₗ[ℂ] ℂ} {α' : W [⋀^ι]→ₗ[ℂ] ℂ} {β' : W [⋀^κ]→ₗ[ℂ] ℂ}
    {w : ι ⊕ κ → V} {w' : ι ⊕ κ → W} {c : ℂ}
    (h : ∀ σ : Equiv.Perm (ι ⊕ κ),
      α (fun i ↦ w (σ (.inl i))) * conj (β fun j ↦ w (σ (.inr j))) =
        c * (α' (fun i ↦ w' (σ (.inl i))) * conj (β' fun j ↦ w' (σ (.inr j))))) :
    wedgeConj α β w = c * wedgeConj α' β' w' := by
  rw [wedgeConj_def, wedgeConj_def, LinearMap.compAlternatingMap_apply,
    LinearMap.compAlternatingMap_apply]
  exact mul'_domCoprod_apply_eq_mul fun σ ↦ by simpa using h σ

/-- The form `α ∧ conj β` is compatible with composition with a linear map. -/
theorem wedgeConj_compLinearMap_apply {W : Type*} [AddCommGroup W] [Module ℂ W]
    (α : V [⋀^ι]→ₗ[ℂ] ℂ) (β : V [⋀^κ]→ₗ[ℂ] ℂ) (F : W →ₗ[ℂ] V) (w : ι ⊕ κ → W) :
    wedgeConj (α.compLinearMap F) (β.compLinearMap F) w = wedgeConj α β (F ∘ w) :=
  (wedgeConj_apply_eq_mul fun σ ↦ by simp).trans (one_mul _)

/-- The form `α ∧ conj β` is additive in `α`. -/
@[simp]
theorem wedgeConj_add_left (α α' : V [⋀^ι]→ₗ[ℂ] ℂ) (β : V [⋀^κ]→ₗ[ℂ] ℂ) :
    wedgeConj (α + α') β = wedgeConj α β + wedgeConj α' β := by
  simp only [wedgeConj_def, restrictScalars_add, ← domCoprod'_apply, TensorProduct.add_tmul,
    map_add, LinearMap.compAlternatingMap_add]

/-- The form `α ∧ conj β` is additive in `β`. -/
@[simp]
theorem wedgeConj_add_right (α : V [⋀^ι]→ₗ[ℂ] ℂ) (β β' : V [⋀^κ]→ₗ[ℂ] ℂ) :
    wedgeConj α (β + β') = wedgeConj α β + wedgeConj α β' := by
  simp only [wedgeConj_def, restrictScalars_add, ← domCoprod'_apply, TensorProduct.tmul_add,
    map_add, LinearMap.compAlternatingMap_add]

/-- The form `α ∧ conj β` is `ℂ`-homogeneous in `α`. -/
@[simp]
theorem wedgeConj_smul_left (c : ℂ) (α : V [⋀^ι]→ₗ[ℂ] ℂ) (β : V [⋀^κ]→ₗ[ℂ] ℂ) :
    wedgeConj (c • α) β = c • wedgeConj α β :=
  ext fun w ↦ wedgeConj_apply_eq_mul fun σ ↦ by
    rw [_root_.smul_apply, smul_eq_mul, mul_assoc]

/-- The form `α ∧ conj β` is conjugate-homogeneous in `β`. -/
@[simp]
theorem wedgeConj_smul_right (c : ℂ) (α : V [⋀^ι]→ₗ[ℂ] ℂ) (β : V [⋀^κ]→ₗ[ℂ] ℂ) :
    wedgeConj α (c • β) = conj c • wedgeConj α β :=
  ext fun w ↦ wedgeConj_apply_eq_mul fun σ ↦ by
    rw [_root_.smul_apply, smul_eq_mul, map_mul, mul_left_comm]

@[simp]
theorem wedgeConj_zero_left (β : V [⋀^κ]→ₗ[ℂ] ℂ) : wedgeConj (0 : V [⋀^ι]→ₗ[ℂ] ℂ) β = 0 := by
  simpa using wedgeConj_smul_left 0 (0 : V [⋀^ι]→ₗ[ℂ] ℂ) β

@[simp]
theorem wedgeConj_zero_right (α : V [⋀^ι]→ₗ[ℂ] ℂ) : wedgeConj α (0 : V [⋀^κ]→ₗ[ℂ] ℂ) = 0 := by
  simpa using wedgeConj_smul_right 0 α (0 : V [⋀^κ]→ₗ[ℂ] ℂ)

end Mixed

/-! ### Top-degree forms -/

variable {V ι : Type*} [AddCommGroup V] [Module ℂ V] [Fintype ι] [DecidableEq ι]

/-- In the coordinates `z` of a basis `b`, the form `α ∧ conj β` is `α(b) conj (β(b))` times the
determinant with rows `z` and `conj z`. -/
private theorem wedgeConj_apply_eq_det (b : Basis ι ℂ V) (α β : V [⋀^ι]→ₗ[ℂ] ℂ) (w : ι ⊕ ι → V) :
    wedgeConj α β w = α b * conj (β b) *
      (fromRows (of fun i k ↦ b.repr (w k) i) (of fun i k ↦ conj (b.repr (w k) i))).det := by
  have hγ (γ : V [⋀^ι]→ₗ[ℂ] ℂ) (v : ι → V) : γ v = γ b * (of fun i k ↦ b.repr (v k) i).det := by
    conv_lhs => rw [γ.eq_smul_basis_det b]
    rw [_root_.smul_apply, smul_eq_mul, Basis.det_apply]
    exact congrArg (γ b * det ·) (Matrix.ext fun i k ↦ by rw [Basis.toMatrix_apply, of_apply])
  have hdet (f : ι → ι → ℂ) : (Pi.basisFun ℂ ι).det f = (of fun i k ↦ f k i).det := by
    rw [Basis.det_apply]
    exact congrArg det (Matrix.ext fun i k ↦ by simp [Basis.toMatrix_apply])
  have hconj (f : ι → ι → ℂ) : (starRingEnd ℂ).mapMatrix (of f) = of fun i k ↦ conj (f i k) := by
    ext
    rw [RingHom.mapMatrix_apply, map_apply, of_apply, of_apply]
  rw [← mul'_domCoprod_det_fst_snd, wedgeConj_def, LinearMap.compAlternatingMap_apply]
  refine mul'_domCoprod_apply_eq_mul fun σ ↦ ?_
  simp only [LinearMap.compAlternatingMap_apply, restrictScalars_apply, compLinearMap_apply,
    LinearMap.fst_apply, LinearMap.snd_apply, AlgEquiv.toLinearMap_apply, Complex.conjAe_coe,
    hdet, col_apply, of_apply]
  rw [hγ α, hγ β, map_mul, RingHom.map_det, hconj, mul_mul_mul_comm]

/-- **The form `α ∧ conj β` in coordinates.** For a basis `b` of `V`, with coordinates
`z = x + i y`, the form `α ∧ conj β` takes on the vectors `w k` the value
`(-2i)^g α(b) conj (β(b))` times the determinant of the matrix of the real coordinates `x` and `y`
of the `w k`. -/
theorem wedgeConj_apply (b : Basis ι ℂ V) (α β : V [⋀^ι]→ₗ[ℂ] ℂ) (w : ι ⊕ ι → V) :
    wedgeConj α β w = (-2 * Complex.I) ^ Fintype.card ι * (α b * conj (β b)) *
      ((fromRows (of fun i k ↦ (b.repr (w k) i).re) (of fun i k ↦ (b.repr (w k) i).im)).det :
        ℝ) := by
  let X : Matrix ι (ι ⊕ ι) ℝ := of fun i k ↦ (b.repr (w k) i).re
  let Y : Matrix ι (ι ⊕ ι) ℝ := of fun i k ↦ (b.repr (w k) i).im
  -- The rows `x + iy` and `x - iy` are combinations of the rows `x` and `y`.
  have h : fromRows (of fun i k ↦ b.repr (w k) i) (of fun i k ↦ conj (b.repr (w k) i)) =
      fromBlocks (1 : Matrix ι ι ℂ) (Complex.I • 1) 1 (-Complex.I • 1) *
        (fromRows X Y).map Complex.ofReal := by
    rw [fromRows_map, fromBlocks_mul_fromRows]
    ext (i | i) k <;> apply Complex.ext <;> simp [X, Y]
  have h' : ((fromRows X Y).map Complex.ofReal).det = ((fromRows X Y).det : ℝ) :=
    (RingHom.map_det Complex.ofRealHom _).symm
  rw [wedgeConj_apply_eq_det b, h, det_mul, det_fromBlocks_one_smul_one_one_smul_one, h',
    show -Complex.I - Complex.I = -2 * Complex.I by ring]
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
