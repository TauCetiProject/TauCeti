/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Order
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.QuadraticForm.TensorProduct
public import Mathlib.LinearAlgebra.SesquilinearForm.Basic
public import TauCeti.LinearAlgebra.BilinearForm.BaseChange
public import TauCeti.LinearAlgebra.Complex.Conjugation
public import TauCeti.LinearAlgebra.SesquilinearForm.BaseChange

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# The sesquilinear complexification of a real bilinear form

A real bilinear form `B` on `V` has two complex extensions to the complexification
`ℂ ⊗[ℝ] V`. Mathlib's `LinearMap.BilinForm.baseChange` is the complex-*bilinear* one, `B_ℂ`.
Composing it in the first argument with the conjugation `TauCeti.tmulConj` of the
complexification gives the *sesquilinear* one,

`h (x, y) = B_ℂ (conj x, y)`, so `h (z ⊗ v, w ⊗ u) = conj z * w * B (v, u)`,

which is conjugate-linear in the first argument and linear in the second, Mathlib's convention
for sesquilinear forms. When `B` is symmetric, `h` is Hermitian; when `B` is moreover positive
definite, so is `h`. This is the positive Hermitian form that a Euclidean metric `g` induces on
`ℂ ⊗[ℝ] V`; it is a different form from the complex-bilinear `g_ℂ`, to which it is related by
`h (conj x, y) = g_ℂ (x, y)`. Real-linear maps preserving `B` complexify to maps preserving `h`.

The form `h` is the sesquilinear base change `LinearMap.baseChangeSesq` of `B` along `ℝ → ℂ` with
complex conjugation, which carries its values on pure tensors and its Gram matrix.

## Main definitions

* `LinearMap.BilinForm.sesqComplexification`: the form `h (x, y) = B_ℂ (conj x, y)`.

## Main results

* `LinearMap.BilinForm.sesqComplexification_eq_baseChangeSesq`: `h` is the sesquilinear base
  change of `B` with complex conjugation.
* `LinearMap.BilinForm.sesqComplexification_tmul_tmul`: its values on pure tensors.
* `LinearMap.BilinForm.sesqComplexification_tmulConj_left`: `h (conj x, y) = B_ℂ (x, y)`.
* `LinearMap.BilinForm.sesqComplexification_tmulConj_tmulConj`: `h (conj x, conj y)` is the
  conjugate of `h (x, y)`.
* `LinearMap.BilinForm.sesqComplexification_baseChange_baseChange`: complexified maps preserving
  `B` preserve `h`.
* `LinearMap.BilinForm.IsometryEquiv.sesqComplexification_baseChange_map_app`: the same for the
  complexification of an isometric equivalence.
* `LinearMap.BilinForm.sesqComplexification_toLinearMap₂` and
  `LinearMap.BilinForm.sesqComplexification_toLinearMap₂_one`: the sesquilinear complexification
  of `Matrix.toLinearMap₂ b b M` is `Matrix.toLinearMapₛₗ₂ (starRingEnd ℂ)` in `b.baseChange ℂ`
  of the entrywise complexified matrix (and of `1` when `M = 1`).
* `LinearMap.BilinForm.sesqComplexification_eq_zero_of_mem_eigenspace`: eigenspaces of a
  complexified map preserving `B` are `h`-orthogonal unless `conj z * w = 1`.
* `LinearMap.BilinForm.sesqComplexification_baseChange_left_of_skewAdjoint`: real
  skew-adjoint maps remain skew-adjoint after complexification.
* `LinearMap.BilinForm.sesqComplexification_eq_zero_of_mem_eigenspace_of_skewAdjoint`:
  their eigenspaces are orthogonal unless `conj z + w = 0`.
* `LinearMap.BilinForm.IsSymm.sesqComplexification`: `h` is Hermitian when `B` is symmetric.
* `LinearMap.BilinForm.sesqComplexification_one_tmul_add_I_tmul_self`: for symmetric `B`,
  `h (a + i b, a + i b) = B (a, a) + B (b, b)`.
* `LinearMap.BilinForm.baseChange_one_tmul_add_I_tmul_self`: for symmetric `B`,
  `B_ℂ (a + i b, a + i b) = B (a, a) - B (b, b) + 2 i B (a, b)`.
* `QuadraticForm.polar_baseChange_tmulConj_eq_two_mul_sesqComplexification`: for symmetric `B` and
  `Q v = B v v`, `polar (Q.baseChange ℂ) (conj x) y = 2 * B.sesqComplexification x y`.
* `LinearMap.BilinForm.IsPosSemidef.sesqComplexification` and
  `LinearMap.BilinForm.sesqComplexification_self_pos`: `h` is positive semidefinite, respectively
  positive definite, when `B` is.
-/

public section

open scoped TensorProduct ComplexOrder
open TauCeti
open LinearMap (BilinForm)

namespace LinearMap.BilinForm

variable {V V' : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup V'] [Module ℝ V']

/-! ### The bilinear complexification and conjugation -/

/-- Conjugating both arguments of the complex-bilinear extension of a real form conjugates its
value. -/
@[simp]
theorem baseChange_tmulConj_tmulConj (B : BilinForm ℝ V) (x y : ℂ ⊗[ℝ] V) :
    B.baseChange ℂ (tmulConj V x) (tmulConj V y) = starRingEnd ℂ (B.baseChange ℂ x y) := by
  induction x using TensorProduct.inductionOn with
  | add x₁ x₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]
  | tmul z v =>
    induction y using TensorProduct.inductionOn with
    | add y₁ y₂ h₁ h₂ => simp only [map_add, h₁, h₂]
    | tmul w u => simp [baseChange_tmul, Complex.real_smul]

/-! ### The sesquilinear complexification -/

variable (B : BilinForm ℝ V)

/-- **The sesquilinear complexification** of a real bilinear form `B`: the form
`h (x, y) = B_ℂ (conj x, y)` on `ℂ ⊗[ℝ] V`, conjugate-linear in the first argument and linear in
the second, with `h (z ⊗ v, w ⊗ u) = conj z * w * B (v, u)`
(`LinearMap.BilinForm.sesqComplexification_tmul_tmul`). For a Euclidean metric it is the
induced positive Hermitian form on the complexification. -/
noncomputable def sesqComplexification : ℂ ⊗[ℝ] V →ₗ⋆[ℂ] ℂ ⊗[ℝ] V →ₗ[ℂ] ℂ :=
  LinearMap.comp (B.baseChange ℂ) (tmulConj V)

theorem sesqComplexification_apply (x y : ℂ ⊗[ℝ] V) :
    B.sesqComplexification x y = B.baseChange ℂ (tmulConj V x) y :=
  (rfl)

/-- **The sesquilinear complexification is the sesquilinear base change** of `B` along `ℝ → ℂ`,
with complex conjugation as the involution of `ℂ`. -/
theorem sesqComplexification_eq_baseChangeSesq :
    B.sesqComplexification = B.baseChangeSesq ℂ (starRingEnd ℂ) fun k ↦ Complex.conj_ofReal k :=
  (LinearMap.eq_baseChangeSesq_iff _ _).2 fun v u ↦ by
    rw [sesqComplexification_apply, tmulConj_tmul, map_one, baseChange_tmul, mul_one,
      Algebra.algebraMap_eq_smul_one]

/-- The sesquilinear complexification on pure tensors. -/
@[simp]
theorem sesqComplexification_tmul_tmul (z w : ℂ) (v u : V) :
    B.sesqComplexification (z ⊗ₜ v) (w ⊗ₜ u) = starRingEnd ℂ z * w * B v u := by
  rw [sesqComplexification_eq_baseChangeSesq, LinearMap.baseChangeSesq_tmul,
    Complex.coe_algebraMap]

/-- Negating a real bilinear form negates its sesquilinear complexification. -/
@[simp]
theorem sesqComplexification_neg : (-B).sesqComplexification = -B.sesqComplexification := by
  have h : (-B).baseChange ℂ = -B.baseChange ℂ := by ext; simp
  rw [sesqComplexification, sesqComplexification, h, LinearMap.neg_comp]

/-- The sesquilinear complexification evaluated at a conjugate is the complex-bilinear
extension: `h (conj x, y) = B_ℂ (x, y)`. -/
@[simp]
theorem sesqComplexification_tmulConj_left (x y : ℂ ⊗[ℝ] V) :
    B.sesqComplexification (tmulConj V x) y = B.baseChange ℂ x y := by
  rw [sesqComplexification_apply, tmulConj_tmulConj]

/-- Conjugating both arguments of the sesquilinear complexification conjugates its value. -/
theorem sesqComplexification_tmulConj_tmulConj (x y : ℂ ⊗[ℝ] V) :
    B.sesqComplexification (tmulConj V x) (tmulConj V y) =
      starRingEnd ℂ (B.sesqComplexification x y) := by
  rw [sesqComplexification_tmulConj_left, sesqComplexification_apply,
    ← baseChange_tmulConj_tmulConj, tmulConj_tmulConj]

/-- **Complexified maps preserving a real bilinear form preserve its sesquilinear
complexification**: if `f` carries `B` to `B'`, then `f.baseChange ℂ` carries the induced form
of `B` to that of `B'`. -/
theorem sesqComplexification_baseChange_baseChange {B' : BilinForm ℝ V'} {f : V →ₗ[ℝ] V'}
    (hf : ∀ v w, B' (f v) (f w) = B v w) (x y : ℂ ⊗[ℝ] V) :
    B'.sesqComplexification (f.baseChange ℂ x) (f.baseChange ℂ y) =
      B.sesqComplexification x y := by
  rw [sesqComplexification_apply, sesqComplexification_apply, tmulConj_baseChange,
    baseChange_baseChange_baseChange hf]

variable {B} in
/-- **Complexified isometric equivalences preserve the sesquilinear complexification**, read
through the complexification of the underlying linear equivalence. -/
@[simp]
theorem IsometryEquiv.sesqComplexification_baseChange_map_app {B' : BilinForm ℝ V'}
    (e : B.IsometryEquiv B') (x y : ℂ ⊗[ℝ] V) :
    B'.sesqComplexification ((e : V ≃ₗ[ℝ] V').baseChange ℝ ℂ V V' x)
        ((e : V ≃ₗ[ℝ] V').baseChange ℝ ℂ V V' y) = B.sesqComplexification x y :=
  sesqComplexification_baseChange_baseChange B (fun v w ↦ e.map_app w v) x y

/-- **The sesquilinear complexification of a matrix-represented real bilinear form** is the
complex sesquilinear form of the entrywise complexified matrix in the complexified basis. -/
theorem sesqComplexification_toLinearMap₂ {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ V) (M : Matrix ι ι ℝ) :
    sesqComplexification (Matrix.toLinearMap₂ b b M) =
      Matrix.toLinearMapₛₗ₂ (starRingEnd ℂ) (b.baseChange ℂ) (b.baseChange ℂ)
        (M.map (algebraMap ℝ ℂ)) := by
  rw [sesqComplexification_eq_baseChangeSesq, ← LinearMap.toMatrix₂_toLinearMap₂ b b M,
    ← LinearMap.toMatrix₂_baseChangeSesq, Matrix.toLinearMapₛₗ₂_toMatrix₂,
    LinearMap.toMatrix₂_toLinearMap₂]

/-- **The sesquilinear complexification of the form making a real basis `b` orthonormal** is the
Hermitian form making `b.baseChange ℂ` orthonormal. -/
@[simp]
theorem sesqComplexification_toLinearMap₂_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ V) :
    sesqComplexification (Matrix.toLinearMap₂ b b (1 : Matrix ι ι ℝ)) =
      Matrix.toLinearMapₛₗ₂ (starRingEnd ℂ) (b.baseChange ℂ) (b.baseChange ℂ)
        (1 : Matrix ι ι ℂ) := by
  rw [sesqComplexification_toLinearMap₂, Matrix.map_one _ (map_zero _) (map_one _)]

/-- **Eigenspaces of a complexified map preserving a real bilinear form are orthogonal for its
sesquilinear complexification** unless their eigenvalues satisfy `conj z * w = 1`: the
complexification of `f` preserves `h`, and scales `h (x, y)` by `conj z * w` on eigenvectors. -/
theorem sesqComplexification_eq_zero_of_mem_eigenspace {f : V →ₗ[ℝ] V}
    (hf : ∀ v w, B (f v) (f w) = B v w) {z w : ℂ} (hzw : starRingEnd ℂ z * w ≠ 1)
    {x y : ℂ ⊗[ℝ] V} (hx : x ∈ Module.End.eigenspace (f.baseChange ℂ) z)
    (hy : y ∈ Module.End.eigenspace (f.baseChange ℂ) w) :
    B.sesqComplexification x y = 0 := by
  have h := B.sesqComplexification_baseChange_baseChange hf x y
  rw [Module.End.mem_eigenspace_iff.mp hx, Module.End.mem_eigenspace_iff.mp hy] at h
  simp only [map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply] at h
  have h' : (starRingEnd ℂ z * w - 1) * B.sesqComplexification x y = 0 := by
    linear_combination h
  exact (mul_eq_zero.mp h').resolve_left (sub_ne_zero.mpr hzw)

/-- A real skew-adjoint endomorphism remains skew-adjoint for the sesquilinear
complexification. Neither symmetry nor nondegeneracy of the form is required. -/
theorem sesqComplexification_baseChange_left_of_skewAdjoint {f : V →ₗ[ℝ] V}
    (hf : ∀ v w, B (f v) w = -B v (f w)) (x y : ℂ ⊗[ℝ] V) :
    B.sesqComplexification (f.baseChange ℂ x) y =
      -B.sesqComplexification x (f.baseChange ℂ y) := by
  induction x using TensorProduct.inductionOn with
  | tmul c v =>
    induction y using TensorProduct.inductionOn with
    | tmul d w => simp [sesqComplexification_tmul_tmul, hf]
    | add y z hy hz => simp only [map_add, hy, hz, neg_add_rev, add_comm]
  | add x z hx hz =>
    simp only [map_add, LinearMap.add_apply, hx, hz, neg_add_rev, add_comm]

/-- Eigenvectors of a complexified skew-adjoint endomorphism are orthogonal unless their
eigenvalues satisfy `conj z + w = 0`. -/
theorem sesqComplexification_eq_zero_of_mem_eigenspace_of_skewAdjoint {f : V →ₗ[ℝ] V}
    (hf : ∀ v w, B (f v) w = -B v (f w)) {z w : ℂ}
    (hzw : starRingEnd ℂ z + w ≠ 0) {x y : ℂ ⊗[ℝ] V}
    (hx : x ∈ Module.End.eigenspace (f.baseChange ℂ) z)
    (hy : y ∈ Module.End.eigenspace (f.baseChange ℂ) w) :
    B.sesqComplexification x y = 0 := by
  have h := B.sesqComplexification_baseChange_left_of_skewAdjoint hf x y
  rw [Module.End.mem_eigenspace_iff.mp hx, Module.End.mem_eigenspace_iff.mp hy] at h
  simp only [map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply] at h
  have h' : (starRingEnd ℂ z + w) * B.sesqComplexification x y = 0 := by
    linear_combination h
  exact (mul_eq_zero.mp h').resolve_left hzw

/-! ### Hermitian symmetry and positivity -/

variable {B}

/-- **The sesquilinear complexification of a symmetric form is Hermitian.** -/
theorem IsSymm.sesqComplexification (hB : B.IsSymm) : B.sesqComplexification.IsSymm := by
  refine LinearMap.isSymm_def.mpr fun x y => ?_
  rw [sesqComplexification_apply, sesqComplexification_apply, ← baseChange_tmulConj_tmulConj,
    tmulConj_tmulConj]
  exact (isSymm_iff.mpr (IsSymm.baseChange ℂ (isSymm_iff.mp hB))).eq x (tmulConj V y)

/-- **The diagonal of the sesquilinear complexification of a symmetric form**: writing a vector
of the complexification as `a + i b` with `a`, `b` real, `h (a + i b, a + i b)` is the real
number `B (a, a) + B (b, b)`. -/
theorem sesqComplexification_one_tmul_add_I_tmul_self (hB : B.IsSymm) (a b : V) :
    B.sesqComplexification ((1 : ℂ) ⊗ₜ a + Complex.I ⊗ₜ b) ((1 : ℂ) ⊗ₜ a + Complex.I ⊗ₜ b) =
      ((B a a + B b b : ℝ) : ℂ) := by
  have hba : B b a = B a b := hB.eq b a
  simp only [map_add, LinearMap.add_apply, sesqComplexification_tmul_tmul, map_one,
    Complex.conj_I, hba, Complex.ofReal_add]
  linear_combination (-(B b b : ℂ)) * Complex.I_mul_I

/-- **The diagonal of the bilinear complexification of a symmetric form**: writing a vector of the
complexification as `a + i b` with `a`, `b` real,
`B_ℂ (a + i b, a + i b) = B (a, a) - B (b, b) + 2 i B (a, b)`. -/
theorem baseChange_one_tmul_add_I_tmul_self (hB : B.IsSymm) (a b : V) :
    B.baseChange ℂ ((1 : ℂ) ⊗ₜ a + Complex.I ⊗ₜ b) ((1 : ℂ) ⊗ₜ a + Complex.I ⊗ₜ b) =
      ((B a a - B b b : ℝ) : ℂ) + ((2 * B a b : ℝ) : ℂ) * Complex.I := by
  have hba : B b a = B a b := hB.eq b a
  simp only [map_add, LinearMap.add_apply, baseChange_tmul, hba, Complex.real_smul]
  push_cast
  linear_combination (B b b : ℂ) * Complex.I_mul_I

/-- **The polar form of a complexified quadratic form against complex conjugation**: for a
symmetric real bilinear form `B` and a quadratic form `Q` with `Q v = B v v`,
`polar (Q.baseChange ℂ) (conj x) y = 2 * B.sesqComplexification x y`. -/
theorem _root_.QuadraticForm.polar_baseChange_tmulConj_eq_two_mul_sesqComplexification
    {Q : QuadraticForm ℝ V} (hB : B.IsSymm) (hQB : ∀ v, Q v = B v v) (x y : ℂ ⊗[ℝ] V) :
    QuadraticMap.polar (Q.baseChange ℂ) (tmulConj V x) y =
      2 * B.sesqComplexification x y := by
  have hQ : Q = B.toQuadraticMap := QuadraticMap.ext hQB
  rw [hQ, ← QuadraticMap.polarBilin_apply_apply, ← QuadraticMap.two_nsmul_associated ℂ,
    QuadraticMap.coe_associatedHom, QuadraticForm.associated_baseChange,
    QuadraticMap.associated_left_inverse ℝ hB.eq, LinearMap.smul_apply, LinearMap.smul_apply,
    nsmul_eq_mul, Nat.cast_ofNat, ← sesqComplexification_apply]

/-- **The sesquilinear complexification of a positive semidefinite form is positive
semidefinite.** -/
theorem IsPosSemidef.sesqComplexification (hB : B.IsPosSemidef) :
    B.sesqComplexification.IsPosSemidef where
  isSymm := hB.isSymm.sesqComplexification
  isNonneg := ⟨fun x => by
    obtain ⟨a, b, rfl⟩ := exists_one_tmul_add_I_tmul x
    rw [sesqComplexification_one_tmul_add_I_tmul_self hB.isSymm a b]
    exact Complex.zero_le_real.mpr (add_nonneg (hB.isNonneg.nonneg a) (hB.isNonneg.nonneg b))⟩

/-- **The sesquilinear complexification of a positive definite symmetric form is positive
definite.** -/
theorem sesqComplexification_self_pos (hB : B.IsSymm) (hpos : B.toQuadraticMap.PosDef)
    {x : ℂ ⊗[ℝ] V} (hx : x ≠ 0) : 0 < B.sesqComplexification x x := by
  obtain ⟨a, b, rfl⟩ := exists_one_tmul_add_I_tmul x
  rw [sesqComplexification_one_tmul_add_I_tmul_self hB a b, Complex.zero_lt_real]
  have hnonneg (c : V) : 0 ≤ B c c := hpos.nonneg c
  have hpos' {c : V} (hc : c ≠ 0) : 0 < B c c := hpos c hc
  have hab : a ≠ 0 ∨ b ≠ 0 := by
    contrapose! hx
    simp [hx.1, hx.2]
  rcases hab with h | h <;> linarith [hpos' h, hnonneg a, hnonneg b]

end LinearMap.BilinForm
