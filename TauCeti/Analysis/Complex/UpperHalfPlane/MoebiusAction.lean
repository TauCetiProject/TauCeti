/-
Copyright (c) 2026 Chris Birkbeck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck, The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.ConjJ.Basic
import TauCeti.Algebra.Field.LinearFractional
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.GLPos.Basic

/-!
# The Möbius action and signed denominators

Mathlib's `UpperHalfPlane.σ` sends a matrix `g : GL(2, ℝ)` to the automorphism of `ℂ` which is
the identity when `det g` is positive and complex conjugation otherwise. It is the twist that
makes the Möbius action of a negative-determinant matrix antiholomorphic, and it is carried
through the weight-`k` slash action of a general real matrix.

The conjugation is trivial on congruence subgroups, the semigroups `Δ₀(N)` of the Hecke
theory, and the scaling matrices `diag(d, 1)` for `d > 0`. For any real invertible matrix,
the signed denominator map combines `σ g` with multiplication by `denom g τ`.

## Main results

* `UpperHalfPlane.σ_eq_refl_of_det_pos`: `σ g = ContinuousAlgEquiv.refl ℝ ℂ` for `0 < det g`.
* `UpperHalfPlane.smul_eq_smul_of_coe_eq_smul`: matrices in `GL(2, ℝ)` differing by a nonzero
  scalar act identically on `ℍ`.
* `UpperHalfPlane.ofReal_mul_add_eq_zero_iff`: `m z + n = 0` for real `m`, `n` and `z ∈ ℍ` only
  when `m = n = 0`, the `iff` form of Mathlib's `UpperHalfPlane.linear_ne_zero`.
* `UpperHalfPlane.denom_sub_conj_denom`: the automorphy factor `j = c z + d` satisfies
  `j - conj j = 2 i c Im z`.
* `UpperHalfPlane.ofReal_im_smul`: `Im (g • z) = |det g| · Im z / (j · conj j)`, as an identity in
  `ℂ`.
* `UpperHalfPlane.num_sub_smul_mul_denom`: the difference formula
  `g • z - g • τ = det g · (z - τ) / ((cz + d)(cτ + d))` for `det g > 0`, with the denominator of
  `g • z` cleared.
* `UpperHalfPlane.smul_eq_vadd_smul_of_apply_one_zero_eq_zero`: an upper triangular real matrix
  of positive determinant acts by scaling by `a / d` followed by translation by `b / d`.
* `UpperHalfPlane.coe_smul_of_apply_zero_one_eq_zero`: an upper triangular element
  `!![a, b; 0, a⁻¹]` of `SL(2, ℝ)` acts on `ℍ` by `τ ↦ a ^ 2 * τ + a * b`.
* `UpperHalfPlane.J_smul_re`, `UpperHalfPlane.J_smul_im`, `UpperHalfPlane.J_smul_J_smul`: the
  involution `J : z ↦ -conj z` negates the real part, preserves the imaginary part, and is an
  involution of `ℍ`.
* `UpperHalfPlane.J_notMem_glPos`: the matrix `J` does not have positive determinant.
* `UpperHalfPlane.val_J_mul_mul_val_J`: conjugation by `J` changes the signs of the off-diagonal
  entries of a matrix.
* `Matrix.SpecialLinearGroup.J_mul_mapGL_mul_J`, `Matrix.SpecialLinearGroup.inv_J_mul_mapGL_mul_J`,
  `Matrix.SpecialLinearGroup.J_mul_mapGL`: conjugation by `J` realizes `conjJ` on the image of
  `SL(2, R)` in `GL(2, ℝ)`.
* `ModularGroup.sl_smul_set`: the `SL(2, ℤ)`-action on subsets of `ℍ` is the `GL(2, ℝ)`-action
  along the coercion, the pointwise-image counterpart of Mathlib's `ModularGroup.sl_moeb`.
* `ModularGroup.smul_eq_smul_of_eq_or_eq_neg`: elements of `SL(2, ℤ)` that agree up to sign act
  alike on `ℍ`.
* `Matrix.SpecialLinearGroup.toGL_smul`, `Matrix.SpecialLinearGroup.mapGL_smul`: the
  `SL(2, ℝ)`- and `SL(2, R)`-actions on `ℍ` agree with the `GL(2, ℝ)`-action of the underlying
  matrix, generalizing Mathlib's `ModularGroup.sl_moeb`.
* `Matrix.SpecialLinearGroup.normSq_smul_I` expresses the squared modulus of the image of
  `i` as the ratio of the squared row lengths after mapping the entries to ℝ.
* `Matrix.GeneralLinearGroup.normSq_denom_I`, `Matrix.GeneralLinearGroup.im_smul_I`: for
  `g = !![a, b; c, d]` in `GL(2, ℝ)`, the squared modulus of `c i + d` is `c ^ 2 + d ^ 2`, and the
  imaginary part of `g • i` is `|det g| / (c ^ 2 + d ^ 2)`.
* `Matrix.SpecialLinearGroup.map_intCastRingHom_smul`: an integral matrix acts on `ℍ` as its
  image in `SL(2, ℝ)`.
* `UpperHalfPlane.coe_specialLinearGroup_int_apply`: an integral matrix `!![a, b; c, d]` acts on
  `ℍ ⊆ ℂ` by `τ ↦ (aτ + b) / (cτ + d)`, its entries cast from `ℤ`.
* `UpperHalfPlane.num_mul`, `UpperHalfPlane.moebius_mul`: off the real line, the numerator of a
  raw Möbius transformation is a cocycle like `UpperHalfPlane.denom_cocycle`, so raw Möbius
  transformations compose like their matrices; `UpperHalfPlane.moebius_im_ne_zero`: they keep
  the imaginary part nonzero.
* `UpperHalfPlane.σ_apply_of_det_pos`, `UpperHalfPlane.σ_apply_of_det_neg`: the automorphism
  `UpperHalfPlane.σ g` is the identity or complex conjugation according to the sign of `det g`.
* `Matrix.GeneralLinearGroup.denomLinear`: the signed denominator map sends `1` and `g • τ` to
  `denom g τ` and `num g τ` by `Matrix.GeneralLinearGroup.denomLinear_apply_one` and
  `Matrix.GeneralLinearGroup.denomLinear_apply_smul`, respectively. The laws
  `Matrix.GeneralLinearGroup.denomLinear_mul` and `UpperHalfPlane.denomLinear_one` describe
  reverse-order composition along the action and evaluation at the identity matrix.
* `Matrix.SpecialLinearGroup.denom_mapGL_mul`: the automorphy factor is a cocycle for the
  `SL(2, R)`-action.
* `ModularGroup.denom_mapGL`: the automorphy factor of `(a b; c d) ∈ SL(2, ℤ)` is `c z + d`.
* `TauCeti.UpperHalfPlane.transformationLawSubgroup`: by that cocycle law, the elements of
  `SL(2, ℝ)` for which a function satisfies the weight-`k` transformation law on all of `ℍ` form a
  subgroup, so that the law need only be checked on generators.
* `TauCeti.sub_ofReal_ne_zero_of_mem_upperHalfPlaneSet`: a point of the upper half-plane differs
  from every real number.
* `TauCeti.bijOn_sub_div_sub_upperHalfPlaneSet`: an ordered pair of real prevertices gives
  a fractional-linear bijection of the upper half-plane.
* `TauCeti.im_neg_one_div_pos`: the inversion `S : τ ↦ -1/τ` maps a complex number with positive
  imaginary part to one with positive imaginary part.
* `ModularGroup.re_S_smul`, `ModularGroup.S_smul_S_smul`: the inversion `S` negates the real
  part up to a `normSq` factor, and is an involution of `ℍ`.
* `ModularGroup.coe_S_smul`, `ModularGroup.coe_T_smul`: `S` and `T` act on `ℍ ⊆ ℂ` by
  `τ ↦ -1 / τ` and `τ ↦ τ + 1`.
* `ModularGroup.sq_smul_smul_eq_vadd_S_smul_vadd`: for `g = !![a, b; c, d] ∈ SL(2, ℤ)` with
  `c ≠ 0`, `c² (g • τ) = a c - 1 / (τ + d / c)`.

## Provenance

The statement and its role follow AINTLIB's `sigma_eq_id_of_pos_det` in the `LeanModularForms`
project
([`LeanModularForms/HeckeRIngs/GL2/HeckeAction.lean`](https://github.com/CBirkbeck/AINTLIB),
commit `2baa76f742bdb4fb8ee323fabba41203bd390e08`, Apache-2.0, Chris Birkbeck), where it
discharges the `σ` branch for the Hecke slash action. The proof is written against the current
pin — `if_pos` is deprecated here in favour of `ite_eq_left`.
-/

public section

open UpperHalfPlane

open scoped MatrixGroups Pointwise ComplexConjugate

namespace UpperHalfPlane

/-- The Möbius-action conjugation `σ` is the identity on matrices of positive determinant:
that is the branch its definition picks. On the other branch `σ` is complex conjugation, which
is where the antiholomorphic behaviour of a negative-determinant Möbius transformation comes
from.

The hypothesis is stated with `Matrix.det` of the underlying matrix rather than with the
`ℝˣ`-valued `GeneralLinearGroup.det`: the two agree by
`Matrix.GeneralLinearGroup.val_det_apply`, which is `simp`, so only this form is in simp-normal
form and only this form makes the lemma usable as a conditional `simp` rule. -/
@[simp]
lemma σ_eq_refl_of_det_pos {g : GL (Fin 2) ℝ}
    (hg : 0 < (g : Matrix (Fin 2) (Fin 2) ℝ).det) : σ g = ContinuousAlgEquiv.refl ℝ ℂ :=
  ite_eq_left (by rwa [Matrix.GeneralLinearGroup.val_det_apply])

/-- An upper triangular real matrix with positive diagonal ratio acts on the upper half-plane
by scaling by `a / d` and then translating by `b / d`. -/
theorem smul_eq_vadd_smul_of_apply_one_zero_eq_zero {g : GL (Fin 2) ℝ} (hg : g 1 0 = 0)
    (hpos : 0 < g 0 0 / g 1 1) (τ : ℍ) :
    g • τ = (g 0 1 / g 1 1 : ℝ) +ᵥ (⟨g 0 0 / g 1 1, hpos⟩ : {x : ℝ // 0 < x}) • τ := by
  have hd : ((g 1 1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr fun h ↦ by
    simp [h] at hpos
  have hdet : 0 < g.det.val := by
    rw [Matrix.GeneralLinearGroup.val_det_apply]
    exact Matrix.GeneralLinearGroup.det_pos_of_apply_one_zero_eq_zero_of_div_pos hg hpos
  apply UpperHalfPlane.ext
  rw [coe_smul_of_det_pos hdet, coe_vadd, coe_pos_real_smul, num, denom, hg]
  simp only [Complex.ofReal_zero, zero_mul, zero_add, Complex.real_smul, Complex.ofReal_div]
  field_simp
  ring

/-- The `SL(2, ℝ)`-action on `ℍ` is the `GL(2, ℝ)`-action of the underlying matrix. -/
@[simp]
theorem _root_.Matrix.SpecialLinearGroup.toGL_smul (g : SL(2, ℝ)) (τ : ℍ) :
    Matrix.SpecialLinearGroup.toGL g • τ = g • τ := by
  -- the action is `MulAction.compHom` along `mapGL ℝ`, and `algebraMap ℝ ℝ` is the identity
  have h : Matrix.SpecialLinearGroup.mapGL ℝ g = Matrix.SpecialLinearGroup.toGL g := by
    ext i j
    simp [Matrix.SpecialLinearGroup.mapGL_coe_matrix]
  rw [MulAction.compHom_smul_def, h]

/-- The `SL(2, R)`-action on `ℍ` is the `GL(2, ℝ)`-action of its image under
`Matrix.SpecialLinearGroup.mapGL`. -/
theorem _root_.Matrix.SpecialLinearGroup.mapGL_smul {R : Type*} [CommRing R] [Algebra R ℝ]
    (g : SL(2, R)) (τ : ℍ) :
    Matrix.SpecialLinearGroup.mapGL ℝ g • τ = g • τ :=
  (MulAction.compHom_smul_def _ _ _).symm

/-- The squared modulus of the image of i is the ratio of the squared row lengths
after mapping the entries to ℝ. -/
theorem _root_.Matrix.SpecialLinearGroup.normSq_smul_I {R : Type*} [CommRing R] [Algebra R ℝ]
    (g : SL(2, R)) :
    Complex.normSq ↑(g • UpperHalfPlane.I) =
      (algebraMap R ℝ (g 0 0) ^ 2 + algebraMap R ℝ (g 0 1) ^ 2) /
        (algebraMap R ℝ (g 1 0) ^ 2 + algebraMap R ℝ (g 1 1) ^ 2) := by
  rw [coe_specialLinearGroup_apply, coe_I, Complex.normSq_div]
  simp only [add_comm (_ * Complex.I) _, Complex.normSq_add_mul_I]
  rw [add_comm, add_comm (algebraMap R ℝ (g 1 1) ^ 2)]

/-- The squared modulus of the automorphy factor `c i + d` of `g = !![a, b; c, d]` in `GL(2, ℝ)` at
`i` is `c ^ 2 + d ^ 2`. -/
theorem _root_.Matrix.GeneralLinearGroup.normSq_denom_I (g : GL (Fin 2) ℝ) :
    Complex.normSq (denom g UpperHalfPlane.I) = g 1 0 ^ 2 + g 1 1 ^ 2 := by
  rw [denom, coe_I, add_comm, Complex.normSq_add_mul_I, add_comm]

/-- The imaginary part of the translate of `i` by `g = !![a, b; c, d]` in `GL(2, ℝ)` is
`|det g| / (c ^ 2 + d ^ 2)`. -/
theorem _root_.Matrix.GeneralLinearGroup.im_smul_I (g : GL (Fin 2) ℝ) :
    (g • UpperHalfPlane.I).im = |g.det.val| / (g 1 0 ^ 2 + g 1 1 ^ 2) := by
  rw [im_smul_eq_div_normSq, g.normSq_denom_I, I_im, mul_one]

/-- An integral matrix acts on `ℍ` as its image in `SL(2, ℝ)`. -/
theorem _root_.Matrix.SpecialLinearGroup.map_intCastRingHom_smul (g : SL(2, ℤ)) (τ : ℍ) :
    Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) g • τ = g • τ := by
  ext1
  simp [coe_specialLinearGroup_apply]

/-- An integral matrix `!![a, b; c, d]` acts on `ℍ ⊆ ℂ` by `τ ↦ (aτ + b) / (cτ + d)`, its entries
cast from `ℤ`: `coe_specialLinearGroup_apply` at `R = ℤ`. -/
theorem coe_specialLinearGroup_int_apply (g : SL(2, ℤ)) (τ : ℍ) :
    ((g • τ : ℍ) : ℂ) = ((g 0 0 : ℂ) * τ + g 0 1) / ((g 1 0 : ℂ) * τ + g 1 1) := by
  simp [coe_specialLinearGroup_apply]

/-- The automorphy factor is a cocycle for the `SL(2, R)`-action on `ℍ`:
`denom (a * b) τ = denom a (b • τ) * denom b τ`. -/
theorem _root_.Matrix.SpecialLinearGroup.denom_mapGL_mul {R : Type*} [CommRing R] [Algebra R ℝ]
    (a b : SL(2, R)) (τ : ℍ) :
    denom (Matrix.SpecialLinearGroup.mapGL ℝ (a * b)) τ =
      denom (Matrix.SpecialLinearGroup.mapGL ℝ a) ((b • τ : ℍ) : ℂ) *
        denom (Matrix.SpecialLinearGroup.mapGL ℝ b) τ := by
  rw [map_mul, denom_cocycle_σ,
    σ_eq_refl_of_det_pos (by rw [← Matrix.GeneralLinearGroup.val_det_apply]; simp),
    ContinuousAlgEquiv.refl_apply, Matrix.SpecialLinearGroup.mapGL_smul]

/-- At a fixed point `τ` of `g`, the automorphy factor of `g ^ n` is the `n`-th power of that of
`g`, by the cocycle relation `Matrix.SpecialLinearGroup.denom_mapGL_mul`. -/
theorem _root_.Matrix.SpecialLinearGroup.denom_mapGL_pow_of_smul_eq_self {R : Type*} [CommRing R]
    [Algebra R ℝ] {g : SL(2, R)} {τ : ℍ} (hgτ : g • τ = τ) (n : ℕ) :
    denom (Matrix.SpecialLinearGroup.mapGL ℝ (g ^ n)) τ =
      denom (Matrix.SpecialLinearGroup.mapGL ℝ g) τ ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, Matrix.SpecialLinearGroup.denom_mapGL_mul, hgτ, ih, pow_succ]

/-- The orientation-reversing involution `J : z ↦ -conj z` negates the real part. -/
@[simp]
theorem J_smul_re (τ : ℍ) : (J • τ).re = -τ.re := by
  rw [← coe_re, coe_J_smul, Complex.neg_re, Complex.conj_re, coe_re]

/-- The orientation-reversing involution `J : z ↦ -conj z` preserves the imaginary part. -/
@[simp]
theorem J_smul_im (τ : ℍ) : (J • τ).im = τ.im := by
  rw [← coe_im, coe_J_smul, Complex.neg_im, Complex.conj_im, neg_neg, coe_im]

/-- The map `J : z ↦ -conj z` is an involution of `ℍ`, as `J ^ 2 = 1`. -/
@[simp]
theorem J_smul_J_smul (τ : ℍ) : J • J • τ = τ := by
  rw [← mul_smul, ← sq, J_sq, one_smul]

/-- The matrix `J = diag(-1, 1)` has negative determinant. -/
theorem J_notMem_glPos : J ∉ GL(2, ℝ)⁺ := by
  rw [Matrix.mem_glpos, det_J]
  norm_num

/-- Conjugation by `J = diag(-1, 1)` changes the signs of the off-diagonal entries of a matrix. -/
theorem val_J_mul_mul_val_J (M : Matrix (Fin 2) (Fin 2) ℝ) :
    (J : Matrix (Fin 2) (Fin 2) ℝ) * M * J = !![M 0 0, -M 0 1; -M 1 0, M 1 1] := by
  rw [val_J, Matrix.eta_fin_two M]
  simp

/-- Conjugation by `J` realizes `conjJ` on the image of `SL(2, R)` in `GL(2, ℝ)`. -/
theorem _root_.Matrix.SpecialLinearGroup.J_mul_mapGL_mul_J {R : Type*} [CommRing R]
    [Algebra R ℝ] (γ : SL(2, R)) :
    J * Matrix.SpecialLinearGroup.mapGL ℝ γ * J =
      Matrix.SpecialLinearGroup.mapGL ℝ (Matrix.SpecialLinearGroup.conjJ γ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [J, Matrix.SpecialLinearGroup.mapGL_coe_matrix, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.vecMul, dotProduct]

/-- `J` intertwines the image of `γ ∈ SL(2, R)` in `GL(2, ℝ)` with that of `conjJ γ`. -/
theorem _root_.Matrix.SpecialLinearGroup.J_mul_mapGL {R : Type*} [CommRing R] [Algebra R ℝ]
    (γ : SL(2, R)) :
    J * Matrix.SpecialLinearGroup.mapGL ℝ γ =
      Matrix.SpecialLinearGroup.mapGL ℝ (Matrix.SpecialLinearGroup.conjJ γ) * J := by
  rw [← Matrix.SpecialLinearGroup.J_mul_mapGL_mul_J, mul_assoc, ← sq, J_sq, mul_one]

/-- Conjugation by `J` realizes `conjJ`, with `J⁻¹` on the left, as for the inner automorphism. -/
theorem _root_.Matrix.SpecialLinearGroup.inv_J_mul_mapGL_mul_J {R : Type*} [CommRing R]
    [Algebra R ℝ] (γ : SL(2, R)) :
    J⁻¹ * Matrix.SpecialLinearGroup.mapGL ℝ γ * J =
      Matrix.SpecialLinearGroup.mapGL ℝ (Matrix.SpecialLinearGroup.conjJ γ) := by
  rw [inv_eq_of_mul_eq_one_left (by rw [← sq, J_sq] : J * J = 1),
    Matrix.SpecialLinearGroup.J_mul_mapGL_mul_J]

/-- A real linear combination `m z + n` of a point `z` of the upper half-plane and `1` vanishes only
when both coefficients do, as `z` is not real: the `iff` form of `UpperHalfPlane.linear_ne_zero`. -/
theorem ofReal_mul_add_eq_zero_iff (z : ℍ) {m n : ℝ} : (m : ℂ) * z + n = 0 ↔ m = 0 ∧ n = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  -- the imaginary part `m (im z)` of `m z + n` vanishes only for `m = 0`
  obtain rfl : m = 0 := by simpa [z.im_ne_zero] using congrArg Complex.im h
  simpa using h

/-- The automorphy factor `j = c z + d` of a real matrix satisfies `j - conj j = 2 i c Im z`. -/
theorem denom_sub_conj_denom (g : GL (Fin 2) ℝ) (z : ℂ) :
    denom g z - conj (denom g z) = 2 * Complex.I * (g 1 0 : ℂ) * z.im := by
  rw [denom, map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal,
    add_sub_add_right_eq_sub, ← mul_sub, Complex.sub_conj]
  push_cast
  ring

/-- `Im (g • z) = |det g| · Im z / (j · conj j)` in `ℂ`, for the automorphy factor `j = c z + d`:
the form of `UpperHalfPlane.im_smul_eq_div_normSq` for computations with `j` and its conjugate. -/
theorem ofReal_im_smul (g : GL (Fin 2) ℝ) (z : ℍ) :
    ((g • z).im : ℂ) = (|g.det.val| : ℝ) * z.im / (denom g z * conj (denom g z)) := by
  rw [im_smul_eq_div_normSq, Complex.mul_conj, Complex.ofReal_div, Complex.ofReal_mul]

/-- For `g = !![a, b; c, d]` of positive determinant,
`(az + b) - (g • τ)(cz + d) = det g · (z - τ) / (cτ + d)`: dividing by `cz + d` gives the
difference formula `g • z - g • τ = det g · (z - τ) / ((cz + d)(cτ + d))`, in the form that
clears the denominator of `g • z`. -/
theorem num_sub_smul_mul_denom {g : GL (Fin 2) ℝ} (hg : 0 < (g : Matrix (Fin 2) (Fin 2) ℝ).det)
    (τ z : ℍ) :
    num g z - (g • τ : ℍ) * denom g z =
      ((g : Matrix (Fin 2) (Fin 2) ℝ).det : ℂ) * ((z : ℂ) - τ) / denom g τ := by
  rw [coe_smul_of_det_pos (by rwa [Matrix.GeneralLinearGroup.val_det_apply]),
    eq_div_iff (denom_ne_zero g τ)]
  field_simp [denom_ne_zero g τ]
  simp only [num, denom, Matrix.det_fin_two, Complex.ofReal_sub, Complex.ofReal_mul]
  ring

/-- **The displacement between two images under a matrix of positive determinant**: the
displacement of `g • τ` from `g • z` is that of `τ` from `z` scaled by
`det g / (denom g τ * denom g z)`. -/
theorem coe_smul_sub_coe_smul {g : GL (Fin 2) ℝ} (hdet : 0 < g.det.val) (z τ : ℍ) :
    ((g • τ : ℍ) : ℂ) - (g • z : ℍ) = g.det.val * ((τ : ℂ) - z) / (denom g τ * denom g z) := by
  rw [coe_smul_of_det_pos hdet τ, div_sub' (denom_ne_zero g τ), mul_comm (denom g τ),
    num_sub_smul_mul_denom (by rwa [← Matrix.GeneralLinearGroup.val_det_apply]) z τ, div_div,
    mul_comm (denom g z), Matrix.GeneralLinearGroup.val_det_apply]

/-- **The displacement from `conj (g • z)` under a matrix of positive determinant**: the
displacement of `g • τ` from `conj (g • z)` is that of `τ` from `conj z` scaled by
`det g / (denom g τ * conj (denom g z))`. Since `g` has real entries, its Möbius transformation
carries `conj z` to `conj (g • z)`, and this is the difference formula at `conj z`. -/
theorem coe_smul_sub_conj_smul {g : GL (Fin 2) ℝ} (hdet : 0 < g.det.val) (z τ : ℍ) :
    ((g • τ : ℍ) : ℂ) - conj ((g • z : ℍ) : ℂ) =
      g.det.val * ((τ : ℂ) - conj (z : ℂ)) / (denom g τ * conj (denom g z)) := by
  have hj : conj (denom g z) ≠ 0 := (map_ne_zero _).mpr (denom_ne_zero g z)
  have hjτ := denom_ne_zero g τ
  rw [coe_smul_of_det_pos hdet, coe_smul_of_det_pos hdet, map_div₀]
  simp only [num, denom, map_add, map_mul, Complex.conj_ofReal] at hj hjτ ⊢
  rw [TauCeti.moebius_sub_moebius hj hjτ]
  simp [Matrix.det_fin_two]

/-- **An upper triangular element of `SL(2, ℝ)` acts on `ℍ` by a real affine map**: if
`g = !![a, b; 0, a⁻¹]`, then `g • τ = a ^ 2 * τ + a * b`. This is the explicit form of Mathlib's
`UpperHalfPlane.exists_SL2_smul_eq_of_apply_zero_one_eq_zero`. -/
theorem coe_smul_of_apply_zero_one_eq_zero {g : SL(2, ℝ)} (hg : g 1 0 = 0) (τ : ℍ) :
    ((g • τ : ℍ) : ℂ) = (g 0 0 : ℂ) ^ 2 * τ + g 0 0 * g 0 1 := by
  have hdet : (g 0 0 : ℂ) * g 1 1 = 1 := by
    have h := g.det_coe
    rw [Matrix.det_fin_two, hg, mul_zero, sub_zero] at h
    exact_mod_cast h
  have h11 : (g 1 1 : ℂ) ≠ 0 := right_ne_zero_of_mul_eq_one hdet
  rw [coe_specialLinearGroup_apply, hg]
  simp only [Algebra.algebraMap_self, RingHom.id_apply, Complex.ofReal_zero, zero_mul, zero_add]
  field_simp
  linear_combination (-((g 0 0 : ℂ) * τ + g 0 1)) * hdet

/-- Scalar action invariance for `GL (Fin 2) ℝ`: a matrix that is a scalar multiple of another
acts identically on `ℍ`, through Mathlib's scalar-matrix action `glScalar_smul`. The scalar is
necessarily nonzero, since an invertible matrix is not zero. -/
lemma smul_eq_smul_of_coe_eq_smul {g h : GL (Fin 2) ℝ} {c : ℝ}
    (h_eq : ((h : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
      c • ((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ))
    (τ : ℍ) :
    h • τ = g • τ := by
  have hc : c ≠ 0 := by
    rintro rfl
    rw [zero_smul] at h_eq
    exact h.ne_zero h_eq
  have h_mul : h = Matrix.GeneralLinearGroup.scalar (Fin 2) (Units.mk0 c hc) * g := by
    refine Units.ext ?_
    rw [Units.val_mul, Matrix.GeneralLinearGroup.coe_scalar, h_eq]
    ext i j
    simp [Matrix.scalar, Matrix.diagonal_mul]
  rw [h_mul, mul_smul, glScalar_smul]

/-- A raw Möbius transformation `z ↦ (a z + b) / (c z + d)` of `GL(2, ℝ)` keeps the imaginary
part of a non-real complex number nonzero. -/
theorem moebius_im_ne_zero (g : GL (Fin 2) ℝ) {z : ℂ} (hz : z.im ≠ 0) :
    (num g z / denom g z).im ≠ 0 := by
  rw [moebius_im]
  exact div_ne_zero (mul_ne_zero g.det.ne_zero hz) (normSq_denom_ne_zero g hz)

/-- The numerator of a raw Möbius transformation transforms like the denominator: this is
the companion of `UpperHalfPlane.denom_cocycle`. -/
theorem num_mul (g h : GL (Fin 2) ℝ) {z : ℂ} (hz : z.im ≠ 0) :
    num (g * h) z = num g (num h z / denom h z) * denom h z := by
  have hd := denom_ne_zero_of_im h hz
  simp only [num, denom, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, Complex.ofReal_add,
    Complex.ofReal_mul] at hd ⊢
  field_simp
  ring

/-- Raw Möbius transformations `z ↦ (a z + b) / (c z + d)` of `GL(2, ℝ)` compose on non-real
complex numbers like the matrices. -/
theorem moebius_mul (g h : GL (Fin 2) ℝ) {z : ℂ} (hz : z.im ≠ 0) :
    num (g * h) z / denom (g * h) z =
      num g (num h z / denom h z) / denom g (num h z / denom h z) := by
  rw [num_mul g h hz, denom_cocycle g h hz,
    mul_div_mul_right _ _ (denom_ne_zero_of_im h hz)]

/-- For positive determinant, the automorphism `UpperHalfPlane.σ g` of `ℂ` is the identity. -/
theorem σ_apply_of_det_pos {g : GL (Fin 2) ℝ} (hg : 0 < g.det.val) (z : ℂ) : σ g z = z := by
  rw [σ, ite_eq_left hg, ContinuousAlgEquiv.refl_apply]

/-- For negative determinant, the automorphism `UpperHalfPlane.σ g` of `ℂ` is complex
conjugation. -/
theorem σ_apply_of_det_neg {g : GL (Fin 2) ℝ} (hg : g.det.val < 0) (z : ℂ) :
    σ g z = conj z := by
  rw [σ, ite_eq_right hg.not_gt, Complex.conjCAE_apply]

end UpperHalfPlane

namespace Matrix.GeneralLinearGroup

/-- The real-linear signed denominator map `z ↦ denom g τ * σ g z`. -/
noncomputable def denomLinear (g : GL (Fin 2) ℝ) (τ : ℍ) : ℂ →ₗ[ℝ] ℂ :=
  (LinearMap.mulLeft ℝ (denom g τ)).comp (σ g).toLinearEquiv.toLinearMap

/-- The signed denominator map is multiplication by `denom g τ` after applying `σ g`. -/
theorem denomLinear_apply (g : GL (Fin 2) ℝ) (τ : ℍ) (z : ℂ) :
    g.denomLinear τ z = denom g τ * σ g z := by
  simp only [denomLinear, LinearMap.comp_apply, LinearMap.mulLeft_apply,
    LinearEquiv.coe_toLinearMap, AlgEquiv.coe_toLinearEquiv, ContinuousAlgEquiv.coe_toAlgEquiv]

/-- The signed denominator map sends `1` to the denominator. -/
@[simp]
theorem denomLinear_apply_one (g : GL (Fin 2) ℝ) (τ : ℍ) :
    g.denomLinear τ 1 = denom g τ := by
  rw [denomLinear_apply, map_one, mul_one]

/-- The signed denominator map sends the transformed period `g • τ` to the numerator. -/
@[simp]
theorem denomLinear_apply_smul (g : GL (Fin 2) ℝ) (τ : ℍ) :
    g.denomLinear τ ↑(g • τ) = num g τ := by
  rw [denomLinear_apply, coe_smul, σ_sq, mul_div_cancel₀ _ (denom_ne_zero g τ)]

/-- The signed denominator maps compose in reverse order along the Möbius action. -/
theorem denomLinear_mul (g h : GL (Fin 2) ℝ) (τ : ℍ) :
    (g * h).denomLinear τ = (h.denomLinear τ).comp (g.denomLinear (h • τ)) := by
  ext1 z
  simp only [LinearMap.comp_apply, denomLinear_apply, denom_cocycle_σ, σ_mul, map_mul]
  rw [σ_mul_comm g h, mul_assoc, mul_left_comm]

end Matrix.GeneralLinearGroup

/-- The signed denominator map for the identity matrix is the identity linear map. -/
@[simp]
theorem UpperHalfPlane.denomLinear_one (τ : ℍ) :
    (1 : GL (Fin 2) ℝ).denomLinear τ = LinearMap.id := by
  ext1 z
  simpa only [Matrix.GeneralLinearGroup.denomLinear_apply, denom_one, one_mul,
    LinearMap.id_apply, σ_sq] using σ_mul 1 1 z

namespace TauCeti.UpperHalfPlane

/-- **The subgroup of the transformation law.** The elements `g ∈ SL(2, ℝ)` for which `f`
satisfies the weight-`k` transformation law `f (g • τ) = denom g τ ^ k * f τ` on all of `ℍ` form
a subgroup, by the cocycle law of the automorphy factor
(`Matrix.SpecialLinearGroup.denom_mapGL_mul`). -/
def transformationLawSubgroup (k : ℤ) (f : ℍ → ℂ) : Subgroup SL(2, ℝ) where
  carrier := {g | ∀ τ : ℍ, f (g • τ) = denom (Matrix.SpecialLinearGroup.mapGL ℝ g) τ ^ k * f τ}
  mul_mem' {a b} ha hb τ := by
    rw [mul_smul, ha, hb, ← mul_assoc, ← mul_zpow, ← Matrix.SpecialLinearGroup.denom_mapGL_mul]
  one_mem' τ := by simp
  inv_mem' {a} ha τ := by
    have h := ha (a⁻¹ • τ)
    have hd := Matrix.SpecialLinearGroup.denom_mapGL_mul a a⁻¹ τ
    rw [smul_inv_smul] at h
    rw [mul_inv_cancel, map_one, denom_one] at hd
    rw [h, ← mul_assoc, ← mul_zpow, mul_comm (denom (Matrix.SpecialLinearGroup.mapGL ℝ a⁻¹) τ),
      ← hd, one_zpow, one_mul]

@[simp]
theorem mem_transformationLawSubgroup {k : ℤ} {f : ℍ → ℂ} {g : SL(2, ℝ)} :
    g ∈ transformationLawSubgroup k f ↔
      ∀ τ : ℍ, f (g • τ) = denom (Matrix.SpecialLinearGroup.mapGL ℝ g) τ ^ k * f τ :=
  Iff.rfl

end TauCeti.UpperHalfPlane

namespace ModularGroup

/-- **The `SL(2, ℤ)`-action on subsets of `ℍ` is the `GL(2, ℝ)`-action along the coercion**, the
pointwise-image counterpart of `ModularGroup.sl_moeb`. This is useful as a rewrite even though
the two actions are definitionally equal. -/
@[simp]
theorem sl_smul_set (γ : SL(2, ℤ)) (S : Set ℍ) : γ • S = (γ : GL (Fin 2) ℝ) • S := (rfl)

/-- The automorphy factor of the image of `γ = (a b; c d) ∈ SL(2, ℤ)` in `GL(2, ℝ)` under
`Matrix.SpecialLinearGroup.mapGL` is `c z + d`, the `mapGL` counterpart of Mathlib's
`ModularGroup.denom_apply`. -/
theorem denom_mapGL (γ : SL(2, ℤ)) (z : ℂ) :
    denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) z = (γ 1 0 : ℂ) * z + γ 1 1 := by
  simp only [denom, Matrix.SpecialLinearGroup.mapGL_coe_matrix, algebraMap_int_eq,
    Matrix.SpecialLinearGroup.map_apply_coe, Int.coe_castRingHom, Matrix.map_apply,
    Complex.ofReal_intCast]

/-- Elements of `SL(2, ℤ)` that agree up to sign act alike on `ℍ`, since `-1` acts trivially
(`ModularGroup.SL_neg_smul`). This absorbs the sign ambiguity `g = k ∨ g = -k` in the cases of
Mathlib's classification `ModularGroup.cases_of_mem_fd_smul_mem_fd`. -/
theorem smul_eq_smul_of_eq_or_eq_neg {g k : SL(2, ℤ)} {z : ℍ} (hg : g = k ∨ g = -k) :
    g • z = k • z :=
  hg.elim (· ▸ rfl) (· ▸ SL_neg_smul _ _)

-- Not `@[simp]`: the simpNF linter rewrites the stated LHS through the unconditional simp lemma
-- `ModularGroup.sl_moeb` to the `GL (Fin 2) ℝ`-lifted action, which is not how call sites state
-- the `S`-action.
/-- The inversion `S` negates the real part of every point and divides by its norm-square. -/
lemma re_S_smul (p : ℍ) : (S • p).re = -p.re / Complex.normSq (p : ℂ) := by
  rw [modular_S_smul]
  simp [Complex.inv_re]
  ring

-- Not `@[simp]`: the simpNF linter rewrites the stated LHS through the unconditional simp
-- lemma `ModularGroup.sl_moeb` to the `GL (Fin 2) ℝ`-lifted double action, the same reason
-- `re_S_smul` above is not tagged.
/-- The inversion `S` is an involution of `ℍ`. -/
lemma S_smul_S_smul (p : ℍ) : S • (S • p) = p := by
  rw [← SL_neg_smul, ← S_inv, inv_smul_smul]

-- Not `@[simp]`, for the same reason as `re_S_smul` above.
/-- The inversion `S` acts on `ℍ ⊆ ℂ` by `τ ↦ -1 / τ`. -/
lemma coe_S_smul (τ : ℍ) : ((S • τ : ℍ) : ℂ) = -1 / τ := by
  rw [modular_S_smul, coe_mk, neg_div, one_div, inv_neg]

-- Not `@[simp]`, for the same reason as `re_S_smul` above.
/-- The translation `T` acts on `ℍ ⊆ ℂ` by `τ ↦ τ + 1`. -/
lemma coe_T_smul (τ : ℍ) : ((T • τ : ℍ) : ℂ) = τ + 1 := by
  rw [modular_T_smul, coe_vadd, add_comm, Complex.ofReal_one]

/-- For `g = !![a, b; c, d] ∈ SL(2, ℤ)` with `c ≠ 0`, scaling `g • τ` by `c²` gives
`a c - 1 / (τ + d / c)`: in terms of the actions on `ℍ`,
`c² • (g • τ) = a c +ᵥ S • (d / c +ᵥ τ)`. This is an explicit form of Mathlib's
`UpperHalfPlane.exists_SL2_smul_eq_of_apply_zero_one_ne_zero`, adapted to reading `g • τ` near
the cusp `a / c` at the scale `c²`. -/
theorem sq_smul_smul_eq_vadd_S_smul_vadd (g : SL(2, ℤ)) (hc : g 1 0 ≠ 0) (τ : ℍ) :
    (⟨(g 1 0 : ℝ) ^ 2, sq_pos_of_ne_zero (Int.cast_ne_zero.mpr hc)⟩ : {r : ℝ // 0 < r}) •
        (g • τ) =
      ((g 0 0 * g 1 0 : ℤ) : ℝ) +ᵥ S • (((g 1 1 : ℝ) / g 1 0) +ᵥ τ) := by
  have hdet : (g 0 0 : ℂ) * g 1 1 - g 0 1 * g 1 0 = 1 := by
    have h := g.det_coe
    rw [Matrix.det_fin_two] at h
    exact_mod_cast h
  have hc' : (g 1 0 : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hc
  have hden : (g 1 0 : ℂ) * τ + g 1 1 ≠ 0 := by
    simpa [denom_apply] using denom_ne_zero g τ
  have hS : ((S • (((g 1 1 : ℝ) / g 1 0) +ᵥ τ) : ℍ) : ℂ) = -((τ : ℂ) + (g 1 1 : ℂ) / g 1 0)⁻¹ := by
    rw [modular_S_smul, coe_mk, coe_vadd, inv_neg]
    push_cast
    ring
  rw [UpperHalfPlane.ext_iff, coe_pos_real_smul, coe_vadd, coe_specialLinearGroup_apply, hS]
  simp only [algebraMap_int_eq, eq_intCast, Complex.ofReal_intCast, Complex.real_smul,
    Complex.ofReal_pow]
  push_cast
  field_simp
  linear_combination -hdet

open Matrix.SpecialLinearGroup in
/-- The bottom row of `(S * T * S⁻¹) ^ r` in `SL₂(ℤ)` has entries `-r` and `1`, so its automorphy
factor at `z` is `-r z + 1`. -/
theorem denom_mapGL_STS_inv_pow (r : ℕ) (z : ℍ) :
    denom (mapGL ℝ ((S * T * S⁻¹ : SL(2, ℤ)) ^ r)) z = -(r : ℂ) * z + 1 := by
  let g : SL(2, ℤ) := (S * T * S⁻¹ : SL(2, ℤ)) ^ r
  have hg : (S * T * S⁻¹ : SL(2, ℤ)) ^ r = g := rfl
  have hp : g = S * T ^ r * S⁻¹ := by simp [g, conj_pow]
  have h10 : (g : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = -(r : ℤ) := by
    rw [hp, ← zpow_natCast]
    simp only [Matrix.SpecialLinearGroup.coe_mul, ModularGroup.S_inv,
      Matrix.SpecialLinearGroup.coe_neg, coe_S, coe_T_zpow]
    norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  have h11 : (g : Matrix (Fin 2) (Fin 2) ℤ) 1 1 = 1 := by
    rw [hp, ← zpow_natCast]
    simp only [Matrix.SpecialLinearGroup.coe_mul, ModularGroup.S_inv,
      Matrix.SpecialLinearGroup.coe_neg, coe_S, coe_T_zpow]
    norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  rw [hg, denom, mapGL_coe_matrix, map_apply_coe]
  simp only [Matrix.map_apply, h10, h11]
  simp [algebraMap_int_eq]

open Matrix.SpecialLinearGroup in
/-- The denominators of `(S T S⁻¹) ^ (n * m)` at a point `z` are pairwise distinct as `m` varies,
for `n > 0`. -/
theorem denom_mapGL_STS_inv_pow_injective {n : ℕ} (hn : 0 < n) (z : ℍ) :
    Function.Injective fun m : ℕ ↦ denom (mapGL ℝ ((S * T * S⁻¹ : SL(2, ℤ)) ^ (n * m))) z :=
  fun m₁ m₂ hm ↦ by
    have him := congrArg Complex.im hm
    simp only [denom_mapGL_STS_inv_pow, Complex.add_im, Complex.one_im, add_zero,
      Complex.neg_im, Complex.mul_im, Complex.natCast_im] at him
    have hmul : ((n * m₁ : ℕ) : ℝ) = ((n * m₂ : ℕ) : ℝ) :=
      mul_right_cancel₀ z.im_ne_zero (by simpa using him)
    exact Nat.eq_of_mul_eq_mul_left hn (Nat.cast_injective hmul)

end ModularGroup

namespace TauCeti

open Complex Function Set

/-- A point of the upper half-plane differs from every real number: the `upperHalfPlaneSet` form
of Mathlib's `UpperHalfPlane.ne_ofReal`. -/
theorem sub_ofReal_ne_zero_of_mem_upperHalfPlaneSet {w : ℂ} (hw : w ∈ upperHalfPlaneSet)
    (p : ℝ) : w - p ≠ 0 :=
  sub_ne_zero.mpr (UpperHalfPlane.ne_ofReal ⟨w, hw⟩ p)

/-- For `p < q`, the real fractional-linear transformation sending `p` to infinity
and `q` to zero preserves the upper half-plane bijectively. -/
theorem bijOn_sub_div_sub_upperHalfPlaneSet {p q : ℝ} (hpq : p < q) :
    BijOn (fun z : ℂ => (z - (q : ℂ)) / (z - (p : ℂ)))
      upperHalfPlaneSet upperHalfPlaneSet := by
  let g : GL (Fin 2) ℝ := Matrix.GeneralLinearGroup.mkOfDetNeZero
    !![1, -q; 1, -p] (by simpa [Matrix.det_fin_two, sub_eq_add_neg, add_comm] using
      (sub_pos.mpr hpq).ne')
  have hg : 0 < g.det.val := by
    simpa [g, Matrix.GeneralLinearGroup.mkOfDetNeZero,
      Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two] using sub_pos.mpr hpq
  have hsemi : Semiconj ((↑) : ℍ → ℂ) (fun z => g • z)
      (fun z : ℂ => (z - (q : ℂ)) / (z - (p : ℂ))) := by
    intro z
    rw [UpperHalfPlane.coe_smul_of_det_pos hg]
    simp [UpperHalfPlane.num, UpperHalfPlane.denom, g,
      Matrix.GeneralLinearGroup.mkOfDetNeZero, sub_eq_add_neg]
  simpa only [UpperHalfPlane.range_coe] using
    hsemi.bijOn_range (MulAction.toPerm g).bijective UpperHalfPlane.coe_injective

/-- `S : τ ↦ -1/τ` preserves the upper half-plane: `0 < (-1/τ).im` whenever `0 < τ.im`. -/
theorem im_neg_one_div_pos {τ : ℂ} (hτ : 0 < τ.im) : 0 < (-1 / τ).im := by
  simpa [neg_div, inv_neg] using UpperHalfPlane.im_inv_neg_coe_pos ⟨τ, hτ⟩

end TauCeti
