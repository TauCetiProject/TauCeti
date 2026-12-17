/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.SymplecticGroup.ConleyZehnder
public import TauCeti.Geometry.Symplectic.Cotangent.Hamilton
public import TauCeti.Geometry.Symplectic.Hamiltonian.Flow
public import TauCeti.Geometry.Symplectic.Hamiltonian.Oscillator.Basic
import Mathlib.Analysis.Calculus.FDeriv.Pow

/-!
# The harmonic oscillator on `T*ℝ` and its Conley–Zehnder index

On the linear cotangent space `T*ℝ = ℝ × ℝ*`, with position `q = x.1` and momentum `p = x.2 1`,
the canonical form `ω = dλ` and the convention `ω(X_H, ·) = -dH`, this file computes the
linearized flow of the harmonic oscillator `H = (q² + p²) / 2` and its Conley–Zehnder index.

* **The flow.** The Hamiltonian vector field of `H` is `p ∂_q - q ∂_p`
  (`TauCeti.hamiltonianVectorField_real_sq_add_momentum_sq_div_two`), whose flow is the clockwise
  rotation `(q, p) ↦ (q cos t + p sin t, -q sin t + p cos t)`, the evolution
  `TauCeti.oscillatorEvolution` of the oscillator on `ℝ × ℝ` read on `T*ℝ`
  (`TauCeti.realCotangentRotation`, `TauCeti.hamiltonianFlow_real_sq_add_momentum_sq_div_two`). It
  is linear, so it is its own linearization.
* **The frame.** The basis `(∂_q, ∂_p)` (`TauCeti.realCotangentBasis`) is symplectic for `ω` in the
  convention `ω(b i, b j) = J i j` of `Matrix.J` (`TauCeti.toMatrix_realCotangentBasis`).
* **The symplectic path.** In this frame the linearized flow has, at every time and every base
  point, the matrix of the realification of `e^{-it}`
  (`TauCeti.toMatrix_fderiv_hamiltonianFlow_real_sq_add_momentum_sq_div_two`). So, for
  `t ∈ [0, 1]`, it is the path `TauCeti.realCotangentRotationPath` of symplectic matrices, and its
  Conley–Zehnder index is `1` (`TauCeti.conleyZehnderIndex_realCotangentRotationPath`), as for the
  clockwise rotation path `exp (t J S)` with `S = -1` of `TauCeti.GLSymplectic.conleyZehnderIndex`.

## References

* C. Wendl, *Signs (or how to annoy a symplectic topologist)*, 2015, for the sign conventions.
* J. Robbin and D. Salamon, *The Maslov index for paths*, Topology **32** (1993), 827–844,
  Section 4 (the Conley–Zehnder index of a path of symplectic matrices).
-/

public section

noncomputable section

open Matrix
open scoped NNReal unitInterval

namespace TauCeti

open SymplecticForm

/-! ### Coordinates and a symplectic frame on `T*ℝ` -/

/-- The identification of the phase plane `ℝ × ℝ` of positions and momenta with
`T*ℝ = ℝ × ℝ*`, reading a momentum `p` as the covector `y ↦ y p`, through Mathlib's
`ContinuousLinearMap.toSpanSingletonCLE`. -/
def realCotangentProdEquiv : (ℝ × ℝ) ≃L[ℝ] (ℝ × StrongDual ℝ ℝ) :=
  (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr ContinuousLinearMap.toSpanSingletonCLE

/-- `realCotangentProdEquiv` keeps the position and sends the momentum `p` to `y ↦ y p`. -/
@[simp]
theorem realCotangentProdEquiv_apply (x : ℝ × ℝ) :
    realCotangentProdEquiv x = (x.1, ContinuousLinearMap.toSpanSingleton ℝ x.2) := by
  ext <;> simp [realCotangentProdEquiv]

/-- The inverse of `realCotangentProdEquiv` evaluates the covector at `1`. -/
@[simp]
theorem realCotangentProdEquiv_symm_apply (x : ℝ × StrongDual ℝ ℝ) :
    realCotangentProdEquiv.symm x = (x.1, x.2 1) := by
  simp [realCotangentProdEquiv]

/-- The basis `(∂_q, ∂_p)` of `T*ℝ`: the image under `realCotangentProdEquiv` of the standard basis
of `ℝ × ℝ`, indexed by `Fin 1 ⊕ Fin 1` as in `Matrix.J`. -/
def realCotangentBasis : Module.Basis (Fin 1 ⊕ Fin 1) ℝ (ℝ × StrongDual ℝ ℝ) :=
  ((Module.Basis.singleton (Fin 1) ℝ).prod (Module.Basis.singleton (Fin 1) ℝ)).map
    realCotangentProdEquiv.toLinearEquiv

/-- The first coordinate of a vector of `T*ℝ` in the basis `(∂_q, ∂_p)` is its position. -/
@[simp]
theorem realCotangentBasis_repr_inl (x : ℝ × StrongDual ℝ ℝ) (i : Fin 1) :
    realCotangentBasis.repr x (Sum.inl i) = x.1 := by
  simp [realCotangentBasis]

/-- The second coordinate of a vector of `T*ℝ` in the basis `(∂_q, ∂_p)` is its momentum. -/
@[simp]
theorem realCotangentBasis_repr_inr (x : ℝ × StrongDual ℝ ℝ) (i : Fin 1) :
    realCotangentBasis.repr x (Sum.inr i) = x.2 1 := by
  simp [realCotangentBasis]

/-- The first vector of `realCotangentBasis` is the position direction `∂_q = (1, 0)`. -/
@[simp]
theorem realCotangentBasis_inl (i : Fin 1) : realCotangentBasis (Sum.inl i) = (1, 0) := by
  simp [realCotangentBasis]

/-- The second vector of `realCotangentBasis` is the momentum direction `∂_p = (0, 1)`. -/
@[simp]
theorem realCotangentBasis_inr (i : Fin 1) :
    realCotangentBasis (Sum.inr i) = (0, ContinuousLinearMap.id ℝ ℝ) := by
  ext <;> simp [realCotangentBasis]

/-- **`(∂_q, ∂_p)` is a symplectic frame.** The matrix of the canonical form `ω = dλ` in the basis
`(∂_q, ∂_p)` is the standard matrix `Matrix.J`. -/
theorem toMatrix_realCotangentBasis :
    LinearMap.BilinForm.toMatrix realCotangentBasis strongDualCotangentSymplecticForm.toBilinForm =
      J (Fin 1) ℝ := by
  ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
    simp [LinearMap.BilinForm.toMatrix_apply, J]

/-! ### The oscillator flow -/

/-- The momentum coordinate `p = x.2 1` of `T*ℝ` has derivative `(δq, δp) ↦ δp(1)`. -/
private theorem hasFDerivAt_momentum (x : ℝ × StrongDual ℝ ℝ) :
    HasFDerivAt (fun y : ℝ × StrongDual ℝ ℝ ↦ y.2 1)
      ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).comp
        (ContinuousLinearMap.snd ℝ ℝ (StrongDual ℝ ℝ))) x :=
  ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).comp
    (ContinuousLinearMap.snd ℝ ℝ (StrongDual ℝ ℝ))).hasFDerivAt

/-- The harmonic oscillator `(q² + p²) / 2` has partial derivatives `q` in `q` and `p` in `p`, in
the form `(δq, δp) ↦ q δq + δp(p)` used in Hamilton's equations. -/
private theorem hasFDerivAt_sq_add_momentum_sq_div_two (x : ℝ × StrongDual ℝ ℝ) :
    HasFDerivAt (fun y : ℝ × StrongDual ℝ ℝ ↦ (y.1 ^ 2 + y.2 1 ^ 2) / 2)
      ((x.1 • ContinuousLinearMap.id ℝ ℝ).comp (ContinuousLinearMap.fst ℝ ℝ (StrongDual ℝ ℝ)) +
        (ContinuousLinearMap.apply ℝ ℝ (x.2 1)).comp
          (ContinuousLinearMap.snd ℝ ℝ (StrongDual ℝ ℝ))) x := by
  have h := HasFDerivAt.mul_const (HasFDerivAt.add (HasFDerivAt.pow (hasFDerivAt_fst (p := x)) 2)
    (HasFDerivAt.pow (hasFDerivAt_momentum x) 2)) (2⁻¹ : ℝ)
  have h' : HasFDerivAt (fun y : ℝ × StrongDual ℝ ℝ ↦ (y.1 ^ 2 + y.2 1 ^ 2) / 2)
      (x.1 • ContinuousLinearMap.fst ℝ ℝ (StrongDual ℝ ℝ) +
        x.2 1 • (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).comp
          (ContinuousLinearMap.snd ℝ ℝ (StrongDual ℝ ℝ))) x := by
    convert h using 1
    · funext y
      simp [div_eq_mul_inv]
    · ext v
      · simp
      · simp
        ring
  convert h' using 1
  ext v
  · simp
  · simpa [mul_comm] using (Dual.apply_one_mul_eq (v : Module.Dual ℝ ℝ) (x.2 1)).symm

/-- **The harmonic oscillator.** For `H = (q² + p²) / 2` on `T*ℝ`, the Hamiltonian vector field is
`p ∂_q - q ∂_p`. -/
theorem hamiltonianVectorField_real_sq_add_momentum_sq_div_two (x : ℝ × StrongDual ℝ ℝ) :
    strongDualCotangentSymplecticForm.hamiltonianVectorField
        (fun y : ℝ × StrongDual ℝ ℝ ↦ (y.1 ^ 2 + y.2 1 ^ 2) / 2) x =
      (x.2 1, -x.1 • ContinuousLinearMap.id ℝ ℝ) := by
  rw [strongDualCotangentSymplecticForm_hamiltonianVectorField
      (hasFDerivAt_sq_add_momentum_sq_div_two x), ← neg_smul]

/-- The clockwise rotation `(q, p) ↦ (q cos t + p sin t, -q sin t + p cos t)` of `T*ℝ` through the
angle `t`: the evolution `TauCeti.oscillatorEvolution t` of the harmonic oscillator on `ℝ × ℝ`,
read on `T*ℝ` through `realCotangentProdEquiv`. It is the time-`t` map of the harmonic oscillator
`(q² + p²) / 2` (`TauCeti.hamiltonianFlow_real_sq_add_momentum_sq_div_two`). -/
def realCotangentRotation (t : ℝ) : (ℝ × StrongDual ℝ ℝ) →L[ℝ] (ℝ × StrongDual ℝ ℝ) :=
  (realCotangentProdEquiv : (ℝ × ℝ) →L[ℝ] (ℝ × StrongDual ℝ ℝ)).comp
    ((oscillatorEvolution t).comp
      (realCotangentProdEquiv.symm : (ℝ × StrongDual ℝ ℝ) →L[ℝ] (ℝ × ℝ)))

theorem realCotangentRotation_apply (t : ℝ) (x : ℝ × StrongDual ℝ ℝ) :
    realCotangentRotation t x =
      realCotangentProdEquiv (oscillatorEvolution t (realCotangentProdEquiv.symm x)) :=
  (rfl)

@[simp]
theorem realCotangentRotation_apply_fst (t : ℝ) (x : ℝ × StrongDual ℝ ℝ) :
    (realCotangentRotation t x).1 = Real.cos t * x.1 + Real.sin t * x.2 1 := by
  simp [realCotangentRotation_apply, oscillatorEvolution_apply]

@[simp]
theorem realCotangentRotation_apply_snd_apply (t : ℝ) (x : ℝ × StrongDual ℝ ℝ) (y : ℝ) :
    (realCotangentRotation t x).2 y = (-Real.sin t * x.1 + Real.cos t * x.2 1) * y := by
  simp [realCotangentRotation_apply, oscillatorEvolution_apply, mul_comm]

@[simp]
theorem realCotangentRotation_zero : realCotangentRotation 0 = ContinuousLinearMap.id ℝ _ := by
  ext x <;> simp

/-- The Hamiltonian vector field `p ∂_q - q ∂_p` of the harmonic oscillator is the continuous
linear map `(q, p) ↦ (p, -q)`. -/
private theorem hamiltonianVectorField_real_sq_add_momentum_sq_div_two_eq :
    strongDualCotangentSymplecticForm.hamiltonianVectorField
        (fun y : ℝ × StrongDual ℝ ℝ ↦ (y.1 ^ 2 + y.2 1 ^ 2) / 2) =
      ⇑(((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).comp
          (ContinuousLinearMap.snd ℝ ℝ (StrongDual ℝ ℝ))).prod
        (-(ContinuousLinearMap.fst ℝ ℝ (StrongDual ℝ ℝ)).smulRight
          (ContinuousLinearMap.id ℝ ℝ))) := by
  funext x
  rw [hamiltonianVectorField_real_sq_add_momentum_sq_div_two]
  ext <;> simp

/-- The Hamiltonian vector field of the harmonic oscillator is globally Lipschitz, being linear. -/
theorem exists_lipschitzWith_hamiltonianVectorField_real_sq_add_momentum_sq_div_two :
    ∃ K : ℝ≥0, LipschitzWith K
      (strongDualCotangentSymplecticForm.hamiltonianVectorField
        (fun y : ℝ × StrongDual ℝ ℝ ↦ (y.1 ^ 2 + y.2 1 ^ 2) / 2)) := by
  rw [hamiltonianVectorField_real_sq_add_momentum_sq_div_two_eq]
  exact ⟨_, ContinuousLinearMap.lipschitzWith _⟩

/-- The rotations solve Hamilton's equations `q' = p`, `p' = -q` of the harmonic oscillator. -/
theorem hasDerivAt_realCotangentRotation (t : ℝ) (x : ℝ × StrongDual ℝ ℝ) :
    HasDerivAt (fun s ↦ realCotangentRotation s x)
      (strongDualCotangentSymplecticForm.hamiltonianVectorField
        (fun y : ℝ × StrongDual ℝ ℝ ↦ (y.1 ^ 2 + y.2 1 ^ 2) / 2) (realCotangentRotation t x))
      t := by
  rw [hamiltonianVectorField_real_sq_add_momentum_sq_div_two]
  -- Read the oscillator equation `q' = p`, `p' = -q` on `ℝ × ℝ` through `realCotangentProdEquiv`.
  convert (realCotangentProdEquiv : (ℝ × ℝ) →L[ℝ] (ℝ × StrongDual ℝ ℝ)).hasFDerivAt.comp_hasDerivAt
    t (hasDerivAt_oscillatorEvolution t (realCotangentProdEquiv.symm x)) using 1
  · ext <;> simp [oscillatorEvolution_apply]
  · ext <;> simp [oscillatorEvolution_apply]

/-- **The flow of the harmonic oscillator.** For `H = (q² + p²) / 2` on `T*ℝ`, the Hamiltonian flow
is the clockwise rotation `realCotangentRotation t`. -/
theorem hamiltonianFlow_real_sq_add_momentum_sq_div_two {K : ℝ≥0}
    (hX : LipschitzWith K
      (strongDualCotangentSymplecticForm.hamiltonianVectorField
        (fun y : ℝ × StrongDual ℝ ℝ ↦ (y.1 ^ 2 + y.2 1 ^ 2) / 2)))
    (t : ℝ) (x : ℝ × StrongDual ℝ ℝ) :
    strongDualCotangentSymplecticForm.hamiltonianFlow
        (fun y : ℝ × StrongDual ℝ ℝ ↦ (y.1 ^ 2 + y.2 1 ^ 2) / 2) hX t x =
      realCotangentRotation t x := by
  have h := eq_flowOfLipschitz hX (γ := fun s ↦ realCotangentRotation s x)
    (fun s ↦ hasDerivAt_realCotangentRotation s x) t
  rw [realCotangentRotation_zero, ContinuousLinearMap.id_apply] at h
  rw [SymplecticForm.hamiltonianFlow_eq]
  exact h.symm

/-! ### The linearized flow and its Conley–Zehnder index -/

/-- The linearized flow of the harmonic oscillator is the rotation itself. -/
theorem fderiv_hamiltonianFlow_real_sq_add_momentum_sq_div_two {K : ℝ≥0}
    (hX : LipschitzWith K
      (strongDualCotangentSymplecticForm.hamiltonianVectorField
        (fun y : ℝ × StrongDual ℝ ℝ ↦ (y.1 ^ 2 + y.2 1 ^ 2) / 2)))
    (t : ℝ) (x : ℝ × StrongDual ℝ ℝ) :
    fderiv ℝ (strongDualCotangentSymplecticForm.hamiltonianFlow
        (fun y : ℝ × StrongDual ℝ ℝ ↦ (y.1 ^ 2 + y.2 1 ^ 2) / 2) hX t) x =
      realCotangentRotation t := by
  have h : (strongDualCotangentSymplecticForm.hamiltonianFlow
      (fun y : ℝ × StrongDual ℝ ℝ ↦ (y.1 ^ 2 + y.2 1 ^ 2) / 2) hX t :
        ℝ × StrongDual ℝ ℝ → ℝ × StrongDual ℝ ℝ) = realCotangentRotation t :=
    funext (hamiltonianFlow_real_sq_add_momentum_sq_div_two hX t)
  rw [h, ContinuousLinearMap.fderiv]

/-- In the frame `(∂_q, ∂_p)` the rotation `realCotangentRotation t` has the matrix
`[[cos t, sin t], [-sin t, cos t]]`, the realification of `e^{-it}`. -/
theorem toMatrix_realCotangentRotation (t : ℝ) :
    LinearMap.toMatrix realCotangentBasis realCotangentBasis (realCotangentRotation t) =
      (diagonal fun _ : Fin 1 ↦ Complex.exp (((-t : ℝ) : ℂ) * Complex.I)).realify := by
  have hre : (Complex.exp (((-t : ℝ) : ℂ) * Complex.I)).re = Real.cos t := by
    rw [Complex.exp_ofReal_mul_I_re, Real.cos_neg]
  have him : (Complex.exp (((-t : ℝ) : ℂ) * Complex.I)).im = -Real.sin t := by
    rw [Complex.exp_ofReal_mul_I_im, Real.sin_neg]
  ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
    simp only [LinearMap.toMatrix_apply, realify_apply_inl_inl, realify_apply_inl_inr,
      realify_apply_inr_inl, realify_apply_inr_inr, diagonal_apply_eq, RCLike.re_to_complex,
      RCLike.im_to_complex, hre, him] <;> simp

/-- The path `t ↦ e^{-it}`, `t ∈ [0, 1]`, of `1 × 1` unitary matrices. -/
def realCotangentRotationUnitaryPath :
    Path (unitaryTorusHom (Fin 1) fun _ ↦ Circle.exp 0)
      (unitaryTorusHom (Fin 1) fun _ ↦ Circle.exp (-1)) where
  toFun t := unitaryTorusHom (Fin 1) fun _ ↦ Circle.exp (-t)
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp

/-- `realCotangentRotationUnitaryPath t` is `e^{-it}`. -/
@[simp]
theorem realCotangentRotationUnitaryPath_apply (t : I) :
    realCotangentRotationUnitaryPath t = unitaryTorusHom (Fin 1) fun _ ↦ Circle.exp (-t) :=
  (rfl)

/-- The path `t ↦ [[cos t, sin t], [-sin t, cos t]]`, `t ∈ [0, 1]`, of symplectic matrices: the
realification of `t ↦ e^{-it}`, the clockwise rotation `exp (t J S)` with `S = -1`. It is the
linearized flow of the harmonic oscillator on `T*ℝ` in the symplectic frame `(∂_q, ∂_p)`. -/
def realCotangentRotationPath :
    Path (GLSymplectic.ofUnitary (unitaryTorusHom (Fin 1) fun _ ↦ Circle.exp 0))
      (GLSymplectic.ofUnitary (unitaryTorusHom (Fin 1) fun _ ↦ Circle.exp (-1))) :=
  realCotangentRotationUnitaryPath.map GLSymplectic.continuous_ofUnitary

/-- The matrix of `realCotangentRotationPath t` is the realification of `e^{-it}`. -/
@[simp]
theorem coe_realCotangentRotationPath (t : I) :
    ((realCotangentRotationPath t : GL (Fin 1 ⊕ Fin 1) ℝ) :
        Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) =
      (diagonal fun _ : Fin 1 ↦ Complex.exp (((-t : ℝ) : ℂ) * Complex.I)).realify := by
  simp [realCotangentRotationPath, Circle.coe_exp, Complex.exp_neg]

/-- **The linearized flow of the harmonic oscillator.** For `H = (q² + p²) / 2` on `T*ℝ`, the
linearized flow at any base point has, in the symplectic frame `(∂_q, ∂_p)`, the matrix
`realCotangentRotationPath t` at every time `t ∈ [0, 1]`. -/
theorem toMatrix_fderiv_hamiltonianFlow_real_sq_add_momentum_sq_div_two {K : ℝ≥0}
    (hX : LipschitzWith K
      (strongDualCotangentSymplecticForm.hamiltonianVectorField
        (fun y : ℝ × StrongDual ℝ ℝ ↦ (y.1 ^ 2 + y.2 1 ^ 2) / 2)))
    (t : I) (x : ℝ × StrongDual ℝ ℝ) :
    LinearMap.toMatrix realCotangentBasis realCotangentBasis
        (fderiv ℝ (strongDualCotangentSymplecticForm.hamiltonianFlow
          (fun y : ℝ × StrongDual ℝ ℝ ↦ (y.1 ^ 2 + y.2 1 ^ 2) / 2) hX t) x) =
      ((realCotangentRotationPath t : GL (Fin 1 ⊕ Fin 1) ℝ) :
        Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) := by
  rw [fderiv_hamiltonianFlow_real_sq_add_momentum_sq_div_two, coe_realCotangentRotationPath,
    ← toMatrix_realCotangentRotation]

/-- **The Conley–Zehnder index of the harmonic oscillator.** The linearized flow
`realCotangentRotationPath` of the harmonic oscillator on `T*ℝ` has Conley–Zehnder index `1`: it
is the clockwise rotation through the angle `1 < 2π`. -/
theorem conleyZehnderIndex_realCotangentRotationPath :
    GLSymplectic.conleyZehnderIndex realCotangentRotationPath = 1 := by
  rw [realCotangentRotationPath,
    GLSymplectic.conleyZehnderIndex_map_ofUnitary_eq_neg_sum_sign_of_rotation
      realCotangentRotationUnitaryPath (α := fun _ ↦ -1)
      (fun _ ↦ by rw [abs_neg, abs_one]; linarith [Real.two_le_pi])
      (fun t ↦ by
        simp [Circle.coe_exp, Complex.exp_neg])]
  simp [Real.sign_neg, Real.sign_one]

end TauCeti
