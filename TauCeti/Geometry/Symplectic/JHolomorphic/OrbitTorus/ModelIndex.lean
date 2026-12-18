/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Complex.Module
public import TauCeti.Analysis.Matrix.SymplecticGroup.ConleyZehnder.Normalization
public import TauCeti.Analysis.ODE.DysonSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.LinearAlgebra.Matrix.SymplecticMultiplier

/-!
# Conley–Zehnder indices of the model loops of orbit tori

Let `γ` be a closed orbit of period `d > 0` of the suspension flow of an area-preserving surface
map. In a unitary trivialization of the normal line of the orbit torus `S¹ × γ`, identified with
`ℂ`, the normal operator is `∂s + i ∂t + S(t)` for a `d`-periodic loop `S` of symmetric real-linear
maps of `ℂ`, and the linearized return map is `P = Ψ(d)`, where `Ψ` is the propagator of the loop
equation `w' = i S(t) w`. Read in the basis `(1, i)` of `ℂ`, which the twisted signs
`TauCeti.orbitTorusTwistSign` use, the propagator over one period is a path of symplectic `2 × 2`
matrices from the identity to the matrix of `P`; its Conley–Zehnder index
`TauCeti.GLSymplectic.conleyZehnderIndex` is the index of the orbit in that trivialization. Here a
path `γ` in `TauCeti.GLSymplectic (Fin 1) ℝ` *follows the propagator* of `S` when, for every
`t ∈ [0, 1]`, the matrix of `γ t`, reindexed from `Fin 1 ⊕ Fin 1` to `Fin 2` by `finSumFinEquiv`,
is the matrix of `Ψ(t d)` in the basis `(1, i)`.

The twisted determinant signs of the orbit-torus operator are known to be the signs that the
return map prescribes for two families of *model loops*: the constant loops `2 (a + c conj)`
(`TauCeti.torusTwistSign_const_eq_orbitTorusTwistSign`) and the constant loops read in a frame
rotating by `e^(k π i t / d)`,

`S(t) w = 2 ((a + k π / (2 d)) w + b e^(2 k π i t / d) conj w)`

(`TauCeti.torusTwistSign_const_mul_phase_eq_orbitTorusTwistSign`). By the Conley–Zehnder
classification of nondegenerate symplectic paths
(`TauCeti.GLSymplectic.exists_homotopy_of_conleyZehnderIndex_eq`), the paths with a given index
form one homotopy class through nondegenerate paths, so the label of an arbitrary nondegenerate
orbit torus can be compared with that of a model loop of the same index. This file computes the
indices of the models and shows that every integer occurs.

* **Complex-linear constant loops.** For `S(t) = 2 a`, the propagator is the rotation
  `w ↦ e^(2 a t i) w`, and a path following it has index `-(⌊a d / π⌋ + ⌈a d / π⌉)`
  (`TauCeti.conleyZehnderIndex_eq_neg_floor_add_ceil_of_forall_apply_eq_mul`), by the computation
  on rotations `TauCeti.GLSymplectic.conleyZehnderIndex_map_ofUnitary_diagonalExpPath`. For
  `a d / π` not an integer, this is the odd integer `-(2 ⌊a d / π⌋ + 1)`.
* **A positive hyperbolic constant loop.** For `S(t) w = 2 b conj w`, the propagator is
  `w ↦ cosh (2 b t) w + sinh (2 b t) i conj w`, whose matrix
  `[[cosh (2 b t), sinh (2 b t)], [sinh (2 b t), cosh (2 b t)]]` never has the eigenvalue `-1`.
  By the signature formula for such paths
  (`TauCeti.GLSymplectic.conleyZehnderIndex_eq_signature_sub_of_isUnit_det_add_one`), a path
  following it has index `0` (`TauCeti.conleyZehnderIndex_eq_zero_of_forall_apply_eq_mul_conj`):
  the symmetric matrix `Ψᵀ J - J Ψ` is `diag (2 sinh, -2 sinh)`, of signature zero.
* **The rotated hyperbolic loop.** In the frame rotating by `e^(k π i t / d)` with `k` even, the
  propagator is the hyperbolic one followed by the rotation, a loop of `k / 2` turns
  (`TauCeti.dysonSeriesLeft_apply_of_rotate`). By the loop axiom
  (`TauCeti.GLSymplectic.conleyZehnderIndex_mul`) the index drops by `k`, so a path following the
  propagator has index `-k`
  (`TauCeti.conleyZehnderIndex_eq_neg_of_forall_apply_eq_rotate`).

Hence every integer `m` is the index of a model loop of the rotating family whose return map has no
eigenvalue `1` (`TauCeti.exists_conleyZehnderIndex_eq_of_forall_apply_eq`): for odd `m` the
complex-linear loop `S(t) = -m π / d`, and for even `m` the hyperbolic loop `2 conj` read in the
frame of winding `k = -m`.

## Main results

* `TauCeti.conleyZehnderIndex_eq_neg_floor_add_ceil_of_forall_apply_eq_mul`: the index of the
  complex-linear constant loop `2 a`.
* `TauCeti.conleyZehnderIndex_eq_zero_of_forall_apply_eq_mul_conj`: the index of the hyperbolic
  constant loop `2 b conj`.
* `TauCeti.conleyZehnderIndex_eq_neg_of_forall_apply_eq_rotate`: the index of that loop in a
  rotating frame of even winding `k` is `-k`.
* `TauCeti.exists_conleyZehnderIndex_eq_of_forall_apply_eq`: every integer is the index of a
  nondegenerate model loop.

## References

* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*,
  J. Differential Geom. 44 (1996), 818--893.
* E.-N. Ionel and T. H. Parker, *Gromov invariants and symplectic maps*, Math. Ann. 314 (1999),
  127--158, Lemma 3.2.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. **7**, AMS, 1999, Section 2.4.
-/

public section

noncomputable section

open Complex Matrix ComplexConjugate

namespace TauCeti

/-! ### Matrices in the basis `(1, i)` -/

/-- The matrix of a real-linear map of `ℂ` in the basis `(1, i)`. -/
private theorem toMatrix_basisOneI_eq (f : ℂ →ₗ[ℝ] ℂ) :
    LinearMap.toMatrix basisOneI basisOneI f = !![(f 1).re, (f I).re; (f 1).im, (f I).im] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [LinearMap.toMatrix_apply]

/-- A block matrix with `1 × 1` blocks, reindexed by `finSumFinEquiv`. -/
private theorem reindex_fromBlocks_finOne (p q r s : ℝ) :
    reindex finSumFinEquiv finSumFinEquiv (fromBlocks !![p] !![q] !![r] !![s]) =
      !![p, q; r, s] := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- `1 - M` for a matrix indexed by `Fin 1 ⊕ Fin 1`, reindexed by `finSumFinEquiv`. -/
private theorem reindex_one_sub_finOne (M : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) :
    reindex finSumFinEquiv finSumFinEquiv (1 - M) =
      1 - reindex finSumFinEquiv finSumFinEquiv M := by
  have h : reindex finSumFinEquiv finSumFinEquiv (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) =
      1 := by
    rw [reindex_apply, submatrix_one_equiv]
  have h' := map_sub (reindexLinearEquiv ℝ ℝ finSumFinEquiv finSumFinEquiv) 1 M
  rwa [coe_reindexLinearEquiv, h] at h'

/-- The realification of the `1 × 1` matrix `z`, reindexed by `finSumFinEquiv`, is the matrix of
multiplication by `z` in the basis `(1, i)`. -/
private theorem reindex_realify_diagonal_finOne (z : ℂ) :
    reindex finSumFinEquiv finSumFinEquiv (diagonal fun _ : Fin 1 ↦ z).realify =
      !![z.re, -z.im; z.im, z.re] := by
  have h : (diagonal fun _ : Fin 1 ↦ z).realify =
      fromBlocks !![z.re] !![-z.im] !![z.im] !![z.re] := by
    ext (i | i) (j | j) <;> simp [Fin.fin_one_eq_zero i, Fin.fin_one_eq_zero j]
  rw [h, reindex_fromBlocks_finOne]

/-! ### The hyperbolic matrices -/

/-- The symplectic matrix `[[cosh x, sinh x], [sinh x, cosh x]]`, indexed by `Fin 1 ⊕ Fin 1`. -/
private def hypMatrix (x : ℝ) : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
  fromBlocks !![Real.cosh x] !![Real.sinh x] !![Real.sinh x] !![Real.cosh x]

private theorem reindex_hypMatrix (x : ℝ) :
    reindex finSumFinEquiv finSumFinEquiv (hypMatrix x) =
      !![Real.cosh x, Real.sinh x; Real.sinh x, Real.cosh x] :=
  reindex_fromBlocks_finOne _ _ _ _

private theorem hypMatrix_mul (x y : ℝ) : hypMatrix x * hypMatrix y = hypMatrix (x + y) := by
  refine (reindex finSumFinEquiv finSumFinEquiv).injective ?_
  rw [reindex_apply (M := hypMatrix x * hypMatrix y),
    ← submatrix_mul_equiv _ _ _ finSumFinEquiv.symm, ← reindex_apply, ← reindex_apply,
    reindex_hypMatrix, reindex_hypMatrix, reindex_hypMatrix, mul_fin_two,
    Real.cosh_add, Real.sinh_add]
  congr 1
  ring_nf

private theorem hypMatrix_zero : hypMatrix 0 = 1 := by
  refine (reindex finSumFinEquiv finSumFinEquiv).injective ?_
  rw [reindex_hypMatrix, reindex_apply, submatrix_one_equiv, Real.cosh_zero, Real.sinh_zero,
    one_fin_two]

private theorem continuous_hypMatrix : Continuous hypMatrix := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  rcases i with i | i <;> rcases j with j | j <;>
    simp only [hypMatrix, Fin.fin_one_eq_zero i, Fin.isValue, Fin.fin_one_eq_zero j,
      fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂, of_apply,
      cons_val', cons_val_fin_one] <;> fun_prop

/-- `hypMatrix x` as an invertible matrix, with inverse `hypMatrix (-x)`. -/
private def hypUnit (x : ℝ) : GL (Fin 1 ⊕ Fin 1) ℝ where
  val := hypMatrix x
  inv := hypMatrix (-x)
  val_inv := by rw [hypMatrix_mul, add_neg_cancel, hypMatrix_zero]
  inv_val := by rw [hypMatrix_mul, neg_add_cancel, hypMatrix_zero]

private theorem coe_hypUnit (x : ℝ) :
    (hypUnit x : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) = hypMatrix x :=
  rfl

private theorem hypUnit_mem (x : ℝ) : hypUnit x ∈ GLSymplectic (Fin 1) ℝ := by
  rw [GLSymplectic.mem_iff_mem_symplecticGroup, mem_symplecticGroup_iff_det_eq_one, coe_hypUnit,
    ← det_reindex_self finSumFinEquiv, reindex_hypMatrix, det_fin_two_of, ← sq, ← sq,
    Real.cosh_sq_sub_sinh_sq]

/-- `hypMatrix x` as a symplectic matrix. -/
private def hypElem (x : ℝ) : GLSymplectic (Fin 1) ℝ :=
  ⟨hypUnit x, hypUnit_mem x⟩

private theorem coe_hypElem (x : ℝ) :
    ((hypElem x : GL (Fin 1 ⊕ Fin 1) ℝ) : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) =
      hypMatrix x :=
  rfl

private theorem hypElem_zero : hypElem 0 = 1 :=
  Subtype.ext (Units.ext hypMatrix_zero)

/-- The path `t ↦ hypMatrix (x t)`, `t ∈ [0, 1]`, of positive hyperbolic symplectic matrices. -/
private def hypPath (x : ℝ) : Path (hypElem 0) (hypElem x) where
  toFun t := hypElem (x * t)
  continuous_toFun := by
    refine Continuous.subtype_mk (Units.continuous_iff.2 ⟨?_, ?_⟩) _
    · exact continuous_hypMatrix.comp (continuous_const.mul continuous_subtypeVal)
    · exact continuous_hypMatrix.comp (continuous_const.mul continuous_subtypeVal).neg
  source' := by simp
  target' := by simp

private theorem hypPath_apply (x : ℝ) (t : unitInterval) : hypPath x t = hypElem (x * t) :=
  rfl

/-- The matrix `Ψᵀ J - J Ψ` of `Ψ = hypMatrix y` is `diag (2 sinh y, -2 sinh y)`. -/
private theorem hypMatrix_transpose_mul_J_sub (y : ℝ) :
    (hypMatrix y)ᵀ * J (Fin 1) ℝ - J (Fin 1) ℝ * hypMatrix y =
      diagonal (Sum.elim (fun _ ↦ 2 * Real.sinh y) fun _ ↦ -(2 * Real.sinh y)) := by
  ext (i | i) (j | j) <;>
    simp only [hypMatrix, fromBlocks_transpose, transpose_of, J, fromBlocks_multiply, mul_zero,
      mul_one, zero_add, mul_neg, neg_of, add_zero, zero_mul, neg_mul, one_mul, neg_cons, neg_empty,
      Fin.fin_one_eq_zero i, Fin.isValue, Fin.fin_one_eq_zero j, Matrix.sub_apply,
      fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂, of_apply,
      Pi.neg_apply, cons_val', cons_val_fin_one, sub_neg_eq_add, sub_self, ne_eq, reduceCtorEq,
      not_false_eq_true, diagonal_apply_eq, diagonal_apply_ne, Sum.elim_inl, Sum.elim_inr] <;>
    ring

private theorem signature_hypMatrix_transpose_mul_J_sub (y : ℝ) :
    signature ((hypMatrix y)ᵀ * J (Fin 1) ℝ - J (Fin 1) ℝ * hypMatrix y) = 0 := by
  rw [hypMatrix_transpose_mul_J_sub, signature_diagonal, Fintype.sum_sum_type]
  rcases lt_trichotomy (Real.sinh y) 0 with h | h | h
  · have h₁ : ¬0 < 2 * Real.sinh y := by linarith
    have h₂ : 2 * Real.sinh y < 0 := by linarith
    have h₃ : 0 < -(2 * Real.sinh y) := by linarith
    simp [h₁, h₂, h₃]
  · simp [h]
  · have h₁ : 0 < 2 * Real.sinh y := by linarith
    have h₂ : ¬0 < -(2 * Real.sinh y) := by linarith
    have h₃ : -(2 * Real.sinh y) < 0 := by linarith
    simp [h₁, h₂, h₃]

private theorem hypMatrix_add_one (y : ℝ) :
    hypMatrix y + 1 =
      fromBlocks !![Real.cosh y + 1] !![Real.sinh y] !![Real.sinh y] !![Real.cosh y + 1] := by
  ext (i | i) (j | j) <;> simp [hypMatrix, Fin.fin_one_eq_zero i, Fin.fin_one_eq_zero j]

/-- `det (1 - hypMatrix x) = 2 - 2 cosh x`, negative for `x ≠ 0`. -/
private theorem det_one_sub_hypMatrix (x : ℝ) : (1 - hypMatrix x).det = 2 - 2 * Real.cosh x := by
  have h : 1 - hypMatrix x =
      fromBlocks !![1 - Real.cosh x] !![-Real.sinh x] !![-Real.sinh x] !![1 - Real.cosh x] := by
    ext (i | i) (j | j) <;> simp [hypMatrix, Fin.fin_one_eq_zero i, Fin.fin_one_eq_zero j]
  rw [h, ← det_reindex_self finSumFinEquiv, reindex_fromBlocks_finOne, det_fin_two_of]
  nlinarith [Real.cosh_sq_sub_sinh_sq x]

/-- **The hyperbolic path has index zero.** No matrix of `hypPath x` has eigenvalue `-1`, and the
signature of `Ψᵀ J - J Ψ` vanishes at both ends. -/
private theorem conleyZehnderIndex_hypPath (x : ℝ) :
    GLSymplectic.conleyZehnderIndex (hypPath x) = 0 := by
  rw [GLSymplectic.conleyZehnderIndex_eq_signature_sub_of_isUnit_det_add_one _ fun t ↦ ?_,
    coe_hypElem, coe_hypElem, signature_hypMatrix_transpose_mul_J_sub,
    signature_hypMatrix_transpose_mul_J_sub]
  · simp
  rw [hypPath_apply, coe_hypElem, isUnit_iff_ne_zero, hypMatrix_add_one,
    ← det_reindex_self finSumFinEquiv, reindex_fromBlocks_finOne, det_fin_two_of]
  nlinarith [Real.cosh_sq_sub_sinh_sq (x * t), Real.cosh_pos (x * t)]

/-! ### Rotations -/

/-- The matrix of the realified rotation path `t ↦ e^(i b t)` at `t`, reindexed by
`finSumFinEquiv`. -/
private theorem reindex_diagonalExpPath_map_ofUnitary (b : ℝ) (t : unitInterval) :
    reindex finSumFinEquiv finSumFinEquiv
        ((((diagonalExpPath (Fin 1) b).map GLSymplectic.continuous_ofUnitary) t :
          GL (Fin 1 ⊕ Fin 1) ℝ) : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) =
      !![Real.cos (b * t), -Real.sin (b * t); Real.sin (b * t), Real.cos (b * t)] := by
  rw [Path.map_coe, Function.comp_apply, GLSymplectic.coe_ofUnitary, coe_diagonalExpPath_apply,
    reindex_realify_diagonal_finOne, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im]

private theorem ofUnitary_unitaryTorusHom_exp_zero (b : ℝ) :
    (1 : GLSymplectic (Fin 1) ℝ) = GLSymplectic.ofUnitary
      (unitaryTorusHom (Fin 1) fun _ ↦ Circle.exp (b * ((0 : unitInterval) : ℝ))) := by
  simp [← Pi.one_def]

/-- For even `k`, the realified rotation path `t ↦ e^(i k π t)` is a loop at the identity. -/
private def rotationLoop {k : ℤ} (hk : Even k) : Path (1 : GLSymplectic (Fin 1) ℝ) 1 :=
  ((diagonalExpPath (Fin 1) (k * Real.pi)).map GLSymplectic.continuous_ofUnitary).cast
    (ofUnitary_unitaryTorusHom_exp_zero _) (by
      obtain ⟨j, rfl⟩ := hk
      have h : ((j + j : ℤ) : ℝ) * Real.pi * ((1 : unitInterval) : ℝ) = j * (2 * Real.pi) := by
        push_cast
        ring
      simp only [h, Circle.exp_int_mul_two_pi, ← Pi.one_def, map_one])

private theorem rotationLoop_apply {k : ℤ} (hk : Even k) (t : unitInterval) :
    rotationLoop hk t =
      ((diagonalExpPath (Fin 1) (k * Real.pi)).map GLSymplectic.continuous_ofUnitary) t :=
  rfl

/-- The rotation loop of `k / 2` turns has index `-k`. -/
private theorem conleyZehnderIndex_rotationLoop {k : ℤ} (hk : Even k) :
    GLSymplectic.conleyZehnderIndex (rotationLoop hk) = -k := by
  rw [GLSymplectic.conleyZehnderIndex_congr _ _ (rotationLoop_apply hk),
    GLSymplectic.conleyZehnderIndex_map_ofUnitary_diagonalExpPath]
  obtain ⟨j, rfl⟩ := hk
  have h : ((j + j : ℤ) : ℝ) * Real.pi / (2 * Real.pi) = j := by
    field_simp
    push_cast
    ring
  simp only [h, Int.floor_intCast, Int.ceil_intCast, Fintype.card_unique, Nat.cast_one]
  push_cast
  ring

/-! ### Propagators of the model loops -/

variable {S : ℝ → ℂ →L[ℝ] ℂ}

private theorem continuous_I_smul_comp_of_forall_eq {T : ℂ →L[ℝ] ℂ} (hS : ∀ t, S t = T) :
    Continuous fun s ↦ (I • ContinuousLinearMap.id ℝ ℂ) ∘L S s := by
  simp only [hS]
  exact continuous_const

/-- The propagator of the complex-linear constant loop `2 a` is the rotation by `2 a t`. -/
private theorem dysonSeriesLeft_apply_of_forall_apply_eq_mul {a : ℝ}
    (hS : ∀ t w, S t w = 2 * (a * w)) (t : ℝ) (w : ℂ) :
    dysonSeriesLeft (fun s ↦ (I • ContinuousLinearMap.id ℝ ℂ) ∘L S s) t w =
      cexp ((2 * a * t : ℝ) * I) * w := by
  have hM := continuous_I_smul_comp_of_forall_eq (S := S) (T := S 0)
    fun s ↦ ContinuousLinearMap.ext fun w ↦ by rw [hS, hS]
  have h := eq_dysonSeriesLeft_apply hM (w := fun t ↦ cexp ((2 * a * t : ℝ) * I) * w)
    (fun s ↦ ?_) t
  · simpa using h.symm
  have h₁ : HasDerivAt (fun t : ℝ ↦ ((2 * a * t : ℝ) : ℂ) * I) ((2 * a : ℝ) * I) s := by
    simpa using (((hasDerivAt_id s).const_mul (2 * a)).ofReal_comp).mul_const I
  refine HasDerivAt.congr_deriv ((h₁.cexp).mul_const w) ?_
  simp only [ContinuousLinearMap.comp_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.id_apply, smul_eq_mul, hS]
  push_cast
  ring

/-- The propagator of the hyperbolic constant loop `2 b conj` is
`w ↦ cosh (2 b t) w + sinh (2 b t) i conj w`. -/
private theorem dysonSeriesLeft_apply_of_forall_apply_eq_mul_conj {b : ℝ}
    (hS : ∀ t w, S t w = 2 * (b * conj w)) (t : ℝ) (w : ℂ) :
    dysonSeriesLeft (fun s ↦ (I • ContinuousLinearMap.id ℝ ℂ) ∘L S s) t w =
      Real.cosh (2 * b * t) * w + Real.sinh (2 * b * t) * (I * conj w) := by
  have hM := continuous_I_smul_comp_of_forall_eq (S := S) (T := S 0)
    fun s ↦ ContinuousLinearMap.ext fun w ↦ by rw [hS, hS]
  have h := eq_dysonSeriesLeft_apply hM
    (w := fun t ↦ (Real.cosh (2 * b * t) : ℂ) * w + Real.sinh (2 * b * t) * (I * conj w))
    (fun s ↦ ?_) t
  · simpa using h.symm
  have hc := ((Real.hasDerivAt_cosh (2 * b * s)).comp s
    ((hasDerivAt_id s).const_mul (2 * b))).ofReal_comp
  have hs := ((Real.hasDerivAt_sinh (2 * b * s)).comp s
    ((hasDerivAt_id s).const_mul (2 * b))).ofReal_comp
  refine HasDerivAt.congr_deriv ((hc.mul_const w).add (hs.mul_const (I * conj w))) ?_
  simp only [ContinuousLinearMap.comp_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.id_apply, smul_eq_mul, hS, map_add, map_mul,
    conj_ofReal, conj_I, conj_conj]
  push_cast
  linear_combination (2 * b * Complex.sinh (2 * b * s) * w) * I_sq

/-- The exponential identity behind the rotating frame:
`e^(2 k π i t / d) conj (e^(k π i t / d)) = e^(k π i t / d)`. -/
private theorem cexp_mul_conj_cexp {d : ℝ} (hd : d ≠ 0) (k : ℤ) (t : ℝ) :
    cexp (2 * k * Real.pi * I * t / d) * conj (cexp ((k * Real.pi / d : ℝ) * t * I)) =
      cexp ((k * Real.pi / d : ℝ) * t * I) := by
  rw [← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  have hd' : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hd
  push_cast
  field_simp
  ring

/-- In the frame rotating by `e^(k π i t / d)`, the propagator of the hyperbolic loop is followed
by the rotation. -/
private theorem dysonSeriesLeft_apply_of_forall_apply_eq_rotate {d b : ℝ} (hd : d ≠ 0) {k : ℤ}
    {S' : ℝ → ℂ →L[ℝ] ℂ} (hS : ∀ t w, S t w = 2 * (b * conj w))
    (hS' : ∀ t w, S' t w = 2 * (((k * Real.pi / (2 * d) : ℝ) : ℂ) * w +
      b * cexp (2 * k * Real.pi * I * t / d) * conj w)) (t : ℝ) (w : ℂ) :
    dysonSeriesLeft (fun s ↦ (I • ContinuousLinearMap.id ℝ ℂ) ∘L S' s) t w =
      cexp ((k * Real.pi / d : ℝ) * t * I) *
        dysonSeriesLeft (fun s ↦ (I • ContinuousLinearMap.id ℝ ℂ) ∘L S s) t w := by
  have hM := continuous_I_smul_comp_of_forall_eq (S := S) (T := S 0)
    fun s ↦ ContinuousLinearMap.ext fun w ↦ by rw [hS, hS]
  have hS'eq : S' = fun t : ℝ ↦ ((k * Real.pi / d : ℝ) : ℂ) • ContinuousLinearMap.id ℝ ℂ +
      (2 * b * cexp (2 * k * Real.pi * I * t / d)) • (Complex.conjCLE : ℂ →L[ℝ] ℂ) := by
    refine funext fun t ↦ ContinuousLinearMap.ext fun w ↦ ?_
    simp only [hS', FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
      ContinuousLinearMap.id_apply, smul_eq_mul, ContinuousLinearEquiv.coe_coe,
      Complex.conjCLE_apply]
    push_cast
    field_simp
  have hM' : Continuous fun s ↦ (I • ContinuousLinearMap.id ℝ ℂ) ∘L S' s := by
    rw [hS'eq]
    fun_prop
  have h := dysonSeriesLeft_apply_of_rotate hM hM' (θ := k * Real.pi / d) (fun s v ↦ ?_) t w
  · simpa only [smul_eq_mul] using h
  have hkey := cexp_mul_conj_cexp hd k s
  simp only [ContinuousLinearMap.comp_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.id_apply, smul_eq_mul, hS, hS', map_mul]
  push_cast at hkey ⊢
  linear_combination (2 * I * b * conj v) * hkey

/-! ### Matrices of the model propagators -/

/-- The rotation path `t ↦ e^(2 a d t i)` follows the propagator of the loop `2 a`. -/
private theorem reindex_diagonalExpPath_eq_toMatrix {d a : ℝ} (hS : ∀ t w, S t w = 2 * (a * w))
    (t : unitInterval) :
    reindex finSumFinEquiv finSumFinEquiv
        ((((diagonalExpPath (Fin 1) (2 * a * d)).map GLSymplectic.continuous_ofUnitary) t :
          GL (Fin 1 ⊕ Fin 1) ℝ) : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) =
      LinearMap.toMatrix basisOneI basisOneI
        ((dysonSeriesLeft (fun s ↦ (I • ContinuousLinearMap.id ℝ ℂ) ∘L S s) (t * d) :
          ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) := by
  have h : 2 * a * (t * d) = 2 * a * d * t := by ring
  rw [reindex_diagonalExpPath_map_ofUnitary, toMatrix_basisOneI_eq, ContinuousLinearMap.coe_coe,
    dysonSeriesLeft_apply_of_forall_apply_eq_mul hS,
    dysonSeriesLeft_apply_of_forall_apply_eq_mul hS, h]
  generalize 2 * a * d * (t : ℝ) = x
  simp [exp_ofReal_mul_I_re, exp_ofReal_mul_I_im]

/-- The hyperbolic path `t ↦ hypMatrix (2 b d t)` follows the propagator of the loop `2 b conj`. -/
private theorem reindex_hypPath_eq_toMatrix {d b : ℝ} (hS : ∀ t w, S t w = 2 * (b * conj w))
    (t : unitInterval) :
    reindex finSumFinEquiv finSumFinEquiv
        ((hypPath (2 * b * d) t : GL (Fin 1 ⊕ Fin 1) ℝ) :
          Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) =
      LinearMap.toMatrix basisOneI basisOneI
        ((dysonSeriesLeft (fun s ↦ (I • ContinuousLinearMap.id ℝ ℂ) ∘L S s) (t * d) :
          ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) := by
  have h : 2 * b * (t * d) = 2 * b * d * t := by ring
  rw [hypPath_apply, coe_hypElem, reindex_hypMatrix, toMatrix_basisOneI_eq,
    ContinuousLinearMap.coe_coe, dysonSeriesLeft_apply_of_forall_apply_eq_mul_conj hS,
    dysonSeriesLeft_apply_of_forall_apply_eq_mul_conj hS, h]
  generalize 2 * b * d * (t : ℝ) = x
  simp [Complex.cosh_ofReal_re, Complex.cosh_ofReal_im, Complex.sinh_ofReal_re,
    Complex.sinh_ofReal_im]

/-- The product of the rotation loop and the hyperbolic path follows the propagator of the
hyperbolic loop read in the rotating frame. -/
private theorem reindex_rotationLoop_mul_hypPath_eq_toMatrix {d b : ℝ} (hd : d ≠ 0) {k : ℤ}
    (hk : Even k) {S' : ℝ → ℂ →L[ℝ] ℂ}
    (hS' : ∀ t w, S' t w = 2 * (((k * Real.pi / (2 * d) : ℝ) : ℂ) * w +
      b * cexp (2 * k * Real.pi * I * t / d) * conj w)) (t : unitInterval) :
    reindex finSumFinEquiv finSumFinEquiv
        ((rotationLoop hk t * hypPath (2 * b * d) t : GL (Fin 1 ⊕ Fin 1) ℝ) :
          Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) =
      LinearMap.toMatrix basisOneI basisOneI
        ((dysonSeriesLeft (fun s ↦ (I • ContinuousLinearMap.id ℝ ℂ) ∘L S' s) (t * d) :
          ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) := by
  set S₀ : ℝ → ℂ →L[ℝ] ℂ := fun _ ↦ ((2 * b : ℝ) : ℂ) • (Complex.conjCLE : ℂ →L[ℝ] ℂ)
  have hS₀ : ∀ t w, S₀ t w = 2 * (b * conj w) := fun t w ↦ by
    simp only [S₀, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearEquiv.coe_coe,
      Complex.conjCLE_apply, smul_eq_mul]
    push_cast
    ring
  have hθ : ((k * Real.pi / d : ℝ) : ℂ) * ((t * d : ℝ) : ℂ) = ((k * Real.pi * t : ℝ) : ℂ) := by
    rw [← ofReal_mul]
    congr 1
    field_simp
  rw [Units.val_mul, reindex_apply (M := _ * _),
    ← submatrix_mul_equiv _ _ _ finSumFinEquiv.symm, ← reindex_apply, ← reindex_apply,
    rotationLoop_apply,
    reindex_diagonalExpPath_map_ofUnitary, reindex_hypPath_eq_toMatrix hS₀ t,
    toMatrix_basisOneI_eq, toMatrix_basisOneI_eq, mul_fin_two]
  simp only [ContinuousLinearMap.coe_coe,
    dysonSeriesLeft_apply_of_forall_apply_eq_rotate hd hS₀ hS', hθ]
  generalize k * Real.pi * (t : ℝ) = θ
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [ContinuousLinearMap.smul_comp, ContinuousLinearMap.id_comp, neg_mul, Fin.zero_eta,
      Fin.isValue, Fin.mk_one, of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_fin_one,
      mul_re, mul_im, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im] <;>
    ring

/-! ### The indices of the model loops -/

/-- **The index of a complex-linear constant loop.** For the constant loop `S(t) = 2 a`, whose
propagator is the rotation `w ↦ e^(2 a t i) w`, a path of symplectic matrices following the
propagator over `[0, d]` in the basis `(1, i)` has Conley–Zehnder index
`-(⌊a d / π⌋ + ⌈a d / π⌉)`. -/
theorem conleyZehnderIndex_eq_neg_floor_add_ceil_of_forall_apply_eq_mul {d a : ℝ}
    (hS : ∀ t w, S t w = 2 * (a * w)) {A B : GLSymplectic (Fin 1) ℝ} (γ : Path A B)
    (hγ : ∀ t : unitInterval, reindex finSumFinEquiv finSumFinEquiv
        ((γ t : GL (Fin 1 ⊕ Fin 1) ℝ) : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) =
      LinearMap.toMatrix basisOneI basisOneI
        ((dysonSeriesLeft (fun s ↦ (I • ContinuousLinearMap.id ℝ ℂ) ∘L S s) (t * d) :
          ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ)) :
    GLSymplectic.conleyZehnderIndex γ = -(⌊a * d / Real.pi⌋ + ⌈a * d / Real.pi⌉ : ℤ) := by
  rw [GLSymplectic.conleyZehnderIndex_congr γ _ fun t ↦ Subtype.ext (Units.ext
      ((reindex finSumFinEquiv finSumFinEquiv).injective
        ((hγ t).trans (reindex_diagonalExpPath_eq_toMatrix hS t).symm))),
    GLSymplectic.conleyZehnderIndex_map_ofUnitary_diagonalExpPath]
  have h : 2 * a * d / (2 * Real.pi) = a * d / Real.pi := by
    field_simp
  rw [h, Fintype.card_unique, Nat.cast_one, neg_one_mul]

/-- **The index of a hyperbolic constant loop.** For the constant loop `S(t) w = 2 b conj w`, a
path of symplectic matrices following its propagator over `[0, d]` in the basis `(1, i)` has
Conley–Zehnder index `0`: the propagator `[[cosh (2 b t), sinh (2 b t)], [sinh (2 b t),
cosh (2 b t)]]` never has the eigenvalue `-1`, and the signature of `Ψᵀ J - J Ψ` vanishes. -/
theorem conleyZehnderIndex_eq_zero_of_forall_apply_eq_mul_conj {d b : ℝ}
    (hS : ∀ t w, S t w = 2 * (b * conj w)) {A B : GLSymplectic (Fin 1) ℝ} (γ : Path A B)
    (hγ : ∀ t : unitInterval, reindex finSumFinEquiv finSumFinEquiv
        ((γ t : GL (Fin 1 ⊕ Fin 1) ℝ) : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) =
      LinearMap.toMatrix basisOneI basisOneI
        ((dysonSeriesLeft (fun s ↦ (I • ContinuousLinearMap.id ℝ ℂ) ∘L S s) (t * d) :
          ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ)) :
    GLSymplectic.conleyZehnderIndex γ = 0 := by
  rw [GLSymplectic.conleyZehnderIndex_congr γ (hypPath (2 * b * d)) fun t ↦ Subtype.ext
      (Units.ext ((reindex finSumFinEquiv finSumFinEquiv).injective
        ((hγ t).trans (reindex_hypPath_eq_toMatrix hS t).symm))),
    conleyZehnderIndex_hypPath]

/-- **The index of the hyperbolic loop in a rotating frame.** Let `k` be even and consider the loop
`S(t) w = 2 ((k π / (2 d)) w + b e^(2 k π i t / d) conj w)`, the loop `2 b conj` read in the frame
rotating by `e^(k π i t / d)`. A path of symplectic matrices following its propagator over
`[0, d]` in the basis `(1, i)` has Conley–Zehnder index `-k`: the propagator is the hyperbolic one
followed by a rotation loop of `k / 2` turns, which lowers the index by `k`. -/
theorem conleyZehnderIndex_eq_neg_of_forall_apply_eq_rotate {d b : ℝ} (hd : d ≠ 0) {k : ℤ}
    (hk : Even k)
    (hS : ∀ t w, S t w = 2 * (((k * Real.pi / (2 * d) : ℝ) : ℂ) * w +
      b * cexp (2 * k * Real.pi * I * t / d) * conj w))
    {A B : GLSymplectic (Fin 1) ℝ} (γ : Path A B)
    (hγ : ∀ t : unitInterval, reindex finSumFinEquiv finSumFinEquiv
        ((γ t : GL (Fin 1 ⊕ Fin 1) ℝ) : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) =
      LinearMap.toMatrix basisOneI basisOneI
        ((dysonSeriesLeft (fun s ↦ (I • ContinuousLinearMap.id ℝ ℂ) ∘L S s) (t * d) :
          ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ)) :
    GLSymplectic.conleyZehnderIndex γ = -k := by
  rw [GLSymplectic.conleyZehnderIndex_congr γ ((rotationLoop hk).mul (hypPath (2 * b * d)))
      fun t ↦ Subtype.ext (Units.ext ((reindex finSumFinEquiv finSumFinEquiv).injective
        ((hγ t).trans (reindex_rotationLoop_mul_hypPath_eq_toMatrix hd hk hS t).symm))),
    GLSymplectic.conleyZehnderIndex_mul, conleyZehnderIndex_hypPath,
    ← conleyZehnderIndex_rotationLoop hk,
    GLSymplectic.conleyZehnderIndex_eq_neg_two_mul_maslovIndex (rotationLoop hk)]
  ring

/-- For even `m = n + n`, the hyperbolic loop `2 conj` in the frame of winding `-(n + n)` is a
nondegenerate model loop of index `m`. -/
private theorem exists_conleyZehnderIndex_eq_add_self {d : ℝ} (hd : 0 < d) (n : ℤ) :
    ∃ (a b : ℝ) (k : ℤ) (S : ℝ → ℂ →L[ℝ] ℂ),
      (∀ t w, S t w = 2 * (((a + k * Real.pi / (2 * d) : ℝ) : ℂ) * w +
        b * cexp (2 * k * Real.pi * I * t / d) * conj w)) ∧
      ∃ (B : GLSymplectic (Fin 1) ℝ) (γ : Path 1 B),
        (∀ t : unitInterval, reindex finSumFinEquiv finSumFinEquiv
            ((γ t : GL (Fin 1 ⊕ Fin 1) ℝ) : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) =
          LinearMap.toMatrix basisOneI basisOneI
            ((dysonSeriesLeft (fun s ↦ (I • ContinuousLinearMap.id ℝ ℂ) ∘L S s) (t * d) :
              ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ)) ∧
        (1 - ((B : GL (Fin 1 ⊕ Fin 1) ℝ) : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ)).det ≠ 0 ∧
        GLSymplectic.conleyZehnderIndex γ = (n + n : ℤ) := by
  have hk : Even (-(n + n)) := ⟨-n, by ring⟩
  let S : ℝ → ℂ →L[ℝ] ℂ := fun t ↦
    (((-(n + n) : ℤ) * Real.pi / d : ℝ) : ℂ) • ContinuousLinearMap.id ℝ ℂ +
      (2 * cexp (2 * ((-(n + n) : ℤ) : ℂ) * Real.pi * I * t / d)) •
        (Complex.conjCLE : ℂ →L[ℝ] ℂ)
  have hS : ∀ t w, S t w = 2 * ((((-(n + n) : ℤ) * Real.pi / (2 * d) : ℝ) : ℂ) * w +
      ((1 : ℝ) : ℂ) * cexp (2 * ((-(n + n) : ℤ) : ℂ) * Real.pi * I * t / d) * conj w) :=
    fun t w ↦ by
      simp only [S, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
        ContinuousLinearMap.id_apply, smul_eq_mul, ContinuousLinearEquiv.coe_coe,
        Complex.conjCLE_apply]
      push_cast
      field_simp
  refine ⟨0, 1, -(n + n), S, fun t w ↦ by rw [hS, zero_add], ?_⟩
  refine ⟨_, ((rotationLoop hk).mul (hypPath (2 * 1 * d))).cast
    (by rw [hypElem_zero, mul_one]) rfl,
    fun t ↦ reindex_rotationLoop_mul_hypPath_eq_toMatrix hd.ne' hk hS t, ?_, ?_⟩
  · -- The end matrix is positive hyperbolic.
    rw [one_mul, coe_hypElem, det_one_sub_hypMatrix]
    have h := Real.one_lt_cosh.2 (by positivity : 2 * 1 * d ≠ 0)
    linarith
  · rw [conleyZehnderIndex_eq_neg_of_forall_apply_eq_rotate hd.ne' hk hS _
      fun t ↦ reindex_rotationLoop_mul_hypPath_eq_toMatrix hd.ne' hk hS t]
    push_cast
    ring

/-- At the half-integer `-n - 1 / 2`, the floor and the ceiling add up to `-(2 n + 1)`. -/
private theorem floor_add_ceil_neg_sub_one_half (n : ℤ) :
    ⌊-(n : ℝ) - 1 / 2⌋ + ⌈-(n : ℝ) - 1 / 2⌉ = -(2 * n + 1) := by
  have hfl : ⌊-(n : ℝ) - 1 / 2⌋ = -n - 1 := by
    rw [Int.floor_eq_iff]
    push_cast
    constructor <;> linarith
  have hce : ⌈-(n : ℝ) - 1 / 2⌉ = -n := by
    rw [Int.ceil_eq_iff]
    push_cast
    constructor <;> linarith
  rw [hfl, hce]
  ring

/-- For odd `m = 2 n + 1`, the complex-linear constant loop `-(2 n + 1) π / d` is a nondegenerate
model loop of index `m`. -/
private theorem exists_conleyZehnderIndex_eq_two_mul_add_one {d : ℝ} (hd : 0 < d) (n : ℤ) :
    ∃ (a b : ℝ) (k : ℤ) (S : ℝ → ℂ →L[ℝ] ℂ),
      (∀ t w, S t w = 2 * (((a + k * Real.pi / (2 * d) : ℝ) : ℂ) * w +
        b * cexp (2 * k * Real.pi * I * t / d) * conj w)) ∧
      ∃ (B : GLSymplectic (Fin 1) ℝ) (γ : Path 1 B),
        (∀ t : unitInterval, reindex finSumFinEquiv finSumFinEquiv
            ((γ t : GL (Fin 1 ⊕ Fin 1) ℝ) : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) =
          LinearMap.toMatrix basisOneI basisOneI
            ((dysonSeriesLeft (fun s ↦ (I • ContinuousLinearMap.id ℝ ℂ) ∘L S s) (t * d) :
              ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ)) ∧
        (1 - ((B : GL (Fin 1 ⊕ Fin 1) ℝ) : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ)).det ≠ 0 ∧
        GLSymplectic.conleyZehnderIndex γ = (2 * n + 1 : ℤ) := by
  set a : ℝ := -((2 * n + 1 : ℤ) * Real.pi) / (2 * d) with ha
  let S : ℝ → ℂ →L[ℝ] ℂ := fun _ ↦ (2 * a) • ContinuousLinearMap.id ℝ ℂ
  have hS : ∀ t w, S t w = 2 * (a * w) := fun t w ↦ by
    simp only [S, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply,
      Complex.real_smul]
    push_cast
    ring
  refine ⟨a, 0, 0, S, fun t w ↦ by simp [hS], ?_⟩
  let γ : Path (1 : GLSymplectic (Fin 1) ℝ) _ :=
    ((diagonalExpPath (Fin 1) (2 * a * d)).map GLSymplectic.continuous_ofUnitary).cast
      (ofUnitary_unitaryTorusHom_exp_zero _) rfl
  have hγ (t : unitInterval) := reindex_diagonalExpPath_eq_toMatrix (d := d) hS t
  refine ⟨_, γ, hγ, ?_, ?_⟩
  · -- The end matrix is the rotation by `-(2 n + 1) π`, that is `-1`.
    have hθ : 2 * a * d * ((1 : unitInterval) : ℝ) = (-n - 1 : ℤ) * (2 * Real.pi) + Real.pi := by
      rw [ha]
      field_simp
      push_cast
      ring
    have hB := reindex_diagonalExpPath_map_ofUnitary (2 * a * d) 1
    rw [Path.target, hθ, Real.cos_int_mul_two_pi_add_pi] at hB
    set s := Real.sin ((-n - 1 : ℤ) * (2 * Real.pi) + Real.pi)
    have h : (1 : Matrix (Fin 2) (Fin 2) ℝ) - !![-1, -s; s, -1] = !![2, s; -s, 2] := by
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [one_apply]
    rw [← det_reindex_self finSumFinEquiv, reindex_one_sub_finOne, hθ, hB, h, det_fin_two_of]
    nlinarith [sq_nonneg s]
  · have hx : a * d / Real.pi = -(n : ℝ) - 1 / 2 := by
      rw [ha]
      field_simp
      push_cast
      ring
    rw [conleyZehnderIndex_eq_neg_floor_add_ceil_of_forall_apply_eq_mul hS γ hγ, hx,
      floor_add_ceil_neg_sub_one_half]
    push_cast
    ring

/-- **Every integer is the index of a nondegenerate model loop.** Let `d > 0`. For every integer
`m` there are reals `a`, `b` and an integer `k` such that the loop
`S(t) w = 2 ((a + k π / (2 d)) w + b e^(2 k π i t / d) conj w)`, the constant loop `2 (a + b conj)`
read in the frame rotating by `e^(k π i t / d)`, has a propagator over `[0, d]` that is followed,
in the basis `(1, i)`, by a path `γ` of symplectic matrices from the identity whose end matrix `B`
has no eigenvalue `1` and whose Conley–Zehnder index is `m`. For odd `m` the loop is the
complex-linear constant loop `-m π / d`, and for even `m` it is the hyperbolic loop `2 conj` read
in the frame of winding `k = -m`. -/
theorem exists_conleyZehnderIndex_eq_of_forall_apply_eq {d : ℝ} (hd : 0 < d) (m : ℤ) :
    ∃ (a b : ℝ) (k : ℤ) (S : ℝ → ℂ →L[ℝ] ℂ),
      (∀ t w, S t w = 2 * (((a + k * Real.pi / (2 * d) : ℝ) : ℂ) * w +
        b * cexp (2 * k * Real.pi * I * t / d) * conj w)) ∧
      ∃ (B : GLSymplectic (Fin 1) ℝ) (γ : Path 1 B),
        (∀ t : unitInterval, reindex finSumFinEquiv finSumFinEquiv
            ((γ t : GL (Fin 1 ⊕ Fin 1) ℝ) : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) =
          LinearMap.toMatrix basisOneI basisOneI
            ((dysonSeriesLeft (fun s ↦ (I • ContinuousLinearMap.id ℝ ℂ) ∘L S s) (t * d) :
              ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ)) ∧
        (1 - ((B : GL (Fin 1 ⊕ Fin 1) ℝ) : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ)).det ≠ 0 ∧
        GLSymplectic.conleyZehnderIndex γ = m := by
  rcases Int.even_or_odd m with ⟨n, rfl⟩ | ⟨n, rfl⟩
  · exact exists_conleyZehnderIndex_eq_add_self hd n
  · exact exists_conleyZehnderIndex_eq_two_mul_add_one hd n

end TauCeti
