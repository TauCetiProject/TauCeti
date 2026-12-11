/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Symbols of elliptic systems

A coefficient tensor is a matrix on pairs of component and spatial indices. Its symbol at a
covector is the matrix on components obtained by contracting both spatial indices against that
covector. The Legendre–Hadamard inequality is precisely the coercivity inequality for this
symbol. A positive Legendre–Hadamard constant makes the symbol invertible away from zero,
with the Euclidean operator norm bound needed to recover normal derivatives in elliptic systems.

The ellipticity inequalities are stated inline, so that their constants can be arbitrary real
numbers until positivity is actually needed. No symmetry of the coefficient tensor is assumed.
-/

public section

open scoped Matrix
open WithLp

namespace Matrix

variable {ι κ : Type*} [Fintype ι]

/-- The principal symbol of a second-order system, without the Fourier normalization factor:
`systemSymbol A η i j = ∑ α β, A (i, α) (j, β) η α η β`. -/
def systemSymbol (A : Matrix (κ × ι) (κ × ι) ℝ) (η : ι → ℝ) : Matrix κ κ ℝ :=
  fun i j ↦ ∑ α, ∑ β, A (i, α) (j, β) * η α * η β

/-- The entries of the system symbol. -/
theorem systemSymbol_apply (A : Matrix (κ × ι) (κ × ι) ℝ) (η : ι → ℝ) (i j : κ) :
    A.systemSymbol η i j = ∑ α, ∑ β, A (i, α) (j, β) * η α * η β := (rfl)

@[simp] theorem systemSymbol_zero (A : Matrix (κ × ι) (κ × ι) ℝ) :
    A.systemSymbol 0 = 0 := by
  ext; simp [systemSymbol]

@[simp] theorem zero_systemSymbol (η : ι → ℝ) :
    (0 : Matrix (κ × ι) (κ × ι) ℝ).systemSymbol η = 0 := by
  ext; simp [systemSymbol]

@[simp] theorem systemSymbol_add (A B : Matrix (κ × ι) (κ × ι) ℝ) (η : ι → ℝ) :
    (A + B).systemSymbol η = A.systemSymbol η + B.systemSymbol η := by
  ext; simp [systemSymbol, add_mul, Finset.sum_add_distrib]

@[simp] theorem systemSymbol_smul (A : Matrix (κ × ι) (κ × ι) ℝ) (c : ℝ) (η : ι → ℝ) :
    (c • A).systemSymbol η = c • A.systemSymbol η := by
  ext; simp [systemSymbol, Finset.mul_sum, mul_assoc]

/-- The symbol is homogeneous of degree two in its covector. -/
@[simp] theorem systemSymbol_smul_covector (A : Matrix (κ × ι) (κ × ι) ℝ) (c : ℝ) (η : ι → ℝ) :
    A.systemSymbol (c • η) = c ^ 2 • A.systemSymbol η := by
  ext i j
  simp only [systemSymbol, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  congr 1; funext α
  congr 1; funext β
  ring

@[simp] theorem systemSymbol_neg_covector (A : Matrix (κ × ι) (κ × ι) ℝ) (η : ι → ℝ) :
    A.systemSymbol (-η) = A.systemSymbol η := by
  simpa using A.systemSymbol_smul_covector (-1) η

/-- Transposing the coefficient matrix transposes its symbol. -/
@[simp] theorem systemSymbol_transpose (A : Matrix (κ × ι) (κ × ι) ℝ) (η : ι → ℝ) :
    A.transpose.systemSymbol η = (A.systemSymbol η).transpose := by
  ext i j
  simp only [systemSymbol_apply, transpose_apply]
  rw [Finset.sum_comm]
  congr 1; funext α
  congr 1; funext β
  ring

/-- The componentwise Laplacian has symbol `|η|² I`. -/
@[simp] theorem one_systemSymbol [DecidableEq ι] [DecidableEq κ] (η : ι → ℝ) :
    (1 : Matrix (κ × ι) (κ × ι) ℝ).systemSymbol η = (∑ α, η α ^ 2) • 1 := by
  ext i j
  by_cases hij : i = j
  · subst j
    simp [systemSymbol, Matrix.one_apply, sq]
  · simp [systemSymbol, hij]

/-- A tensor antisymmetric in its spatial indices contributes zero to the principal symbol.
Such a constant tensor is the coefficient tensor of a null Lagrangian. -/
theorem systemSymbol_eq_zero_of_spatial_antisymm (T : Matrix (κ × ι) (κ × ι) ℝ)
    (hT : ∀ i j α β, T (i, α) (j, β) = -T (i, β) (j, α)) (η : ι → ℝ) :
    T.systemSymbol η = 0 := by
  ext i j
  have heq : T.systemSymbol η i j = -T.systemSymbol η i j := by
    calc
      T.systemSymbol η i j = ∑ α, ∑ β, T (i, β) (j, α) * η β * η α :=
        Finset.sum_comm
      _ = ∑ α, ∑ β, -(T (i, α) (j, β) * η α * η β) := by
        apply Finset.sum_congr rfl
        intro α _
        apply Finset.sum_congr rfl
        intro β _
        rw [hT i j β α]
        ring
      _ = -T.systemSymbol η i j := by simp [systemSymbol]
  simpa only [Matrix.zero_apply] using (by linarith : T.systemSymbol η i j = 0)

variable [Fintype κ]

/-- Contracting the symbol with two component vectors equals contracting the tensor with the
corresponding rank-one matrices. -/
theorem dotProduct_systemSymbol_mulVec (A : Matrix (κ × ι) (κ × ι) ℝ)
    (η : ι → ℝ) (ζ θ : κ → ℝ) :
    ζ ⬝ᵥ (A.systemSymbol η *ᵥ θ) =
      (fun q : κ × ι ↦ ζ q.1 * η q.2) ⬝ᵥ
        (A *ᵥ fun q : κ × ι ↦ θ q.1 * η q.2) := by
  simp only [dotProduct, mulVec, systemSymbol_apply, Fintype.sum_prod_type,
    Finset.mul_sum, Finset.sum_mul]
  congr 1; funext i
  rw [Finset.sum_comm]
  congr 1; funext α
  congr 1; funext j
  congr 1; funext β
  ring

/-- The Legendre condition implies the Legendre–Hadamard condition with the same constant. -/
theorem legendreHadamard_of_legendre (A : Matrix (κ × ι) (κ × ι) ℝ) {lam : ℝ}
    (hA : ∀ ξ : κ × ι → ℝ, lam * (∑ q, ξ q ^ 2) ≤ ξ ⬝ᵥ (A *ᵥ ξ))
    (ζ : κ → ℝ) (η : ι → ℝ) :
    lam * (∑ i, ζ i ^ 2) * (∑ α, η α ^ 2) ≤
      (fun q : κ × ι ↦ ζ q.1 * η q.2) ⬝ᵥ
        (A *ᵥ fun q : κ × ι ↦ ζ q.1 * η q.2) := by
  convert hA (fun q ↦ ζ q.1 * η q.2) using 1
  simp only [Fintype.sum_prod_type, mul_pow, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

/-- The Legendre–Hadamard condition is exactly the lower quadratic bound for the symbol. -/
theorem legendreHadamard_iff_systemSymbol (A : Matrix (κ × ι) (κ × ι) ℝ) (lam : ℝ) :
    (∀ (ζ : κ → ℝ) (η : ι → ℝ),
      lam * (∑ i, ζ i ^ 2) * (∑ α, η α ^ 2) ≤
        (fun q : κ × ι ↦ ζ q.1 * η q.2) ⬝ᵥ
          (A *ᵥ fun q : κ × ι ↦ ζ q.1 * η q.2)) ↔
    (∀ (η : ι → ℝ) (ζ : κ → ℝ),
      lam * (∑ i, ζ i ^ 2) * (∑ α, η α ^ 2) ≤ ζ ⬝ᵥ (A.systemSymbol η *ᵥ ζ)) := by
  simp only [dotProduct_systemSymbol_mulVec]
  exact forall_comm

/-- The symbol has lower Euclidean stretch `lam * |η|²` under the Legendre–Hadamard
inequality. This estimate itself does not require the constant or covector to be positive. -/
theorem mul_norm_le_norm_systemSymbol_mulVec (A : Matrix (κ × ι) (κ × ι) ℝ) {lam : ℝ}
    (hA : ∀ (ζ : κ → ℝ) (η : ι → ℝ),
      lam * (∑ i, ζ i ^ 2) * (∑ α, η α ^ 2) ≤
        (fun q : κ × ι ↦ ζ q.1 * η q.2) ⬝ᵥ
          (A *ᵥ fun q : κ × ι ↦ ζ q.1 * η q.2))
    (η : ι → ℝ) (ζ : κ → ℝ) :
    lam * (∑ α, η α ^ 2) * ‖toLp 2 ζ‖ ≤ ‖toLp 2 (A.systemSymbol η *ᵥ ζ)‖ := by
  by_cases hζ : ζ = 0
  · simp [hζ]
  have hn : 0 < ‖toLp 2 ζ‖ := norm_pos_iff.mpr (by simpa using hζ)
  have hb := (A.legendreHadamard_iff_systemSymbol lam).mp hA η ζ
  have hi := real_inner_le_norm (toLp 2 (A.systemSymbol η *ᵥ ζ)) (toLp 2 ζ)
  simp only [EuclideanSpace.inner_toLp_toLp, star_trivial] at hi
  apply (mul_le_mul_iff_left₀ hn).mp
  calc
    (lam * (∑ α, η α ^ 2) * ‖toLp 2 ζ‖) * ‖toLp 2 ζ‖ =
        lam * (∑ i, ζ i ^ 2) * (∑ α, η α ^ 2) := by
      rw [mul_assoc, ← sq, EuclideanSpace.real_norm_sq_eq]
      ring
    _ ≤ ζ ⬝ᵥ (A.systemSymbol η *ᵥ ζ) := hb
    _ ≤ ‖toLp 2 (A.systemSymbol η *ᵥ ζ)‖ * ‖toLp 2 ζ‖ := hi

/-- A positive Legendre–Hadamard constant makes the symbol invertible at every nonzero
covector, even for nonsymmetric coefficient tensors. -/
theorem isUnit_systemSymbol [DecidableEq κ] (A : Matrix (κ × ι) (κ × ι) ℝ)
    {lam : ℝ} (hlam : 0 < lam)
    (hA : ∀ (ζ : κ → ℝ) (η : ι → ℝ),
      lam * (∑ i, ζ i ^ 2) * (∑ α, η α ^ 2) ≤
        (fun q : κ × ι ↦ ζ q.1 * η q.2) ⬝ᵥ
          (A *ᵥ fun q : κ × ι ↦ ζ q.1 * η q.2))
    {η : ι → ℝ} (hη : η ≠ 0) : IsUnit (A.systemSymbol η) := by
  have hηpos : 0 < ∑ α, η α ^ 2 := by
    rw [← EuclideanSpace.real_norm_sq_eq (toLp 2 η)]
    exact sq_pos_of_pos (norm_pos_iff.mpr (by simpa using hη))
  apply mulVec_injective_iff_isUnit.mp
  apply (A.systemSymbol η).mulVecLin.ker_eq_bot.1
  rw [LinearMap.ker_eq_bot']
  intro ζ hζ
  have hb := A.mul_norm_le_norm_systemSymbol_mulVec hA η ζ
  have hz : (A.systemSymbol η) *ᵥ ζ = 0 := hζ
  rw [hz] at hb
  simp only [toLp_zero, norm_zero] at hb
  have hn : ‖toLp 2 ζ‖ ≤ 0 :=
    (mul_le_mul_iff_right₀ (mul_pos hlam hηpos)).mp (by simpa using hb)
  simpa using norm_eq_zero.mp (le_antisymm hn (norm_nonneg _))

/-- The inverse symbol has Euclidean operator norm at most `(lam * |η|²)⁻¹`.
The norm is taken on the induced map of Euclidean spaces, rather than the sup norm on entries. -/
theorem norm_inv_systemSymbol_le [DecidableEq κ]
    (A : Matrix (κ × ι) (κ × ι) ℝ) {lam : ℝ} (hlam : 0 < lam)
    (hA : ∀ (ζ : κ → ℝ) (η : ι → ℝ),
      lam * (∑ i, ζ i ^ 2) * (∑ α, η α ^ 2) ≤
        (fun q : κ × ι ↦ ζ q.1 * η q.2) ⬝ᵥ
          (A *ᵥ fun q : κ × ι ↦ ζ q.1 * η q.2))
    (η : ι → ℝ) :
    ‖(A.systemSymbol η)⁻¹.toEuclideanLin.toContinuousLinearMap‖ ≤
      (lam * (∑ α, η α ^ 2))⁻¹ := by
  by_cases hη : η = 0
  · simp [hη]
  have hηpos : 0 < ∑ α, η α ^ 2 := by
    rw [← EuclideanSpace.real_norm_sq_eq (toLp 2 η)]
    exact sq_pos_of_pos (norm_pos_iff.mpr (by simpa using hη))
  have hpos := mul_pos hlam hηpos
  have hunit := (A.systemSymbol η).isUnit_iff_isUnit_det.mp (A.isUnit_systemSymbol hlam hA hη)
  refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hpos.le) fun x ↦ ?_
  rw [LinearMap.coe_toContinuousLinearMap', toLpLin_apply]
  have hb := A.mul_norm_le_norm_systemSymbol_mulVec hA η ((A.systemSymbol η)⁻¹ *ᵥ ofLp x)
  rw [mulVec_mulVec, mul_nonsing_inv _ hunit, one_mulVec, toLp_ofLp] at hb
  exact (le_inv_mul_iff₀ hpos).mpr hb

end Matrix
