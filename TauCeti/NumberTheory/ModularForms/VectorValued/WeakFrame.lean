/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/

module

public import TauCeti.NumberTheory.ModularForms.VectorValued.WeakForm
public import Mathlib.NumberTheory.ModularForms.EisensteinSeries.QExpansion
import TauCeti.Geometry.Manifold.MFDeriv.Det

/-!
# Weak frames at a prescribed weight

Given `d` weak vector-valued modular forms for one representation, of weights `k + 2j`,
with determinant not identically zero, multiply their columns by `E₄ᵃ E₆ᵇ Δ⁻ᵐ` to get a
frame of any common weight congruent to `k` modulo two. Here a frame is a square family of
columns with determinant not identically zero. Its determinant may vanish at individual
points of the upper half-plane.

`weakFrameScalar` is the scalar factor and `weakFrameColumn` applies it to a column.
`exists_weakFrameColumn_of_det_ne_zero` constructs the new columns with the prescribed
weight and nonzero determinant. `det_frameMatrix_smul` gives the determinant multiplier
of a family of columns of a common weight.
-/

public section

noncomputable section

open Matrix ModularForm UpperHalfPlane
open scoped BigOperators Manifold MatrixGroups Pointwise

namespace TauCeti

/-- If `w - k` is even, there is one `m` such that for every `j < d`, the gap
`w + 12*m - (k + 2*j)` is at least four and has the form `4*a + 6*b` with `a, b ∈ ℕ`. -/
theorem exists_compatible_weight_adjustment (d : ℕ) {k w : ℤ} (hpar : Even (w - k)) :
    ∃ m : ℕ, ∃ a b : Fin d → ℕ, ∀ j : Fin d,
      w + 12 * (m : ℤ) - (k + 2 * (j : ℤ)) = 4 * (a j : ℤ) + 6 * (b j : ℤ) ∧
        4 ≤ w + 12 * (m : ℤ) - (k + 2 * (j : ℤ)) := by
  let m := (k - w).toNat + d + 1
  have hgap (j : Fin d) : 4 ≤ w + 12 * (m : ℤ) - (k + 2 * (j : ℤ)) := by
    have hle := Int.self_le_toNat (k - w)
    have hj : (j : ℕ) < d := j.isLt
    dsimp [m]
    omega
  -- An even integer `n ≥ 4` is `4 * (n / 4 - n % 4 / 2) + 6 * (n % 4 / 2)`.
  have hrepr (j : Fin d) : ∃ a b : ℕ,
      w + 12 * (m : ℤ) - (k + 2 * (j : ℤ)) = 4 * (a : ℤ) + 6 * (b : ℤ) := by
    obtain ⟨t, ht⟩ := hpar
    have := hgap j
    exact ⟨((w + 12 * (m : ℤ) - (k + 2 * (j : ℤ))) / 4 -
      (w + 12 * (m : ℤ) - (k + 2 * (j : ℤ))) % 4 / 2).toNat,
      ((w + 12 * (m : ℤ) - (k + 2 * (j : ℤ))) % 4 / 2).toNat, by omega⟩
  choose a b hab using hrepr
  exact ⟨m, a, b, fun j ↦ ⟨hab j, hgap j⟩⟩

/-- The scalar factor `E₄ᵃ E₆ᵇ Δ⁻ᵐ` used to change a column's weight. -/
def weakFrameScalar (a b m : ℕ) : ℍ → ℂ :=
  ⇑E₄ ^ a * ⇑E₆ ^ b * discriminant⁻¹ ^ m

/-- The pointwise value of the scalar weight adjustment. -/
theorem weakFrameScalar_apply (a b m : ℕ) (τ : ℍ) :
    weakFrameScalar a b m τ = E₄ τ ^ a * E₆ τ ^ b * (discriminant τ)⁻¹ ^ m := (rfl)

/-- The scaling factor is a scalar weak form of weight `4a + 6b - 12m`. -/
lemma isWeakForm_weakFrameScalar (a b m : ℕ) :
    IsWeakForm ⊤ (4 * (a : ℤ) + 6 * (b : ℤ) - 12 * (m : ℤ))
      (weakFrameScalar a b m) := by
  have h4 := (ModularForm.E₄.isWeakForm_top).pow a
  have h6 := (ModularForm.E₆.isWeakForm_top).pow b
  have hΔ := isWeakForm_inv_discriminant.pow m
  have h := (h4.mul h6).mul hΔ
  convert h using 1
  · ring
  · ext τ
    simp [weakFrameScalar_apply, inv_pow]

/-- The Eisenstein-discriminant scaling factor is nonzero as a function. -/
lemma weakFrameScalar_ne_zero (a b m : ℕ) : weakFrameScalar a b m ≠ 0 := by
  have h4 : ⇑ModularForm.E₄ ≠ 0 := fun h ↦
    EisensteinSeries.E_ne_zero (by omega : 3 ≤ 4) ⟨2, rfl⟩ (ModularForm.ext (congrFun h))
  have h6 : ⇑ModularForm.E₆ ≠ 0 := fun h ↦
    EisensteinSeries.E_ne_zero (by omega : 3 ≤ 6) ⟨3, rfl⟩ (ModularForm.ext (congrFun h))
  have hΔ : ModularForm.discriminant⁻¹ ≠ 0 := fun h ↦
    inv_ne_zero (ModularForm.discriminant_ne_zero UpperHalfPlane.I) (congrFun h UpperHalfPlane.I)
  have hmd4 := (ModularForm.E₄.isWeakForm_top).mdifferentiable
  have hmd6 := (ModularForm.E₆.isWeakForm_top).mdifferentiable
  have hmdΔ := isWeakForm_inv_discriminant.mdifferentiable
  rw [weakFrameScalar]
  rw [Ne, UpperHalfPlane.mul_eq_zero_iff ((hmd4.pow a).mul (hmd6.pow b)) (hmdΔ.pow m),
    UpperHalfPlane.mul_eq_zero_iff (hmd4.pow a) (hmd6.pow b)]
  rintro ((h | h) | h)
  · exact pow_ne_zero a h4 h
  · exact pow_ne_zero b h6 h
  · exact pow_ne_zero m hΔ h

/-- The matrix whose columns are the supplied vector-valued functions evaluated at `τ`. -/
def frameMatrix {ι κ : Type*} (J : κ → ℍ → ι → ℂ) (τ : ℍ) : Matrix ι κ ℂ :=
  Matrix.of fun i j ↦ J j τ i

@[simp]
theorem frameMatrix_apply {ι κ : Type*} (J : κ → ℍ → ι → ℂ) (τ : ℍ) (i : ι) (j : κ) :
    frameMatrix J τ i j = J j τ i := (rfl)

private theorem frameMatrix_col {ι κ : Type*} (J : κ → ℍ → ι → ℂ) (τ : ℍ) (j : κ) :
    (frameMatrix J τ).col j = J j τ := by
  funext i
  simp only [Matrix.col_apply, frameMatrix_apply]

/-- Scale each vector-valued column by its Eisenstein-discriminant factor. -/
def weakFrameColumn {ι κ : Type*} (J : κ → ℍ → ι → ℂ) (a b : κ → ℕ) (m : ℕ)
    (j : κ) (τ : ℍ) : ι → ℂ :=
  weakFrameScalar (a j) (b j) m τ • J j τ

@[simp]
theorem weakFrameColumn_apply {ι κ : Type*} (J : κ → ℍ → ι → ℂ) (a b : κ → ℕ) (m : ℕ)
    (j : κ) (τ : ℍ) (i : ι) :
    weakFrameColumn J a b m j τ i = weakFrameScalar (a j) (b j) m τ * J j τ i := (rfl)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem det_frameMatrix_weakFrameColumn (J : ι → ℍ → ι → ℂ)
    (a b : ι → ℕ) (m : ℕ) (τ : ℍ) :
    (frameMatrix (weakFrameColumn J a b m) τ).det =
      (∏ j, weakFrameScalar (a j) (b j) m τ) * (frameMatrix J τ).det := by
  have hmatrix : frameMatrix (weakFrameColumn J a b m) τ =
      Matrix.of fun i j ↦ weakFrameScalar (a j) (b j) m τ * frameMatrix J τ i j := by
    ext i j
    simp only [frameMatrix_apply, weakFrameColumn_apply, Matrix.of_apply]
  rw [hmatrix, Matrix.det_mul_row]

/-- The determinant of the scaled columns is the original determinant times the product
of the Eisenstein factors and one inverse discriminant power for each column. -/
theorem det_weakFrameColumn (J : ι → ℍ → ι → ℂ) (a b : ι → ℕ) (m : ℕ) (τ : ℍ) :
    (frameMatrix (weakFrameColumn J a b m) τ).det =
      (discriminant τ)⁻¹ ^ (m * Fintype.card ι) *
        (∏ j, E₄ τ ^ a j * E₆ τ ^ b j) * (frameMatrix J τ).det := by
  rw [det_frameMatrix_weakFrameColumn]
  simp only [weakFrameScalar_apply, Finset.prod_mul_distrib]
  rw [Finset.prod_const, Finset.card_univ, ← pow_mul]
  ring

/-- Scaling a family with holomorphic determinant not identically zero leaves its
determinant not identically zero. -/
theorem det_weakFrameColumn_ne_zero (J : ι → ℍ → ι → ℂ)
    (hhol : MDiff fun τ ↦ (frameMatrix J τ).det) (hdet : (fun τ ↦ (frameMatrix J τ).det) ≠ 0)
    (a b : ι → ℕ) (m : ℕ) :
    (fun τ ↦ (frameMatrix (weakFrameColumn J a b m) τ).det) ≠ 0 := by
  have hscalar (j : ι) : MDiff (weakFrameScalar (a j) (b j) m) :=
    (isWeakForm_weakFrameScalar _ _ _).mdifferentiable
  have hprod : ∏ j, weakFrameScalar (a j) (b j) m ≠ 0 := by
    rw [Ne, UpperHalfPlane.prod_eq_zero_iff fun j _ ↦ hscalar j]
    rintro ⟨j, -, hj⟩
    exact weakFrameScalar_ne_zero _ _ _ hj
  have hfactor : (fun τ ↦ (frameMatrix (weakFrameColumn J a b m) τ).det) =
      (∏ j, weakFrameScalar (a j) (b j) m) * fun τ ↦ (frameMatrix J τ).det := by
    ext τ
    rw [Pi.mul_apply, Finset.prod_apply, det_frameMatrix_weakFrameColumn]
  rw [hfactor, Ne, UpperHalfPlane.mul_eq_zero_iff
    (MDifferentiable.prod fun j _ ↦ hscalar j) hhol]
  exact fun h ↦ h.elim hprod hdet

/-- From weak vector-valued columns of weights `k + 2j` with nonzero determinant as a function,
obtain scaled columns of common weight `w` and the same representation whenever `w - k`
is even. The determinant factors into the original determinant and the scalar adjustments
and is still nonzero as a function. -/
theorem exists_weakFrameColumn_of_det_ne_zero {d : ℕ} (ρ : SL(2, ℤ) →* GL (Fin d) ℂ)
    {k w : ℤ} (hpar : Even (w - k)) (J : Fin d → ℍ → Fin d → ℂ)
    (hJ : ∀ j i : Fin d, IsWeakForm ⊥ (k + 2 * (j : ℤ)) (fun τ ↦ J j τ i))
    (hslash : ∀ (j : Fin d) (γ : SL(2, ℤ)) (τ : ℍ) (i : Fin d),
      ((fun z ↦ J j z i) ∣[k + 2 * (j : ℤ)] γ) τ = ((ρ γ).val *ᵥ J j τ) i)
    (hdet : (fun τ ↦ (frameMatrix J τ).det) ≠ 0) :
    ∃ m : ℕ, ∃ a b : Fin d → ℕ,
      (∀ j : Fin d, w + 12 * (m : ℤ) - (k + 2 * (j : ℤ)) =
        4 * (a j : ℤ) + 6 * (b j : ℤ) ∧
        4 ≤ w + 12 * (m : ℤ) - (k + 2 * (j : ℤ))) ∧
      (∀ j i, IsWeakForm ⊥ w fun τ ↦ weakFrameColumn J a b m j τ i) ∧
      (∀ j (γ : SL(2, ℤ)) (τ : ℍ) i,
        ((fun z ↦ weakFrameColumn J a b m j z i) ∣[w] γ) τ =
          ((ρ γ).val *ᵥ weakFrameColumn J a b m j τ) i) ∧
      (∀ τ, (frameMatrix (weakFrameColumn J a b m) τ).det =
        (discriminant τ)⁻¹ ^ (m * d) *
          (∏ j, E₄ τ ^ a j * E₆ τ ^ b j) * (frameMatrix J τ).det) ∧
      (fun τ ↦ (frameMatrix (weakFrameColumn J a b m) τ).det) ≠ 0 := by
  obtain ⟨m, a, b, hab⟩ := exists_compatible_weight_adjustment d hpar
  have hweight (j : Fin d) :
      4 * (a j : ℤ) + 6 * (b j : ℤ) - 12 * (m : ℤ) + (k + 2 * (j : ℤ)) = w := by
    linarith [(hab j).1]
  have hhol : MDiff fun τ ↦ (frameMatrix J τ).det :=
    MDifferentiable.matrix_det fun i j ↦ by
      simpa only [frameMatrix_apply] using (hJ j i).mdifferentiable
  refine ⟨m, a, b, hab, ?_, ?_, ?_, det_weakFrameColumn_ne_zero J hhol hdet a b m⟩
  · intro j i
    rw [← hweight j]
    have hcolumn : (fun τ ↦ weakFrameColumn J a b m j τ i) =
        weakFrameScalar (a j) (b j) m * (fun τ ↦ J j τ i) := by
      funext τ
      rw [weakFrameColumn_apply, Pi.mul_apply]
    rw [hcolumn]
    exact ((isWeakForm_weakFrameScalar (a j) (b j) m).mono bot_le).mul (hJ j i)
  · intro j γ τ i
    rw [← hweight j]
    have hs := (isWeakForm_weakFrameScalar (a j) (b j) m).slash_eq γ (Subgroup.mem_top γ)
    simpa only [weakFrameColumn, Pi.smul_apply] using
      VectorValuedModularForm.smul_slash_eq_mulVec τ (congrFun hs τ) (hslash j γ τ) i
  · intro τ
    simpa only [Fintype.card_fin] using det_weakFrameColumn J a b m τ

/-- At a point where every column satisfies the weight-`w` slash law with matrix `A`,
the column determinant transforms with weight `card ι * w` and multiplier `A.det`. -/
theorem det_frameMatrix_smul (G : ι → ℍ → ι → ℂ) {w : ℤ} {γ : SL(2, ℤ)} (τ : ℍ)
    {A : Matrix ι ι ℂ}
    (hG : ∀ j i, ((fun z ↦ G j z i) ∣[w] γ) τ = (A *ᵥ G j τ) i) :
    (frameMatrix G (γ • τ)).det =
      denom γ τ ^ (Fintype.card ι * w) * A.det * (frameMatrix G τ).det := by
  have hmat : frameMatrix G (γ • τ) =
      (denom γ τ ^ w) • (A * frameMatrix G τ) := by
    refine Matrix.ext_col fun j ↦ ?_
    rw [Matrix.col_smul, Pi.smul_apply, Matrix.col_mul_eq_mulVec_col, frameMatrix_col,
      frameMatrix_col]
    exact (VectorValuedModularForm.slash_apply_eq_mulVec_iff τ).mp (hG j)
  rw [hmat, Matrix.det_smul, Matrix.det_mul, ← zpow_natCast, ← _root_.zpow_mul, mul_comm w,
    mul_assoc]

end TauCeti
