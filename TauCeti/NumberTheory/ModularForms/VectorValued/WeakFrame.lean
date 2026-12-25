/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/

module

public import TauCeti.NumberTheory.ModularForms.VectorValued.Slash
public import TauCeti.NumberTheory.ModularForms.WeakForm.Basic
public import Mathlib.NumberTheory.ModularForms.EisensteinSeries.QExpansion
import TauCeti.Geometry.Manifold.MFDeriv.Det

/-!
# Weak frames at a prescribed weight

Given a square family of weak vector-valued columns for one representation, with weights
of the same parity and determinant not identically zero, multiply the columns by
`E₄ᵃ E₆ᵇ Δ⁻ᵐ` to get a frame of any prescribed weight of that parity. The determinant
of the frame may vanish at individual points of the upper half-plane.

`weakFrameScalar` is the scalar factor and `weakFrameColumn` applies it to a column.
`exists_weakFrameColumn_of_det_ne_zero` constructs the new columns with the prescribed
weight and nonzero determinant.
-/

public section

noncomputable section

open Matrix ModularForm UpperHalfPlane
open scoped BigOperators Manifold MatrixGroups Pointwise

namespace TauCeti

/-- A common inverse discriminant power makes each even gap at least four, so the gap
is a nonnegative combination of the two Eisenstein weights. -/
private theorem exists_add_twelve_mul_sub_eq_four_mul_add_six_mul {ι : Type*} [Finite ι]
    {k : ι → ℤ} {w : ℤ} (hpar : ∀ j, Even (w - k j)) :
    ∃ m : ℕ, ∃ a b : ι → ℕ, ∀ j,
      w + 12 * (m : ℤ) - k j = 4 * (a j : ℤ) + 6 * (b j : ℤ) ∧
        4 ≤ w + 12 * (m : ℤ) - k j := by
  let _ := Fintype.ofFinite ι
  let m := (∑ j, (k j - w).toNat) + 1
  have hgap (j : ι) : 4 ≤ w + 12 * (m : ℤ) - k j := by
    have hle := Int.self_le_toNat (k j - w)
    have hsum : (k j - w).toNat ≤ ∑ i, (k i - w).toNat :=
      Finset.single_le_sum (fun i _ ↦ Nat.zero_le ((k i - w).toNat)) (Finset.mem_univ j)
    dsimp [m]
    omega
  have hrepr (j : ι) : ∃ a b : ℕ,
      w + 12 * (m : ℤ) - k j = 4 * (a : ℤ) + 6 * (b : ℤ) := by
    obtain ⟨t, ht⟩ := hpar j
    have hj := hgap j
    have hhalf : 2 ≤ ((w + 12 * (m : ℤ) - k j) / 2).toNat := by omega
    obtain ⟨a, b, hab⟩ := Nat.exists_add_mul_eq_of_gcd_dvd_of_mul_pred_le 2 3
      _ (by simp) hhalf
    exact ⟨a, b, by omega⟩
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
  have h4 : ⇑ModularForm.E₄ ≠ 0 :=
    FunLike.coe_zero_iff.not.mpr (EisensteinSeries.E_ne_zero (by omega : 3 ≤ 4) ⟨2, rfl⟩)
  have h6 : ⇑ModularForm.E₆ ≠ 0 :=
    FunLike.coe_zero_iff.not.mpr (EisensteinSeries.E_ne_zero (by omega : 3 ≤ 6) ⟨3, rfl⟩)
  have hΔ : ModularForm.discriminant⁻¹ ≠ 0 := by
    intro h
    apply inv_ne_zero (ModularForm.discriminant_ne_zero UpperHalfPlane.I)
    simpa only [Pi.inv_apply, Pi.zero_apply] using congrFun h UpperHalfPlane.I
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

/-- Scale each vector-valued column by its Eisenstein-discriminant factor. -/
def weakFrameColumn {ι κ : Type*} (J : κ → ℍ → ι → ℂ) (a b : κ → ℕ) (m : ℕ)
    (j : κ) (τ : ℍ) : ι → ℂ :=
  weakFrameScalar (a j) (b j) m τ • J j τ

@[simp]
theorem weakFrameColumn_apply {ι κ : Type*} (J : κ → ℍ → ι → ℂ) (a b : κ → ℕ) (m : ℕ)
    (j : κ) (τ : ℍ) (i : ι) :
    weakFrameColumn J a b m j τ i = weakFrameScalar (a j) (b j) m τ * J j τ i := (rfl)

/-- Scaling a weak component adds the weight of the scalar factor. -/
theorem isWeakForm_weakFrameColumn {ι κ : Type*} {J : κ → ℍ → ι → ℂ}
    (a b : κ → ℕ) (m : ℕ) {j : κ} {i : ι} {l : ℤ} {Γ : Subgroup SL(2, ℤ)}
    (hJ : IsWeakForm Γ l (fun τ ↦ J j τ i)) :
    IsWeakForm Γ (4 * (a j : ℤ) + 6 * (b j : ℤ) - 12 * (m : ℤ) + l)
      (fun τ ↦ weakFrameColumn J a b m j τ i) := by
  have hcolumn : (fun τ ↦ weakFrameColumn J a b m j τ i) =
      weakFrameScalar (a j) (b j) m * (fun τ ↦ J j τ i) := by
    funext τ
    rw [weakFrameColumn_apply, Pi.mul_apply]
  rw [hcolumn]
  exact ((isWeakForm_weakFrameScalar (a j) (b j) m).mono le_top).mul hJ

/-- The scalar adjustment preserves the slash matrix and adds its weight to the column weight. -/
theorem weakFrameColumn_slash_eq_mulVec {ι κ : Type*} [Fintype ι] {J : κ → ℍ → ι → ℂ}
    (a b : κ → ℕ) (m : ℕ) {j : κ} {l : ℤ} {γ : SL(2, ℤ)} (τ : ℍ)
    {A : Matrix ι ι ℂ}
    (hJ : ∀ i, ((fun z ↦ J j z i) ∣[l] γ) τ = (A *ᵥ J j τ) i) (i : ι) :
    ((fun z ↦ weakFrameColumn J a b m j z i) ∣[4 * (a j : ℤ) + 6 * (b j : ℤ) -
        12 * (m : ℤ) + l] γ) τ = (A *ᵥ weakFrameColumn J a b m j τ) i := by
  have hs := (isWeakForm_weakFrameScalar (a j) (b j) m).slash_eq γ (Subgroup.mem_top γ)
  simpa only [weakFrameColumn, Pi.smul_apply] using
    VectorValuedModularForm.smul_slash_eq_mulVec τ (congrFun hs τ) hJ i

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

/-- Scale weak vector-valued columns to a common weight `w` whenever every input weight
has the parity of `w`. The scaled columns retain the representation, and the determinant
factors into the original determinant and the scalar adjustments and is still nonzero
as a function. -/
theorem exists_weakFrameColumn_of_det_ne_zero (ρ : SL(2, ℤ) →* GL ι ℂ)
    {k : ι → ℤ} {w : ℤ} (hpar : ∀ j, Even (w - k j)) (J : ι → ℍ → ι → ℂ)
    (hJ : ∀ j i, IsWeakForm ⊥ (k j) (fun τ ↦ J j τ i))
    (hslash : ∀ j (γ : SL(2, ℤ)) (τ : ℍ) i,
      ((fun z ↦ J j z i) ∣[k j] γ) τ = ((ρ γ).val *ᵥ J j τ) i)
    (hdet : (fun τ ↦ (frameMatrix J τ).det) ≠ 0) :
    ∃ m : ℕ, ∃ a b : ι → ℕ,
      (∀ j, w + 12 * (m : ℤ) - k j = 4 * (a j : ℤ) + 6 * (b j : ℤ) ∧
        4 ≤ w + 12 * (m : ℤ) - k j) ∧
      (∀ j i, IsWeakForm ⊥ w fun τ ↦ weakFrameColumn J a b m j τ i) ∧
      (∀ j (γ : SL(2, ℤ)) (τ : ℍ) i,
        ((fun z ↦ weakFrameColumn J a b m j z i) ∣[w] γ) τ =
          ((ρ γ).val *ᵥ weakFrameColumn J a b m j τ) i) ∧
      (∀ τ, (frameMatrix (weakFrameColumn J a b m) τ).det =
        (discriminant τ)⁻¹ ^ (m * Fintype.card ι) *
          (∏ j, E₄ τ ^ a j * E₆ τ ^ b j) * (frameMatrix J τ).det) ∧
      (fun τ ↦ (frameMatrix (weakFrameColumn J a b m) τ).det) ≠ 0 := by
  obtain ⟨m, a, b, hab⟩ := exists_add_twelve_mul_sub_eq_four_mul_add_six_mul hpar
  have hweight (j : ι) : 4 * (a j : ℤ) + 6 * (b j : ℤ) - 12 * (m : ℤ) + k j = w := by
    linarith [(hab j).1]
  have hhol : MDiff fun τ ↦ (frameMatrix J τ).det :=
    MDifferentiable.matrix_det fun i j ↦ by
      simpa only [frameMatrix_apply] using (hJ j i).mdifferentiable
  refine ⟨m, a, b, hab, ?_, ?_, det_weakFrameColumn J a b m,
    det_weakFrameColumn_ne_zero J hhol hdet a b m⟩
  · intro j i
    rw [← hweight j]
    exact isWeakForm_weakFrameColumn a b m (hJ j i)
  · intro j γ τ i
    rw [← hweight j]
    exact weakFrameColumn_slash_eq_mulVec a b m τ (hslash j γ τ) i

end TauCeti
