/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/

module

public import TauCeti.NumberTheory.ModularForms.WeakForm.Basic
public import Mathlib.NumberTheory.ModularForms.EisensteinSeries.QExpansion
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
import TauCeti.Analysis.Matrix.Normed

/-!
# Compatible-weight weak frame assembly

This file isolates the finite weight adjustment and determinant argument in the
weak-frame construction of the MCDE roadmap.  The covariant jets are explicit
inputs: no global existence theorem for them is asserted here.
-/

@[expose] public section

noncomputable section

open scoped Manifold MatrixGroups Pointwise

open Filter Asymptotics Function Matrix ModularForm UpperHalfPlane

namespace TauCeti

/-- A vector-valued weak form on the full modular group.  The last field is the
finite-principal-part condition in the exponential-growth formulation used by
`IsWeakForm`. -/
structure IsWeakVectorForm {d : ℕ} (ρ : SL(2, ℤ) →* GL (Fin d) ℂ) (k : ℤ)
    (F : ℍ → Fin d → ℂ) : Prop where
  mdifferentiable : ∀ i, MDiff fun τ ↦ F τ i
  transform : ∀ (γ : SL(2, ℤ)) (τ : ℍ),
    F (γ • τ) = (denom γ τ ^ k) • (ρ γ : Matrix (Fin d) (Fin d) ℂ).mulVec (F τ)
  exists_isBigO_exp : ∀ (g : SL(2, ℤ)) (i : Fin d), ∃ C : ℝ,
    ((fun τ ↦ F τ i) ∣[k] g) =O[atImInfty] fun τ ↦ Real.exp (C * τ.im)

/-- A full-group scalar weak form satisfies its usual direct transformation law. -/
lemma IsWeakForm.transform_top {r : ℤ} {s : ℍ → ℂ} (hs : IsWeakForm ⊤ r s)
    (γ : SL(2, ℤ)) (τ : ℍ) : s (γ • τ) = denom γ τ ^ r * s τ := by
  simpa [denom] using (ModularForm.slash_action_eq'_iff r s γ τ).mp
    (congrFun (hs.slash_eq γ (Subgroup.mem_top γ)) τ)

/-- Multiplication by a scalar weak form shifts the weight of a weak vector form. -/
lemma IsWeakVectorForm.mul_scalar {d : ℕ} {ρ : SL(2, ℤ) →* GL (Fin d) ℂ}
    {k r : ℤ} {F : ℍ → Fin d → ℂ} {s : ℍ → ℂ}
    (hF : IsWeakVectorForm ρ k F) (hs : IsWeakForm ⊤ r s) :
    IsWeakVectorForm ρ (r + k) fun τ i ↦ s τ * F τ i where
  mdifferentiable i := hs.mdifferentiable.mul (hF.mdifferentiable i)
  transform γ τ := by
    change s (γ • τ) • F (γ • τ) = _ • (ρ γ : Matrix (Fin d) (Fin d) ℂ) *ᵥ (s τ • F τ)
    rw [hs.transform_top, hF.transform, Matrix.mulVec_smul, smul_smul, smul_smul,
      zpow_add₀ (denom_ne_zero γ τ), mul_right_comm]
  exists_isBigO_exp g i := by
    obtain ⟨C, hC⟩ := hs.exists_isBigO_exp g
    obtain ⟨C', hC'⟩ := hF.exists_isBigO_exp g i
    refine ⟨C + C', ?_⟩
    rw [show (fun τ ↦ s τ * F τ i) = s * fun τ ↦ F τ i by rfl, mul_slash_SL2]
    exact (hC.mul hC').congr_right fun τ ↦ by rw [← Real.exp_add, add_mul]

private lemma modularForm_isWeakForm_top {k : ℤ} (f : ModularForm 𝒮ℒ k) :
    IsWeakForm ⊤ k f :=
  ModularFormClass.isWeakForm (Γ := ⊤)
    (f.restrict (𝒢 := (⊤ : Subgroup SL(2, ℤ)).map (SpecialLinearGroup.mapGL ℝ))
      (Subgroup.map_le_range _ _))

/-- Simultaneously raise all jet weights to a common weight modulo a discriminant power. -/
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

/-- The scalar used to shift a covariant jet to the prescribed weight. -/
def weakFrameScalar (a b m : ℕ) : ℍ → ℂ := fun τ ↦
  ModularForm.E₄ τ ^ a * ModularForm.E₆ τ ^ b * (ModularForm.discriminant τ)⁻¹ ^ m

lemma isWeakForm_weakFrameScalar (a b m : ℕ) :
    IsWeakForm ⊤ (4 * (a : ℤ) + 6 * (b : ℤ) - 12 * (m : ℤ))
      (weakFrameScalar a b m) := by
  have h4 := (modularForm_isWeakForm_top ModularForm.E₄).pow a
  have h6 := (modularForm_isWeakForm_top ModularForm.E₆).pow b
  have hΔ := isWeakForm_inv_discriminant.pow m
  have h := (h4.mul h6).mul hΔ
  convert h using 1
  · ring
  · ext τ
    simp [weakFrameScalar, inv_pow]

lemma weakFrameScalar_ne_zero (a b m : ℕ) : weakFrameScalar a b m ≠ 0 := by
  have h4 : ⇑ModularForm.E₄ ≠ 0 := fun h ↦
    EisensteinSeries.E_ne_zero (by omega : 3 ≤ 4) ⟨2, rfl⟩ (ModularForm.ext (congrFun h))
  have h6 : ⇑ModularForm.E₆ ≠ 0 := fun h ↦
    EisensteinSeries.E_ne_zero (by omega : 3 ≤ 6) ⟨3, rfl⟩ (ModularForm.ext (congrFun h))
  have hΔ : ModularForm.discriminant⁻¹ ≠ 0 := fun h ↦
    inv_ne_zero (ModularForm.discriminant_ne_zero UpperHalfPlane.I) (congrFun h UpperHalfPlane.I)
  have hmd4 := (modularForm_isWeakForm_top ModularForm.E₄).mdifferentiable
  have hmd6 := (modularForm_isWeakForm_top ModularForm.E₆).mdifferentiable
  have hmdΔ := isWeakForm_inv_discriminant.mdifferentiable
  -- `weakFrameScalar a b m` is by definition the function product `E₄ ^ a * E₆ ^ b * Δ⁻¹ ^ m`.
  change ⇑ModularForm.E₄ ^ a * ⇑ModularForm.E₆ ^ b * ModularForm.discriminant⁻¹ ^ m ≠ 0
  rw [Ne, UpperHalfPlane.mul_eq_zero_iff ((hmd4.pow a).mul (hmd6.pow b)) (hmdΔ.pow m),
    UpperHalfPlane.mul_eq_zero_iff (hmd4.pow a) (hmd6.pow b)]
  rintro ((h | h) | h)
  · exact pow_ne_zero a h4 h
  · exact pow_ne_zero b h6 h
  · exact pow_ne_zero m hΔ h

/-- The matrix whose columns are the supplied covariant jets. -/
def jetMatrix {d : ℕ} (J : Fin d → ℍ → Fin d → ℂ) (τ : ℍ) : Matrix (Fin d) (Fin d) ℂ :=
  fun i j ↦ J j τ i

/-- Scale every supplied jet by its Eisenstein/discriminant factor. -/
def weakFrameColumn {d : ℕ} (J : Fin d → ℍ → Fin d → ℂ) (a b : Fin d → ℕ) (m : ℕ)
    (j : Fin d) (τ : ℍ) : Fin d → ℂ := fun i ↦ weakFrameScalar (a j) (b j) m τ * J j τ i

/-- Exact determinant factorization for the scaled frame. -/
theorem det_weakFrameColumn {d : ℕ} (J : Fin d → ℍ → Fin d → ℂ)
    (a b : Fin d → ℕ) (m : ℕ) (τ : ℍ) :
    (jetMatrix (weakFrameColumn J a b m) τ).det =
      (ModularForm.discriminant τ)⁻¹ ^ (m * d) *
        (∏ j, ModularForm.E₄ τ ^ a j * ModularForm.E₆ τ ^ b j) * (jetMatrix J τ).det := by
  rw [show (jetMatrix (weakFrameColumn J a b m) τ).det = _ from
    Matrix.det_mul_row (fun j ↦ weakFrameScalar (a j) (b j) m τ) (jetMatrix J τ)]
  simp only [weakFrameScalar, Finset.prod_mul_distrib]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
  ring

open scoped Matrix.Norms.Operator in
lemma mdifferentiable_det_jetMatrix {d : ℕ} (J : Fin d → ℍ → Fin d → ℂ)
    (hJ : ∀ j i, MDiff fun τ ↦ J j τ i) : MDiff fun τ ↦ (jetMatrix J τ).det := by
  have hentries : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin d → Fin d → ℂ) fun τ i j ↦ J j τ i :=
    mdifferentiable_pi_space_iff.2 fun i ↦ mdifferentiable_pi_space_iff.2 fun j ↦ hJ j i
  have hmatrix := (Matrix.ofContinuousLinearEquiv ℂ).differentiable.comp_mdifferentiable hentries
  rw [Matrix.coe_ofContinuousLinearEquiv] at hmatrix
  exact Differentiable.comp_mdifferentiable (Matrix.differentiable_det (n := Fin d)) hmatrix

/-- If the supplied Wronskian is not identically zero, neither is the scaled determinant. -/
theorem det_weakFrameColumn_ne_zero {d : ℕ} (J : Fin d → ℍ → Fin d → ℂ)
    (hJ : ∀ j i, MDiff fun τ ↦ J j τ i) (hW : (fun τ ↦ (jetMatrix J τ).det) ≠ 0)
    (a b : Fin d → ℕ) (m : ℕ) :
    (fun τ ↦ (jetMatrix (weakFrameColumn J a b m) τ).det) ≠ 0 := by
  have hscalar (j : Fin d) : weakFrameScalar (a j) (b j) m ≠ 0 :=
    weakFrameScalar_ne_zero _ _ _
  have hscalarDiff (j : Fin d) : MDiff (weakFrameScalar (a j) (b j) m) :=
    (isWeakForm_weakFrameScalar _ _ _).mdifferentiable
  have hprod : ∏ j, weakFrameScalar (a j) (b j) m ≠ 0 := by
    rw [Ne, UpperHalfPlane.prod_eq_zero_iff fun j _ ↦ hscalarDiff j]
    rintro ⟨j, -, hj⟩
    exact hscalar j hj
  have hfactor : (fun τ ↦ (jetMatrix (weakFrameColumn J a b m) τ).det) =
      (∏ j, weakFrameScalar (a j) (b j) m) * fun τ ↦ (jetMatrix J τ).det := by
    ext τ
    rw [Pi.mul_apply, Finset.prod_apply]
    exact Matrix.det_mul_row (fun j ↦ weakFrameScalar (a j) (b j) m τ) (jetMatrix J τ)
  rw [hfactor, Ne, UpperHalfPlane.mul_eq_zero_iff
    (MDifferentiable.prod fun j _ ↦ hscalarDiff j) (mdifferentiable_det_jetMatrix J hJ)]
  exact fun h ↦ h.elim hprod hW

/-- Assembly from actual covariant jets at every parity-compatible target weight. -/
theorem exists_weak_frame {d : ℕ} (ρ : SL(2, ℤ) →* GL (Fin d) ℂ) {k w : ℤ}
    (hpar : Even (w - k)) (J : Fin d → ℍ → Fin d → ℂ)
    (hJ : ∀ j : Fin d, IsWeakVectorForm ρ (k + 2 * (j : ℤ)) (J j))
    (hW : (fun τ ↦ (jetMatrix J τ).det) ≠ 0) :
    ∃ m : ℕ, ∃ a b : Fin d → ℕ,
      (∀ j : Fin d, w + 12 * (m : ℤ) - (k + 2 * (j : ℤ)) =
        4 * (a j : ℤ) + 6 * (b j : ℤ) ∧
        4 ≤ w + 12 * (m : ℤ) - (k + 2 * (j : ℤ))) ∧
      (∀ j, IsWeakVectorForm ρ w (weakFrameColumn J a b m j)) ∧
      (∀ τ, (jetMatrix (weakFrameColumn J a b m) τ).det =
        (ModularForm.discriminant τ)⁻¹ ^ (m * d) *
          (∏ j, ModularForm.E₄ τ ^ a j * ModularForm.E₆ τ ^ b j) *
            (jetMatrix J τ).det) ∧
      (fun τ ↦ (jetMatrix (weakFrameColumn J a b m) τ).det) ≠ 0 := by
  obtain ⟨m, a, b, hab⟩ := exists_compatible_weight_adjustment d hpar
  refine ⟨m, a, b, hab, ?_, det_weakFrameColumn J a b m,
    det_weakFrameColumn_ne_zero J (fun j i ↦ (hJ j).mdifferentiable i) hW a b m⟩
  intro j
  have hs := isWeakForm_weakFrameScalar (a j) (b j) m
  have hmul := (hJ j).mul_scalar hs
  convert hmul using 1
  · rw [← (hab j).1]
    ring
  · rfl

/-- The determinant multiplier law of any common-weight covariant frame. -/
theorem frameDet_transform {d : ℕ} (ρ : SL(2, ℤ) →* GL (Fin d) ℂ) (w : ℤ)
    (G : Fin d → ℍ → Fin d → ℂ) (hG : ∀ j, IsWeakVectorForm ρ w (G j))
    (γ : SL(2, ℤ)) (τ : ℍ) :
    (jetMatrix G (γ • τ)).det =
      denom γ τ ^ (d * w) * (ρ γ : Matrix (Fin d) (Fin d) ℂ).det * (jetMatrix G τ).det := by
  have hmat : jetMatrix G (γ • τ) =
      (denom γ τ ^ w) • ((ρ γ : Matrix (Fin d) (Fin d) ℂ) * jetMatrix G τ) := by
    refine Matrix.ext_col fun j ↦ ?_
    rw [Matrix.col_smul, Pi.smul_apply, Matrix.col_mul_eq_mulVec_col]
    exact (hG j).transform γ τ
  rw [hmat, Matrix.det_smul, Matrix.det_mul]
  simp only [Fintype.card_fin]
  rw [← zpow_natCast, ← _root_.zpow_mul]
  ring_nf

/-- The rank-one convention check gives the actual `E₄³ / Δ` frame. -/
theorem rankOne_E4_frame (τ : ℍ) :
    weakFrameScalar 2 0 1 τ * ModularForm.E₄ τ =
      ModularForm.E₄ τ ^ 3 / ModularForm.discriminant τ := by
  simp only [weakFrameScalar, pow_zero, mul_one, pow_succ]
  rw [div_eq_mul_inv]
  ring

/-- Generic invertibility does not mean pointwise invertibility: a determinant may vanish inside
the upper half-plane without being the zero function. -/
theorem interior_zero_is_permitted :
    ∃ F : ℍ → Matrix (Fin 1) (Fin 1) ℂ,
      (fun τ ↦ (F τ).det) ≠ 0 ∧ (F UpperHalfPlane.I).det = 0 := by
  let F : ℍ → Matrix (Fin 1) (Fin 1) ℂ := fun τ _ _ ↦ (τ : ℂ) - Complex.I
  refine ⟨F, ?_, ?_⟩
  · intro h
    have hτ := congrFun h ⟨2 * Complex.I, by simp⟩
    rw [Matrix.det_fin_one] at hτ
    change (2 * Complex.I - Complex.I) = (0 : ℂ) at hτ
    apply Complex.I_ne_zero
    simp [two_mul] at hτ
  · rw [Matrix.det_fin_one]
    change (Complex.I - Complex.I) = 0
    simp

end TauCeti
