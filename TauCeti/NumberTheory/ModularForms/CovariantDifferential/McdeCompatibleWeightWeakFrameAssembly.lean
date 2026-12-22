/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/

module

public import TauCeti.NumberTheory.ModularForms.WeakForm.Basic
public import Mathlib.NumberTheory.ModularForms.EisensteinSeries.QExpansion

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
  have h := congrFun (hs.slash_eq γ (Subgroup.mem_top γ)) τ
  rw [SL_slash_apply] at h
  calc
    s (γ • τ) = (s (γ • τ) * denom γ τ ^ (-r)) * denom γ τ ^ r := by
      rw [mul_assoc, ← zpow_add₀ (denom_ne_zero γ τ), neg_add_cancel, zpow_zero, mul_one]
    _ = s τ * denom γ τ ^ r := by rw [h]
    _ = denom γ τ ^ r * s τ := mul_comm _ _

/-- Multiplication by a scalar weak form shifts the weight of a weak vector form. -/
lemma IsWeakVectorForm.mul_scalar {d : ℕ} {ρ : SL(2, ℤ) →* GL (Fin d) ℂ}
    {k r : ℤ} {F : ℍ → Fin d → ℂ} {s : ℍ → ℂ}
    (hF : IsWeakVectorForm ρ k F) (hs : IsWeakForm ⊤ r s) :
    IsWeakVectorForm ρ (r + k) fun τ i ↦ s τ * F τ i where
  mdifferentiable i := hs.mdifferentiable.mul (hF.mdifferentiable i)
  transform γ τ := by
    rw [hs.transform_top, hF.transform, zpow_add₀ (denom_ne_zero γ τ)]
    ext i
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  exists_isBigO_exp g i := by
    obtain ⟨C, hC⟩ := hs.exists_isBigO_exp g
    obtain ⟨C', hC'⟩ := hF.exists_isBigO_exp g i
    refine ⟨C + C', ?_⟩
    rw [show (fun τ ↦ s τ * F τ i) = s * fun τ ↦ F τ i by rfl, mul_slash_SL2]
    exact (hC.mul hC').congr_right fun τ ↦ by rw [← Real.exp_add, add_mul]

/-- Every even natural number at least four is a nonnegative combination of four and six. -/
lemma even_eq_four_mul_add_six_mul {n : ℕ} (hn : Even n) (h4 : 4 ≤ n) :
    ∃ a b : ℕ, n = 4 * a + 6 * b := by
  obtain ⟨q, rfl⟩ := hn
  by_cases hq : Even q
  · obtain ⟨a, rfl⟩ := hq
    exact ⟨a, 0, by omega⟩
  · have hq' : Odd q := Nat.not_even_iff_odd.mp hq
    obtain ⟨a, rfl⟩ := hq'
    refine ⟨a - 1, 1, ?_⟩
    omega

private lemma modularForm_isWeakForm_top {k : ℤ} (f : ModularForm 𝒮ℒ k) :
    IsWeakForm ⊤ k f := by
  let _ : ModularFormClass (ModularForm 𝒮ℒ k)
      (Subgroup.map (SpecialLinearGroup.mapGL ℝ) ⊤) k := by
    simpa only [Subgroup.map_top] using
      (inferInstance : ModularFormClass (ModularForm 𝒮ℒ k) 𝒮ℒ k)
  exact ModularFormClass.isWeakForm (Γ := ⊤) f

/-- Simultaneously raise all jet weights to a common weight modulo a discriminant power. -/
theorem exists_compatible_weight_adjustment (d : ℕ) {k w : ℤ} (hpar : Even (w - k)) :
    ∃ m : ℕ, ∃ a b : Fin d → ℕ, ∀ j : Fin d,
      w + 12 * (m : ℤ) - (k + 2 * (j : ℤ)) = 4 * (a j : ℤ) + 6 * (b j : ℤ) ∧
        4 ≤ w + 12 * (m : ℤ) - (k + 2 * (j : ℤ)) := by
  let m := (k - w).toNat + d + 1
  have hgap (j : Fin d) : 4 ≤ w + 12 * (m : ℤ) - (k + 2 * (j : ℤ)) := by
    have hle : k - w ≤ ((k - w).toNat : ℤ) := by
      by_cases h : 0 ≤ k - w
      · rw [Int.toNat_of_nonneg h]
      · have : k - w ≤ 0 := le_of_not_ge h
        omega
    have hj : (j : ℕ) < d := j.isLt
    dsimp [m]
    omega
  have heven (j : Fin d) : Even (w + 12 * (m : ℤ) - (k + 2 * (j : ℤ))) := by
    obtain ⟨t, ht⟩ := hpar
    use t + 6 * (m : ℤ) - (j : ℤ)
    omega
  have hrepr (j : Fin d) : ∃ a b : ℕ,
      w + 12 * (m : ℤ) - (k + 2 * (j : ℤ)) = 4 * (a : ℤ) + 6 * (b : ℤ) := by
    let n := (w + 12 * (m : ℤ) - (k + 2 * (j : ℤ))).toNat
    have hn : (n : ℤ) = w + 12 * (m : ℤ) - (k + 2 * (j : ℤ)) := by
      rw [Int.toNat_of_nonneg]
      omega
    have hn4 : 4 ≤ n := by omega
    have hneven : Even n := by
      apply (Int.even_natCast n).mp
      rw [hn]
      exact heven j
    obtain ⟨a, b, hab⟩ := even_eq_four_mul_add_six_mul hneven hn4
    exact ⟨a, b, by omega⟩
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
  have h4 : (fun τ ↦ ModularForm.E₄ τ) ≠ 0 := by
    intro h
    apply EisensteinSeries.E_ne_zero (by omega : 3 ≤ 4) ⟨2, rfl⟩
    ext τ
    simpa using congrFun h τ
  have h6 : (fun τ ↦ ModularForm.E₆ τ) ≠ 0 := by
    intro h
    apply EisensteinSeries.E_ne_zero (by omega : 3 ≤ 6) ⟨3, rfl⟩
    ext τ
    simpa using congrFun h τ
  have hΔ : (fun τ ↦ (ModularForm.discriminant τ)⁻¹) ≠ 0 := by
    intro h
    have := congrFun h UpperHalfPlane.I
    simp [ModularForm.discriminant_ne_zero UpperHalfPlane.I] at this
  intro h
  have hmd4 := (modularForm_isWeakForm_top ModularForm.E₄).mdifferentiable
  have hmd6 := (modularForm_isWeakForm_top ModularForm.E₆).mdifferentiable
  have hmdΔ := isWeakForm_inv_discriminant.mdifferentiable
  change (fun τ ↦ ModularForm.E₄ τ ^ a * ModularForm.E₆ τ ^ b *
    (ModularForm.discriminant τ)⁻¹ ^ m) = 0 at h
  have h' : ((fun τ ↦ ModularForm.E₄ τ ^ a) *
      ((fun τ ↦ ModularForm.E₆ τ ^ b) *
      fun τ ↦ (ModularForm.discriminant τ)⁻¹ ^ m)) = 0 := by
    ext τ
    simpa [mul_assoc] using congrFun h τ
  have h'' : ((fun τ ↦ ModularForm.E₄ τ) ^ a *
      ((fun τ ↦ ModularForm.E₆ τ) ^ b *
      (fun τ ↦ (ModularForm.discriminant τ)⁻¹) ^ m)) = 0 := by
    ext τ
    simpa using congrFun h' τ
  change (⇑ModularForm.E₄ ^ a *
    (⇑ModularForm.E₆ ^ b * ModularForm.discriminant⁻¹ ^ m) = 0) at h''
  rw [UpperHalfPlane.mul_eq_zero_iff (hmd4.pow a)
    ((hmd6.pow b).mul (hmdΔ.pow m))] at h''
  rw [UpperHalfPlane.mul_eq_zero_iff (hmd6.pow b) (hmdΔ.pow m)] at h''
  rcases h'' with h' | h' | h'
  · exact pow_ne_zero a h4 h'
  · exact pow_ne_zero b h6 h'
  · exact pow_ne_zero m hΔ h'

/-- The matrix whose columns are the supplied covariant jets. -/
def jetMatrix {d : ℕ} (J : Fin d → ℍ → Fin d → ℂ) (τ : ℍ) : Matrix (Fin d) (Fin d) ℂ :=
  fun i j ↦ J j τ i

/-- Scale every supplied jet by its Eisenstein/discriminant factor. -/
def weakFrameColumn {d : ℕ} (J : Fin d → ℍ → Fin d → ℂ) (a b : Fin d → ℕ) (m : ℕ)
    (j : Fin d) (τ : ℍ) : Fin d → ℂ := fun i ↦ weakFrameScalar (a j) (b j) m τ * J j τ i

lemma jetMatrix_weakFrameColumn {d : ℕ} (J : Fin d → ℍ → Fin d → ℂ)
    (a b : Fin d → ℕ) (m : ℕ) (τ : ℍ) :
    jetMatrix (weakFrameColumn J a b m) τ =
      jetMatrix J τ * diagonal fun j ↦ weakFrameScalar (a j) (b j) m τ := by
  ext i j
  simp [jetMatrix, weakFrameColumn, Matrix.mul_apply, mul_comm, Matrix.diagonal_apply]

/-- Exact determinant factorization for the scaled frame. -/
theorem det_weakFrameColumn {d : ℕ} (J : Fin d → ℍ → Fin d → ℂ)
    (a b : Fin d → ℕ) (m : ℕ) (τ : ℍ) :
    (jetMatrix (weakFrameColumn J a b m) τ).det =
      (ModularForm.discriminant τ)⁻¹ ^ (m * d) *
        (∏ j, ModularForm.E₄ τ ^ a j * ModularForm.E₆ τ ^ b j) * (jetMatrix J τ).det := by
  rw [jetMatrix_weakFrameColumn, Matrix.det_mul, Matrix.det_diagonal]
  simp only [weakFrameScalar, Finset.prod_mul_distrib]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
  ring

lemma mdifferentiable_det_jetMatrix {d : ℕ} (J : Fin d → ℍ → Fin d → ℂ)
    (hJ : ∀ j i, MDiff fun τ ↦ J j τ i) : MDiff fun τ ↦ (jetMatrix J τ).det := by
  have hs (σ : Equiv.Perm (Fin d)) :
      MDiff fun τ ↦ (Equiv.Perm.sign σ : ℂ) * ∏ i, J i τ (σ i) := by
    have hp : MDiff (∏ i, fun τ ↦ J i τ (σ i)) :=
      MDifferentiable.prod (t := Finset.univ) fun i _ ↦ hJ i (σ i)
    have hp' : MDiff fun τ ↦ ∏ i, J i τ (σ i) := by
      rw [show (fun τ ↦ ∏ i, J i τ (σ i)) = ∏ i, (fun τ ↦ J i τ (σ i)) by
        funext τ
        simp]
      exact hp
    exact (mdifferentiable_const : MDiff fun _ : ℍ ↦
      (Equiv.Perm.sign σ : ℂ)).mul hp'
  have hsum : MDiff (∑ σ, fun τ ↦
      (Equiv.Perm.sign σ : ℂ) * ∏ i, J i τ (σ i)) :=
    MDifferentiable.sum (t := Finset.univ) fun σ _ ↦ hs σ
  rw [show (fun τ ↦ (jetMatrix J τ).det) = ∑ σ, (fun τ ↦
      (Equiv.Perm.sign σ : ℂ) * ∏ i, J i τ (σ i)) by
    funext τ
    rw [Matrix.det_apply']
    simp [jetMatrix]]
  exact hsum

/-- If the supplied Wronskian is not identically zero, neither is the scaled determinant. -/
theorem det_weakFrameColumn_ne_zero {d : ℕ} (J : Fin d → ℍ → Fin d → ℂ)
    (hJ : ∀ j i, MDiff fun τ ↦ J j τ i) (hW : (fun τ ↦ (jetMatrix J τ).det) ≠ 0)
    (a b : Fin d → ℕ) (m : ℕ) :
    (fun τ ↦ (jetMatrix (weakFrameColumn J a b m) τ).det) ≠ 0 := by
  have hscalar (j : Fin d) : weakFrameScalar (a j) (b j) m ≠ 0 :=
    weakFrameScalar_ne_zero _ _ _
  have hscalarDiff (j : Fin d) : MDiff (weakFrameScalar (a j) (b j) m) :=
    (isWeakForm_weakFrameScalar _ _ _).mdifferentiable
  have hprod : (fun τ ↦ ∏ j, weakFrameScalar (a j) (b j) m τ) ≠ 0 := by
    intro h
    rw [show (fun τ ↦ ∏ j, weakFrameScalar (a j) (b j) m τ) =
      ∏ j, weakFrameScalar (a j) (b j) m by ext; simp] at h
    rw [UpperHalfPlane.prod_eq_zero_iff (fun j _ ↦ hscalarDiff j)] at h
    obtain ⟨j, _, hj⟩ := h
    exact hscalar j hj
  have hWdiff := mdifferentiable_det_jetMatrix J hJ
  intro h
  have hfactor : (fun τ ↦ (∏ j, weakFrameScalar (a j) (b j) m τ) *
      (jetMatrix J τ).det) = 0 := by
    ext τ
    have ht := congrFun h τ
    rw [jetMatrix_weakFrameColumn, Matrix.det_mul, Matrix.det_diagonal] at ht
    simpa [mul_comm] using ht
  have hfactor' : ((∏ j, weakFrameScalar (a j) (b j) m) *
      fun τ ↦ (jetMatrix J τ).det) = 0 := by
    ext τ
    simpa using congrFun hfactor τ
  have hprod' : (∏ j, weakFrameScalar (a j) (b j) m) ≠ 0 := by
    intro hp
    apply hprod
    ext τ
    simpa using congrFun hp τ
  rw [UpperHalfPlane.mul_eq_zero_iff
    (MDifferentiable.prod fun j _ ↦ hscalarDiff j) hWdiff] at hfactor'
  exact hfactor'.elim hprod' hW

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
    ext i j
    change G j (γ • τ) i = denom γ τ ^ w * ∑ x, (ρ γ : Matrix (Fin d) (Fin d) ℂ) i x * G j τ x
    simpa only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] using
      congrFun ((hG j).transform γ τ) i
  rw [hmat, Matrix.det_smul, Matrix.det_mul]
  simp only [Fintype.card_fin]
  rw [← zpow_natCast, ← _root_.zpow_mul]
  ring_nf

/-- The empty frame has determinant one. -/
theorem emptyFrame_det (J : Fin 0 → ℍ → Fin 0 → ℂ) (τ : ℍ) : (jetMatrix J τ).det = 1 := by
  simp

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
