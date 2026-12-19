/-
Copyright (c) 2026 Joseph Tooby-Smith. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Tooby-Smith
-/
module

public import TauCeti.NumberTheory.ModularForms.VectorValued.PoincareExistence.Estimates

/-!
# High-weight vector-valued Poincare series

This file completes the high-weight Poincare construction from the foundational representation,
primitive-row, and seed material in `PoincareExistence.Estimates`.
-/

@[expose] public section

open Complex Matrix MatrixGroups ModularGroup UpperHalfPlane
open scoped Manifold MatrixGroups Topology

namespace TauCeti

/-- An exponential seed built from a translation eigenvector has the required translation
covariance.  No distinctness hypothesis on the eigenvalue is used. -/
theorem poincareSeed_T_smul {d : ℕ} (ρ : FullModularGroupRepresentation d)
    (r : ℝ) (b : Fin d → ℂ)
    (hb : ρ T b = Complex.exp (2 * Real.pi * (r : ℂ) * Complex.I) • b)
    (τ : ℍ) : poincareSeed r b (T • τ) = ρ T (poincareSeed r b τ) := by
  unfold poincareSeed
  rw [modular_T_smul]
  have harg :
      2 * Real.pi * (r : ℂ) * (((1 : ℝ) +ᵥ τ : ℍ) : ℂ) * Complex.I =
        2 * Real.pi * (r : ℂ) * Complex.I +
          2 * Real.pi * (r : ℂ) * (τ : ℂ) * Complex.I := by
    rw [UpperHalfPlane.coe_vadd]
    push_cast
    ring
  rw [harg, Complex.exp_add, map_smul, hb]
  simp only [smul_smul]
  congr 1
  ring

/-- Translation covariance in the inverse direction, derived from the forward covariance rather
than imposed as another hypothesis. -/
theorem poincareSeed_T_inv_smul {d : ℕ} (ρ : FullModularGroupRepresentation d)
    (r : ℝ) (b : Fin d → ℂ)
    (hb : ρ T b = Complex.exp (2 * Real.pi * (r : ℂ) * Complex.I) • b)
    (τ : ℍ) : poincareSeed r b (T⁻¹ • τ) = ρ T⁻¹ (poincareSeed r b τ) := by
  have h := poincareSeed_T_smul ρ r b hb (T⁻¹ • τ)
  have h' := congrArg (fun v : Fin d → ℂ ↦ ρ T⁻¹ v) h
  simpa [← map_mul] using h'.symm

/-- Translation covariance for every integral power. -/
theorem poincareSeed_T_zpow_smul {d : ℕ} (ρ : FullModularGroupRepresentation d)
    (r : ℝ) (b : Fin d → ℂ)
    (hb : ρ T b = Complex.exp (2 * Real.pi * (r : ℂ) * Complex.I) • b)
    (n : ℤ) (τ : ℍ) :
    poincareSeed r b (T ^ n • τ) = ρ (T ^ n) (poincareSeed r b τ) := by
  refine zpow_induction_left (g := T)
    (P := fun γ : SL(2, ℤ) ↦ ∀ z : ℍ,
      poincareSeed r b (γ • z) = ρ γ (poincareSeed r b z)) ?_ ?_ ?_ n τ
  · simp
  · intro γ hγ z
    rw [mul_smul, poincareSeed_T_smul ρ r b hb, hγ, map_mul]
    rfl
  · intro γ hγ z
    rw [mul_smul, poincareSeed_T_inv_smul ρ r b hb, hγ, map_mul]
    rfl

/-- The seed containing all translation eigenvectors, with independently chosen integral
frequency offsets.  Distinct offsets can be used even when translation eigenvalues repeat. -/
noncomputable def poincareEigenSeed {d : ℕ} {ρ : FullModularGroupRepresentation d}
    (E : TranslationEigenbasis ρ) (offset : Fin d → ℤ) (τ : ℍ) : Fin d → ℂ :=
  ∑ j, poincareSeed (E.shift j + (offset j : ℝ)) (E.basis j) τ

/-- A canonical exponential seed sampled at the `j`th imaginary point is the corresponding
positive cusp base to the power `j+1`. -/
theorem TranslationEigenbasis.poincareSeed_canonicalCuspSample {d : ℕ}
    {ρ : FullModularGroupRepresentation d} (E : TranslationEigenbasis ρ) (i j : Fin d) :
    poincareSeed (E.canonicalFrequency i) (E.basis i) (E.canonicalCuspSample j) =
      E.canonicalCuspBase i ^ ((j : ℕ) + 2) • E.basis i := by
  unfold poincareSeed canonicalCuspSample canonicalCuspBase
  congr 1
  rw [← Complex.exp_mul_natCast]
  congr 1
  push_cast
  ring_nf
  rw [show Complex.I ^ 2 = (-1 : ℂ) by norm_num]
  ring

/-- The coordinate-by-sample evaluation matrix of the canonical combined seed is nonsingular. -/
theorem TranslationEigenbasis.det_poincareEigenSeed_canonicalCuspSample_ne_zero {d : ℕ}
    {ρ : FullModularGroupRepresentation d} (E : TranslationEigenbasis ρ) :
    Matrix.det (fun i j : Fin d ↦
      poincareEigenSeed E E.canonicalOffset (E.canonicalCuspSample j) i) ≠ 0 := by
  let B : Matrix (Fin d) (Fin d) ℂ := fun i j ↦ E.basis j i
  let Q : Matrix (Fin d) (Fin d) ℂ := fun i j ↦
    E.canonicalCuspBase i ^ ((j : ℕ) + 2)
  let M : Matrix (Fin d) (Fin d) ℂ := fun i j ↦
    poincareEigenSeed E E.canonicalOffset (E.canonicalCuspSample j) i
  have hBcols : B.col = E.basis := by
    funext j i
    rfl
  have hBunit : IsUnit B := Matrix.linearIndependent_col_iff_isUnit.mp (by
    rw [hBcols]
    exact E.basis.linearIndependent)
  have hBdet : Matrix.det B ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det B).mp hBunit).ne_zero
  have hQdet : Matrix.det Q ≠ 0 := by
    exact E.det_canonicalCuspBase_add_two_pow_ne_zero
  have hfactor : M = B * Q := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [M, poincareEigenSeed, Finset.sum_apply, Q, B]
    apply Finset.sum_congr rfl
    intro t _
    have ht := congrFun (E.poincareSeed_canonicalCuspSample t j) i
    simpa only [canonicalFrequency, Pi.smul_apply, smul_eq_mul, mul_comm] using ht
  change Matrix.det M ≠ 0
  rw [hfactor, Matrix.det_mul]
  exact mul_ne_zero hBdet hQdet

/-- The canonical combined seed has linearly independent coordinate functions.  The finite
evaluation map at the canonical imaginary samples detects this through the nonsingular
coordinate-by-sample matrix. -/
theorem TranslationEigenbasis.linearIndependent_poincareEigenSeed_components {d : ℕ}
    {ρ : FullModularGroupRepresentation d} (E : TranslationEigenbasis ρ) :
    LinearIndependent ℂ fun i : Fin d ↦
      fun τ : ℍ ↦ poincareEigenSeed E E.canonicalOffset τ i := by
  let ev : (ℍ → ℂ) →ₗ[ℂ] (Fin d → ℂ) :=
    { toFun := fun f j ↦ f (E.canonicalCuspSample j)
      map_add' := by intro f g; rfl
      map_smul' := by intro c f; rfl }
  apply LinearIndependent.of_comp ev
  change LinearIndependent ℂ (Matrix.row fun i j : Fin d ↦
    poincareEigenSeed E E.canonicalOffset (E.canonicalCuspSample j) i)
  exact Matrix.linearIndependent_rows_of_det_ne_zero
    E.det_poincareEigenSeed_canonicalCuspSample_ne_zero

/-- If every shifted frequency is nonnegative, the combined seed is uniformly bounded by the
sum of the norms of its eigenbasis vectors. -/
theorem norm_poincareEigenSeed_le {d : ℕ} {ρ : FullModularGroupRepresentation d}
    (E : TranslationEigenbasis ρ) (offset : Fin d → ℤ)
    (hfreq : ∀ j, 0 ≤ E.shift j + (offset j : ℝ)) (τ : ℍ) :
    ‖poincareEigenSeed E offset τ‖ ≤ ∑ j, ‖E.basis j‖ := by
  unfold poincareEigenSeed
  calc
    ‖∑ j, poincareSeed (E.shift j + (offset j : ℝ)) (E.basis j) τ‖ ≤
        ∑ j, ‖poincareSeed (E.shift j + (offset j : ℝ)) (E.basis j) τ‖ :=
      norm_sum_le _ _
    _ ≤ ∑ j, ‖E.basis j‖ := Finset.sum_le_sum fun j _ ↦
      norm_poincareSeed_le (hfreq j) (E.basis j) τ

/-- Every component of the combined eigenbasis seed is holomorphic. -/
theorem poincareEigenSeed_component_mdifferentiable {d : ℕ}
    {ρ : FullModularGroupRepresentation d} (E : TranslationEigenbasis ρ)
    (offset : Fin d → ℤ) (j : Fin d) :
    MDiff fun τ ↦ poincareEigenSeed E offset τ j := by
  unfold poincareEigenSeed
  simp only [Finset.sum_apply]
  rw [show (fun τ ↦ ∑ i, poincareSeed
      (E.shift i + (offset i : ℝ)) (E.basis i) τ j) =
      ∑ i, fun τ ↦ poincareSeed
        (E.shift i + (offset i : ℝ)) (E.basis i) τ j by
    funext τ
    simp]
  simpa using (MDifferentiable.sum (t := Finset.univ) fun i _ ↦
    poincareSeed_component_mdifferentiable
      (E.shift i + (offset i : ℝ)) (E.basis i) j)

/-- The combined eigenbasis seed has translation covariance term by term. -/
theorem poincareEigenSeed_T_smul {d : ℕ} (ρ : FullModularGroupRepresentation d)
    (E : TranslationEigenbasis ρ) (offset : Fin d → ℤ) (τ : ℍ) :
    poincareEigenSeed E offset (T • τ) = ρ T (poincareEigenSeed E offset τ) := by
  unfold poincareEigenSeed
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  exact poincareSeed_T_smul ρ (E.shift j + (offset j : ℝ)) (E.basis j)
    (E.map_basis_add_int j (offset j)) τ

/-- Forward translation covariance of an arbitrary seed implies inverse translation covariance. -/
theorem seed_T_inv_smul {d : ℕ} (ρ : FullModularGroupRepresentation d)
    (seed : ℍ → Fin d → ℂ) (hT : ∀ τ, seed (T • τ) = ρ T (seed τ)) (τ : ℍ) :
    seed (T⁻¹ • τ) = ρ T⁻¹ (seed τ) := by
  have h := hT (T⁻¹ • τ)
  have h' := congrArg (fun v : Fin d → ℂ ↦ ρ T⁻¹ v) h
  simpa [← map_mul] using h'.symm

/-- Forward translation covariance of an arbitrary seed extends to every integral power. -/
theorem seed_T_zpow_smul {d : ℕ} (ρ : FullModularGroupRepresentation d)
    (seed : ℍ → Fin d → ℂ) (hT : ∀ τ, seed (T • τ) = ρ T (seed τ))
    (n : ℤ) (τ : ℍ) : seed (T ^ n • τ) = ρ (T ^ n) (seed τ) := by
  refine zpow_induction_left (g := T)
    (P := fun γ : SL(2, ℤ) ↦ ∀ z : ℍ, seed (γ • z) = ρ γ (seed z)) ?_ ?_ ?_ n τ
  · simp
  · intro γ hγ z
    rw [mul_smul, hT, hγ, map_mul]
    rfl
  · intro γ hγ z
    rw [mul_smul, seed_T_inv_smul ρ seed hT, hγ, map_mul]
    rfl

/-- The combined eigenbasis seed is covariant under every integral translation. -/
theorem poincareEigenSeed_T_zpow_smul {d : ℕ} (ρ : FullModularGroupRepresentation d)
    (E : TranslationEigenbasis ρ) (offset : Fin d → ℤ) (n : ℤ) (τ : ℍ) :
    poincareEigenSeed E offset (T ^ n • τ) =
      ρ (T ^ n) (poincareEigenSeed E offset τ) :=
  seed_T_zpow_smul ρ (poincareEigenSeed E offset)
    (poincareEigenSeed_T_smul ρ E offset) n τ

/-- Left multiplication by `T` does not change the automorphy denominator. -/
@[simp]
theorem denom_T_mul (γ : SL(2, ℤ)) (τ : ℍ) : denom (T * γ) τ = denom γ τ := by
  simp [denom, coe_T, Matrix.mul_apply, Fin.sum_univ_two]

/-- Left multiplication by `T⁻¹` does not change the automorphy denominator. -/
theorem denom_T_inv_mul (γ : SL(2, ℤ)) (τ : ℍ) : denom (T⁻¹ * γ) τ = denom γ τ := by
  have h := denom_T_mul (T⁻¹ * γ) τ
  simpa [mul_assoc] using h.symm

/-- Left translation by any integral power does not change the automorphy denominator. -/
@[simp]
theorem denom_T_zpow_mul (n : ℤ) (γ : SL(2, ℤ)) (τ : ℍ) :
    denom (T ^ n * γ) τ = denom γ τ := by
  let P : SL(2, ℤ) → Prop := fun a ↦ ∀ h : SL(2, ℤ), ∀ z : ℍ,
    denom (a * h) z = denom h z
  have hOne : P 1 := by
    intro h z
    simp
  have hMul : ∀ a, P a → P (T * a) := by
    intro a ha h z
    have hT := denom_T_mul (a * h) z
    simp only [map_mul] at hT
    simpa only [P, map_mul, mul_assoc] using hT.trans (ha h z)
  have hInv : ∀ a, P a → P (T⁻¹ * a) := by
    intro a ha h z
    have hT := denom_T_inv_mul (a * h) z
    simp only [map_mul] at hT
    simpa only [P, map_mul, mul_assoc] using hT.trans (ha h z)
  have hn : P (T ^ n) := zpow_induction_left hOne hMul hInv n
  simpa only [P, map_zpow] using hn γ τ

/-- A Poincare summand written for a specified group representative. -/
noncomputable def poincareTermAt {d : ℕ} (ρ : FullModularGroupRepresentation d) (k : ℤ)
    (seed : ℍ → Fin d → ℂ) (γ : SL(2, ℤ)) (τ : ℍ) : Fin d → ℂ :=
  denom γ τ ^ (-k) • ρ γ⁻¹ (seed (γ • τ))

/-- One term of the vector-valued Poincare series, indexed by a primitive bottom row. -/
noncomputable def poincareTerm {d : ℕ} (ρ : FullModularGroupRepresentation d) (k : ℤ)
    (seed : ℍ → Fin d → ℂ) (cd : PrimitiveBottomRow) (τ : ℍ) : Fin d → ℂ :=
  poincareTermAt ρ k seed cd.completion τ

/-- Polynomial representative growth and a uniform seed bound give the basic pointwise
majorant for one Poincare summand. -/
theorem norm_poincareTerm_le_of_polynomialGrowth_of_seed_bound {d : ℕ}
    (ρ : FullModularGroupRepresentation d) (k : ℤ) {m : ℕ} {C : ℝ}
    (hgrowth : HasPolynomialCompletionGrowth ρ m C) (seed : ℍ → Fin d → ℂ)
    (B : ℝ) (hseed : ∀ τ, ‖seed τ‖ ≤ B)
    (cd : PrimitiveBottomRow) (τ : ℍ) :
    ‖poincareTerm ρ k seed cd τ‖ ≤
      ‖denom cd.completion τ‖ ^ (-k) * (C * ‖cd.val‖ ^ m * B) := by
  rw [poincareTerm, poincareTermAt, norm_smul]
  rw [norm_zpow]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    ‖ρ cd.completion⁻¹ (seed (cd.completion • τ))‖ ≤
        ‖(ρ cd.completion⁻¹).toContinuousLinearMap‖ *
          ‖seed (cd.completion • τ)‖ :=
      (ρ cd.completion⁻¹).toContinuousLinearMap.le_opNorm _
    _ ≤ (C * ‖cd.val‖ ^ m) * B :=
      mul_le_mul (hgrowth.right cd) (hseed (cd.completion • τ))
        (norm_nonneg _) (mul_nonneg hgrowth.left (by positivity))
    _ = C * ‖cd.val‖ ^ m * B := rfl

/-- The pointwise majorant for a nonnegative-frequency exponential seed. -/
theorem norm_poincareTerm_le_of_polynomialGrowth {d : ℕ}
    (ρ : FullModularGroupRepresentation d) (k : ℤ) {m : ℕ} {C : ℝ}
    (hgrowth : HasPolynomialCompletionGrowth ρ m C) {r : ℝ} (hr : 0 ≤ r)
    (b : Fin d → ℂ) (cd : PrimitiveBottomRow) (τ : ℍ) :
    ‖poincareTerm ρ k (poincareSeed r b) cd τ‖ ≤
      ‖denom cd.completion τ‖ ^ (-k) * (C * ‖cd.val‖ ^ m * ‖b‖) :=
  norm_poincareTerm_le_of_polynomialGrowth_of_seed_bound ρ k hgrowth
    (poincareSeed r b) ‖b‖ (norm_poincareSeed_le hr b) cd τ

/-- The pointwise majorant for the combined eigenbasis seed with nonnegative frequencies. -/
theorem norm_poincareEigenTerm_le_of_polynomialGrowth {d : ℕ}
    (ρ : FullModularGroupRepresentation d) (k : ℤ) {m : ℕ} {C : ℝ}
    (hgrowth : HasPolynomialCompletionGrowth ρ m C) (E : TranslationEigenbasis ρ)
    (offset : Fin d → ℤ) (hfreq : ∀ j, 0 ≤ E.shift j + (offset j : ℝ))
    (cd : PrimitiveBottomRow) (τ : ℍ) :
    ‖poincareTerm ρ k (poincareEigenSeed E offset) cd τ‖ ≤
      ‖denom cd.completion τ‖ ^ (-k) *
        (C * ‖cd.val‖ ^ m * ∑ j, ‖E.basis j‖) :=
  norm_poincareTerm_le_of_polynomialGrowth_of_seed_bound ρ k hgrowth
    (poincareEigenSeed E offset) (∑ j, ‖E.basis j‖)
      (norm_poincareEigenSeed_le E offset hfreq) cd τ

/-- On a fixed vertical strip, a sufficiently large weight absorbs polynomial representation
growth into lattice decay. -/
theorem norm_poincareEigenTerm_le_on_verticalStrip {d : ℕ}
    (ρ : FullModularGroupRepresentation d) (k : ℤ) {m : ℕ} {C : ℝ}
    (hk : 0 ≤ (k : ℝ)) (hgrowth : HasPolynomialCompletionGrowth ρ m C)
    (E : TranslationEigenbasis ρ) (offset : Fin d → ℤ)
    (hfreq : ∀ j, 0 ≤ E.shift j + (offset j : ℝ))
    (cd : PrimitiveBottomRow) (τ : ℍ) {A B : ℝ} (hB : 0 < B)
    (hτ : τ ∈ verticalStrip A B) :
    ‖poincareTerm ρ k (poincareEigenSeed E offset) cd τ‖ ≤
      (EisensteinSeries.r ⟨⟨A, B⟩, hB⟩ ^ (-(k : ℝ)) *
        (C * ∑ j, ‖E.basis j‖)) *
          ‖cd.val‖ ^ (-((k : ℝ) - (m : ℝ))) := by
  have hdenom : ‖denom cd.completion τ‖ ^ (-k) ≤
      EisensteinSeries.r ⟨⟨A, B⟩, hB⟩ ^ (-(k : ℝ)) * ‖cd.val‖ ^ (-k) := by
    rw [cd.denom_completion]
    simpa only [← Real.rpow_intCast, Int.cast_neg] using
      (EisensteinSeries.summand_bound_of_mem_verticalStrip hk cd.val hB hτ)
  calc
    ‖poincareTerm ρ k (poincareEigenSeed E offset) cd τ‖ ≤
        ‖denom cd.completion τ‖ ^ (-k) *
          (C * ‖cd.val‖ ^ m * ∑ j, ‖E.basis j‖) :=
      norm_poincareEigenTerm_le_of_polynomialGrowth ρ k hgrowth E offset hfreq cd τ
    _ = (‖denom cd.completion τ‖ ^ (-k) * ‖cd.val‖ ^ m) *
          (C * ∑ j, ‖E.basis j‖) := by ring
    _ ≤ ((EisensteinSeries.r ⟨⟨A, B⟩, hB⟩ ^ (-(k : ℝ)) * ‖cd.val‖ ^ (-k)) *
          ‖cd.val‖ ^ m) * (C * ∑ j, ‖E.basis j‖) := by
      apply mul_le_mul_of_nonneg_right _ (mul_nonneg hgrowth.left (by positivity))
      exact mul_le_mul_of_nonneg_right hdenom (by positivity)
    _ = (EisensteinSeries.r ⟨⟨A, B⟩, hB⟩ ^ (-(k : ℝ)) *
          (C * ∑ j, ‖E.basis j‖)) *
            ‖cd.val‖ ^ (-((k : ℝ) - (m : ℝ))) := by
      rw [← cd.zpow_mul_pow_eq_rpow_sub k m]
      ring

/-- Holomorphy of every seed component passes to every component of a represented Poincare
summand. -/
theorem poincareTermAt_component_mdifferentiable {d : ℕ}
    (ρ : FullModularGroupRepresentation d) (k : ℤ) (seed : ℍ → Fin d → ℂ)
    (hseed : ∀ j, MDiff fun τ ↦ seed τ j) (γ : SL(2, ℤ)) (j : Fin d) :
    MDiff fun τ ↦ poincareTermAt ρ k seed γ τ j := by
  have hseedVec : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin d → ℂ) seed :=
    mdifferentiable_pi_space_iff.mpr hseed
  have hact : MDiff fun τ : ℍ ↦ γ • τ :=
    UpperHalfPlane.mdifferentiable_smul (g := (γ : GL (Fin 2) ℝ)) (by simp)
  have hcomp : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin d → ℂ) (fun τ ↦ seed (γ • τ)) :=
    hseedVec.comp hact
  have hrep : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin d → ℂ)
      (fun τ ↦ ρ γ⁻¹ (seed (γ • τ))) :=
    ((ρ γ⁻¹).toContinuousLinearMap.contMDiff.mdifferentiable one_ne_zero).comp hcomp
  have hcoord : MDiff fun τ ↦ ρ γ⁻¹ (seed (γ • τ)) j :=
    mdifferentiable_pi_space_iff.mp hrep j
  change MDiff fun τ : ℍ ↦ denom γ τ ^ (-k) * (ρ γ⁻¹ (seed (γ • τ))) j
  exact (UpperHalfPlane.mdifferentiable_denom_zpow (γ : GL (Fin 2) ℝ) (-k)).mul hcoord

/-- A summand is independent of left translation of its representative whenever its seed is
covariant under every integral translation. -/
theorem poincareTermAt_T_zpow_mul_of_covariant {d : ℕ}
    (ρ : FullModularGroupRepresentation d) (k : ℤ) (seed : ℍ → Fin d → ℂ)
    (hseed : ∀ (n : ℤ) (τ : ℍ), seed (T ^ n • τ) = ρ (T ^ n) (seed τ))
    (n : ℤ) (γ : SL(2, ℤ)) (τ : ℍ) :
    poincareTermAt ρ k seed (T ^ n * γ) τ = poincareTermAt ρ k seed γ τ := by
  unfold poincareTermAt
  simp only [map_mul, map_zpow]
  rw [denom_T_zpow_mul, mul_smul, hseed]
  congr 1
  rw [_root_.mul_inv_rev, map_mul]
  have hcancel (x : Fin d → ℂ) : ρ (T ^ n)⁻¹ (ρ (T ^ n) x) = x := by
    exact Representation.inv_self_apply ρ (T ^ n) x
  rw [mul_apply_eq_comp, hcancel]

/-- The positive horizontal-row summand of the combined eigenbasis series is exactly its seed. -/
theorem poincareEigenTerm_primitiveBottomRowOne {d : ℕ}
    (ρ : FullModularGroupRepresentation d) (k : ℤ) (E : TranslationEigenbasis ρ)
    (offset : Fin d → ℤ) (τ : ℍ) :
    poincareTerm ρ k (poincareEigenSeed E offset) primitiveBottomRowOne τ =
      poincareEigenSeed E offset τ := by
  obtain ⟨n, hn⟩ := primitiveBottomRowOne_exists_completion_eq_T_zpow
  rw [poincareTerm, hn]
  rw [show T ^ n = T ^ n * 1 by simp]
  rw [poincareTermAt_T_zpow_mul_of_covariant ρ k (poincareEigenSeed E offset)
    (poincareEigenSeed_T_zpow_smul ρ E offset) n 1 τ]
  simp [poincareTermAt]

/-- With matching central parity, the negative horizontal-row summand is the same seed. -/
theorem poincareEigenTerm_primitiveBottomRowNegOne {d : ℕ}
    (ρ : FullModularGroupRepresentation d) (k w : ℤ) (E : TranslationEigenbasis ρ)
    (offset : Fin d → ℤ) (hcentral : HasCentralParity ρ w)
    (hparity : k % 2 = w % 2) (τ : ℍ) :
    poincareTerm ρ k (poincareEigenSeed E offset) primitiveBottomRowNegOne τ =
      poincareEigenSeed E offset τ := by
  obtain ⟨n, hn⟩ := primitiveBottomRowNegOne_exists_completion_eq_T_zpow_mul_negOne
  rw [poincareTerm, hn]
  rw [poincareTermAt_T_zpow_mul_of_covariant ρ k (poincareEigenSeed E offset)
    (poincareEigenSeed_T_zpow_smul ρ E offset) n (-1) τ]
  have hact : (-1 : SL(2, ℤ)) • τ = τ := by
    simp
  have hdenom : denom (-1 : SL(2, ℤ)) τ = -1 := by
    simp [denom]
  have hpow : (-1 : ℂ) ^ (-k) * (-1 : ℂ) ^ w = 1 := by
    rw [_root_.zpow_neg, neg_one_zpow_eq_of_emod_two_eq k w hparity]
    exact inv_mul_cancel₀ (zpow_ne_zero w (by norm_num))
  unfold poincareTermAt
  rw [hact, hdenom]
  rw [show (-1 : SL(2, ℤ))⁻¹ = -1 by simp]
  rw [hcentral.map_neg_one_apply]
  rw [smul_smul, hpow, one_smul]

/-- Increasing a weight by an even natural number preserves its central parity. -/
def parityWeight (k : ℤ) (n : ℕ) : ℤ := k + 2 * n

@[simp]
theorem parityWeight_emod_two (k : ℤ) (n : ℕ) :
    parityWeight k n % 2 = k % 2 := by
  simp [parityWeight, Int.add_emod]

/-- At the canonical samples, every nonhorizontal Poincare summand tends to zero as the
weight increases through one parity class. -/
theorem tendsto_poincareEigenTerm_parityWeight_zero {d : ℕ}
    (ρ : FullModularGroupRepresentation d) (k : ℤ) (E : TranslationEigenbasis ρ)
    (cd : PrimitiveBottomRow) (hc : cd.val 0 ≠ 0) (j : Fin d) :
    Filter.Tendsto (fun n : ℕ ↦ poincareTerm ρ (parityWeight k n)
      (poincareEigenSeed E E.canonicalOffset) cd (E.canonicalCuspSample j))
      Filter.atTop (𝓝 0) := by
  let z : ℂ := denom cd.completion (E.canonicalCuspSample j)
  let v : Fin d → ℂ := ρ cd.completion⁻¹
    (poincareEigenSeed E E.canonicalOffset
      (cd.completion • E.canonicalCuspSample j))
  have hz : z ≠ 0 := denom_ne_zero cd.completion (E.canonicalCuspSample j)
  have hznorm : 1 < ‖z‖ :=
    cd.one_lt_norm_denom_completion_canonicalCuspSample E hc j
  have hinv : ‖z⁻¹‖ < 1 := by
    rw [norm_inv]
    exact inv_lt_one_of_one_lt₀ hznorm
  have hbase : ‖(z⁻¹) ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hinv (by norm_num)
  have hp : Filter.Tendsto (fun n : ℕ ↦ ((z⁻¹) ^ 2) ^ n) Filter.atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one hbase
  have hscalar : Filter.Tendsto (fun n : ℕ ↦ z ^ (-(parityWeight k n)))
      Filter.atTop (𝓝 0) := by
    have hconst : Filter.Tendsto (fun _ : ℕ ↦ z ^ (-k)) Filter.atTop (𝓝 (z ^ (-k))) :=
      tendsto_const_nhds
    have hmul : Filter.Tendsto
        (fun n : ℕ ↦ z ^ (-k) * ((z⁻¹) ^ 2) ^ n) Filter.atTop (𝓝 0) := by
      simpa using hconst.mul hp
    convert hmul using 1
    · funext n
      rw [show -(parityWeight k n) = -k + (-2) * (n : ℤ) by
        simp [parityWeight]; ring]
      rw [zpow_add₀ hz, _root_.zpow_mul]
      simp
  simpa only [poincareTerm, poincareTermAt, z, v, zero_smul] using
    hscalar.smul_const v

/-- At a canonical sample, raising the weight within its parity class can only decrease the
norm of an individual Poincare summand. -/
theorem norm_poincareEigenTerm_parityWeight_le {d : ℕ}
    (ρ : FullModularGroupRepresentation d) (k : ℤ) (E : TranslationEigenbasis ρ)
    (cd : PrimitiveBottomRow) (j : Fin d) (n : ℕ) :
    ‖poincareTerm ρ (parityWeight k n) (poincareEigenSeed E E.canonicalOffset)
        cd (E.canonicalCuspSample j)‖ ≤
      ‖poincareTerm ρ k (poincareEigenSeed E E.canonicalOffset)
        cd (E.canonicalCuspSample j)‖ := by
  unfold poincareTerm poincareTermAt
  rw [norm_smul, norm_smul, norm_zpow, norm_zpow]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply zpow_le_zpow_right₀
  · exact cd.one_le_norm_denom_completion_canonicalCuspSample E j
  · simp [parityWeight]

/-- Right reindexing can use any seed covariant under integral translations. -/
theorem poincareTerm_rightMul_of_covariant {d : ℕ}
    (ρ : FullModularGroupRepresentation d) (k : ℤ) (seed : ℍ → Fin d → ℂ)
    (hseed : ∀ (n : ℤ) (τ : ℍ), seed (T ^ n • τ) = ρ (T ^ n) (seed τ))
    (γ : SL(2, ℤ)) (cd : PrimitiveBottomRow) (τ : ℍ) :
    poincareTerm ρ k seed (PrimitiveBottomRow.rightMul γ cd) τ =
      poincareTermAt ρ k seed (cd.completion * γ) τ := by
  obtain ⟨n, hn⟩ := cd.exists_completion_rightMul_eq γ
  unfold poincareTerm
  rw [hn]
  exact poincareTermAt_T_zpow_mul_of_covariant ρ k seed hseed n (cd.completion * γ) τ

/-- A summand built from an exponential translation eigenvector is independent of left
translation of its group representative. -/
theorem poincareTermAt_T_zpow_mul {d : ℕ} (ρ : FullModularGroupRepresentation d) (k : ℤ)
    (r : ℝ) (b : Fin d → ℂ)
    (hb : ρ T b = Complex.exp (2 * Real.pi * (r : ℂ) * Complex.I) • b)
    (n : ℤ) (γ : SL(2, ℤ)) (τ : ℍ) :
    poincareTermAt ρ k (poincareSeed r b) (T ^ n * γ) τ =
      poincareTermAt ρ k (poincareSeed r b) γ τ :=
  poincareTermAt_T_zpow_mul_of_covariant ρ k (poincareSeed r b)
    (poincareSeed_T_zpow_smul ρ r b hb) n γ τ

/-- Reindexing a primitive bottom row by right multiplication replaces its chosen completion by
the naively right-multiplied representative without changing the summand. -/
theorem poincareTerm_rightMul {d : ℕ} (ρ : FullModularGroupRepresentation d) (k : ℤ)
    (r : ℝ) (b : Fin d → ℂ)
    (hb : ρ T b = Complex.exp (2 * Real.pi * (r : ℂ) * Complex.I) • b)
    (γ : SL(2, ℤ)) (cd : PrimitiveBottomRow) (τ : ℍ) :
    poincareTerm ρ k (poincareSeed r b) (PrimitiveBottomRow.rightMul γ cd) τ =
      poincareTermAt ρ k (poincareSeed r b) (cd.completion * γ) τ :=
  poincareTerm_rightMul_of_covariant ρ k (poincareSeed r b)
    (poincareSeed_T_zpow_smul ρ r b hb) γ cd τ

/-- The denominator cocycle specialized to the positive-determinant integral modular group. -/
theorem denom_mul_SL2Z (A B : SL(2, ℤ)) (τ : ℍ) :
    denom (A * B) τ = denom A ((B • τ : ℍ) : ℂ) * denom B τ := by
  have haction :
      num (B : GL (Fin 2) ℝ) (τ : ℂ) / denom (B : GL (Fin 2) ℝ) (τ : ℂ) =
        ((B • τ : ℍ) : ℂ) := by
    simp [UpperHalfPlane.specialLinearGroup_apply, denom, num]
  rw [← haction]
  simpa only [map_mul] using
    (denom_cocycle (A : GL (Fin 2) ℝ) (B : GL (Fin 2) ℝ) τ.im_ne_zero)

/-- A Poincare summand transforms covariantly after right multiplication of its representative.
The seed need not satisfy any additional property for this identity. -/
theorem poincareTermAt_smul {d : ℕ} (ρ : FullModularGroupRepresentation d) (k : ℤ)
    (seed : ℍ → Fin d → ℂ) (A B : SL(2, ℤ)) (τ : ℍ) :
    poincareTermAt ρ k seed A (B • τ) =
      denom B τ ^ k • ρ B (poincareTermAt ρ k seed (A * B) τ) := by
  have hscalar :
      denom B τ ^ k *
          (denom A ((B • τ : ℍ) : ℂ) * denom B τ) ^ (-k) =
        denom A ((B • τ : ℍ) : ℂ) ^ (-k) := by
    rw [mul_zpow]
    calc
      denom B τ ^ k *
          (denom A ((B • τ : ℍ) : ℂ) ^ (-k) * denom B τ ^ (-k)) =
          denom A ((B • τ : ℍ) : ℂ) ^ (-k) *
            (denom B τ ^ k * denom B τ ^ (-k)) := by ring
      _ = denom A ((B • τ : ℍ) : ℂ) ^ (-k) := by
        rw [← zpow_add₀ (denom_ne_zero (B : GL (Fin 2) ℝ) τ)]
        simp
  unfold poincareTermAt
  simp only [map_mul]
  rw [map_smul, denom_mul_SL2Z]
  rw [_root_.mul_inv_rev, map_mul, mul_apply_eq_comp,
    Representation.self_inv_apply]
  rw [mul_smul]
  exact (congrArg
    (fun c : ℂ ↦ c • ρ A⁻¹ (seed (A • B • τ))) hscalar.symm).trans
      (smul_smul (denom B τ ^ k)
        ((denom A ((B • τ : ℍ) : ℂ) * denom B τ) ^ (-k))
        (ρ A⁻¹ (seed (A • B • τ)))).symm

/-- The Poincare sum when its primitive-row family is summable. -/
noncomputable def poincareSeries {d : ℕ} (ρ : FullModularGroupRepresentation d) (k : ℤ)
    (seed : ℍ → Fin d → ℂ) (τ : ℍ) : Fin d → ℂ :=
  ∑' cd : PrimitiveBottomRow, poincareTerm ρ k seed cd τ

/-- A summable Poincare series has the expected vector-valued modular covariance. -/
theorem poincareSeries_smul_of_summable_of_covariant {d : ℕ}
    (ρ : FullModularGroupRepresentation d) (k : ℤ) (seed : ℍ → Fin d → ℂ)
    (hseed : ∀ (n : ℤ) (z : ℍ), seed (T ^ n • z) = ρ (T ^ n) (seed z))
    (B : SL(2, ℤ)) (τ : ℍ)
    (hsum : Summable (fun cd : PrimitiveBottomRow ↦
      poincareTerm ρ k seed cd τ)) :
    poincareSeries ρ k seed (B • τ) =
      denom B τ ^ k • ρ B (poincareSeries ρ k seed τ) := by
  let e := PrimitiveBottomRow.rightMul B
  let ρB : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ) := (ρ B).toContinuousLinearMap
  have hright : Summable (fun cd : PrimitiveBottomRow ↦
      poincareTerm ρ k seed (e cd) τ) :=
    hsum.comp_injective e.injective
  have hmap : Summable (fun cd : PrimitiveBottomRow ↦
      ρB (poincareTerm ρ k seed (e cd) τ)) :=
    ρB.summable hright
  have hterm (cd : PrimitiveBottomRow) :
      poincareTerm ρ k seed cd (B • τ) =
        denom B τ ^ k • ρ B (poincareTerm ρ k seed (e cd) τ) := by
    calc
      poincareTerm ρ k seed cd (B • τ) =
          poincareTermAt ρ k seed cd.completion (B • τ) := rfl
      _ = denom B τ ^ k • ρ B
          (poincareTermAt ρ k seed (cd.completion * B) τ) :=
        poincareTermAt_smul ρ k seed cd.completion B τ
      _ = denom B τ ^ k •
          ρ B (poincareTerm ρ k seed (e cd) τ) := by
        rw [show e cd = PrimitiveBottomRow.rightMul B cd from rfl]
        rw [poincareTerm_rightMul_of_covariant ρ k seed hseed B cd τ]
  unfold poincareSeries
  calc
    (∑' cd : PrimitiveBottomRow,
        poincareTerm ρ k seed cd (B • τ)) =
        ∑' cd : PrimitiveBottomRow, denom B τ ^ k •
          ρB (poincareTerm ρ k seed (e cd) τ) :=
      tsum_congr hterm
    _ = denom B τ ^ k • ∑' cd : PrimitiveBottomRow,
          ρB (poincareTerm ρ k seed (e cd) τ) :=
      hmap.tsum_const_smul (denom B τ ^ k)
    _ = denom B τ ^ k • ρB (∑' cd : PrimitiveBottomRow,
          poincareTerm ρ k seed (e cd) τ) := by
      rw [ρB.map_tsum hright]
    _ = denom B τ ^ k • ρ B (∑' cd : PrimitiveBottomRow,
          poincareTerm ρ k seed cd τ) := by
      dsimp only [ρB]
      apply congrArg (fun x : Fin d → ℂ ↦ denom B τ ^ k • ρ B x)
      exact e.tsum_eq (fun cd : PrimitiveBottomRow ↦
        poincareTerm ρ k seed cd τ)

/-- A summable exponential-seed Poincare series has the expected covariance. -/
theorem poincareSeries_smul_of_summable {d : ℕ} (ρ : FullModularGroupRepresentation d)
    (k : ℤ) (r : ℝ) (b : Fin d → ℂ)
    (hb : ρ T b = Complex.exp (2 * Real.pi * (r : ℂ) * Complex.I) • b)
    (B : SL(2, ℤ)) (τ : ℍ)
    (hsum : Summable (fun cd : PrimitiveBottomRow ↦
      poincareTerm ρ k (poincareSeed r b) cd τ)) :
    poincareSeries ρ k (poincareSeed r b) (B • τ) =
      denom B τ ^ k • ρ B (poincareSeries ρ k (poincareSeed r b) τ) :=
  poincareSeries_smul_of_summable_of_covariant ρ k (poincareSeed r b)
    (poincareSeed_T_zpow_smul ρ r b hb) B τ hsum

/-- The summable combined-eigenbasis Poincare series is covariant; repeated translation
eigenvalues require no special case. -/
theorem poincareEigenSeries_smul_of_summable {d : ℕ}
    (ρ : FullModularGroupRepresentation d) (k : ℤ) (E : TranslationEigenbasis ρ)
    (offset : Fin d → ℤ) (B : SL(2, ℤ)) (τ : ℍ)
    (hsum : Summable (fun cd : PrimitiveBottomRow ↦
      poincareTerm ρ k (poincareEigenSeed E offset) cd τ)) :
    poincareSeries ρ k (poincareEigenSeed E offset) (B • τ) =
      denom B τ ^ k • ρ B (poincareSeries ρ k (poincareEigenSeed E offset) τ) :=
  poincareSeries_smul_of_summable_of_covariant ρ k (poincareEigenSeed E offset)
    (poincareEigenSeed_T_zpow_smul ρ E offset) B τ hsum

/-- Extension of a Poincare term to the open upper half-plane in `ℂ`, used by Mathlib's native
locally-uniform summability API. -/
noncomputable def poincareTermOn {d : ℕ} (ρ : FullModularGroupRepresentation d) (k : ℤ)
    (seed : ℍ → Fin d → ℂ) (cd : PrimitiveBottomRow) (z : ℂ) : Fin d → ℂ :=
  if hz : 0 < z.im then poincareTerm ρ k seed cd ⟨z, hz⟩ else 0

/-- The complex extension of a Poincare summand is differentiable at every point of the upper
half-plane when the seed components are holomorphic. -/
theorem poincareTermOn_differentiableAt {d : ℕ}
    (ρ : FullModularGroupRepresentation d) (k : ℤ) (seed : ℍ → Fin d → ℂ)
    (hseed : ∀ j, MDiff fun τ ↦ seed τ j) (cd : PrimitiveBottomRow)
    (z : ℂ) (hz : 0 < z.im) : DifferentiableAt ℂ (poincareTermOn ρ k seed cd) z := by
  rw [differentiableAt_pi]
  intro j
  have h := UpperHalfPlane.mdifferentiableAt_iff.mp
    (poincareTermAt_component_mdifferentiable ρ k seed hseed cd.completion j ⟨z, hz⟩)
  apply h.congr_of_eventuallyEq
  filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds hz] with w hw
  simp [poincareTermOn, poincareTerm,
    UpperHalfPlane.ofComplex_apply_of_im_pos hw, hw]

/-- Normal convergence on compact subsets of the upper half-plane. -/
def PoincareNormallyConverges {d : ℕ} (ρ : FullModularGroupRepresentation d) (k : ℤ)
    (seed : ℍ → Fin d → ℂ) : Prop :=
  SummableLocallyUniformlyOn (poincareTermOn ρ k seed) {z : ℂ | 0 < z.im}

/-- A compact-wise majorant by a summable power of the primitive bottom-row norm implies normal
convergence.  This isolates the analytic topology from the representation-growth estimate. -/
theorem PoincareNormallyConverges.of_norm_le_rpow {d : ℕ}
    (ρ : FullModularGroupRepresentation d) (k : ℤ) (seed : ℍ → Fin d → ℂ)
    {q : ℝ} (hq : 2 < q)
    (hbound : ∀ K : Set ℂ, K ⊆ {z : ℂ | 0 < z.im} → IsCompact K →
      ∃ D : ℝ, ∀ cd : PrimitiveBottomRow, ∀ z ∈ K,
        ‖poincareTermOn ρ k seed cd z‖ ≤ D * ‖cd.val‖ ^ (-q)) :
    PoincareNormallyConverges ρ k seed := by
  apply SummableLocallyUniformlyOn_of_locally_bounded isOpen_upperHalfPlaneSet
  intro K hK hKc
  obtain ⟨D, hD⟩ := hbound K hK hKc
  refine ⟨fun cd : PrimitiveBottomRow ↦ D * ‖cd.val‖ ^ (-q), ?_, hD⟩
  exact ((EisensteinSeries.summable_one_div_norm_rpow hq).subtype
    (fun x : Fin 2 → ℤ ↦ IsCoprime (x 0) (x 1))).mul_left D

/-- Polynomial representative growth implies compact-normal convergence once the integral
weight exceeds the growth degree by more than two. -/
theorem poincareEigenSeries_normalConvergence_of_polynomialGrowth {d : ℕ}
    (ρ : FullModularGroupRepresentation d) (k : ℤ) {m : ℕ} {C : ℝ}
    (hk : 2 < (k : ℝ) - (m : ℝ))
    (hgrowth : HasPolynomialCompletionGrowth ρ m C)
    (E : TranslationEigenbasis ρ) (offset : Fin d → ℤ)
    (hfreq : ∀ j, 0 ≤ E.shift j + (offset j : ℝ)) :
    PoincareNormallyConverges ρ k (poincareEigenSeed E offset) := by
  have hk0 : 0 ≤ (k : ℝ) := by
    have hm0 : 0 ≤ (m : ℝ) := by positivity
    linarith [hm0]
  apply PoincareNormallyConverges.of_norm_le_rpow ρ k
    (poincareEigenSeed E offset) hk
  intro K hK hKc
  lift K to Set ℍ using hK
  obtain ⟨A, B, hB, hABK⟩ := subset_verticalStrip_of_isCompact
    (isEmbedding_coe.isCompact_iff.mpr hKc)
  refine ⟨EisensteinSeries.r ⟨⟨A, B⟩, hB⟩ ^ (-(k : ℝ)) *
    (C * ∑ j, ‖E.basis j‖), ?_⟩
  rintro cd z ⟨τ, hτ, rfl⟩
  simpa [poincareTermOn, τ.im_pos] using
    (norm_poincareEigenTerm_le_on_verticalStrip ρ k hk0 hgrowth E offset hfreq
      cd τ hB (hABK hτ))

/-- The canonical repeated-eigenvalue-safe choice of offsets gives normal convergence at every
weight more than two above the polynomial representation-growth degree. -/
theorem poincareCanonicalEigenSeries_normalConvergence_of_polynomialGrowth {d : ℕ}
    (ρ : FullModularGroupRepresentation d) (k : ℤ) {m : ℕ} {C : ℝ}
    (hk : 2 < (k : ℝ) - (m : ℝ))
    (hgrowth : HasPolynomialCompletionGrowth ρ m C)
    (E : TranslationEigenbasis ρ) :
    PoincareNormallyConverges ρ k (poincareEigenSeed E E.canonicalOffset) :=
  poincareEigenSeries_normalConvergence_of_polynomialGrowth ρ k hk hgrowth E
    E.canonicalOffset E.shift_add_canonicalOffset_nonneg

/-- The same majorant that proves normal convergence gives a uniform norm bound on every
closed vertical strip bounded away from the real axis. -/
theorem norm_poincareEigenSeries_le_on_verticalStrip {d : ℕ}
    (ρ : FullModularGroupRepresentation d) (k : ℤ) {m : ℕ} {C : ℝ}
    (hk : 2 < (k : ℝ) - (m : ℝ))
    (hgrowth : HasPolynomialCompletionGrowth ρ m C)
    (E : TranslationEigenbasis ρ) (offset : Fin d → ℤ)
    (hfreq : ∀ j, 0 ≤ E.shift j + (offset j : ℝ))
    {A B : ℝ} (hB : 0 < B) (τ : ℍ) (hτ : τ ∈ verticalStrip A B) :
    ‖poincareSeries ρ k (poincareEigenSeed E offset) τ‖ ≤
      (EisensteinSeries.r ⟨⟨A, B⟩, hB⟩ ^ (-(k : ℝ)) *
        (C * ∑ j, ‖E.basis j‖)) *
      ∑' cd : PrimitiveBottomRow, ‖cd.val‖ ^ (-((k : ℝ) - (m : ℝ))) := by
  let D := EisensteinSeries.r ⟨⟨A, B⟩, hB⟩ ^ (-(k : ℝ)) *
    (C * ∑ j, ‖E.basis j‖)
  have hk0 : 0 ≤ (k : ℝ) := by
    have hm0 : 0 ≤ (m : ℝ) := by positivity
    linarith [hm0]
  have hbase : Summable (fun cd : PrimitiveBottomRow ↦
      ‖cd.val‖ ^ (-((k : ℝ) - (m : ℝ)))) :=
    (EisensteinSeries.summable_one_div_norm_rpow hk).subtype
      (fun x : Fin 2 → ℤ ↦ IsCoprime (x 0) (x 1))
  unfold poincareSeries
  exact tsum_of_norm_bounded (hbase.hasSum.mul_left D) fun cd ↦ by
    simpa only [D] using
      norm_poincareEigenTerm_le_on_verticalStrip ρ k hk0 hgrowth E offset
        hfreq cd τ hB hτ

/-- The canonical Poincare series is uniformly bounded high in the cusp.  Translation first
moves a point into a fixed vertical strip, and diagonalizability bounds the inverse translation
uniformly. -/
theorem poincareCanonicalEigenSeries_exists_exponential_cusp_bound {d : ℕ}
    (ρ : FullModularGroupRepresentation d) (k : ℤ) {m : ℕ} {C : ℝ}
    (hk : 2 < (k : ℝ) - (m : ℝ))
    (hgrowth : HasPolynomialCompletionGrowth ρ m C)
    (E : TranslationEigenbasis ρ) :
    ∃ A C' Y : ℝ, 0 ≤ A ∧ 0 ≤ C' ∧ ∀ τ : ℍ, Y ≤ τ.im →
      ‖poincareSeries ρ k (poincareEigenSeed E E.canonicalOffset) τ‖ ≤
        C' * Real.exp (A * τ.im) := by
  let F := poincareSeries ρ k (poincareEigenSeed E E.canonicalOffset)
  let V :=
    (EisensteinSeries.r ⟨⟨(1 : ℝ), (1 : ℝ)⟩, by norm_num⟩ ^ (-(k : ℝ)) *
      (C * ∑ j, ‖E.basis j‖)) *
    ∑' cd : PrimitiveBottomRow, ‖cd.val‖ ^ (-((k : ℝ) - (m : ℝ)))
  have hnorm := poincareCanonicalEigenSeries_normalConvergence_of_polynomialGrowth
    ρ k hk hgrowth E
  obtain ⟨Ct, hCt, htranslate⟩ := E.exists_norm_map_zpow_le
  refine ⟨0, Ct * max V 0, 1, le_rfl,
    mul_nonneg hCt (le_max_right V 0), ?_⟩
  intro τ hτ
  let n : ℤ := -⌊τ.re⌋
  let τ' : ℍ := (n : ℝ) +ᵥ τ
  have hre0 : (n : ℝ) + τ.re = Int.fract τ.re := by
    dsimp only [n]
    push_cast
    rw [← Int.fract_sub_self τ.re]
    ring
  have hre : τ'.re = Int.fract τ.re := by
    change (n : ℝ) + τ.re = Int.fract τ.re
    exact hre0
  have him : τ'.im = τ.im := by
    change (((n : ℝ) : ℂ) + (τ : ℂ)).im = τ.im
    simp
  have hstrip : τ' ∈ verticalStrip 1 1 := by
    constructor
    · rw [hre, abs_of_nonneg (Int.fract_nonneg τ.re)]
      exact (Int.fract_lt_one τ.re).le
    · rwa [him]
  have hback : τ = T ^ (-n) • τ' := by
    apply UpperHalfPlane.ext
    rw [coe_T_zpow_smul_eq]
    simp only [τ', UpperHalfPlane.coe_vadd]
    push_cast
    ring
  have hdenom : denom (T ^ (-n)) τ' = 1 := by
    have h := denom_T_zpow_mul (-n) 1 τ'
    simpa using h
  have hsum : Summable (fun cd : PrimitiveBottomRow ↦
      poincareTerm ρ k (poincareEigenSeed E E.canonicalOffset) cd τ') := by
    have hs := SummableLocallyUniformlyOn.summable hnorm
      (show (τ' : ℂ) ∈ {z : ℂ | 0 < z.im} from τ'.im_pos)
    simpa [poincareTermOn, τ'.im_pos] using hs
  have hcov : F τ = ρ (T ^ (-n)) (F τ') := by
    calc
      F τ = F ((T ^ (-n)) • τ') := congrArg F hback
      _ = denom (T ^ (-n)) τ' ^ k • ρ (T ^ (-n)) (F τ') :=
        by simpa only [F, map_zpow] using
          (poincareEigenSeries_smul_of_summable ρ k E E.canonicalOffset
            (T ^ (-n)) τ' hsum)
      _ = ρ (T ^ (-n)) (F τ') := by
        rw [hdenom]
        simp
  have hV : ‖F τ'‖ ≤ V := by
    simpa only [F, V] using
      norm_poincareEigenSeries_le_on_verticalStrip ρ k hk hgrowth E E.canonicalOffset
        E.shift_add_canonicalOffset_nonneg (by norm_num) τ' hstrip
  calc
    ‖F τ‖ = ‖ρ (T ^ (-n)) (F τ')‖ := congrArg norm hcov
    _ ≤ Ct * ‖F τ'‖ := htranslate (-n) (F τ')
    _ ≤ Ct * V := mul_le_mul_of_nonneg_left hV hCt
    _ ≤ Ct * max V 0 := mul_le_mul_of_nonneg_left (le_max_left V 0) hCt
    _ = (Ct * max V 0) * Real.exp (0 * τ.im) := by simp

/-- A concrete weight of prescribed parity lying safely above a polynomial growth degree. -/
def highPoincareWeight (w : ℤ) (m : ℕ) : ℤ :=
  w + 2 * (Int.natAbs w + m + 2)

@[simp]
theorem highPoincareWeight_mod_two (w : ℤ) (m : ℕ) :
    highPoincareWeight w m % 2 = w % 2 := by
  simp [highPoincareWeight, Int.add_emod]

/-- The explicit high weight lies more than two above the completion-growth degree. -/
theorem highPoincareWeight_sub_nat_gt_two (w : ℤ) (m : ℕ) :
    2 < (highPoincareWeight w m : ℝ) - (m : ℝ) := by
  cases w with
  | ofNat n =>
      simp [highPoincareWeight]
      have hn : (0 : ℝ) ≤ n := by positivity
      have hm : (0 : ℝ) ≤ m := by positivity
      linarith [hn, hm]
  | negSucc n =>
      simp [highPoincareWeight]
      have hn : (0 : ℝ) ≤ n := by positivity
      have hm : (0 : ℝ) ≤ m := by positivity
      linarith [hn, hm]

/-- For every requested parity, some explicit high weight gives compact-normal convergence of
the canonical eigenbasis Poincare series. -/
theorem TranslationEigenbasis.exists_weight_normalConvergence {d : ℕ}
    {ρ : FullModularGroupRepresentation d} (E : TranslationEigenbasis ρ) (w : ℤ) :
    ∃ k : ℤ, k % 2 = w % 2 ∧
      PoincareNormallyConverges ρ k (poincareEigenSeed E E.canonicalOffset) := by
  obtain ⟨m, C, hgrowth⟩ := E.exists_polynomialCompletionGrowth
  refine ⟨highPoincareWeight w m, highPoincareWeight_mod_two w m, ?_⟩
  apply poincareCanonicalEigenSeries_normalConvergence_of_polynomialGrowth ρ _
    (m := m) (C := C) (highPoincareWeight_sub_nat_gt_two w m) hgrowth E

/-- Compact-normal convergence supplies the pointwise summability used in the covariance proof. -/
theorem PoincareNormallyConverges.summable {d : ℕ}
    {ρ : FullModularGroupRepresentation d} {k : ℤ} {seed : ℍ → Fin d → ℂ}
    (h : PoincareNormallyConverges ρ k seed) (τ : ℍ) :
    Summable (fun cd : PrimitiveBottomRow ↦ poincareTerm ρ k seed cd τ) := by
  have hs := SummableLocallyUniformlyOn.summable h
    (show (τ : ℂ) ∈ {z : ℂ | 0 < z.im} from τ.im_pos)
  simpa [poincareTermOn, τ.im_pos] using hs

/-- Along an increasing parity class, the value of the canonical Poincare series at each
canonical sample tends to the sum of its two horizontal summands. -/
theorem tendsto_poincareEigenSeries_canonicalCuspSample {d : ℕ}
    (ρ : FullModularGroupRepresentation d) (k w : ℤ) (E : TranslationEigenbasis ρ)
    (hcentral : HasCentralParity ρ w) (hparity : k % 2 = w % 2)
    (hnorm : PoincareNormallyConverges ρ k
      (poincareEigenSeed E E.canonicalOffset)) (j : Fin d) :
    Filter.Tendsto (fun n : ℕ ↦ poincareSeries ρ (parityWeight k n)
      (poincareEigenSeed E E.canonicalOffset) (E.canonicalCuspSample j))
      Filter.atTop (𝓝 (2 • poincareEigenSeed E E.canonicalOffset
        (E.canonicalCuspSample j))) := by
  let s := poincareEigenSeed E E.canonicalOffset (E.canonicalCuspSample j)
  let g : PrimitiveBottomRow → (Fin d → ℂ) := fun cd ↦
    (if cd = primitiveBottomRowOne then s else 0) +
      (if cd = primitiveBottomRowNegOne then s else 0)
  have hone : primitiveBottomRowOne ≠ primitiveBottomRowNegOne := by
    intro h
    have hh := congrArg (fun cd : PrimitiveBottomRow ↦ cd.val 1) h
    norm_num [primitiveBottomRowOne, primitiveBottomRowNegOne] at hh
  have hab (cd : PrimitiveBottomRow) : Filter.Tendsto
      (fun n : ℕ ↦ poincareTerm ρ (parityWeight k n)
        (poincareEigenSeed E E.canonicalOffset) cd (E.canonicalCuspSample j))
      Filter.atTop (𝓝 (g cd)) := by
    by_cases hpos : cd = primitiveBottomRowOne
    · subst cd
      have heq : (fun n : ℕ ↦ poincareTerm ρ (parityWeight k n)
          (poincareEigenSeed E E.canonicalOffset) primitiveBottomRowOne
            (E.canonicalCuspSample j)) = fun _ ↦ s := by
        funext n
        exact poincareEigenTerm_primitiveBottomRowOne ρ _ E E.canonicalOffset _
      rw [heq]
      simp [g, hone]
    · by_cases hneg : cd = primitiveBottomRowNegOne
      · subst cd
        have heq : (fun n : ℕ ↦ poincareTerm ρ (parityWeight k n)
            (poincareEigenSeed E E.canonicalOffset) primitiveBottomRowNegOne
              (E.canonicalCuspSample j)) = fun _ ↦ s := by
          funext n
          exact poincareEigenTerm_primitiveBottomRowNegOne ρ _ w E E.canonicalOffset
            hcentral (by simpa using hparity) _
        rw [heq]
        simp [g, hone.symm]
      · have hc : cd.val 0 ≠ 0 := by
          intro hc
          rcases cd.eq_one_or_negOne_of_apply_zero hc with h | h
          · exact hpos h
          · exact hneg h
        simpa [g, hpos, hneg] using
          (tendsto_poincareEigenTerm_parityWeight_zero ρ k E cd hc j)
  have hsum : Summable (fun cd : PrimitiveBottomRow ↦
      ‖poincareTerm ρ k (poincareEigenSeed E E.canonicalOffset) cd
        (E.canonicalCuspSample j)‖) :=
    (hnorm.summable (E.canonicalCuspSample j)).norm
  have ht := tendsto_tsum_of_dominated_convergence hsum hab
    (Filter.Eventually.of_forall fun n cd ↦
      norm_poincareEigenTerm_parityWeight_le ρ k E cd j n)
  have hsingle (a : PrimitiveBottomRow) : Summable (fun cd : PrimitiveBottomRow ↦
      if cd = a then s else 0) := by
    apply summable_of_hasFiniteSupport
    exact (Set.finite_singleton a).subset (by
      intro cd hcd
      simp only [Function.mem_support, Set.mem_singleton_iff] at hcd ⊢
      by_contra hne
      simp [hne] at hcd)
  have htg : ∑' cd : PrimitiveBottomRow, g cd = 2 • s := by
    rw [show (∑' cd : PrimitiveBottomRow, g cd) =
        (∑' cd : PrimitiveBottomRow, if cd = primitiveBottomRowOne then s else 0) +
        (∑' cd : PrimitiveBottomRow, if cd = primitiveBottomRowNegOne then s else 0) by
      exact (hsingle primitiveBottomRowOne).tsum_add
        (hsingle primitiveBottomRowNegOne)]
    rw [tsum_ite_eq, tsum_ite_eq]
    simp [two_smul]
  simpa only [poincareSeries, htg, s] using ht

/-- Some sufficiently high weight of the prescribed parity makes the canonical Poincare
series have linearly independent component functions. -/
theorem TranslationEigenbasis.exists_parityWeight_independentComponents {d : ℕ}
    {ρ : FullModularGroupRepresentation d} (E : TranslationEigenbasis ρ) (k w : ℤ)
    (hcentral : HasCentralParity ρ w) (hparity : k % 2 = w % 2)
    (hnorm : PoincareNormallyConverges ρ k
      (poincareEigenSeed E E.canonicalOffset)) :
    ∃ n : ℕ, LinearIndependent ℂ fun i : Fin d ↦ fun τ : ℍ ↦
      poincareSeries ρ (parityWeight k n)
        (poincareEigenSeed E E.canonicalOffset) τ i := by
  let M : Matrix (Fin d) (Fin d) ℂ := fun i j ↦
    poincareEigenSeed E E.canonicalOffset (E.canonicalCuspSample j) i
  let A : ℕ → Matrix (Fin d) (Fin d) ℂ := fun n i j ↦
    poincareSeries ρ (parityWeight k n) (poincareEigenSeed E E.canonicalOffset)
      (E.canonicalCuspSample j) i
  have hA' : Filter.Tendsto A Filter.atTop
      (𝓝 (fun i j ↦ (2 : ℕ) • M i j)) := by
    apply tendsto_pi_nhds.2
    intro i
    apply tendsto_pi_nhds.2
    intro j
    have hj := tendsto_pi_nhds.mp
      (tendsto_poincareEigenSeries_canonicalCuspSample ρ k w E
        hcentral hparity hnorm j) i
    change Filter.Tendsto (fun n ↦ poincareSeries ρ (parityWeight k n)
      (poincareEigenSeed E E.canonicalOffset) (E.canonicalCuspSample j) i)
      Filter.atTop (𝓝 ((2 : ℕ) • M i j))
    have heq :
        (((2 : ℕ) • poincareEigenSeed E E.canonicalOffset
          (E.canonicalCuspSample j)) i) = (2 : ℕ) • M i j := by
      rfl
    rw [← heq]
    exact hj
  have hA : Filter.Tendsto A Filter.atTop (𝓝 ((2 : ℕ) • M)) := by
    have hscale : (fun i j ↦ (2 : ℕ) • M i j) = (2 : ℕ) • M := by
      rfl
    rw [hscale] at hA'
    exact hA'
  have hMdet : Matrix.det M ≠ 0 :=
    E.det_poincareEigenSeed_canonicalCuspSample_ne_zero
  have hlimdet : Matrix.det ((2 : ℕ) • M) ≠ 0 := by
    have hscale : (2 : ℕ) • M = (2 : ℂ) • M := by
      ext i j
      simp only [Matrix.smul_apply, two_smul]
    rw [hscale]
    rw [Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) hMdet
  have hdetcont : Continuous (Matrix.det : Matrix (Fin d) (Fin d) ℂ → ℂ) := by
    fun_prop
  have hdet : Filter.Tendsto (fun n ↦ Matrix.det (A n)) Filter.atTop
      (𝓝 (Matrix.det ((2 : ℕ) • M))) :=
    Filter.Tendsto.comp hdetcont.continuousAt hA
  obtain ⟨n, hn⟩ := (hdet.eventually_ne hlimdet).exists
  refine ⟨n, ?_⟩
  let ev : (ℍ → ℂ) →ₗ[ℂ] (Fin d → ℂ) :=
    { toFun := fun f j ↦ f (E.canonicalCuspSample j)
      map_add' := by intro f g; rfl
      map_smul' := by intro c f; rfl }
  apply LinearIndependent.of_comp ev
  change LinearIndependent ℂ (Matrix.row (A n))
  exact Matrix.linearIndependent_rows_of_det_ne_zero hn

/-- Normal convergence of holomorphic summands makes every component of the Poincare series
holomorphic on the upper half-plane. -/
theorem PoincareNormallyConverges.component_mdifferentiable {d : ℕ}
    {ρ : FullModularGroupRepresentation d} {k : ℤ} {seed : ℍ → Fin d → ℂ}
    (hnorm : PoincareNormallyConverges ρ k seed)
    (hterm : ∀ (cd : PrimitiveBottomRow) (z : ℂ), 0 < z.im →
      DifferentiableAt ℂ (poincareTermOn ρ k seed cd) z) :
    ∀ j, MDiff fun τ ↦ poincareSeries ρ k seed τ j := by
  have hdiff : DifferentiableOn ℂ
      (fun z ↦ ∑' cd : PrimitiveBottomRow, poincareTermOn ρ k seed cd z)
      {z : ℂ | 0 < z.im} :=
    hnorm.differentiableOn isOpen_upperHalfPlaneSet hterm
  intro j
  rw [UpperHalfPlane.mdifferentiable_iff]
  refine (differentiableOn_pi.mp hdiff j).congr ?_
  intro z hz
  simp only [Function.comp_apply, poincareSeries]
  apply congrArg (fun v : Fin d → ℂ ↦ v j)
  apply tsum_congr
  intro cd
  rw [poincareTermOn]
  split
  · next h => rw [UpperHalfPlane.ofComplex_apply_of_im_pos h]
  · next h => exact (h hz).elim

/-- For a holomorphic seed, normal convergence alone supplies component holomorphy of the
Poincare series. -/
theorem PoincareNormallyConverges.component_mdifferentiable_of_seed {d : ℕ}
    {ρ : FullModularGroupRepresentation d} {k : ℤ} {seed : ℍ → Fin d → ℂ}
    (hnorm : PoincareNormallyConverges ρ k seed)
    (hseed : ∀ j, MDiff fun τ ↦ seed τ j) :
    ∀ j, MDiff fun τ ↦ poincareSeries ρ k seed τ j :=
  hnorm.component_mdifferentiable fun cd z hz ↦
    poincareTermOn_differentiableAt ρ k seed hseed cd z hz

/-- The normally convergent exponential-seed Poincare series is covariant. -/
theorem poincareSeries_smul_of_normalConvergence {d : ℕ}
    (ρ : FullModularGroupRepresentation d) (k : ℤ) (r : ℝ) (b : Fin d → ℂ)
    (hb : ρ T b = Complex.exp (2 * Real.pi * (r : ℂ) * Complex.I) • b)
    (hnorm : PoincareNormallyConverges ρ k (poincareSeed r b))
    (B : SL(2, ℤ)) (τ : ℍ) :
    poincareSeries ρ k (poincareSeed r b) (B • τ) =
      denom B τ ^ k • ρ B (poincareSeries ρ k (poincareSeed r b) τ) :=
  poincareSeries_smul_of_summable ρ k r b hb B τ (hnorm.summable τ)

/-- The component functions of `F` are linearly independent over `ℂ`. -/
def HasIndependentComponents {d : ℕ} (F : ℍ → Fin d → ℂ) : Prop :=
  LinearIndependent ℂ fun j : Fin d ↦ fun τ : ℍ ↦ F τ j

/-- The direct analytic and automorphy properties required of the constructed form. -/
structure IsVectorValuedModularForm {d : ℕ} (ρ : FullModularGroupRepresentation d)
    (k : ℤ) (F : ℍ → Fin d → ℂ) : Prop where
  component_mdifferentiable : ∀ j, MDiff fun τ ↦ F τ j
  map_smul : ∀ (γ : SL(2, ℤ)) (τ : ℍ),
    F (γ • τ) = denom γ τ ^ k • ρ γ (F τ)
  exists_exponential_cusp_bound : ∃ A C Y : ℝ, 0 ≤ A ∧ 0 ≤ C ∧
    ∀ τ : ℍ, Y ≤ τ.im → ‖F τ‖ ≤ C * Real.exp (A * τ.im)

/-- Normal convergence and an exponential bound assemble the combined eigenbasis Poincare
series into the analytic and automorphic carrier used by the existence theorem. -/
theorem poincareEigenSeries_isVectorValuedModularForm {d : ℕ}
    (ρ : FullModularGroupRepresentation d) (k : ℤ) (E : TranslationEigenbasis ρ)
    (offset : Fin d → ℤ)
    (hnorm : PoincareNormallyConverges ρ k (poincareEigenSeed E offset))
    (hgrowth : ∃ A C Y : ℝ, 0 ≤ A ∧ 0 ≤ C ∧ ∀ τ : ℍ, Y ≤ τ.im →
      ‖poincareSeries ρ k (poincareEigenSeed E offset) τ‖ ≤
        C * Real.exp (A * τ.im)) :
    IsVectorValuedModularForm ρ k
      (poincareSeries ρ k (poincareEigenSeed E offset)) where
  component_mdifferentiable := hnorm.component_mdifferentiable_of_seed
    (poincareEigenSeed_component_mdifferentiable E offset)
  map_smul γ τ := poincareEigenSeries_smul_of_summable ρ k E offset γ τ
    (hnorm.summable τ)
  exists_exponential_cusp_bound := hgrowth

/-- At the explicit high weight, the canonical Poincare series itself supplies the analytic,
automorphic, and cusp-growth carrier; no external growth hypothesis remains. -/
theorem TranslationEigenbasis.exists_weight_isVectorValuedModularForm {d : ℕ}
    {ρ : FullModularGroupRepresentation d} (E : TranslationEigenbasis ρ) (w : ℤ) :
    ∃ k : ℤ, k % 2 = w % 2 ∧
      IsVectorValuedModularForm ρ k
        (poincareSeries ρ k (poincareEigenSeed E E.canonicalOffset)) := by
  obtain ⟨m, C, hgrowth⟩ := E.exists_polynomialCompletionGrowth
  let k := highPoincareWeight w m
  have hk : 2 < (k : ℝ) - (m : ℝ) := highPoincareWeight_sub_nat_gt_two w m
  have hnorm := poincareCanonicalEigenSeries_normalConvergence_of_polynomialGrowth
    ρ k hk hgrowth E
  refine ⟨k, highPoincareWeight_mod_two w m,
    poincareEigenSeries_isVectorValuedModularForm ρ k E E.canonicalOffset hnorm ?_⟩
  exact poincareCanonicalEigenSeries_exists_exponential_cusp_bound ρ k hk hgrowth E

/-- A finite-principal-part expansion in an eigenbasis of the translation operator.

The coefficient at coordinate `j` starts at the integer `lower j`; hence only finitely many
negative modes occur.  Repeated eigenvalues are allowed because no injectivity condition is put
on `eigenvalue` or `shift`.
-/
structure SemisimpleCuspExpansion {d : ℕ} (ρ : FullModularGroupRepresentation d)
    (F : ℍ → Fin d → ℂ) where
  /-- The basis in which the translation operator is diagonal. -/
  eigenbasis : Module.Basis (Fin d) ℂ (Fin d → ℂ)
  /-- The translation eigenvalue of each basis vector. -/
  eigenvalue : Fin d → ℂ
  /-- A real logarithm of each unit-circle eigenvalue. -/
  shift : Fin d → ℝ
  /-- The Fourier coefficient at each integral mode in every eigen-coordinate. -/
  coeff : Fin d → ℤ → ℂ
  /-- The lowest mode retained in each eigen-coordinate. -/
  lower : Fin d → ℤ
  eigenvector_translation : ∀ j,
    ρ T (eigenbasis j) = eigenvalue j • eigenbasis j
  eigenvalue_norm : ∀ j, ‖eigenvalue j‖ = 1
  eigenvalue_eq_exp : ∀ j,
    eigenvalue j = Complex.exp (2 * Real.pi * shift j * Complex.I)
  hasSum_coordinate : ∀ (j : Fin d) (τ : ℍ),
    HasSum (fun n : ℕ ↦
      coeff j (lower j + n) *
        Complex.exp (2 * Real.pi *
          ((shift j : ℂ) + (lower j + n : ℤ)) * (τ : ℂ) * Complex.I))
      ((eigenbasis.repr (F τ)) j)

/-- Every vector-valued modular form with semisimple unit-circle translation has a genuine
finite-principal-part expansion in translation eigen-coordinates. -/
theorem IsVectorValuedModularForm.exists_semisimpleCuspExpansion {d : ℕ}
    {ρ : FullModularGroupRepresentation d} {k : ℤ} {F : ℍ → Fin d → ℂ}
    (hF : IsVectorValuedModularForm ρ k F) (E : TranslationEigenbasis ρ) :
    Nonempty (SemisimpleCuspExpansion ρ F) := by
  have hFT (τ : ℍ) : F (T • τ) = ρ T (F τ) := by
    simpa [denom_apply] using hF.map_smul T τ
  choose lower hlower using fun j ↦
    E.exists_twistedCoordinate_isBoundedAtImInfty F hF.exists_exponential_cusp_bound j
  let coeff : Fin d → ℤ → ℂ := fun j r ↦
    (UpperHalfPlane.qExpansion 1 (E.twistedCoordinate F j (lower j))).coeff
      (r - lower j).toNat
  refine ⟨{
    eigenbasis := E.basis
    eigenvalue := E.eigenvalue
    shift := E.shift
    coeff := coeff
    lower := lower
    eigenvector_translation := E.map_basis
    eigenvalue_norm := E.eigenvalue_norm
    eigenvalue_eq_exp := E.eigenvalue_eq_exp
    hasSum_coordinate := ?_ }⟩
  intro j τ
  let U : ℂ := Complex.exp
    (2 * Real.pi * (((E.shift j + lower j : ℝ) : ℂ)) * (τ : ℂ) * Complex.I)
  have hper : Function.Periodic ((E.twistedCoordinate F j (lower j)) ∘
      UpperHalfPlane.ofComplex) 1 :=
    UpperHalfPlane.periodic_comp_ofComplex
      (E.twistedCoordinate_vadd_one F hFT j (lower j))
  have hq := UpperHalfPlane.hasSum_qExpansion (h := (1 : ℝ)) zero_lt_one hper
    (E.twistedCoordinate_mdifferentiable F hF.component_mdifferentiable j (lower j))
    (hlower j) τ
  have hs := hq.mul_left U
  have hlimit : U * E.twistedCoordinate F j (lower j) τ = E.basis.repr (F τ) j := by
    dsimp only [U, TranslationEigenbasis.twistedCoordinate]
    have harg :
        2 * Real.pi * (((E.shift j + lower j : ℝ) : ℂ)) * (τ : ℂ) * Complex.I +
          -2 * Real.pi * (((E.shift j + lower j : ℝ) : ℂ)) * (τ : ℂ) * Complex.I = 0 := by
      ring
    calc
      _ = (Complex.exp
          (2 * Real.pi * (((E.shift j + lower j : ℝ) : ℂ)) * (τ : ℂ) * Complex.I) *
        Complex.exp
          (-2 * Real.pi * (((E.shift j + lower j : ℝ) : ℂ)) * (τ : ℂ) * Complex.I)) *
          E.basis.repr (F τ) j := by ring
      _ = Complex.exp (2 * Real.pi * (((E.shift j + lower j : ℝ) : ℂ)) *
          (τ : ℂ) * Complex.I +
        -2 * Real.pi * (((E.shift j + lower j : ℝ) : ℂ)) * (τ : ℂ) * Complex.I) *
          E.basis.repr (F τ) j := by rw [Complex.exp_add]
      _ = _ := by rw [harg, Complex.exp_zero, one_mul]
  rw [hlimit] at hs
  refine hs.congr_fun fun n ↦ ?_
  dsimp only [coeff, U]
  simp only [add_sub_cancel_left, Int.toNat_natCast, smul_eq_mul,
    Function.Periodic.qParam, ofReal_one, div_one]
  rw [← Complex.exp_natCast_mul]
  have hexp :
      Complex.exp (2 * Real.pi * ((E.shift j : ℂ) + (lower j + n : ℤ)) *
        (τ : ℂ) * Complex.I) =
      Complex.exp (2 * Real.pi * (((E.shift j + lower j : ℝ) : ℂ)) *
        (τ : ℂ) * Complex.I) *
      Complex.exp (n * (2 * Real.pi * Complex.I * (τ : ℂ))) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hexp]
  ring

/-- Complete output of the high-weight Poincare construction. -/
structure HighWeightPoincareForm {d : ℕ} (ρ : FullModularGroupRepresentation d)
    (w : ℤ) where
  /-- The sufficiently large weight produced by the construction. -/
  weight : ℤ
  parity : weight % 2 = w % 2
  /-- The constructed vector-valued holomorphic function. -/
  toFun : ℍ → Fin d → ℂ
  isVectorValuedModularForm : IsVectorValuedModularForm ρ weight toFun
  independent_components : HasIndependentComponents toFun
  /-- Its finite-principal-part expansion in translation eigen-coordinates. -/
  cuspExpansion : SemisimpleCuspExpansion ρ toFun

/-- A semisimple unit-circle translation representation of the prescribed central parity
admits a high-weight Poincare form with independent components and a finite-principal-part
cusp expansion. -/
theorem exists_highWeightPoincareForm {d : ℕ}
    (ρ : FullModularGroupRepresentation d) (w : ℤ)
    (hcentral : HasCentralParity ρ w)
    (hsemi : Module.End.IsSemisimple (ρ T))
    (hunit : HasUnitCircleTranslationSpectrum ρ) :
    Nonempty (HighWeightPoincareForm ρ w) := by
  obtain ⟨E⟩ := exists_translationEigenbasis ρ hsemi hunit
  obtain ⟨m, C, hgrowth⟩ := E.exists_polynomialCompletionGrowth
  let k₀ := highPoincareWeight w m
  have hk₀ : 2 < (k₀ : ℝ) - (m : ℝ) :=
    highPoincareWeight_sub_nat_gt_two w m
  have hnorm₀ : PoincareNormallyConverges ρ k₀
      (poincareEigenSeed E E.canonicalOffset) :=
    poincareCanonicalEigenSeries_normalConvergence_of_polynomialGrowth
      ρ k₀ hk₀ hgrowth E
  obtain ⟨n, hind⟩ := E.exists_parityWeight_independentComponents
    k₀ w hcentral (highPoincareWeight_mod_two w m) hnorm₀
  let k := parityWeight k₀ n
  have hk : 2 < (k : ℝ) - (m : ℝ) := by
    have hle : (k₀ : ℝ) ≤ (k : ℝ) := by
      dsimp only [k, parityWeight]
      push_cast
      have hn : (0 : ℝ) ≤ n := by positivity
      linarith [hn]
    linarith
  have hnorm : PoincareNormallyConverges ρ k
      (poincareEigenSeed E E.canonicalOffset) :=
    poincareCanonicalEigenSeries_normalConvergence_of_polynomialGrowth
      ρ k hk hgrowth E
  have hgrowth' := poincareCanonicalEigenSeries_exists_exponential_cusp_bound
    ρ k hk hgrowth E
  have hform := poincareEigenSeries_isVectorValuedModularForm
    ρ k E E.canonicalOffset hnorm hgrowth'
  obtain ⟨hexp⟩ := hform.exists_semisimpleCuspExpansion E
  refine ⟨{
    weight := k
    parity := ?_
    toFun := poincareSeries ρ k (poincareEigenSeed E E.canonicalOffset)
    isVectorValuedModularForm := hform
    independent_components := ?_
    cuspExpansion := hexp }⟩
  · simpa only [k, k₀, parityWeight_emod_two] using
      highPoincareWeight_mod_two w m
  · exact hind

end TauCeti
