/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.SummableUniformlyOn
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.NumberTheory.ModularForms.EisensteinSeries.Summable
public import Mathlib.Topology.Algebra.InfiniteSum.TsumUniformlyOn
public import TauCeti.NumberTheory.ModularForms.VectorValued.CuspExpansion
public import TauCeti.NumberTheory.ModularForms.VectorValued.PoincareExistence.Estimates
import TauCeti.Algebra.GroupWithZero.Basic
import TauCeti.Analysis.Complex.UpperHalfPlane.MoebiusAction
import TauCeti.Analysis.Complex.UpperHalfPlane.Manifold
import TauCeti.Analysis.SpecificLimits.ZPow
import TauCeti.RepresentationTheory.Basic
import TauCeti.Topology.Instances.Matrix

/-!
# High-weight vector-valued Poincare series

This file completes the high-weight Poincare construction from the foundational representation,
primitive-row, and seed material in `PoincareExistence.Estimates`. The scalar models for
covariance, locally uniform convergence, and the cusp bound are Mathlib’s
`EisensteinSeries.eisensteinSeries_slash_apply`,
`EisensteinSeries.eisensteinSeries_tendstoLocallyUniformly`, and
`isBoundedAtImInfty_eisensteinSeriesSIF`, respectively.
-/

public noncomputable section

open Complex Matrix MatrixGroups ModularGroup UpperHalfPlane
open scoped Manifold MatrixGroups Topology

namespace TauCeti

/-- Absorbing integral polynomial growth into an integral denominator weight gives the expected
real decay exponent. -/
private theorem PrimitiveBottomRow.zpow_mul_pow_eq_rpow_sub (cd : PrimitiveBottomRow)
    (k : ℤ) (m : ℕ) :
    ‖cd.val‖ ^ (-k) * ‖cd.val‖ ^ m =
      ‖cd.val‖ ^ (-((k : ℝ) - (m : ℝ))) := by
  rw [← Real.rpow_intCast, ← Real.rpow_natCast]
  rw [← Real.rpow_add cd.norm_pos]
  congr 1
  push_cast
  ring

/-- An exponential seed built from a translation eigenvector has the required translation
covariance.  No distinctness hypothesis on the eigenvalue is used. -/
theorem poincareSeed_T_smul {d : ℕ} (ρ : FullModularGroupRepresentation d)
    (r : ℝ) (b : Fin d → ℂ)
    (hb : ρ T b = Complex.exp (2 * Real.pi * (r : ℂ) * Complex.I) • b)
    (τ : ℍ) : poincareSeed r b (T • τ) = ρ T (poincareSeed r b τ) := by
  simp only [poincareSeed_apply]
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

/-- The seed containing all translation eigenvectors, with independently chosen integral
frequency offsets.  Distinct offsets can be used even when translation eigenvalues repeat. -/
noncomputable def poincareEigenSeed {d : ℕ} {ρ : FullModularGroupRepresentation d}
    (E : TranslationEigenbasis ρ) (offset : Fin d → ℤ) (τ : ℍ) : Fin d → ℂ :=
  ∑ j, poincareSeed (E.shift j + (offset j : ℝ)) (E.basis j) τ

/-- The combined seed is the sum of the shifted eigenvector seeds. -/
theorem poincareEigenSeed_apply {d : ℕ} {ρ : FullModularGroupRepresentation d}
    (E : TranslationEigenbasis ρ) (offset : Fin d → ℤ) (τ : ℍ) :
    poincareEigenSeed E offset τ =
      ∑ j, poincareSeed (E.shift j + (offset j : ℝ)) (E.basis j) τ := by rfl

/-- A canonical exponential seed sampled at the `j`th imaginary point is the corresponding
positive cusp base to the power `j + 2`, acting by scalar multiplication
on the eigenvector `E.basis i`. -/
theorem TranslationEigenbasis.poincareSeed_canonicalCuspSample {d : ℕ}
    {ρ : FullModularGroupRepresentation d} (E : TranslationEigenbasis ρ) (i j : Fin d) :
    poincareSeed (E.canonicalFrequency i) (E.basis i) (canonicalCuspSample j) =
      E.canonicalCuspBase i ^ ((j : ℕ) + 2) • E.basis i := by
  rw [poincareSeed_apply, canonicalCuspSample_coe, E.canonicalCuspBase_eq]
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
      poincareEigenSeed E E.canonicalOffset (canonicalCuspSample j) i) ≠ 0 := by
  let B : Matrix (Fin d) (Fin d) ℂ := fun i j ↦ E.basis j i
  let Q : Matrix (Fin d) (Fin d) ℂ := fun i j ↦
    E.canonicalCuspBase i ^ ((j : ℕ) + 2)
  let M : Matrix (Fin d) (Fin d) ℂ := fun i j ↦
    poincareEigenSeed E E.canonicalOffset (canonicalCuspSample j) i
  have hBcols : B.col = E.basis := by
    funext j i
    exact Matrix.col_apply B j i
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
    simpa only [E.canonicalFrequency_eq, Pi.smul_apply, smul_eq_mul, mul_comm] using ht
  change Matrix.det M ≠ 0
  rw [hfactor, Matrix.det_mul]
  exact mul_ne_zero hBdet hQdet

private theorem funLeft_sample_eq_matrix_row {d : ℕ} (F : ℍ → Fin d → ℂ) :
    (⇑(LinearMap.funLeft ℂ ℂ (canonicalCuspSample (d := d))) ∘ fun i τ ↦ F τ i) =
      Matrix.row (fun i j : Fin d ↦ F (canonicalCuspSample j) i) := by
  funext i j
  simp only [Function.comp_apply, LinearMap.funLeft_apply]
  exact (Matrix.row_apply (fun i j : Fin d ↦ F (canonicalCuspSample j) i) i j).symm

/-- The canonical combined seed has linearly independent coordinate functions.  The finite
evaluation map at the canonical imaginary samples detects this through the nonsingular
coordinate-by-sample matrix. -/
theorem TranslationEigenbasis.linearIndependent_poincareEigenSeed_components {d : ℕ}
    {ρ : FullModularGroupRepresentation d} (E : TranslationEigenbasis ρ) :
    LinearIndependent ℂ fun i : Fin d ↦
      fun τ : ℍ ↦ poincareEigenSeed E E.canonicalOffset τ i := by
  apply LinearIndependent.of_comp (LinearMap.funLeft ℂ ℂ canonicalCuspSample)
  rw [funLeft_sample_eq_matrix_row (poincareEigenSeed E E.canonicalOffset)]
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
  simpa only [smul_inv_smul, Representation.inv_self_apply] using
    (congrArg (fun v : Fin d → ℂ ↦ ρ T⁻¹ v) h).symm

/-- Forward translation covariance of an arbitrary seed extends to every integral power. -/
theorem seed_T_zpow_smul {d : ℕ} (ρ : FullModularGroupRepresentation d)
    (seed : ℍ → Fin d → ℂ) (hT : ∀ τ, seed (T • τ) = ρ T (seed τ))
    (n : ℤ) (τ : ℍ) : seed (T ^ n • τ) = ρ (T ^ n) (seed τ) := by
  refine zpow_induction_left (g := T)
    (P := fun γ : SL(2, ℤ) ↦ ∀ z : ℍ, seed (γ • z) = ρ γ (seed z)) ?_ ?_ ?_ n τ
  · simp
  · intro γ hγ z
    rw [mul_smul, hT, hγ, map_mul, mul_apply_eq_comp]
  · intro γ hγ z
    rw [mul_smul, seed_T_inv_smul ρ seed hT, hγ, map_mul, mul_apply_eq_comp]

/-- The combined eigenbasis seed is covariant under every integral translation. -/
theorem poincareEigenSeed_T_zpow_smul {d : ℕ} (ρ : FullModularGroupRepresentation d)
    (E : TranslationEigenbasis ρ) (offset : Fin d → ℤ) (n : ℤ) (τ : ℍ) :
    poincareEigenSeed E offset (T ^ n • τ) =
      ρ (T ^ n) (poincareEigenSeed E offset τ) :=
  seed_T_zpow_smul ρ (poincareEigenSeed E offset)
    (poincareEigenSeed_T_smul ρ E offset) n τ

/-- A Poincare summand written for a specified group representative. -/
noncomputable def poincareTermAt {d : ℕ} (ρ : FullModularGroupRepresentation d) (k : ℤ)
    (seed : ℍ → Fin d → ℂ) (γ : SL(2, ℤ)) (τ : ℍ) : Fin d → ℂ :=
  denom γ τ ^ (-k) • ρ γ⁻¹ (seed (γ • τ))

/-- Evaluation of a summand in a specified representative. -/
theorem poincareTermAt_apply {d : ℕ} (ρ : FullModularGroupRepresentation d) (k : ℤ)
    (seed : ℍ → Fin d → ℂ) (γ : SL(2, ℤ)) (τ : ℍ) :
    poincareTermAt ρ k seed γ τ = denom γ τ ^ (-k) • ρ γ⁻¹ (seed (γ • τ)) := by rfl

/-- One term of the vector-valued Poincare series, indexed by a primitive bottom row. -/
noncomputable def poincareTerm {d : ℕ} (ρ : FullModularGroupRepresentation d) (k : ℤ)
    (seed : ℍ → Fin d → ℂ) (cd : PrimitiveBottomRow) (τ : ℍ) : Fin d → ℂ :=
  poincareTermAt ρ k seed cd.completion τ

/-- The summand indexed by a primitive row uses its chosen completion. -/
theorem poincareTerm_apply {d : ℕ} (ρ : FullModularGroupRepresentation d) (k : ℤ)
    (seed : ℍ → Fin d → ℂ) (cd : PrimitiveBottomRow) (τ : ℍ) :
    poincareTerm ρ k seed cd τ = poincareTermAt ρ k seed cd.completion τ := by rfl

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
      mul_le_mul (((hasPolynomialCompletionGrowth_iff ρ m C).mp hgrowth).2 cd)
        (hseed (cd.completion • τ))
        (norm_nonneg _)
        (mul_nonneg ((hasPolynomialCompletionGrowth_iff ρ m C).mp hgrowth).1 (by positivity))
    _ = C * ‖cd.val‖ ^ m * B := by rfl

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
      have hC := ((hasPolynomialCompletionGrowth_iff ρ m C).mp hgrowth).1
      apply mul_le_mul_of_nonneg_right _ (mul_nonneg hC (by positivity))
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
  simp only [poincareTermAt, Pi.smul_apply, smul_eq_mul]
  exact (UpperHalfPlane.mdifferentiable_denom_zpow (γ : GL (Fin 2) ℝ) (-k)).mul hcoord

/-- A summand is independent of left translation of its representative whenever its seed is
covariant under every integral translation. -/
theorem poincareTermAt_T_zpow_mul_of_covariant {d : ℕ}
    (ρ : FullModularGroupRepresentation d) (k : ℤ) (seed : ℍ → Fin d → ℂ)
    (hseed : ∀ (n : ℤ) (τ : ℍ), seed (T ^ n • τ) = ρ (T ^ n) (seed τ))
    (n : ℤ) (γ : SL(2, ℤ)) (τ : ℍ) :
    poincareTermAt ρ k seed (T ^ n * γ) τ = poincareTermAt ρ k seed γ τ := by
  have hden : denom (T ^ n * γ : SL(2, ℤ)) τ = denom γ τ := by
    simpa only [map_mul, map_zpow] using denom_T_zpow_mul n γ τ
  unfold poincareTermAt
  rw [hden, mul_smul, hseed]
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
    rw [_root_.zpow_neg, TauCeti.zpow_eq_zpow_of_modEq (n := 2) (η := (-1 : ℂ))
      (by norm_num) hparity]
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
      (poincareEigenSeed E E.canonicalOffset) cd (canonicalCuspSample j))
      Filter.atTop (𝓝 0) := by
  let z : ℂ := denom cd.completion (canonicalCuspSample j)
  let v : Fin d → ℂ := ρ cd.completion⁻¹
    (poincareEigenSeed E E.canonicalOffset
      (cd.completion • canonicalCuspSample j))
  have hznorm : 1 < ‖z‖ :=
    cd.one_lt_norm_denom_completion_canonicalCuspSample hc j
  have hweight : Filter.Tendsto (parityWeight k) Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop_mono' _ ?_ tendsto_natCast_atTop_atTop
    filter_upwards [Filter.eventually_ge_atTop k.natAbs] with n hn
    dsimp [parityWeight]
    omega
  have hscalar : Filter.Tendsto (fun n : ℕ ↦ z ^ (-(parityWeight k n)))
      Filter.atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp only [norm_zpow]
    exact (TauCeti.tendsto_zpow_atBot_nhds_zero_of_one_lt hznorm).comp
      (Filter.tendsto_neg_atTop_atBot.comp hweight)
  simpa only [poincareTerm, poincareTermAt, z, v, zero_smul] using
    hscalar.smul_const v

/-- At a canonical sample, raising the weight within its parity class can only decrease the
norm of an individual Poincare summand. -/
theorem norm_poincareEigenTerm_parityWeight_le {d : ℕ}
    (ρ : FullModularGroupRepresentation d) (k : ℤ) (E : TranslationEigenbasis ρ)
    (cd : PrimitiveBottomRow) (j : Fin d) (n : ℕ) :
    ‖poincareTerm ρ (parityWeight k n) (poincareEigenSeed E E.canonicalOffset)
        cd (canonicalCuspSample j)‖ ≤
      ‖poincareTerm ρ k (poincareEigenSeed E E.canonicalOffset)
        cd (canonicalCuspSample j)‖ := by
  unfold poincareTerm poincareTermAt
  rw [norm_smul, norm_smul, norm_zpow, norm_zpow]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply zpow_le_zpow_right₀
  · exact cd.one_le_norm_denom_completion_canonicalCuspSample j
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
  have hden : denom (A * B : SL(2, ℤ)) τ = denom A ((B • τ : ℍ) : ℂ) * denom B τ :=
    Matrix.SpecialLinearGroup.denom_mapGL_mul A B τ
  unfold poincareTermAt
  rw [map_smul, hden, _root_.mul_inv_rev, map_mul, mul_apply_eq_comp,
    Representation.self_inv_apply]
  simp only [mul_smul]
  exact (congrArg (fun c : ℂ ↦ c • ρ A⁻¹ (seed (A • B • τ))) hscalar.symm).trans
    (smul_smul _ _ _).symm

/-- The Poincare sum when its primitive-row family is summable. -/
noncomputable def poincareSeries {d : ℕ} (ρ : FullModularGroupRepresentation d) (k : ℤ)
    (seed : ℍ → Fin d → ℂ) (τ : ℍ) : Fin d → ℂ :=
  ∑' cd : PrimitiveBottomRow, poincareTerm ρ k seed cd τ

/-- Evaluation of the Poincare series as a sum over primitive rows. -/
theorem poincareSeries_apply {d : ℕ} (ρ : FullModularGroupRepresentation d) (k : ℤ)
    (seed : ℍ → Fin d → ℂ) (τ : ℍ) :
    poincareSeries ρ k seed τ = ∑' cd : PrimitiveBottomRow, poincareTerm ρ k seed cd τ := by rfl

/-- A summable Poincare series is modular covariant if its seed is covariant under all
integral translations. -/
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
          poincareTermAt ρ k seed cd.completion (B • τ) := by rfl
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

/-- A represented Poincare summand is differentiable in the complex chart on the upper
half-plane if its seed components are holomorphic. -/
private theorem poincareTerm_differentiableAt_comp_ofComplex {d : ℕ}
    (ρ : FullModularGroupRepresentation d) (k : ℤ) (seed : ℍ → Fin d → ℂ)
    (hseed : ∀ j, MDiff fun τ ↦ seed τ j) (cd : PrimitiveBottomRow)
    (z : ℂ) (hz : 0 < z.im) :
    DifferentiableAt ℂ (poincareTerm ρ k seed cd ∘ UpperHalfPlane.ofComplex) z := by
  let τ : ℍ := ⟨z, hz⟩
  have hterm : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin d → ℂ) (poincareTerm ρ k seed cd) := by
    apply mdifferentiable_pi_space_iff.mpr
    intro j
    exact poincareTermAt_component_mdifferentiable ρ k seed hseed cd.completion j
  exact TauCeti.UpperHalfPlane.mdifferentiableAt_iff_differentiableAt_comp_ofComplex.mp (hterm τ)

/-- Normal convergence on compact subsets of the upper half-plane: on every compact subset, the
summands admit a summable uniform norm majorant indexed by primitive bottom rows. -/
def PoincareNormallyConverges {d : ℕ} (ρ : FullModularGroupRepresentation d) (k : ℤ)
    (seed : ℍ → Fin d → ℂ) : Prop :=
  ∀ K : Set ℂ, K ⊆ {z : ℂ | 0 < z.im} → IsCompact K →
    ∃ u : PrimitiveBottomRow → ℝ, Summable u ∧
      ∀ cd : PrimitiveBottomRow, ∀ z ∈ K,
        ‖poincareTerm ρ k seed cd (UpperHalfPlane.ofComplex z)‖ ≤ u cd

/-- Normal convergence gives a summable family of term bounds on each compact subset. -/
theorem poincareNormallyConverges_iff {d : ℕ}
    (ρ : FullModularGroupRepresentation d) (k : ℤ) (seed : ℍ → Fin d → ℂ) :
    PoincareNormallyConverges ρ k seed ↔
      ∀ K : Set ℂ, K ⊆ {z : ℂ | 0 < z.im} → IsCompact K →
        ∃ u : PrimitiveBottomRow → ℝ, Summable u ∧
          ∀ cd : PrimitiveBottomRow, ∀ z ∈ K,
            ‖poincareTerm ρ k seed cd (UpperHalfPlane.ofComplex z)‖ ≤ u cd :=
  Iff.rfl

/-- Normal convergence on compact subsets implies locally uniform summability. -/
theorem PoincareNormallyConverges.summableLocallyUniformlyOn {d : ℕ}
    {ρ : FullModularGroupRepresentation d} {k : ℤ} {seed : ℍ → Fin d → ℂ}
    (h : PoincareNormallyConverges ρ k seed) :
    SummableLocallyUniformlyOn (fun cd ↦ poincareTerm ρ k seed cd ∘ UpperHalfPlane.ofComplex)
      {z : ℂ | 0 < z.im} :=
  SummableLocallyUniformlyOn_of_locally_bounded isOpen_upperHalfPlaneSet
    ((poincareNormallyConverges_iff ρ k seed).mp h)

/-- Compact-normal convergence supplies the pointwise summability used in the covariance proof. -/
theorem PoincareNormallyConverges.summable {d : ℕ}
    {ρ : FullModularGroupRepresentation d} {k : ℤ} {seed : ℍ → Fin d → ℂ}
    (h : PoincareNormallyConverges ρ k seed) (τ : ℍ) :
    Summable (fun cd : PrimitiveBottomRow ↦ poincareTerm ρ k seed cd τ) := by
  have hs := h.summableLocallyUniformlyOn.summable
    (show (τ : ℂ) ∈ {z : ℂ | 0 < z.im} from τ.im_pos)
  simpa only [Function.comp_apply, UpperHalfPlane.ofComplex_apply] using hs

/-- A compact-wise majorant by a summable power of the primitive bottom-row norm implies normal
convergence.  This isolates the analytic topology from the representation-growth estimate. -/
theorem PoincareNormallyConverges.of_norm_le_rpow {d : ℕ}
    (ρ : FullModularGroupRepresentation d) (k : ℤ) (seed : ℍ → Fin d → ℂ)
    {q : ℝ} (hq : 2 < q)
    (hbound : ∀ K : Set ℂ, K ⊆ {z : ℂ | 0 < z.im} → IsCompact K →
      ∃ D : ℝ, ∀ cd : PrimitiveBottomRow, ∀ z ∈ K,
        ‖poincareTerm ρ k seed cd (UpperHalfPlane.ofComplex z)‖ ≤ D * ‖cd.val‖ ^ (-q)) :
    PoincareNormallyConverges ρ k seed := by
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
  simpa only [Function.comp_apply, UpperHalfPlane.ofComplex_apply] using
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

/-- The Poincare series with nonnegative frequencies is uniformly bounded high in the cusp.
Translation moves a point into a fixed vertical strip, and diagonalizability bounds the
inverse translation uniformly. -/
theorem poincareEigenSeries_isBoundedAtImInfty {d : ℕ}
    (ρ : FullModularGroupRepresentation d) (k : ℤ) {m : ℕ} {C : ℝ}
    (hk : 2 < (k : ℝ) - (m : ℝ))
    (hgrowth : HasPolynomialCompletionGrowth ρ m C)
    (E : TranslationEigenbasis ρ) (offset : Fin d → ℤ)
    (hfreq : ∀ j, 0 ≤ E.shift j + (offset j : ℝ)) :
    IsBoundedAtImInfty (poincareSeries ρ k (poincareEigenSeed E offset)) := by
  let F := poincareSeries ρ k (poincareEigenSeed E offset)
  let V :=
    (EisensteinSeries.r ⟨⟨(1 : ℝ), (1 : ℝ)⟩, by norm_num⟩ ^ (-(k : ℝ)) *
      (C * ∑ j, ‖E.basis j‖)) *
    ∑' cd : PrimitiveBottomRow, ‖cd.val‖ ^ (-((k : ℝ) - (m : ℝ)))
  have hnorm := poincareEigenSeries_normalConvergence_of_polynomialGrowth
    ρ k hk hgrowth E offset hfreq
  obtain ⟨Ct, hCt, htranslate⟩ := E.exists_norm_map_zpow_le
  refine UpperHalfPlane.isBoundedAtImInfty_iff.mpr ⟨Ct * max V 0, 1, ?_⟩
  intro τ hτ
  obtain ⟨n, hn⟩ := ModularGroup_T_zpow_mem_verticalStrip τ (N := 1) one_pos
  let τ' : ℍ := T ^ n • τ
  have hstrip : τ' ∈ verticalStrip 1 1 :=
    verticalStrip_anti_right 1 hτ (by simpa only [Nat.cast_one, one_mul, τ'] using hn)
  have hback : τ = T ^ (-n) • τ' := by
    dsimp only [τ']
    rw [_root_.zpow_neg, inv_smul_smul]
  have hdenom : denom (T ^ (-n) : SL(2, ℤ)) τ' = 1 := by
    simpa only [map_mul, map_zpow, map_one, mul_one, denom_one] using
      denom_T_zpow_mul (-n) 1 τ'
  have hcov : F τ = ρ (T ^ (-n)) (F τ') := by
    calc
      F τ = F ((T ^ (-n)) • τ') := congrArg F hback
      _ = denom (T ^ (-n) : SL(2, ℤ)) τ' ^ k • ρ (T ^ (-n)) (F τ') :=
        by simpa only [F, map_zpow] using
          (poincareEigenSeries_smul_of_summable ρ k E offset
            (T ^ (-n)) τ' (hnorm.summable τ'))
      _ = ρ (T ^ (-n)) (F τ') := by
        rw [hdenom]
        simp
  have hV : ‖F τ'‖ ≤ V := by
    simpa only [F, V] using
      norm_poincareEigenSeries_le_on_verticalStrip ρ k hk hgrowth E offset
        hfreq (by norm_num) τ' hstrip
  calc
    ‖F τ‖ = ‖ρ (T ^ (-n)) (F τ')‖ := congrArg norm hcov
    _ ≤ Ct * ‖F τ'‖ := htranslate (-n) (F τ')
    _ ≤ Ct * V := mul_le_mul_of_nonneg_left hV hCt
    _ ≤ Ct * max V 0 := mul_le_mul_of_nonneg_left (le_max_left V 0) hCt

/-- A concrete weight of prescribed parity lying safely above a polynomial growth degree. -/
private def highPoincareWeight (w : ℤ) (m : ℕ) : ℤ :=
  w + 2 * (Int.natAbs w + m + 2)

@[simp]
private theorem highPoincareWeight_mod_two (w : ℤ) (m : ℕ) :
    highPoincareWeight w m % 2 = w % 2 := by
  simp [highPoincareWeight, Int.add_emod]

/-- The explicit high weight lies more than two above the completion-growth degree. -/
private theorem highPoincareWeight_sub_nat_gt_two (w : ℤ) (m : ℕ) :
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

/-- Along an increasing parity class, the value of the canonical Poincare series at each
canonical sample tends to the sum of its two horizontal summands. -/
theorem tendsto_poincareEigenSeries_canonicalCuspSample {d : ℕ}
    (ρ : FullModularGroupRepresentation d) (k w : ℤ) (E : TranslationEigenbasis ρ)
    (hcentral : HasCentralParity ρ w) (hparity : k % 2 = w % 2)
    (j : Fin d) (hsum₀ : Summable (fun cd : PrimitiveBottomRow ↦
      poincareTerm ρ k (poincareEigenSeed E E.canonicalOffset) cd (canonicalCuspSample j))) :
    Filter.Tendsto (fun n : ℕ ↦ poincareSeries ρ (parityWeight k n)
      (poincareEigenSeed E E.canonicalOffset) (canonicalCuspSample j))
      Filter.atTop (𝓝 (2 • poincareEigenSeed E E.canonicalOffset
        (canonicalCuspSample j))) := by
  let s := poincareEigenSeed E E.canonicalOffset (canonicalCuspSample j)
  let g : PrimitiveBottomRow → (Fin d → ℂ) := fun cd ↦
    (if cd = primitiveBottomRowOne then s else 0) +
      (if cd = primitiveBottomRowNegOne then s else 0)
  have hone : primitiveBottomRowOne ≠ primitiveBottomRowNegOne := by
    intro h
    have hh := congrArg (fun cd : PrimitiveBottomRow ↦ cd.val 1) h
    norm_num at hh
  have hab (cd : PrimitiveBottomRow) : Filter.Tendsto
      (fun n : ℕ ↦ poincareTerm ρ (parityWeight k n)
        (poincareEigenSeed E E.canonicalOffset) cd (canonicalCuspSample j))
      Filter.atTop (𝓝 (g cd)) := by
    by_cases hpos : cd = primitiveBottomRowOne
    · subst cd
      simp [g, hone, s, poincareEigenTerm_primitiveBottomRowOne]
    · by_cases hneg : cd = primitiveBottomRowNegOne
      · subst cd
        have hweight (n : ℕ) : parityWeight k n % 2 = w % 2 := by
          simpa using hparity
        simp [g, hone.symm, s,
          poincareEigenTerm_primitiveBottomRowNegOne ρ _ w E E.canonicalOffset hcentral
            (hweight _)]
      · have hc : cd.val 0 ≠ 0 := by
          intro hc
          rcases cd.eq_one_or_negOne_of_apply_zero hc with h | h
          · exact hpos h
          · exact hneg h
        simpa [g, hpos, hneg] using
          (tendsto_poincareEigenTerm_parityWeight_zero ρ k E cd hc j)
  have hsum : Summable (fun cd : PrimitiveBottomRow ↦
      ‖poincareTerm ρ k (poincareEigenSeed E E.canonicalOffset) cd
        (canonicalCuspSample j)‖) :=
    hsum₀.norm
  have ht := tendsto_tsum_of_dominated_convergence hsum hab
    (Filter.Eventually.of_forall fun n cd ↦
      norm_poincareEigenTerm_parityWeight_le ρ k E cd j n)
  have htg : ∑' cd : PrimitiveBottomRow, g cd = 2 • s := by
    have hp := hasSum_ite_eq primitiveBottomRowOne s
    have hn := hasSum_ite_eq primitiveBottomRowNegOne s
    simpa only [g, two_smul] using (hp.add hn).tsum_eq
  simpa only [poincareSeries, htg, s] using ht

/-- Some sufficiently high weight of the prescribed parity makes the canonical Poincare
series have linearly independent component functions. -/
theorem TranslationEigenbasis.exists_parityWeight_independentComponents {d : ℕ}
    {ρ : FullModularGroupRepresentation d} (E : TranslationEigenbasis ρ) (k w : ℤ)
    (hcentral : HasCentralParity ρ w) (hparity : k % 2 = w % 2)
    (hsum₀ : ∀ j : Fin d, Summable (fun cd : PrimitiveBottomRow ↦
      poincareTerm ρ k (poincareEigenSeed E E.canonicalOffset) cd (canonicalCuspSample j))) :
    ∃ n : ℕ, LinearIndependent ℂ fun i : Fin d ↦ fun τ : ℍ ↦
      poincareSeries ρ (parityWeight k n)
        (poincareEigenSeed E E.canonicalOffset) τ i := by
  let M : Matrix (Fin d) (Fin d) ℂ := fun i j ↦
    poincareEigenSeed E E.canonicalOffset (canonicalCuspSample j) i
  let A : ℕ → Matrix (Fin d) (Fin d) ℂ := fun n i j ↦
    poincareSeries ρ (parityWeight k n) (poincareEigenSeed E E.canonicalOffset)
      (canonicalCuspSample j) i
  have hA : Filter.Tendsto A Filter.atTop (𝓝 ((2 : ℕ) • M)) := by
    rw [Matrix.tendsto_iff_tendsto_apply]
    intro i j
    exact tendsto_pi_nhds.mp
      (tendsto_poincareEigenSeries_canonicalCuspSample ρ k w E
        hcentral hparity j (hsum₀ j)) i
  have hMdet : Matrix.det M ≠ 0 :=
    E.det_poincareEigenSeed_canonicalCuspSample_ne_zero
  have hlimdet : Matrix.det ((2 : ℕ) • M) ≠ 0 := by
    have hscale : (2 : ℕ) • M = (2 : ℂ) • M := by
      ext i j
      simp only [Matrix.smul_apply, two_smul]
    rw [hscale]
    rw [Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) hMdet
  obtain ⟨n, hn⟩ := (hA.eventually_matrix_det_ne_zero hlimdet).exists
  refine ⟨n, ?_⟩
  apply LinearIndependent.of_comp (LinearMap.funLeft ℂ ℂ canonicalCuspSample)
  rw [funLeft_sample_eq_matrix_row
    (poincareSeries ρ (parityWeight k n) (poincareEigenSeed E E.canonicalOffset))]
  exact Matrix.linearIndependent_rows_of_det_ne_zero hn

/-- Normal convergence of holomorphic summands makes every component of the Poincare series
holomorphic on the upper half-plane. -/
theorem PoincareNormallyConverges.component_mdifferentiable {d : ℕ}
    {ρ : FullModularGroupRepresentation d} {k : ℤ} {seed : ℍ → Fin d → ℂ}
    (hnorm : PoincareNormallyConverges ρ k seed)
    (hterm : ∀ (cd : PrimitiveBottomRow) (z : ℂ), 0 < z.im →
      DifferentiableAt ℂ (poincareTerm ρ k seed cd ∘ UpperHalfPlane.ofComplex) z) :
    ∀ j, MDiff fun τ ↦ poincareSeries ρ k seed τ j := by
  have hdiff : DifferentiableOn ℂ
      (fun z ↦ ∑' cd : PrimitiveBottomRow, poincareTerm ρ k seed cd (UpperHalfPlane.ofComplex z))
      {z : ℂ | 0 < z.im} :=
    hnorm.summableLocallyUniformlyOn.differentiableOn isOpen_upperHalfPlaneSet hterm
  apply mdifferentiable_pi_space_iff.mp
  apply TauCeti.UpperHalfPlane.mdifferentiable_iff_differentiableOn_comp_ofComplex.mpr
  exact hdiff.congr fun z _ ↦ poincareSeries_apply ρ k seed (UpperHalfPlane.ofComplex z)

/-- For a holomorphic seed, normal convergence alone supplies component holomorphy of the
Poincare series. -/
theorem PoincareNormallyConverges.component_mdifferentiable_of_seed {d : ℕ}
    {ρ : FullModularGroupRepresentation d} {k : ℤ} {seed : ℍ → Fin d → ℂ}
    (hnorm : PoincareNormallyConverges ρ k seed)
    (hseed : ∀ j, MDiff fun τ ↦ seed τ j) :
    ∀ j, MDiff fun τ ↦ poincareSeries ρ k seed τ j :=
  hnorm.component_mdifferentiable fun cd z hz ↦
    poincareTerm_differentiableAt_comp_ofComplex ρ k seed hseed cd z hz

/-- Normal convergence and a uniform cusp bound assemble the combined eigenbasis Poincare
series into the holomorphic vector-valued modular form used by the existence theorem. -/
theorem poincareEigenSeries_isVectorValuedModularForm {d : ℕ}
    (ρ : FullModularGroupRepresentation d) (k : ℤ) (E : TranslationEigenbasis ρ)
    (offset : Fin d → ℤ)
    (hnorm : PoincareNormallyConverges ρ k (poincareEigenSeed E offset))
    (hbounded : IsBoundedAtImInfty (poincareSeries ρ k (poincareEigenSeed E offset))) :
    IsVectorValuedModularForm ρ k
      (poincareSeries ρ k (poincareEigenSeed E offset)) where
  component_mdifferentiable := hnorm.component_mdifferentiable_of_seed
    (poincareEigenSeed_component_mdifferentiable E offset)
  map_smul γ τ := poincareEigenSeries_smul_of_summable ρ k E offset γ τ
    (hnorm.summable τ)
  isBoundedAtImInfty := hbounded

/-- Complete output of the high-weight Poincare construction.

It retains the translation eigenbasis and the polynomial representation-growth witness, the
inequality `2 < weight - growthDegree`, normal convergence, and the identification of the form
with the canonical Poincare series built from these data.  The form is holomorphic at the cusp,
has linearly independent components, and has a finite-principal-part expansion in the
coordinates of that eigenbasis. -/
structure HighWeightPoincareForm {d : ℕ} (ρ : FullModularGroupRepresentation d)
    (w : ℤ) where
  /-- The sufficiently large weight produced by the construction. -/
  weight : ℤ
  parity : weight % 2 = w % 2
  /-- The translation eigenbasis defining the canonical seed. -/
  eigenbasis : TranslationEigenbasis ρ
  /-- The degree of the polynomial representation-growth witness. -/
  growthDegree : ℕ
  /-- The constant of the polynomial representation-growth witness. -/
  growthConstant : ℝ
  hasPolynomialCompletionGrowth :
    HasPolynomialCompletionGrowth ρ growthDegree growthConstant
  two_lt_weight_sub_growthDegree : 2 < (weight : ℝ) - (growthDegree : ℝ)
  normallyConverges :
    PoincareNormallyConverges ρ weight (poincareEigenSeed eigenbasis eigenbasis.canonicalOffset)
  /-- The constructed vector-valued holomorphic function. -/
  toFun : ℍ → Fin d → ℂ
  toFun_eq : toFun = poincareSeries ρ weight
    (poincareEigenSeed eigenbasis eigenbasis.canonicalOffset)
  isVectorValuedModularForm : IsVectorValuedModularForm ρ weight toFun
  independent_components : HasIndependentComponents toFun
  /-- Its finite-principal-part expansion in the coordinates of `eigenbasis`. -/
  cuspExpansion : SemisimpleCuspExpansion eigenbasis toFun

/-- A semisimple unit-circle translation representation of the prescribed central parity
admits a high-weight Poincare form, holomorphic at the cusp, with independent components and a
finite-principal-part cusp expansion. -/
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
    k₀ w hcentral (highPoincareWeight_mod_two w m)
    (fun j ↦ hnorm₀.summable (canonicalCuspSample j))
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
  have hbounded := poincareEigenSeries_isBoundedAtImInfty ρ k hk hgrowth E
    E.canonicalOffset E.shift_add_canonicalOffset_nonneg
  have hform := poincareEigenSeries_isVectorValuedModularForm
    ρ k E E.canonicalOffset hnorm hbounded
  obtain ⟨hexp⟩ := hform.exists_semisimpleCuspExpansion E
  refine ⟨{
    weight := k
    parity := ?_
    eigenbasis := E
    growthDegree := m
    growthConstant := C
    hasPolynomialCompletionGrowth := hgrowth
    two_lt_weight_sub_growthDegree := hk
    normallyConverges := hnorm
    toFun := poincareSeries ρ k (poincareEigenSeed E E.canonicalOffset)
    toFun_eq := by rfl
    isVectorValuedModularForm := hform
    independent_components := (hasIndependentComponents_iff _).mpr hind
    cuspExpansion := hexp }⟩
  simpa only [k, k₀, parityWeight_emod_two] using highPoincareWeight_mod_two w m

end TauCeti
