/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.PontryaginDual
public import TauCeti.Analysis.Normed.Algebra.GroupAlgebra.Basic
public import TauCeti.Topology.Algebra.Module.Spaces.CharacterSpace
import TauCeti.MeasureTheory.Function.Lp.OpenPosMeasure
import TauCeti.MeasureTheory.Integral.Bochner.Detection

/-!
# Characters of the L¹ group algebra

The continuous unitary group character `γ` acts by `f ↦ ∫ x, f x * γ x ∂μ`, with no
conjugation. The inverse reads the scalar by which translation acts on a character.
The kernel of an algebra character is invariant under left translation, because the
continuous translation coefficient of a kernel element pairs to zero against every
integrable test function. Thus the correspondence `characterSpaceEquiv` works even for
noncommutative groups. Neither σ-finiteness nor a countability assumption is needed.
-/

public section

noncomputable section

open MeasureTheory WeakDual

namespace TauCeti.L1GroupAlgebra

section Functional

variable {G : Type*} [Monoid G] [TopologicalSpace G] [MeasurableSpace G] [OpensMeasurableSpace G]
  {μ : Measure G}

local notation "A" => L1GroupAlgebra ℂ μ

/-- Integrating against a continuous unitary character, with a positive sign. -/
def characterCLM (μ : Measure G) (γ : PontryaginDual G) : L1GroupAlgebra ℂ μ →L[ℂ] ℂ :=
  let K := fun x : G ↦ (γ x : ℂ) • ContinuousLinearMap.id ℂ ℂ
  let T := weightedStrongIntegralL1 K μ
    (fun f v ↦ (L1.integrable_coeFn f).mul_bdd (g := fun x ↦ K x v) (c := ‖v‖)
      (by
        simp only [K, smul_apply, ContinuousLinearMap.id_apply]
        fun_prop)
      (.of_forall fun x ↦ by simp [K]))
    ⟨1, zero_le_one, fun v ↦ .of_forall fun x ↦ by simp [K]⟩
  (T.flip 1).comp (linearIsometryEquiv ℂ ℂ μ).toContinuousLinearEquiv.toContinuousLinearMap

@[simp] theorem characterCLM_apply (γ : PontryaginDual G) (f : A) :
    characterCLM μ γ f = ∫ x, f.ofConv x * (γ x : ℂ) ∂μ := by
  simp [characterCLM, weightedStrongIntegralL1_apply]

variable [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure]

/-- Integration against a unitary character is a nonzero functional. -/
theorem characterCLM_ne_zero (γ : PontryaginDual G) : characterCLM μ γ ≠ 0 := by
  have hc : Continuous (fun x ↦ (γ x : ℂ)) := by fun_prop
  obtain ⟨f, hf, hne⟩ := hc.exists_integrable_integral_mul_ne_zero (μ := μ) (γ 1).coe_ne_zero
  intro h
  apply hne
  have he := characterCLM_apply γ (ofIntegrable hf)
  simp only [h, zero_apply] at he
  refine (integral_congr_ae ?_).trans he.symm
  filter_upwards [coeFn_ofConv_ofIntegrable hf] with x hx
  rw [hx]

end Functional

section Forward

variable {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  {μ : Measure G}

local notation "A" => L1GroupAlgebra ℂ μ
variable [IsTopologicalGroup G] [μ.IsMulLeftInvariant]

/-- A group character diagonalizes left translation, with eigenvalue `γ x`. -/
theorem characterCLM_leftTranslation (γ : PontryaginDual G) (x : G) (f : A) :
    characterCLM μ γ (leftTranslation ℂ μ x f) = (γ x : ℂ) * characterCLM μ γ f := by
  rw [characterCLM_apply, characterCLM_apply]
  refine (integral_congr_ae ((coeFn_ofConv_leftTranslation x f).mul
    (Filter.EventuallyEq.refl _ (fun y ↦ (γ y : ℂ))))).trans ?_
  rw [← integral_mul_left_eq_self (μ := μ) _ x, ← integral_const_mul]
  simp [map_mul, mul_left_comm]

variable [IsLocallyFiniteMeasure μ] [μ.InnerRegularCompactLTTop]

/-- Integration against a group character is multiplicative for convolution. -/
theorem characterCLM_mul (γ : PontryaginDual G) (f h : A) :
    characterCLM μ γ (f * h) = characterCLM μ γ f * characterCLM μ γ h := by
  rw [map_mul_eq_integral]
  simp_rw [characterCLM_leftTranslation, smul_eq_mul, ← mul_assoc, integral_mul_const,
    characterCLM_apply]

variable [μ.IsOpenPosMeasure]

variable (μ) in
/-- A continuous unitary group character as a nonzero character of the convolution algebra. -/
def integratedCharacter (γ : PontryaginDual G) : characterSpace ℂ A :=
  ⟨StrongDual.toWeakDual (characterCLM μ γ),
    (map_ne_zero_iff _ StrongDual.toWeakDual.injective).mpr (characterCLM_ne_zero γ),
    fun f h ↦ by
      simp only [StrongDual.toWeakDual_apply]
      exact characterCLM_mul γ f h⟩

@[simp] theorem integratedCharacter_apply (γ : PontryaginDual G) (f : A) :
    integratedCharacter μ γ f = ∫ x, f.ofConv x * (γ x : ℂ) ∂μ := by
  rw [← CharacterSpace.coe_coe, integratedCharacter, StrongDual.toWeakDual_apply]
  exact characterCLM_apply γ f

/-- Covariance of the integrated character under left translation. -/
theorem integratedCharacter_leftTranslation (γ : PontryaginDual G) (x : G) (f : A) :
    integratedCharacter μ γ (leftTranslation ℂ μ x f) = (γ x : ℂ) * integratedCharacter μ γ f := by
  rw [← CharacterSpace.coe_coe, integratedCharacter, StrongDual.coe_toWeakDual]
  exact characterCLM_leftTranslation γ x f

end Forward

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] {μ : Measure G}
  [μ.IsMulLeftInvariant] [IsLocallyFiniteMeasure μ] [μ.InnerRegularCompactLTTop]

local notation "A" => L1GroupAlgebra ℂ μ

private theorem isOpenPosMeasure_of_character (χ : characterSpace ℂ A) : μ.IsOpenPosMeasure := by
  obtain ⟨f, hf⟩ := CharacterSpace.exists_ne_zero χ
  have h : f ≠ 0 := fun he ↦ hf (he ▸ map_zero χ)
  exact Lp.isOpenPosMeasure_of_ne_zero ENNReal.one_ne_top (f := f.ofConv)
    (by simpa only [ofConv_zero] using ofConv_injective.ne h)

/-- The kernel of a character is invariant under left translation. -/
theorem apply_leftTranslation_eq_zero_of_apply_eq_zero (χ : characterSpace ℂ A) {f : A}
    (hf : χ f = 0) (x : G) :
    χ (leftTranslation ℂ μ x f) = 0 := by
  by_contra hx
  have : μ.IsOpenPosMeasure := isOpenPosMeasure_of_character χ
  obtain ⟨g, hg, hne⟩ := ((map_continuous χ).comp
    (continuous_leftTranslation_apply f)).exists_integrable_integral_mul_ne_zero (μ := μ) hx
  apply hne
  have he := map_mul_eq_integral (ofIntegrable hg) f (CharacterSpace.toCLM χ)
  simp only [CharacterSpace.coe_toCLM, map_mul, hf, mul_zero, smul_eq_mul] at he
  refine (integral_congr_ae ?_).trans he.symm
  filter_upwards [coeFn_ofConv_ofIntegrable hg] with y hy
  simp only [Function.comp_apply, hy]

private theorem character_leftTranslation (χ : characterSpace ℂ A) {f₀ : A} (hf₀ : χ f₀ ≠ 0)
    (x : G) (f : A) :
    χ (leftTranslation ℂ μ x f) = χ (leftTranslation ℂ μ x f₀) / χ f₀ * χ f := by
  have he := apply_leftTranslation_eq_zero_of_apply_eq_zero χ (f := f - (χ f / χ f₀) • f₀)
    (by simp [div_mul_cancel₀ _ hf₀]) x
  simp only [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at he
  rw [he, div_mul_eq_mul_div, div_mul_eq_mul_div, mul_comm]

private theorem norm_character_div (χ : characterSpace ℂ A) {f₀ : A} (hf₀ : χ f₀ ≠ 0)
    (x : G) : ‖χ (leftTranslation ℂ μ x f₀) / χ f₀‖ = 1 := by
  have hχ : CharacterSpace.toCLM χ ≠ 0 := by
    intro h
    apply hf₀
    simpa only [CharacterSpace.coe_toCLM, zero_apply] using
      DFunLike.congr_fun h f₀
  let L := leftTranslation ℂ μ x
  have he : (CharacterSpace.toCLM χ).comp (L : A →L[ℂ] A) =
      (χ (L f₀) / χ f₀) • CharacterSpace.toCLM χ := by
    ext1 f
    simp only [ContinuousLinearMap.comp_apply, CharacterSpace.coe_toCLM, smul_apply, smul_eq_mul]
    exact character_leftTranslation χ hf₀ x f
  have h := congrArg norm he
  rw [ContinuousLinearMap.opNorm_comp_linearIsometryEquiv, norm_smul] at h
  exact mul_right_cancel₀ (norm_ne_zero_iff.mpr hχ) (h.symm.trans (one_mul _).symm)

/-- Every character is an eigenvector of translation on the dual, with an eigencharacter
determined by its value on any one function it does not annihilate. -/
theorem exists_character_leftTranslation (χ : characterSpace ℂ A) :
    ∃ γ : PontryaginDual G, ∀ (x : G) (f : A), χ (leftTranslation ℂ μ x f) = (γ x : ℂ) * χ f := by
  obtain ⟨f₀, hf₀⟩ := CharacterSpace.exists_ne_zero χ
  let c : G → Circle := fun x ↦ ⟨χ (leftTranslation ℂ μ x f₀) / χ f₀,
    mem_sphere_zero_iff_norm.mpr (norm_character_div χ hf₀ x)⟩
  have hc (x : G) : (c x : ℂ) = χ (leftTranslation ℂ μ x f₀) / χ f₀ := rfl
  let γ : G →ₜ* Circle :=
    { toFun := c
      map_one' := by apply Circle.ext; simp [hc, hf₀]
      map_mul' x y := by
        apply Circle.ext
        rw [Circle.coe_mul, hc, hc, hc, map_mul]
        exact congrArg (· / χ f₀)
          (character_leftTranslation χ hf₀ x (leftTranslation ℂ μ y f₀)) |>.trans
            (mul_div_assoc _ _ _)
      continuous_toFun := Continuous.subtype_mk
        (((map_continuous χ).comp (continuous_leftTranslation_apply f₀)).div_const _) _ }
  exact ⟨γ, character_leftTranslation χ hf₀⟩

variable [μ.IsOpenPosMeasure]

/-- Eigenvalues of left translation recover the character by integration. -/
theorem integratedCharacter_eq_of_leftTranslation (χ : characterSpace ℂ A)
    {γ : PontryaginDual G}
    (he : ∀ (x : G) (f : A), χ (leftTranslation ℂ μ x f) = (γ x : ℂ) * χ f) :
    integratedCharacter μ γ = χ := by
  obtain ⟨h, hh⟩ := CharacterSpace.exists_ne_zero χ
  ext1 f
  apply mul_right_cancel₀ hh
  have hm := map_mul_eq_integral f h (CharacterSpace.toCLM χ)
  simp only [CharacterSpace.coe_toCLM, map_mul, he, smul_eq_mul, ← mul_assoc,
    integral_mul_const] at hm
  rw [integratedCharacter_apply]
  exact hm.symm

variable (μ) in
/-- Continuous unitary group characters correspond bijectively to nonzero bounded
complex characters of L¹, with the positive-character integral convention. -/
def characterSpaceEquiv : PontryaginDual G ≃ characterSpace ℂ A :=
  Equiv.ofBijective (integratedCharacter μ) <| by
    constructor
    · intro γ δ he
      obtain ⟨f, hf⟩ := CharacterSpace.exists_ne_zero (integratedCharacter μ δ)
      apply PontryaginDual.ext
      intro x
      apply Circle.ext
      apply mul_right_cancel₀ hf
      rw [← integratedCharacter_leftTranslation, ← he, integratedCharacter_leftTranslation]
    · intro χ
      obtain ⟨γ, he⟩ := exists_character_leftTranslation χ
      exact ⟨γ, integratedCharacter_eq_of_leftTranslation χ he⟩

@[simp] theorem characterSpaceEquiv_apply (γ : PontryaginDual G) :
    characterSpaceEquiv μ γ = integratedCharacter μ γ := (rfl)

/-- The inverse group character satisfies the eigenvalue equation at every function. -/
theorem apply_leftTranslation (χ : characterSpace ℂ A) (x : G) (f : A) :
    χ (leftTranslation ℂ μ x f) = ((characterSpaceEquiv μ).symm χ x : ℂ) * χ f := by
  obtain ⟨γ, rfl⟩ := (characterSpaceEquiv μ).surjective χ
  rw [Equiv.symm_apply_apply, characterSpaceEquiv_apply]
  exact integratedCharacter_leftTranslation γ x f

/-- The ratio formula is independent of the chosen function outside the kernel. -/
theorem characterSpaceEquiv_symm_apply (χ : characterSpace ℂ A) {f : A} (hf : χ f ≠ 0) (x : G) :
    ((characterSpaceEquiv μ).symm χ x : ℂ) = χ (leftTranslation ℂ μ x f) / χ f := by
  rw [apply_leftTranslation χ x f, mul_div_cancel_right₀ _ hf]

omit [μ.IsOpenPosMeasure] in
/-- Pointwise integral characterization of the unique group character. -/
theorem existsUnique_eq_integral_mul (χ : characterSpace ℂ A) :
    ∃! γ : PontryaginDual G, ∀ f : A, χ f = ∫ x, f.ofConv x * (γ x : ℂ) ∂μ := by
  have : μ.IsOpenPosMeasure := isOpenPosMeasure_of_character χ
  simp_rw [← integratedCharacter_apply, ← characterSpaceEquiv_apply]
  refine ⟨(characterSpaceEquiv μ).symm χ, by simp, fun γ he ↦ ?_⟩
  exact (characterSpaceEquiv μ).eq_symm_apply.mpr (CharacterSpace.ext fun f ↦ (he f).symm)

end TauCeti.L1GroupAlgebra
