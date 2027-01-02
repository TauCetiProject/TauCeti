/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.PontryaginDual
public import TauCeti.Analysis.Normed.Algebra.GroupAlgebra.Basic
public import TauCeti.Topology.Algebra.Module.Spaces.CharacterSpace
import TauCeti.LinearAlgebra.Dual.Lemmas
import TauCeti.MeasureTheory.Function.Holder
import TauCeti.MeasureTheory.Function.Lp.Linfty.Circle
import TauCeti.MeasureTheory.Function.Lp.OpenPosMeasure
import TauCeti.MeasureTheory.Integral.Bochner.Detection

/-!
# Characters of the L¹ group algebra

The continuous unitary group character `γ` acts by `f ↦ ∫ x, f x * γ x ∂μ`, with no
conjugation. The inverse reads the scalar by which translation acts on a character.
The kernel of an algebra character is invariant under left translation, because the
continuous translation coefficient of a kernel element pairs to zero against every
integrable test function. Thus the correspondence
`MeasureTheory.Measure.pontryaginDualEquivCharacterSpace` works even for noncommutative groups.
Neither σ-finiteness nor a countability assumption is needed.

## References

* J. B. Conway, *A Course in Functional Analysis*, 2nd ed., Springer (1990), VII.9.6 and VII.9.10,
  pp. 226–229, for the correspondence on locally compact abelian groups. Conway integrates against
  the inverse character `x ↦ γ x⁻¹`; here the integral is against `γ` itself, and the group need
  not be abelian.
-/

public section

noncomputable section

open MeasureTheory WeakDual
open scoped ENNReal

namespace TauCeti.L1GroupAlgebra

section Functional

variable {G : Type*} [Monoid G] [TopologicalSpace G] [MeasurableSpace G] [OpensMeasurableSpace G]
  {μ : Measure G}

local notation "A" => L1GroupAlgebra ℂ μ

/-- For a continuous unitary character `γ`, the continuous linear functional
`f ↦ ∫ x, f x * γ x ∂μ` on `L¹(μ)`. -/
def _root_.MeasureTheory.Measure.integratedCharacterCLM (μ : Measure G) (γ : PontryaginDual G) :
    L1GroupAlgebra ℂ μ →L[ℂ] ℂ :=
  (((ContinuousLinearMap.mul ℂ ℂ).lpPairing μ 1 ∞).flip
    ((map_continuous γ).aemeasurable.memLp_coe_circle.toLp _)).comp
    (linearIsometryEquiv ℂ ℂ μ).toContinuousLinearEquiv.toContinuousLinearMap

@[simp] theorem _root_.PontryaginDual.integratedCharacterCLM_apply (γ : PontryaginDual G) (f : A) :
    μ.integratedCharacterCLM γ f = ∫ x, f.ofConv x * (γ x : ℂ) ∂μ := by
  simp only [Measure.integratedCharacterCLM, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, linearIsometryEquiv_apply]
  exact ContinuousLinearMap.lpPairing_mul_toLp_right_eq_integral f.ofConv _

/-- Integration against a unitary character is a nonzero functional whenever `L¹(μ)` is
nontrivial. -/
theorem _root_.PontryaginDual.integratedCharacterCLM_ne_zero [Nontrivial (Lp ℂ 1 μ)]
    (γ : PontryaginDual G) : μ.integratedCharacterCLM γ ≠ 0 := by
  obtain ⟨s, -, hpos, hfin⟩ := ((nontrivial_Lp_iff ENNReal.one_ne_top).mp ‹_›).2
  have hc : Continuous fun x ↦ (γ x : ℂ) := by fun_prop
  obtain ⟨f, hf, hne⟩ :=
    hc.measurable.aestronglyMeasurable.exists_integrable_integral_mul_ne_zero hpos hfin one_pos
      fun x _ ↦ (γ x).norm_coe.ge
  refine fun h ↦ hne ?_
  have he := γ.integratedCharacterCLM_apply (ofIntegrable hf)
  rw [h, zero_apply] at he
  refine (integral_congr_ae ?_).trans he.symm
  filter_upwards [coeFn_ofConv_ofIntegrable hf] with x hx
  rw [hx]

end Functional

section Forward

variable {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  {μ : Measure G}

local notation "A" => L1GroupAlgebra ℂ μ
variable [IsTopologicalGroup G] [μ.IsMulLeftInvariant]

/-- Covariance of integration against a group character: left translation by `x` multiplies the
integral by `γ x`. -/
theorem _root_.PontryaginDual.integratedCharacterCLM_leftTranslation (γ : PontryaginDual G) (x : G)
    (f : A) :
    μ.integratedCharacterCLM γ (leftTranslation ℂ μ x f) =
      (γ x : ℂ) * μ.integratedCharacterCLM γ f := by
  rw [γ.integratedCharacterCLM_apply, γ.integratedCharacterCLM_apply]
  refine (integral_congr_ae ((coeFn_ofConv_leftTranslation x f).mul
    (Filter.EventuallyEq.refl _ (fun y ↦ (γ y : ℂ))))).trans ?_
  rw [← integral_mul_left_eq_self (μ := μ) _ x, ← integral_const_mul]
  simp [map_mul, mul_left_comm]

variable [IsLocallyFiniteMeasure μ] [μ.InnerRegularCompactLTTop]

/-- Integration against a group character is multiplicative for convolution. -/
theorem _root_.PontryaginDual.integratedCharacterCLM_mul (γ : PontryaginDual G) (f h : A) :
    μ.integratedCharacterCLM γ (f * h) =
      μ.integratedCharacterCLM γ f * μ.integratedCharacterCLM γ h := by
  rw [map_mul_eq_integral]
  simp_rw [γ.integratedCharacterCLM_leftTranslation, smul_eq_mul, ← mul_assoc, integral_mul_const,
    γ.integratedCharacterCLM_apply]

variable [μ.IsOpenPosMeasure]

variable (μ) in
/-- For a continuous unitary character `γ` of the group, the character `f ↦ ∫ x, f x * γ x ∂μ` of
the convolution algebra. -/
def _root_.MeasureTheory.Measure.integratedCharacter (γ : PontryaginDual G) :
    characterSpace ℂ A :=
  ⟨StrongDual.toWeakDual (μ.integratedCharacterCLM γ),
    (map_ne_zero_iff _ StrongDual.toWeakDual.injective).mpr <| by
      obtain ⟨U, h1, hU, hfin⟩ := μ.exists_isOpen_measure_lt_top 1
      have : Nontrivial (Lp ℂ 1 μ) := (nontrivial_Lp_iff ENNReal.one_ne_top).mpr
        ⟨inferInstance, U, hU.measurableSet, (hU.measure_pos μ ⟨1, h1⟩).ne', hfin.ne⟩
      exact γ.integratedCharacterCLM_ne_zero,
    fun f h ↦ by
      simp only [StrongDual.toWeakDual_apply]
      exact γ.integratedCharacterCLM_mul f h⟩

/-- The continuous linear functional underlying the integrated character is integration against
the group character. -/
@[simp] theorem _root_.PontryaginDual.toCLM_integratedCharacter (γ : PontryaginDual G) :
    CharacterSpace.toCLM (μ.integratedCharacter γ) = μ.integratedCharacterCLM γ := (rfl)

@[simp] theorem _root_.PontryaginDual.integratedCharacter_apply (γ : PontryaginDual G) (f : A) :
    μ.integratedCharacter γ f = ∫ x, f.ofConv x * (γ x : ℂ) ∂μ := by
  rw [← CharacterSpace.coe_toCLM, γ.toCLM_integratedCharacter, γ.integratedCharacterCLM_apply]

/-- Left translation by `x` multiplies the value of the integrated character of `γ` by `γ x`. -/
theorem _root_.PontryaginDual.integratedCharacter_leftTranslation (γ : PontryaginDual G) (x : G)
    (f : A) :
    μ.integratedCharacter γ (leftTranslation ℂ μ x f) = (γ x : ℂ) * μ.integratedCharacter γ f := by
  rw [← CharacterSpace.coe_toCLM, γ.toCLM_integratedCharacter]
  exact γ.integratedCharacterCLM_leftTranslation x f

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
  let φ : Module.Dual ℂ A := (CharacterSpace.toCLM χ).toLinearMap
  have hφ (g : A) : φ g = χ g := by simp [φ]
  have hker : φ.ker ≤ (φ.comp (leftTranslation ℂ μ x).toLinearEquiv.toLinearMap).ker :=
    fun g hg ↦ by
      simp only [LinearMap.mem_ker, hφ, LinearMap.coe_comp, LinearEquiv.coe_toLinearMap,
        LinearIsometryEquiv.coe_toLinearEquiv, Function.comp_apply] at hg ⊢
      exact apply_leftTranslation_eq_zero_of_apply_eq_zero χ hg x
  rw [div_mul_eq_mul_div, eq_div_iff hf₀, mul_comm]
  simpa only [hφ, LinearMap.coe_comp, LinearEquiv.coe_toLinearMap,
    LinearIsometryEquiv.coe_toLinearEquiv, Function.comp_apply] using
    Module.Dual.mul_apply_eq_mul_apply_of_ker_le_ker hker f₀ f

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

/-- Every character `χ` satisfies `χ (L_x f) = γ x * χ f` for a continuous unitary character `γ`
of the group. The values of `χ` on the translation orbit of any one function outside its kernel
determine `γ`. -/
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

/-- If `χ (L_x h) = γ x * χ h` for all `x` and one function `h` outside the kernel of `χ`, then `χ`
is integration against `γ`. -/
theorem integratedCharacter_eq_of_leftTranslation (χ : characterSpace ℂ A)
    {γ : PontryaginDual G} {h : A} (hh : χ h ≠ 0)
    (he : ∀ x : G, χ (leftTranslation ℂ μ x h) = (γ x : ℂ) * χ h) :
    μ.integratedCharacter γ = χ := by
  ext1 f
  apply mul_right_cancel₀ hh
  have hm := map_mul_eq_integral f h (CharacterSpace.toCLM χ)
  simp only [CharacterSpace.coe_toCLM, map_mul, he, smul_eq_mul, ← mul_assoc,
    integral_mul_const] at hm
  rw [γ.integratedCharacter_apply]
  exact hm.symm

variable (μ) in
/-- Continuous unitary group characters correspond bijectively to nonzero bounded
complex characters of L¹, with the positive-character integral convention. For abelian groups and
the inverse-character convention this is Conway, VII.9.6 and VII.9.10. -/
def _root_.MeasureTheory.Measure.pontryaginDualEquivCharacterSpace :
    PontryaginDual G ≃ characterSpace ℂ A :=
  Equiv.ofBijective μ.integratedCharacter <| by
    constructor
    · intro γ δ he
      obtain ⟨f, hf⟩ := CharacterSpace.exists_ne_zero (μ.integratedCharacter δ)
      apply PontryaginDual.ext
      intro x
      apply Circle.ext
      apply mul_right_cancel₀ hf
      rw [← δ.integratedCharacter_leftTranslation, ← he, γ.integratedCharacter_leftTranslation]
    · intro χ
      obtain ⟨γ, he⟩ := exists_character_leftTranslation χ
      obtain ⟨h, hh⟩ := CharacterSpace.exists_ne_zero χ
      exact ⟨γ, integratedCharacter_eq_of_leftTranslation χ hh (he · h)⟩

@[simp] theorem _root_.PontryaginDual.pontryaginDualEquivCharacterSpace_apply
    (γ : PontryaginDual G) :
    μ.pontryaginDualEquivCharacterSpace γ = μ.integratedCharacter γ := (rfl)

/-- Two continuous unitary group characters are equal when they give the same character of the
convolution algebra. -/
@[simp] theorem _root_.PontryaginDual.integratedCharacter_inj {γ δ : PontryaginDual G} :
    μ.integratedCharacter γ = μ.integratedCharacter δ ↔ γ = δ :=
  μ.pontryaginDualEquivCharacterSpace.apply_eq_iff_eq

@[simp] theorem _root_.PontryaginDual.pontryaginDualEquivCharacterSpace_symm_integratedCharacter
    (γ : PontryaginDual G) :
    μ.pontryaginDualEquivCharacterSpace.symm (μ.integratedCharacter γ) = γ :=
  μ.pontryaginDualEquivCharacterSpace.symm_apply_apply γ

@[simp] theorem integratedCharacter_pontryaginDualEquivCharacterSpace_symm
    (χ : characterSpace ℂ A) :
    μ.integratedCharacter (μ.pontryaginDualEquivCharacterSpace.symm χ) = χ :=
  μ.pontryaginDualEquivCharacterSpace.apply_symm_apply χ

/-- For every `f` and `x`, `χ (L_x f) = γ x * χ f`, where `γ` is the group character corresponding
to `χ`. -/
theorem apply_leftTranslation (χ : characterSpace ℂ A) (x : G) (f : A) :
    χ (leftTranslation ℂ μ x f) =
      (μ.pontryaginDualEquivCharacterSpace.symm χ x : ℂ) * χ f := by
  obtain ⟨γ, rfl⟩ := μ.pontryaginDualEquivCharacterSpace.surjective χ
  rw [Equiv.symm_apply_apply, γ.pontryaginDualEquivCharacterSpace_apply]
  exact γ.integratedCharacter_leftTranslation x f

/-- For every `f` outside the kernel of `χ`, the group character corresponding to `χ` is
`x ↦ χ (L_x f) / χ f`. -/
theorem pontryaginDualEquivCharacterSpace_symm_apply (χ : characterSpace ℂ A) {f : A}
    (hf : χ f ≠ 0) (x : G) :
    (μ.pontryaginDualEquivCharacterSpace.symm χ x : ℂ) =
      χ (leftTranslation ℂ μ x f) / χ f := by
  rw [apply_leftTranslation χ x f, mul_div_cancel_right₀ _ hf]

omit [μ.IsOpenPosMeasure] in
/-- Every character `χ` of the algebra is integration against a unique continuous unitary character
`γ`: `χ f = ∫ x, f x * γ x ∂μ` for all `f`. -/
theorem existsUnique_eq_integral_mul (χ : characterSpace ℂ A) :
    ∃! γ : PontryaginDual G, ∀ f : A, χ f = ∫ x, f.ofConv x * (γ x : ℂ) ∂μ := by
  have : μ.IsOpenPosMeasure := isOpenPosMeasure_of_character χ
  simp_rw [← PontryaginDual.integratedCharacter_apply]
  refine ⟨μ.pontryaginDualEquivCharacterSpace.symm χ, by simp, fun γ he ↦ ?_⟩
  exact μ.pontryaginDualEquivCharacterSpace.eq_symm_apply.mpr
    (CharacterSpace.ext fun f ↦ (he f).symm)

end TauCeti.L1GroupAlgebra
