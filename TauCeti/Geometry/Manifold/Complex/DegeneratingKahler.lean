/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Complex.EigenvalueFunction
public import TauCeti.Geometry.Manifold.Complex.FormPowIntegral
public import TauCeti.Geometry.Symplectic.Manifold.Kahler
import TauCeti.Geometry.Manifold.Complex.EigenvalueFunction.TopPower

/-!
# Degenerating Kähler backgrounds

For a smooth closed semipositive real (1,1)-form `χ` and a Kähler form `κ`, the backgrounds
`χ + t κ` are Kähler for `t > 0`. On a compact manifold of positive complex dimension, their
volumes `V_t = ∫ (χ + t κ)^n` satisfy `V_t ≥ t^n ∫ κ^n` for `t ≥ 0`.

## References

* B. Guo, D. H. Phong, and F. Tong, *On L∞ estimates for complex Monge–Ampère equations*,
  Ann. of Math. 198 (2023), §2. https://annals.math.princeton.edu/2023/198-1/p04
-/

public section

noncomputable section

open Complex Module
open scoped ContDiff Manifold TauCeti.ComplexManifold

namespace TauCeti.SmoothTwoForm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {X : Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
  {χ κ : SmoothTwoForm 𝓘(ℝ, E) X} {t : ℝ}

/-- The degenerating background `χ + t κ`. The parameter is unrestricted in the definition. -/
def degeneratingKahlerForm (χ κ : SmoothTwoForm 𝓘(ℝ, E) X) (t : ℝ) : SmoothTwoForm 𝓘(ℝ, E) X :=
  χ + t • κ

/-- The background is the sum of the base form and a scaled reference form. -/
theorem degeneratingKahlerForm_def :
    degeneratingKahlerForm χ κ t = χ + t • κ := (rfl)

/-- At parameter zero, the family recovers the base form. -/
@[simp]
theorem degeneratingKahlerForm_zero :
    degeneratingKahlerForm χ κ 0 = χ := by
  rw [degeneratingKahlerForm_def, zero_smul, add_zero]

/-- With zero background, the family is just the scaled reference form. -/
@[simp]
theorem degeneratingKahlerForm_zero_left :
    degeneratingKahlerForm 0 κ t = t • κ :=
  degeneratingKahlerForm_def.trans (zero_add _)

/-- For `χ = κ`, the background is `(1 + t) κ`. -/
@[simp]
theorem degeneratingKahlerForm_self :
    degeneratingKahlerForm κ κ t = (1 + t) • κ := by
  rw [degeneratingKahlerForm_def, add_smul, one_smul]

/-- The spectrum of a scaled reference form has every entry equal to the scale. -/
theorem Compatible.relEigenvalueFunction_degeneratingKahlerForm_zero_left
    (hκ : κ.Compatible (SmoothAlmostComplexStructure.ofComplexManifold E X)) (x : X) :
    relEigenvalueFunction E κ (degeneratingKahlerForm 0 κ t).val 0 x = fun _ ↦ t := by
  have h := hκ.relEigenvalueFunction_add_smul_self (α := 0) (φ := (0 : X → ℝ))
    (x := x) (by simp) contMDiffAt_const t
  have hzero : relEigenvalueFunction E κ 0 0 x = 0 := by
    rw [relEigenvalueFunction_def, ddbarHermitianForm_zero]
    have hz : twoFormHermitianForm E (0 : RoughForm 𝓘(ℝ, E) X ℝ 2) x = fun _ _ ↦ 0 :=
      funext fun u ↦ funext fun v ↦ twoFormHermitianForm_zero u v
    rw [hz, relEigenvalueVector_zero]
  simpa only [degeneratingKahlerForm_zero_left, SmoothForm.smul_toRoughForm, zero_add, hzero]
    using h

/-- A sum of invariant forms `χ + t κ` is invariant. -/
theorem Invariant.degeneratingKahlerForm_invariant
    (hχ : χ.Invariant (SmoothAlmostComplexStructure.ofComplexManifold E X))
    (hκ : κ.Invariant (SmoothAlmostComplexStructure.ofComplexManifold E X)) :
    (degeneratingKahlerForm χ κ t).Invariant
      (SmoothAlmostComplexStructure.ofComplexManifold E X) := by
  rw [invariant_iff]
  intro x u v
  simp only [degeneratingKahlerForm_def, SmoothBundleForm.eval₂_add, SmoothForm.eval₂_smul,
    hχ.apply, hκ.apply]

/-- The background `χ + t κ` is compatible for `t > 0` when `χ` is invariant and semipositive
and `κ` is compatible. -/
theorem Compatible.degeneratingKahlerForm_compatible
    (hκ : κ.Compatible (SmoothAlmostComplexStructure.ofComplexManifold E X))
    (hχ : χ.Invariant (SmoothAlmostComplexStructure.ofComplexManifold E X))
    (hχ0 : ∀ (x : X) (v : E), 0 ≤ χ.val x ![v, I • v]) (ht : 0 < t) :
    (degeneratingKahlerForm χ κ t).Compatible
      (SmoothAlmostComplexStructure.ofComplexManifold E X) := by
  refine ⟨hχ.degeneratingKahlerForm_invariant hκ.invariant, tames_iff.mpr fun x v hv ↦ ?_⟩
  simp only [degeneratingKahlerForm_def, SmoothBundleForm.eval₂_add, SmoothForm.eval₂_smul,
    smul_eq_mul]
  have hχv : 0 ≤ χ.eval₂ x v ((SmoothAlmostComplexStructure.ofComplexManifold E X) x v) := by
    rw [SmoothBundleForm.eval₂_apply]
    let w : E := v
    calc
      0 ≤ χ.val x ![w, I • w] := hχ0 x w
      _ = _ := congrArg (fun z : E ↦ χ.val x ![w, z])
        (SmoothAlmostComplexStructure.ofComplexManifold_apply (E := E) x w).symm
  exact add_pos_of_nonneg_of_pos hχv (mul_pos ht ((tames_iff.mp hκ.tames) x v hv))

/-- A closed semipositive real (1,1)-form plus a positive multiple of a Kähler form is Kähler. -/
theorem IsKahler.degeneratingKahlerForm [FiniteDimensional ℂ E]
    (hκ : κ.IsKahler (SmoothAlmostComplexStructure.ofComplexManifold E X))
    (hχc : χ.IsClosed) (hχ : χ.Invariant (SmoothAlmostComplexStructure.ofComplexManifold E X))
    (hχ0 : ∀ (x : X) (v : E), 0 ≤ χ.val x ![v, I • v]) (ht : 0 < t) :
    (degeneratingKahlerForm χ κ t).IsKahler
      (SmoothAlmostComplexStructure.ofComplexManifold E X) :=
  ⟨hχc.add (hκ.isClosed.smul t), hκ.compatible.degeneratingKahlerForm_compatible hχ hχ0 ht,
    hκ.nijenhuis_eq_zero⟩

variable [FiniteDimensional ℂ E]

/-- The volume `V_t = ∫ (χ + t κ)^n` of the degenerating background. -/
def degeneratingKahlerVolume (χ κ : SmoothTwoForm 𝓘(ℝ, E) X) (t : ℝ) : ℝ :=
  formPowIntegral (degeneratingKahlerForm χ κ t) 1

/-- The background volume is the integral of its top wedge power. -/
theorem degeneratingKahlerVolume_def :
    degeneratingKahlerVolume χ κ t = formPowIntegral (degeneratingKahlerForm χ κ t) 1 := (rfl)

/-- At parameter zero, the volume is the integral of the unperturbed top wedge power. -/
@[simp]
theorem degeneratingKahlerVolume_zero :
    degeneratingKahlerVolume χ κ 0 = formPowIntegral χ 1 := by
  rw [degeneratingKahlerVolume_def, degeneratingKahlerForm_zero]

/-- The volume of the scaled reference form is exactly `t^n` times the reference volume. -/
@[simp]
theorem degeneratingKahlerVolume_zero_left :
    degeneratingKahlerVolume 0 κ t = t ^ finrank ℂ E * formPowIntegral κ 1 := by
  rw [degeneratingKahlerVolume_def, degeneratingKahlerForm_zero_left, formPowIntegral_smul]

/-- For `χ = κ`, the volume of the background is `V_t = (1 + t)^n V`, where `V = ∫ κ^n`. -/
@[simp]
theorem degeneratingKahlerVolume_self :
    degeneratingKahlerVolume κ κ t = (1 + t) ^ finrank ℂ E * formPowIntegral κ 1 := by
  rw [degeneratingKahlerVolume_def, degeneratingKahlerForm_self, formPowIntegral_smul]

omit [FiniteDimensional ℂ E] in
/-- The relative spectral product of the background is at least `t^n` for `t ≥ 0`. -/
private theorem Compatible.pow_le_prod_relEigenvalueFunction_degeneratingKahlerForm
    (hκ : κ.Compatible (SmoothAlmostComplexStructure.ofComplexManifold E X))
    (hχ : χ.Invariant (SmoothAlmostComplexStructure.ofComplexManifold E X))
    (hχ0 : ∀ (x : X) (v : E), 0 ≤ χ.val x ![v, I • v]) (ht : 0 ≤ t) (x : X) :
    t ^ finrank ℂ E ≤ ∏ i, relEigenvalueFunction E κ (degeneratingKahlerForm χ κ t).val 0 x i := by
  rw [degeneratingKahlerForm_def, SmoothForm.add_toRoughForm, SmoothForm.smul_toRoughForm,
    hκ.relEigenvalueFunction_add_smul_self (φ := (0 : X → ℝ))
      (hχ.apply_I_smul_I_smul x) contMDiffAt_const]
  calc
    t ^ finrank ℂ E = ∏ _ : Fin (finrank ℂ E), t := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ ↦ ht) fun i _ ↦
      le_add_of_nonneg_left
        (hκ.relEigenvalueFunction_zero_nonneg (hχ.apply_I_smul_I_smul x) (hχ0 x) i)

/-- The volume of the background is at least `t^n` times the reference volume, using the
invariance and semipositivity of the background. -/
theorem Compatible.pow_mul_formPowIntegral_one_le_degeneratingKahlerVolume
    [NeZero (finrank ℂ E)] [CompactSpace X]
    (hκ : κ.Compatible (SmoothAlmostComplexStructure.ofComplexManifold E X))
    (hχ : χ.Invariant (SmoothAlmostComplexStructure.ofComplexManifold E X))
    (hχ0 : ∀ (x : X) (v : E), 0 ≤ χ.val x ![v, I • v]) (ht : 0 ≤ t) :
    t ^ finrank ℂ E * formPowIntegral κ 1 ≤ degeneratingKahlerVolume χ κ t := by
  let n := finrank ℂ E
  let o := complexManifoldOrientation E X
  let P := SmoothForm.wedgePow (degeneratingKahlerForm χ κ t) n
  let Q := SmoothForm.wedgePow κ n
  have hχt := hχ.degeneratingKahlerForm_invariant (t := t) hκ.invariant
  have hn : NeZero (2 * n) := ⟨Nat.mul_ne_zero (by decide) (NeZero.ne _)⟩
  have hpos : 0 ≤ SmoothForm.integralTopFormₗ o (P - t ^ n • Q) := by
    rw [SmoothForm.integralTopFormₗ_apply]
    refine integralTopForm_nonneg o fun x b hb ↦ ?_
    rw [Submodule.coe_sub, Pi.sub_apply, _root_.sub_apply,
      SmoothForm.smul_toRoughForm, Pi.smul_apply, _root_.smul_apply, smul_eq_mul]
    apply sub_nonneg.mpr
    -- Evaluate both smooth top powers on the same positively oriented basis.
    change t ^ n * Q.val x b ≤ P.val x b
    simp only [P, Q, SmoothForm.wedgePow_apply]
    rw [hκ.wedgePow_eq_prod_relEigenvalueFunction_smul (hχt.apply_I_smul_I_smul x),
      _root_.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_right
      (hκ.pow_le_prod_relEigenvalueFunction_degeneratingKahlerForm hχ hχ0 ht x)
      (by simpa only [SmoothForm.wedgePow_apply] using (hκ.wedgePow_apply_pos b hb).le)
  rw [map_sub, map_smul, smul_eq_mul] at hpos
  simpa only [degeneratingKahlerVolume_def, formPowIntegral_def, Pi.one_apply, one_smul,
    SmoothForm.integralTopFormₗ_apply, sub_nonneg] using hpos

/-- The volume of a perturbed background over a nonempty compact manifold is positive for
every positive parameter. -/
theorem Compatible.degeneratingKahlerVolume_pos
    [NeZero (finrank ℂ E)] [CompactSpace X] [Nonempty X]
    (hκ : κ.Compatible (SmoothAlmostComplexStructure.ofComplexManifold E X))
    (hχ : χ.Invariant (SmoothAlmostComplexStructure.ofComplexManifold E X))
    (hχ0 : ∀ (x : X) (v : E), 0 ≤ χ.val x ![v, I • v]) (ht : 0 < t) :
    0 < degeneratingKahlerVolume χ κ t :=
  (hκ.degeneratingKahlerForm_compatible hχ hχ0 ht).tames.formPowIntegral_one_pos

end TauCeti.SmoothTwoForm
