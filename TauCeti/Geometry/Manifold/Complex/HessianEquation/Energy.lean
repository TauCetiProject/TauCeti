/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Complex.DegeneratingKahler
public import TauCeti.Geometry.Manifold.Complex.HessianEquation
import TauCeti.Geometry.Manifold.Complex.EigenvalueFunction.Continuity
import TauCeti.Geometry.Manifold.Complex.HessianEquation.KahlerConstant

/-!
# The energy of a complex Hessian equation with degenerating background

Let `X` be a complex manifold of dimension `n` with a Hermitian metric `κ`, let `χ` be a real
two-form of type (1,1), and consider the backgrounds `ω_t = χ + t κ` with volumes `V_t = ∫ ω_t^n`
(`TauCeti.SmoothTwoForm.degeneratingKahlerForm`,
`TauCeti.SmoothTwoForm.degeneratingKahlerVolume`). For a symmetric function `f` of the eigenvalues,
the energy of a real function `φ` is

`E_t(φ) = V_t⁻¹ ∫ (-φ) f(λ_κ[ω_t + i ∂∂bar φ])^n κ^n`

(`TauCeti.hessianEnergy`). The eigenvalues and the volume form are those of the fixed metric `κ`;
only the background and the normalizing volume depend on `t`.

## Main results

* `TauCeti.IsNormalizedSolution.hessianEnergy_eq`: for a solution of
  `f(λ_κ[ω_t + i ∂∂bar φ]) = c e^F`, `E_t(φ) = (c^n / V_t) ∫ (-φ) e^{nF} κ^n`.
* `TauCeti.IsNormalizedSolution.hessianEnergy_nonneg`: the energy of a normalized solution is
  nonnegative for `t > 0` and `χ ≥ 0`.
* `TauCeti.hessianEnergy_add_const`: adding a constant `a` to `φ` subtracts from the energy `a`
  times the mass `V_t⁻¹ ∫ f(λ_κ[ω_t + i ∂∂bar φ])^n κ^n`, so the energy changes under a shift
  unless this mass vanishes.
* `TauCeti.IsAdmissiblePair.hessianEnergy_smul`: for `f` homogeneous of degree one,
  `E_{st}^{sχ}(s φ) = s E_t^χ(φ)` for `s > 0`.
* `TauCeti.IsNormalizedSolution.degeneratingKahlerVolume_eq_of_prod`: for the Monge–Ampère
  equation with `κ` and `χ` closed, `V_t = c^n ∫ e^{nF} κ^n`, so that
  `E_t(φ) = ∫ (-φ) e^{nF} κ^n / ∫ e^{nF} κ^n`
  (`TauCeti.IsNormalizedSolution.hessianEnergy_eq_of_prod`). For a normalized density `F` this
  is `c^n / V_t = 1 / V` with `V = ∫ κ^n`
  (`TauCeti.IsNormalizedSolution.pow_constant_div_degeneratingKahlerVolume_eq_of_prod`).

## References

* B. Guo, D. H. Phong, and F. Tong, *On L∞ estimates for complex Monge–Ampère equations*,
  Ann. of Math. 198 (2023), [arXiv:2106.02224v1](https://arxiv.org/abs/2106.02224v1),
  equation (1.9) and Lemma 5.
-/

public section

noncomputable section

open Complex Module
open scoped ContDiff Manifold TauCeti.ComplexManifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {X : Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
  {χ κ : SmoothTwoForm 𝓘(ℝ, E) X} {Γ : Set (Fin (finrank ℂ E) → ℝ)}
  {f : (Fin (finrank ℂ E) → ℝ) → ℝ} {F φ : X → ℝ} {c t : ℝ}

open SmoothTwoForm

/-- The energy `E_t(φ) = V_t⁻¹ ∫ (-φ) f(λ_κ[ω_t + i∂∂bar φ])^n κ^n` of a function `φ` for the
background `ω_t = χ + t κ` of volume `V_t = ∫ ω_t^n`. The eigenvalues are relative to `κ`, not to
`ω_t`. -/
def hessianEnergy (χ κ : SmoothTwoForm 𝓘(ℝ, E) X) (f : (Fin (finrank ℂ E) → ℝ) → ℝ) (t : ℝ)
    (φ : X → ℝ) : ℝ :=
  formPowIntegral κ (fun x ↦ -φ x *
    f (relEigenvalueFunction E κ (degeneratingKahlerForm χ κ t).val φ x) ^ finrank ℂ E) /
      degeneratingKahlerVolume χ κ t

/-- The integral formula for the energy. -/
theorem hessianEnergy_def (χ κ : SmoothTwoForm 𝓘(ℝ, E) X) (f : (Fin (finrank ℂ E) → ℝ) → ℝ)
    (t : ℝ) (φ : X → ℝ) :
    hessianEnergy χ κ f t φ = formPowIntegral κ (fun x ↦ -φ x *
      f (relEigenvalueFunction E κ (degeneratingKahlerForm χ κ t).val φ x) ^ finrank ℂ E) /
        degeneratingKahlerVolume χ κ t :=
  (rfl)

/-- The zero function has zero energy. -/
@[simp]
theorem hessianEnergy_zero : hessianEnergy χ κ f t 0 = 0 := by
  have h : (fun x : X ↦ -(0 : X → ℝ) x * f (relEigenvalueFunction E κ
      (degeneratingKahlerForm χ κ t).val 0 x) ^ finrank ℂ E) = 0 := by
    funext x
    simp
  rw [hessianEnergy_def, h, formPowIntegral_zero, zero_div]

/-- **The energy of a solution.** If `(c, φ)` is a normalized solution of
`f(λ_κ[ω_t + i∂∂bar φ]) = c e^F` for the background `ω_t = χ + t κ`, then
`E_t(φ) = (c^n / V_t) ∫ (-φ) e^{nF} κ^n`. -/
theorem IsNormalizedSolution.hessianEnergy_eq
    (hs : IsNormalizedSolution κ (degeneratingKahlerForm χ κ t).val Γ f F c φ) :
    hessianEnergy χ κ f t φ = c ^ finrank ℂ E / degeneratingKahlerVolume χ κ t *
      formPowIntegral κ (fun x ↦ -φ x * Real.exp (finrank ℂ E * F x)) := by
  rw [hessianEnergy_def, div_mul_eq_mul_div, ← formPowIntegral_const_mul]
  congr 2
  funext x
  rw [hs.equation, mul_pow, Real.exp_natCast_mul]
  ring

/-- **The energy is homogeneous of degree one.** For an admissible pair `(f, Γ)` and `s > 0`,
scaling the background `χ`, the parameter and the potential by `s` scales the energy by `s`. -/
theorem IsAdmissiblePair.hessianEnergy_smul (h : IsAdmissiblePair Γ f)
    (hκ : κ.Compatible (SmoothAlmostComplexStructure.ofComplexManifold E X))
    (hχ : χ.Invariant (SmoothAlmostComplexStructure.ofComplexManifold E X))
    (hφ : IsAdmissiblePotential κ (degeneratingKahlerForm χ κ t).val Γ φ) {s : ℝ} (hs : 0 < s) :
    hessianEnergy (s • χ) κ f (s * t) (s • φ) = s * hessianEnergy χ κ f t φ := by
  have hform : degeneratingKahlerForm (s • χ) κ (s * t) = s • degeneratingKahlerForm χ κ t := by
    rw [degeneratingKahlerForm_def, degeneratingKahlerForm_def, smul_add, smul_smul]
  have hinv := (hχ.degeneratingKahlerForm_invariant (t := t) hκ.invariant).apply_I_smul_I_smul
  have hspec (x : X) : relEigenvalueFunction E κ (s • degeneratingKahlerForm χ κ t).val (s • φ) x =
      s • relEigenvalueFunction E κ (degeneratingKahlerForm χ κ t).val φ x := by
    rw [SmoothForm.smul_toRoughForm]
    exact hκ.relEigenvalueFunction_smul_smul (hinv x) hs.le
  have hV : degeneratingKahlerVolume (s • χ) κ (s * t) =
      s ^ finrank ℂ E * degeneratingKahlerVolume χ κ t := by
    rw [degeneratingKahlerVolume_def, degeneratingKahlerVolume_def, hform, formPowIntegral_smul]
  rw [hessianEnergy_def, hessianEnergy_def, hform, hV]
  have hint : (fun x ↦ -(s • φ) x * f (relEigenvalueFunction E κ
      (s • degeneratingKahlerForm χ κ t).val (s • φ) x) ^ finrank ℂ E) = fun x ↦
        (s * s ^ finrank ℂ E) * (-φ x *
          f (relEigenvalueFunction E κ (degeneratingKahlerForm χ κ t).val φ x) ^ finrank ℂ E) := by
    funext x
    rw [hspec, h.apply_smul hs (hφ.mem_cone x), mul_pow, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hint, formPowIntegral_const_mul, mul_assoc, mul_div_assoc,
    mul_div_mul_left _ _ (pow_ne_zero _ hs.ne')]

/-- **Nonnegativity.** On a complex manifold of positive dimension with a Hermitian metric `κ` and
`χ ≥ 0` of type (1,1), the energy for `t > 0` of a function `φ ≤ 0` is nonnegative when
`f(λ_κ[ω_t + i ∂∂bar φ]) ≥ 0`. -/
theorem SmoothTwoForm.Compatible.hessianEnergy_nonneg [NeZero (finrank ℂ E)]
    (hκ : κ.Compatible (SmoothAlmostComplexStructure.ofComplexManifold E X))
    (hχ : χ.Invariant (SmoothAlmostComplexStructure.ofComplexManifold E X))
    (hχ0 : ∀ (x : X) (v : E), 0 ≤ χ.val x ![v, I • v]) (ht : 0 < t)
    (hf : ∀ x, 0 ≤ f (relEigenvalueFunction E κ (degeneratingKahlerForm χ κ t).val φ x))
    (hφ : ∀ x, φ x ≤ 0) : 0 ≤ hessianEnergy χ κ f t φ := by
  rw [hessianEnergy_def, degeneratingKahlerVolume_def]
  exact div_nonneg (hκ.tames.formPowIntegral_nonneg fun x ↦
      mul_nonneg (neg_nonneg.2 (hφ x)) (pow_nonneg (hf x) _))
    ((hκ.degeneratingKahlerForm_compatible hχ hχ0 ht).tames.formPowIntegral_nonneg
      fun _ ↦ zero_le_one)

/-- The energy of a normalized solution is nonnegative for `t > 0` and `χ ≥ 0`. -/
theorem IsNormalizedSolution.hessianEnergy_nonneg [NeZero (finrank ℂ E)]
    (hs : IsNormalizedSolution κ (degeneratingKahlerForm χ κ t).val Γ f F c φ)
    (hκ : κ.Compatible (SmoothAlmostComplexStructure.ofComplexManifold E X))
    (hχ : χ.Invariant (SmoothAlmostComplexStructure.ofComplexManifold E X))
    (hχ0 : ∀ (x : X) (v : E), 0 ≤ χ.val x ![v, I • v]) (ht : 0 < t) :
    0 ≤ hessianEnergy χ κ f t φ :=
  hκ.hessianEnergy_nonneg hχ hχ0 ht
    (fun x ↦ hs.equation x ▸ (mul_pos hs.constant_pos (Real.exp_pos _)).le) hs.nonpos

/-- **Adding a constant to the potential.** On a compact complex manifold with a Hermitian metric
`κ`, for `χ` of type (1,1), `f` continuous on `Γ` and an admissible potential `φ`,
`E_t(φ + a) = E_t(φ) - a V_t⁻¹ ∫ f(λ_κ[ω_t + i ∂∂bar φ])^n κ^n`. -/
theorem hessianEnergy_add_const [CompactSpace X] (hf : ContinuousOn f Γ)
    (hκ : κ.Compatible (SmoothAlmostComplexStructure.ofComplexManifold E X))
    (hχ : χ.Invariant (SmoothAlmostComplexStructure.ofComplexManifold E X))
    (hφ : IsAdmissiblePotential κ (degeneratingKahlerForm χ κ t).val Γ φ) (a : ℝ) :
    hessianEnergy χ κ f t (φ + fun _ ↦ a) = hessianEnergy χ κ f t φ -
      a * (formPowIntegral κ (fun x ↦ f (relEigenvalueFunction E κ
        (degeneratingKahlerForm χ κ t).val φ x) ^ finrank ℂ E) /
          degeneratingKahlerVolume χ κ t) := by
  set β := degeneratingKahlerForm χ κ t
  have hinv := (hχ.degeneratingKahlerForm_invariant (t := t) hκ.invariant).apply_I_smul_I_smul
  have hcont : Continuous fun x ↦ f (relEigenvalueFunction E κ β.val φ x) ^ finrank ℂ E :=
    (hf.comp_continuous (continuous_iff_continuousAt.2 fun _ ↦
      hκ.continuousAt_relEigenvalueFunction (β.isSmoothForm.of_le (by simp)) hinv
        hφ.contMDiff.contMDiffAt) hφ.mem_cone).pow _
  have hint : (fun x ↦ -(φ + fun _ ↦ a : X → ℝ) x * f (relEigenvalueFunction E κ β.val
      (φ + fun _ ↦ a) x) ^ finrank ℂ E) = fun x ↦
        -φ x * f (relEigenvalueFunction E κ β.val φ x) ^ finrank ℂ E -
          a * f (relEigenvalueFunction E κ β.val φ x) ^ finrank ℂ E := by
    funext x
    rw [relEigenvalueFunction_add_const κ β.val hφ.contMDiff.contMDiffAt, Pi.add_apply]
    ring
  have hsub := formPowIntegral_sub κ
    (g := fun x ↦ -φ x * f (relEigenvalueFunction E κ β.val φ x) ^ finrank ℂ E)
    (h := fun x ↦ a * f (relEigenvalueFunction E κ β.val φ x) ^ finrank ℂ E)
    (hφ.contMDiff.continuous.neg.mul hcont) (continuous_const.mul hcont)
  rw [hessianEnergy_def, hessianEnergy_def, hint, hsub, formPowIntegral_const_mul, sub_div,
    mul_div_assoc a]

/-- **The Monge–Ampère constant on degenerating backgrounds.** On a compact complex manifold
of dimension `n` with a closed Hermitian metric `κ` and a closed real (1,1)-form `χ`, let
`(c, φ)` be a normalized solution of the Monge–Ampère equation `(∏ᵢ μᵢ)^{1/n} = c e^F` for the
background `ω_t = χ + t κ`. Then `V_t = c^n ∫ e^{nF} κ^n`, where `V_t = ∫ ω_t^n`. -/
theorem IsNormalizedSolution.degeneratingKahlerVolume_eq_of_prod
    [T2Space X] [CompactSpace X]
    (hs : IsNormalizedSolution κ (degeneratingKahlerForm χ κ t).val {μ | ∀ i, 0 < μ i}
      (fun μ ↦ (∏ i, μ i) ^ (finrank ℂ E : ℝ)⁻¹) F c φ)
    (hκ : κ.Compatible (SmoothAlmostComplexStructure.ofComplexManifold E X)) (hdκ : κ.IsClosed)
    (hχ : χ.Invariant (SmoothAlmostComplexStructure.ofComplexManifold E X)) (hdχ : χ.IsClosed) :
    degeneratingKahlerVolume χ κ t =
      c ^ finrank ℂ E * formPowIntegral κ (fun x ↦ Real.exp (finrank ℂ E * F x)) := by
  have hdω : (degeneratingKahlerForm χ κ t).IsClosed := by
    rw [degeneratingKahlerForm_def]
    exact hdχ.add (hdκ.smul t)
  rw [degeneratingKahlerVolume_def,
    ← hs.pow_constant_mul_formPowIntegral_exp_eq_of_isClosed_of_prod hκ
      (hχ.degeneratingKahlerForm_invariant hκ.invariant).apply_I_smul_I_smul hdω]

/-- **The Monge–Ampère normalization on degenerating backgrounds.** In the setting of
`TauCeti.IsNormalizedSolution.degeneratingKahlerVolume_eq_of_prod`, if the density `F` is
normalized, then `c^n / V_t = 1 / V`, where `V_t = ∫ ω_t^n` and `V = ∫ κ^n`. -/
theorem IsNormalizedSolution.pow_constant_div_degeneratingKahlerVolume_eq_of_prod
    [T2Space X] [CompactSpace X]
    (hs : IsNormalizedSolution κ (degeneratingKahlerForm χ κ t).val {μ | ∀ i, 0 < μ i}
      (fun μ ↦ (∏ i, μ i) ^ (finrank ℂ E : ℝ)⁻¹) F c φ)
    (hκ : κ.Compatible (SmoothAlmostComplexStructure.ofComplexManifold E X)) (hdκ : κ.IsClosed)
    (hχ : χ.Invariant (SmoothAlmostComplexStructure.ofComplexManifold E X)) (hdχ : χ.IsClosed)
    (hF : IsNormalizedHessianDensity κ F) :
    c ^ finrank ℂ E / degeneratingKahlerVolume χ κ t = (formPowIntegral κ 1)⁻¹ := by
  rw [hs.degeneratingKahlerVolume_eq_of_prod hκ hdκ hχ hdχ,
    (isNormalizedHessianDensity_iff κ F).1 hF,
    div_mul_cancel_left₀ (pow_ne_zero _ hs.constant_pos.ne')]

/-- **The energy of a Monge–Ampère solution on a degenerating background.** In the setting of
`TauCeti.IsNormalizedSolution.degeneratingKahlerVolume_eq_of_prod`, the energy of the solution
is `E_t(φ) = ∫ (-φ) e^{nF} κ^n / ∫ e^{nF} κ^n`, independently of `χ` and `t`. -/
theorem IsNormalizedSolution.hessianEnergy_eq_of_prod [T2Space X] [CompactSpace X]
    (hs : IsNormalizedSolution κ (degeneratingKahlerForm χ κ t).val {μ | ∀ i, 0 < μ i}
      (fun μ ↦ (∏ i, μ i) ^ (finrank ℂ E : ℝ)⁻¹) F c φ)
    (hκ : κ.Compatible (SmoothAlmostComplexStructure.ofComplexManifold E X)) (hdκ : κ.IsClosed)
    (hχ : χ.Invariant (SmoothAlmostComplexStructure.ofComplexManifold E X)) (hdχ : χ.IsClosed) :
    hessianEnergy χ κ (fun μ ↦ (∏ i, μ i) ^ (finrank ℂ E : ℝ)⁻¹) t φ =
      formPowIntegral κ (fun x ↦ -φ x * Real.exp (finrank ℂ E * F x)) /
        formPowIntegral κ (fun x ↦ Real.exp (finrank ℂ E * F x)) := by
  rw [hs.hessianEnergy_eq,
    hs.degeneratingKahlerVolume_eq_of_prod hκ hdκ hχ hdχ,
    div_mul_cancel_left₀ (pow_ne_zero _ hs.constant_pos.ne'), inv_mul_eq_div]

end TauCeti
