/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Complex.DegeneratingKahler
public import TauCeti.Geometry.Manifold.Complex.HessianEquation
import TauCeti.Geometry.Manifold.Complex.EigenvalueFunction.Continuity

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
  times the mass `V_t⁻¹ ∫ f(λ_κ[ω_t + i ∂∂bar φ])^n κ^n`. In particular the energy depends on the
  normalization of the potential.
* `TauCeti.IsAdmissiblePair.hessianEnergy_smul`: for `f` homogeneous of degree one,
  `E_{st}^{sχ}(s φ) = s E_t^χ(φ)` for `s > 0`.
* `TauCeti.SmoothTwoForm.degeneratingKahlerVolume_self`: for `χ = κ`, `V_t = (1 + t)^n V`.

## References

* B. Guo, D. H. Phong, and F. Tong, *On L∞ estimates for complex Monge–Ampère equations*,
  Ann. of Math. 198 (2023), [arXiv:2106.02224v1](https://arxiv.org/abs/2106.02224v1),
  equation (1.9).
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

omit [FiniteDimensional ℂ E] in
/-- **Scaling the form and the potential scales the eigenvalues**: where `α` has type (1,1) and for
`s ≥ 0`, `λ_κ[s α + i ∂∂bar (s φ)] = s λ_κ[α + i ∂∂bar φ]`. -/
theorem SmoothTwoForm.Compatible.relEigenvalueFunction_smul_smul
    (hκ : κ.Compatible (SmoothAlmostComplexStructure.ofComplexManifold E X))
    {α : RoughForm 𝓘(ℝ, E) X ℝ 2} {x : X}
    (hα : ∀ u v : E, α x ![I • u, I • v] = α x ![u, v]) {s : ℝ} (hs : 0 ≤ s) :
    relEigenvalueFunction E κ (s • α) (s • φ) x = s • relEigenvalueFunction E κ α φ x := by
  have hform : ddbarHermitianForm E (s • α) (s • φ) x =
      fun u v ↦ ((s : ℂ) • ddbarSesqForm E φ hα) u v := by
    ext u v
    simp only [ddbarHermitianForm_def, twoFormHermitianForm_smul, manifoldLeviForm_smul,
      LinearMap.smul_apply, ddbarSesqForm_apply, smul_eq_mul]
    ring
  rw [relEigenvalueFunction_def, relEigenvalueFunction_def, hform,
    ← coe_twoFormSesqForm (hκ.invariant.apply_I_smul_I_smul x), ← coe_ddbarSesqForm hα]
  exact relEigenvalueVector_smul_right hs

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
    have hvol := degeneratingKahlerVolume_zero_left (κ := degeneratingKahlerForm χ κ t) (t := s)
    rwa [degeneratingKahlerVolume_def, degeneratingKahlerForm_zero_left, ← hform,
      ← degeneratingKahlerVolume_def, ← degeneratingKahlerVolume_def] at hvol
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

omit [FiniteDimensional ℂ E] in
/-- For `χ = κ`, the background is `ω_t = (1 + t) κ`. -/
theorem SmoothTwoForm.degeneratingKahlerForm_self :
    degeneratingKahlerForm κ κ t = (1 + t) • κ := by
  rw [degeneratingKahlerForm_def, add_smul, one_smul]

/-- For `χ = κ`, the volume of the background is `V_t = (1 + t)^n V`. -/
theorem SmoothTwoForm.degeneratingKahlerVolume_self :
    degeneratingKahlerVolume κ κ t = (1 + t) ^ finrank ℂ E * formPowIntegral κ 1 := by
  rw [← degeneratingKahlerVolume_zero_left, degeneratingKahlerVolume_def,
    degeneratingKahlerVolume_def, degeneratingKahlerForm_self, degeneratingKahlerForm_zero_left]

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
`κ`, for `f` continuous on `Γ` and an admissible potential `φ`,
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
  have hspec (x : X) : relEigenvalueFunction E κ β.val (φ + fun _ ↦ a) x =
      relEigenvalueFunction E κ β.val φ x := by
    rw [relEigenvalueFunction_def, relEigenvalueFunction_def]
    congr 1
    ext u v
    rw [ddbarHermitianForm_add hφ.contMDiff.contMDiffAt contMDiff_const.contMDiffAt]
    simp
  have hcont : Continuous fun x ↦ f (relEigenvalueFunction E κ β.val φ x) ^ finrank ℂ E :=
    (hf.comp_continuous (continuous_iff_continuousAt.2 fun _ ↦
      hκ.continuousAt_relEigenvalueFunction (β.isSmoothForm.of_le (by simp)) hinv
        hφ.contMDiff.contMDiffAt) hφ.mem_cone).pow _
  have hint : (fun x ↦ -(φ + fun _ ↦ a : X → ℝ) x * f (relEigenvalueFunction E κ β.val
      (φ + fun _ ↦ a) x) ^ finrank ℂ E) = fun x ↦
        -φ x * f (relEigenvalueFunction E κ β.val φ x) ^ finrank ℂ E -
          a * f (relEigenvalueFunction E κ β.val φ x) ^ finrank ℂ E := by
    funext x
    rw [hspec, Pi.add_apply]
    ring
  have hsub := formPowIntegral_sub κ
    (g := fun x ↦ -φ x * f (relEigenvalueFunction E κ β.val φ x) ^ finrank ℂ E)
    (h := fun x ↦ a * f (relEigenvalueFunction E κ β.val φ x) ^ finrank ℂ E)
    (hφ.contMDiff.continuous.neg.mul hcont) (continuous_const.mul hcont)
  rw [hessianEnergy_def, hessianEnergy_def, hint, hsub, formPowIntegral_const_mul, sub_div,
    mul_div_assoc a]

end TauCeti
