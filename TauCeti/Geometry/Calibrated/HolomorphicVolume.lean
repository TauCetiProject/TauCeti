/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Calibrated.Basic
public import TauCeti.Geometry.Calibrated.SpecialLagrangian
public import TauCeti.Geometry.Manifold.Complex.AlmostComplexStructure
public import TauCeti.Geometry.Manifold.DifferentialForm.MapCoeff
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Basic
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Complex
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Unitary
import TauCeti.Geometry.Manifold.DifferentialForm.Closed.Basic

/-!
# Normalized holomorphic volume forms and special Lagrangian calibrations

Let `M` be a manifold with a smooth Riemannian metric `g` and a smooth almost complex structure
`J` preserving `g`, for instance a Kähler manifold. A *normalized holomorphic volume form* is a
smooth closed complex-valued `n`-form `Ω` which is complex-linear in each argument,
`Ω_x(…, J v, …) = i Ω_x(…, v, …)`, and has modulus one on every unitary frame `u` of a tangent
space: `u` is `g`-orthonormal and `g(J uᵢ, uⱼ) = 0` for all `i` and `j`
(`TauCeti.IsNormalizedHolomorphicVolumeForm`). On flat `ℂⁿ` this is `dz₁ ∧ ⋯ ∧ dzₙ`. On a
complex manifold a closed form of type `(n, 0)` is holomorphic, and when `n` is the complex
dimension the modulus condition is the pointwise form of the normalization
`ωⁿ / n! = (-1)^(n(n-1)/2) (i/2)ⁿ Ω ∧ conj Ω` for the Kähler form `ω` of `g`.

The *special Lagrangian form* of phase `θ` is the real `n`-form `Re (e^(-iθ) Ω)`
(`TauCeti.specialLagrangianForm`). It is a calibration
(`TauCeti.isCalibration_specialLagrangianForm`). It is closed because `Ω` is, and its comass is
at most one at every point. Indeed, a complex-linear form has its comass tested on unitary frames
(`ContinuousAlternatingMap.opNorm_le_iff_le_unitary`), so `‖Ω_x‖ ≤ 1`, and taking the real part
of `e^(-iθ) Ω_x` does not increase it. The submanifolds it calibrates are the special
Lagrangians of phase `θ`. Integrability of `J` and closedness of the Kähler form play no role.

## Main definitions

* `TauCeti.IsNormalizedHolomorphicVolumeForm g J Ω`: `Ω` is a normalized holomorphic volume form
  for the metric `g` and the almost complex structure `J`.
* `TauCeti.specialLagrangianForm Ω θ`: the real `n`-form `Re (e^(-iθ) Ω)`.

## Main results

* `TauCeti.IsNormalizedHolomorphicVolumeForm.opNorm_le_one`: a normalized holomorphic volume form
  has comass at most one at every point.
* `TauCeti.isCalibration_specialLagrangianForm`: the special Lagrangian forms of a normalized
  holomorphic volume form are calibrations.
* `TauCeti.specialLagrangianForm_add_pi`, `TauCeti.specialLagrangianForm_add_pi_div_two_apply`:
  shifting the phase by `π` negates the form, and by `π / 2` gives `Im (e^(-iθ) Ω)`.
* `TauCeti.isNormalizedHolomorphicVolumeForm_standardComplexVolume`: on flat `ℂⁿ`,
  `dz₁ ∧ ⋯ ∧ dzₙ` is a normalized holomorphic volume form, and
  `TauCeti.specialLagrangianForm_const_standardComplexVolume` identifies its special Lagrangian
  forms with the constant forms `TauCeti.standardSpecialLagrangianForm n θ`.

## References

* R. Harvey and H. B. Lawson, *Calibrated geometries*, Acta Math. **148** (1982), 47–157,
  Theorem III.1.10.
* R. C. McLean, *Deformations of calibrated submanifolds*, Comm. Anal. Geom. **6** (1998),
  705–747, Section 3.
-/

public section

noncomputable section

open Bundle Manifold
open scoped ContDiff Manifold

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ}

/-! ### Special Lagrangian forms -/

/-- The special Lagrangian form `Re (e^(-iθ) Ω)` of phase `θ` of a complex-valued form `Ω`. -/
def specialLagrangianForm (Ω : RoughForm I M ℂ n) (θ : ℝ) : RoughForm I M ℝ n :=
  RoughForm.mapCoeff
    (Complex.reCLM.comp (ContinuousLinearMap.mul ℝ ℂ (Complex.exp (-(θ : ℂ) * Complex.I)))) Ω

/-- Pointwise formula for `specialLagrangianForm`: `φ_θ(v) = Re (e^(-iθ) Ω(v))`. -/
@[simp]
theorem specialLagrangianForm_apply (Ω : RoughForm I M ℂ n) (θ : ℝ) (x : M)
    (v : Fin n → TangentSpace I x) :
    specialLagrangianForm Ω θ x v = (Complex.exp (-(θ : ℂ) * Complex.I) * Ω x v).re := by
  simp [specialLagrangianForm, RoughForm.mapCoeff_apply]

/-- Shifting the phase by `π` negates the special Lagrangian form: a special Lagrangian of phase
`θ` with the opposite orientation has phase `θ + π`. -/
theorem specialLagrangianForm_add_pi (Ω : RoughForm I M ℂ n) (θ : ℝ) :
    specialLagrangianForm Ω (θ + Real.pi) = -specialLagrangianForm Ω θ := by
  funext x
  ext v
  have h : Complex.exp (-((θ + Real.pi : ℝ) : ℂ) * Complex.I) =
      -Complex.exp (-(θ : ℂ) * Complex.I) := by
    rw [Complex.ofReal_add, neg_add, add_mul, Complex.exp_add, neg_mul (Real.pi : ℂ),
      Complex.exp_neg, Complex.exp_pi_mul_I]
    simp
  rw [Pi.neg_apply, neg_apply, specialLagrangianForm_apply,
    specialLagrangianForm_apply, h, neg_mul, Complex.neg_re]

/-- Shifting the phase by `π / 2` turns the real part into the imaginary part:
`Re (e^(-i(θ + π/2)) Ω) = Im (e^(-iθ) Ω)`. -/
theorem specialLagrangianForm_add_pi_div_two_apply (Ω : RoughForm I M ℂ n) (θ : ℝ) (x : M)
    (v : Fin n → TangentSpace I x) :
    specialLagrangianForm Ω (θ + Real.pi / 2) x v =
      (Complex.exp (-(θ : ℂ) * Complex.I) * Ω x v).im := by
  have h : Complex.exp (-((θ + Real.pi / 2 : ℝ) : ℂ) * Complex.I) =
      -Complex.I * Complex.exp (-(θ : ℂ) * Complex.I) := by
    rw [Complex.ofReal_add, neg_add, add_mul, Complex.exp_add, mul_comm]
    congr 1
    rw [neg_mul, Complex.exp_neg, Complex.ofReal_div, Complex.ofReal_ofNat,
      Complex.exp_pi_div_two_mul_I, Complex.inv_I]
  rw [specialLagrangianForm_apply, h, mul_assoc]
  simp

/-! ### Normalized holomorphic volume forms -/

variable [IsManifold I ∞ M]

/-- A normalized holomorphic volume form for the smooth Riemannian metric `g` and the smooth
almost complex structure `J`: a smooth closed complex-valued `n`-form `Ω`, complex-linear in each
argument (`Ω_x(…, J v, …) = i Ω_x(…, v, …)`), with `‖Ω_x u‖ = 1` for every unitary frame `u`,
that is every `g_x`-orthonormal frame with `g_x(J uᵢ, uⱼ) = 0` for all `i` and `j`. -/
def IsNormalizedHolomorphicVolumeForm
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (J : SmoothAlmostComplexStructure I M) (Ω : RoughForm I M ℂ n) : Prop :=
  IsSmoothForm I ∞ Ω ∧ mextDeriv Ω = 0 ∧
    (∀ x (v : Fin n → TangentSpace I x) (i : Fin n),
      Ω x (Function.update v i (J x (v i))) = Complex.I • Ω x v) ∧
    ∀ x (u : Fin n → TangentSpace I x),
      (∀ i j, g.inner x (u i) (u j) = if i = j then 1 else 0) →
      (∀ i j, g.inner x (J x (u i)) (u j) = 0) → ‖Ω x u‖ = 1

/-- Unfolding characterization of `IsNormalizedHolomorphicVolumeForm`. -/
theorem isNormalizedHolomorphicVolumeForm_iff
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (J : SmoothAlmostComplexStructure I M) (Ω : RoughForm I M ℂ n) :
    IsNormalizedHolomorphicVolumeForm g J Ω ↔
      IsSmoothForm I ∞ Ω ∧ mextDeriv Ω = 0 ∧
        (∀ x (v : Fin n → TangentSpace I x) (i : Fin n),
          Ω x (Function.update v i (J x (v i))) = Complex.I • Ω x v) ∧
        ∀ x (u : Fin n → TangentSpace I x),
          (∀ i j, g.inner x (u i) (u j) = if i = j then 1 else 0) →
          (∀ i j, g.inner x (J x (u i)) (u j) = 0) → ‖Ω x u‖ = 1 :=
  Iff.rfl

namespace IsNormalizedHolomorphicVolumeForm

variable {g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
  {J : SmoothAlmostComplexStructure I M} {Ω : RoughForm I M ℂ n}

/-- A normalized holomorphic volume form is smooth. -/
theorem isSmoothForm (hΩ : IsNormalizedHolomorphicVolumeForm g J Ω) : IsSmoothForm I ∞ Ω :=
  hΩ.1

/-- A normalized holomorphic volume form is closed. -/
theorem mextDeriv_eq_zero (hΩ : IsNormalizedHolomorphicVolumeForm g J Ω) : mextDeriv Ω = 0 :=
  hΩ.2.1

/-- A normalized holomorphic volume form is complex-linear in each argument. -/
theorem apply_update_eq_I_smul (hΩ : IsNormalizedHolomorphicVolumeForm g J Ω) (x : M)
    (v : Fin n → TangentSpace I x) (i : Fin n) :
    Ω x (Function.update v i (J x (v i))) = Complex.I • Ω x v :=
  hΩ.2.2.1 x v i

/-- A normalized holomorphic volume form has modulus one on unitary frames. -/
theorem norm_apply_eq_one (hΩ : IsNormalizedHolomorphicVolumeForm g J Ω) (x : M)
    (u : Fin n → TangentSpace I x) (hu : ∀ i j, g.inner x (u i) (u j) = if i = j then 1 else 0)
    (huJ : ∀ i j, g.inner x (J x (u i)) (u j) = 0) : ‖Ω x u‖ = 1 :=
  hΩ.2.2.2 x u hu huJ

/-- **A normalized holomorphic volume form has comass at most one.** With `g` installed as the
Riemannian bundle metric and `J` preserving it, `‖Ω_x‖ ≤ 1` at every point: by complex
linearity the comass is tested on unitary frames, where `Ω` has modulus one. -/
theorem opNorm_le_one (hΩ : IsNormalizedHolomorphicVolumeForm g J Ω)
    (hJ : ∀ x (u w : TangentSpace I x), g.inner x (J x u) (J x w) = g.inner x u w) (x : M) :
    letI : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩
    ‖Ω x‖ ≤ 1 := by
  let : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩
  let Jx := J.almostComplexStructureAt x
  have hJx (u w : TangentSpace I x) : g.inner x (Jx u) (Jx w) = g.inner x u w := by
    simpa only [Jx, SmoothAlmostComplexStructure.almostComplexStructureAt_apply] using hJ x u w
  have hΩx (v : Fin n → TangentSpace I x) (i : Fin n) :
      Ω x (Function.update v i (Jx (v i))) = Complex.I • Ω x v := by
    simpa only [Jx, SmoothAlmostComplexStructure.almostComplexStructureAt_apply] using
      hΩ.apply_update_eq_I_smul x v i
  refine (ContinuousAlternatingMap.opNorm_le_iff_le_unitary (J := Jx) hJx hΩx
    zero_le_one).2 fun u hu huJ ↦ ?_
  refine (hΩ.norm_apply_eq_one x u (orthonormal_iff_ite.1 hu) fun i j ↦ ?_).le
  have h := huJ i j
  rw [SmoothAlmostComplexStructure.almostComplexStructureAt_apply] at h
  exact h

end IsNormalizedHolomorphicVolumeForm

/-- **Special Lagrangian calibrations.** For a smooth almost complex structure `J` preserving the
metric `g` and a normalized holomorphic volume form `Ω`, the special Lagrangian form
`Re (e^(-iθ) Ω)` is a calibration for every phase `θ`. -/
theorem isCalibration_specialLagrangianForm
    {g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {J : SmoothAlmostComplexStructure I M} {Ω : RoughForm I M ℂ n}
    (hJ : ∀ x (u w : TangentSpace I x), g.inner x (J x u) (J x w) = g.inner x u w)
    (hΩ : IsNormalizedHolomorphicVolumeForm g J Ω) (θ : ℝ) :
    IsCalibration g (specialLagrangianForm Ω θ) := by
  refine (isCalibration_iff_opNorm_le_one g _).2
    ⟨hΩ.isSmoothForm.mapCoeff _, ?_, fun x ↦ ?_⟩
  · rw [specialLagrangianForm, mextDeriv_mapCoeff _ (hΩ.isSmoothForm.of_le (by simp)),
      hΩ.mextDeriv_eq_zero, RoughForm.mapCoeff_zero]
  · let : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩
    refine (specialLagrangianForm Ω θ x).opNorm_le_bound zero_le_one fun v ↦ ?_
    rw [Real.norm_eq_abs, specialLagrangianForm_apply, one_mul]
    calc |(Complex.exp (-(θ : ℂ) * Complex.I) * Ω x v).re|
        ≤ ‖Complex.exp (-(θ : ℂ) * Complex.I) * Ω x v‖ := Complex.abs_re_le_norm _
      _ = ‖Ω x v‖ := by
        rw [norm_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I, one_mul]
      _ ≤ ‖Ω x‖ * ∏ i, ‖v i‖ := (Ω x).le_opNorm v
      _ ≤ ∏ i, ‖v i‖ := mul_le_of_le_one_left (by positivity) (hΩ.opNorm_le_one hJ x)

/-! ### Flat complex space -/

section Flat

variable (n : ℕ)

/-- **`dz₁ ∧ ⋯ ∧ dzₙ` is a normalized holomorphic volume form on flat `ℂⁿ`**: the constant form
`standardComplexVolume n`, for any smooth metric equal to the Euclidean inner product at every
point and the almost complex structure of multiplication by `i`. -/
theorem isNormalizedHolomorphicVolumeForm_standardComplexVolume
    {g : ContMDiffRiemannianMetric 𝓘(ℝ, EuclideanSpace ℂ (Fin n)) ∞ (EuclideanSpace ℂ (Fin n))
      (fun x : EuclideanSpace ℂ (Fin n) ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℂ (Fin n)) x)}
    (hg : ∀ x (u w : EuclideanSpace ℂ (Fin n)), g.inner x u w = inner ℝ u w) :
    IsNormalizedHolomorphicVolumeForm g
      (SmoothAlmostComplexStructure.ofComplexManifold (EuclideanSpace ℂ (Fin n))
        (EuclideanSpace ℂ (Fin n)))
      (SmoothForm.const (standardComplexVolume n)).val := by
  refine ⟨(SmoothForm.const _).isSmoothForm,
    (SmoothForm.isClosed_def _).1 (SmoothForm.isClosed_const _), fun x v i ↦ ?_,
    fun x u hu huJ ↦ ?_⟩
  · erw [SmoothAlmostComplexStructure.ofComplexManifold_apply]
    simp only [SmoothForm.const_apply, NormedSpace.fromTangentSpace_apply (𝕜 := ℝ), smul_eq_mul]
    exact (standardComplexVolume_update_smul n v i Complex.I (v i)).trans
      (congrArg (fun w ↦ Complex.I * standardComplexVolume n w) (Function.update_eq_self i v))
  · let u' : Fin n → EuclideanSpace ℂ (Fin n) := u
    have hu' : Orthonormal ℝ u' := orthonormal_iff_ite.2 fun i j ↦ (hg x _ _).symm.trans (hu i j)
    have huc : Orthonormal ℂ u' := hu'.complex_iff_forall_real_inner_I_smul_eq_zero.2 fun i j ↦ by
      have h := huJ i j
      erw [SmoothAlmostComplexStructure.ofComplexManifold_apply, hg] at h
      exact h
    simpa [SmoothForm.const_apply, NormedSpace.fromTangentSpace_apply (𝕜 := ℝ)] using
      (norm_standardComplexVolume_apply_eq_one_iff_orthonormal_complex n
        fun i ↦ (hu'.1 i).le).2 huc

/-- On flat `ℂⁿ` the special Lagrangian forms of `dz₁ ∧ ⋯ ∧ dzₙ` are the constant forms
`standardSpecialLagrangianForm n θ`. -/
theorem specialLagrangianForm_const_standardComplexVolume (θ : ℝ) :
    specialLagrangianForm (SmoothForm.const (standardComplexVolume n)).val θ =
      (SmoothForm.const (standardSpecialLagrangianForm n θ)).val := by
  funext x
  ext v
  simp [SmoothForm.const_apply, standardSpecialLagrangianForm_apply]

end Flat

end TauCeti
