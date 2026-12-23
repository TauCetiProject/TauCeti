/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Analysis.Complex.Poisson.Fourier
public import TauCeti.Analysis.Fourier.AddCircle
import TauCeti.Analysis.Normed.Operator.Dense
import TauCeti.MeasureTheory.Function.LpSeminorm.Comp

/-!
# Strong continuity of Poisson dilation

Poisson dilation induces a contraction on each Bochner `Lᵖ` space for `1 ≤ p ≤ ∞`.
For complex Banach-valued functions and real scalar functions with finite `p`,
the dilates converge in `Lᵖ` to the boundary data as the radius tends to one from below.
This approximation permits estimates for regular
Poisson averages to pass to arbitrary boundary data.

The argument combines the density `TauCeti.dense_span_fourierModeLp` of vector-valued
Fourier modes, the Fourier multipliers `ρ ^ |n|`, and
`ContinuousLinearMap.continuous_apply_of_dense_span`.
The latter extends continuity from the dense span using the uniform contraction bound.

## References

* F. B. Weissler, *Logarithmic Sobolev inequalities and hypercontractive estimates on the
  circle*, J. Funct. Anal. **37** (1980), 218–234.
-/

public noncomputable section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace TauCeti

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedSpace ℝ E] [SMulCommClass ℝ 𝕜 E]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The Poisson contraction on Bochner `Lᵖ` over the probability circle, including the
identity radius and the essential-supremum exponent. -/
def poissonDilationLp (𝕜 : Type*) [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [NormedSpace ℝ E] [SMulCommClass ℝ 𝕜 E]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (ρ : Set.Icc (0 : ℝ) 1) :
    Lp E p (AddCircle.haarAddCircle (T := (1 : ℝ))) →L[𝕜]
      Lp E p (AddCircle.haarAddCircle (T := (1 : ℝ))) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ (memLp_poissonDilation ρ.property.1 ρ.property.2 (Lp.memLp f)
          (Fact.out)).toLp (poissonDilation ρ f)
      map_add' := fun f g ↦ by
        apply Lp.ext
        exact (MemLp.coeFn_toLp _).trans <| (poissonDilation_congr_ae _
          (Lp.coeFn_add f g)).trans <| by
            rw [poissonDilation_add ρ.property.1 ρ.property.2
              ((Lp.memLp f).integrable (Fact.out)) ((Lp.memLp g).integrable (Fact.out))]
            exact ((MemLp.coeFn_toLp _).add (MemLp.coeFn_toLp _)).symm.trans
              (Lp.coeFn_add _ _).symm
      map_smul' := fun c f ↦ by
        apply Lp.ext
        exact (MemLp.coeFn_toLp _).trans <| (poissonDilation_congr_ae _
          (Lp.coeFn_smul c f)).trans <| by
            have heq : poissonDilation ρ (c • (f : UnitAddCircle → E)) =
                c • poissonDilation ρ f := by
              by_cases hρ : (ρ : ℝ) = 1
              · simp [hρ]
              ext x
              simp only [poissonDilation_apply hρ, Pi.smul_apply, smul_comm _ c, integral_smul]
            rw [heq]
            exact ((MemLp.coeFn_toLp _).const_smul c).symm.trans (Lp.coeFn_smul c _).symm }
    1 fun f ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [Lp.norm_toLp, one_mul, Lp.norm_def]
      exact ENNReal.toReal_mono (Lp.memLp f).eLpNorm_ne_top
        (eLpNorm_poissonDilation_le ρ.property.1 ρ.property.2 (Lp.memLp f).aestronglyMeasurable
          (Fact.out))

/-- The Poisson operator on `Lᵖ` is represented by the dilation of its input representative. -/
theorem coeFn_poissonDilationLp (ρ : Set.Icc (0 : ℝ) 1)
    (f : Lp E p (AddCircle.haarAddCircle (T := (1 : ℝ)))) :
    poissonDilationLp 𝕜 p ρ f =ᵐ[AddCircle.haarAddCircle] poissonDilation ρ f := by
  rw [poissonDilationLp, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  exact MemLp.coeFn_toLp (memLp_poissonDilation ρ.property.1 ρ.property.2
    (Lp.memLp f) (Fact.out))

/-- The operator norm of Poisson dilation is at most one. -/
theorem norm_poissonDilationLp_le (ρ : Set.Icc (0 : ℝ) 1) :
    ‖poissonDilationLp 𝕜 (E := E) p ρ‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- The Poisson operator on `Lᵖ` has the same underlying map over every compatible
coefficient field. -/
theorem coe_poissonDilationLp_eq (𝕜' : Type*) [NontriviallyNormedField 𝕜'] [NormedSpace 𝕜' E]
    [SMulCommClass ℝ 𝕜' E] (ρ : Set.Icc (0 : ℝ) 1) :
    ⇑(poissonDilationLp 𝕜 (E := E) p ρ) = poissonDilationLp 𝕜' p ρ := by
  funext f
  exact Lp.ext ((coeFn_poissonDilationLp ρ f).trans (coeFn_poissonDilationLp ρ f).symm)

/-- At radius zero, the Poisson operator on `Lᵖ` returns the constant Haar average. -/
@[simp] theorem poissonDilationLp_zero (f : Lp E p (AddCircle.haarAddCircle (T := (1 : ℝ)))) :
    poissonDilationLp 𝕜 p 0 f =
      Lp.const p AddCircle.haarAddCircle (∫ x, f x ∂AddCircle.haarAddCircle) := by
  apply Lp.ext
  filter_upwards [coeFn_poissonDilationLp (𝕜 := 𝕜) 0 f,
    Lp.coeFn_const p AddCircle.haarAddCircle (∫ x, f x ∂AddCircle.haarAddCircle)] with x h0 hc
  rw [h0, hc, Set.Icc.coe_zero, poissonDilation_zero, Function.const_apply]

/-- At the boundary radius, the Poisson operator on `Lᵖ` is the identity. -/
@[simp] theorem poissonDilationLp_one :
    poissonDilationLp 𝕜 (E := E) p 1 = ContinuousLinearMap.id 𝕜 _ := by
  apply ContinuousLinearMap.ext
  intro f
  apply Lp.ext
  simpa only [Set.Icc.coe_one, poissonDilation_one, ContinuousLinearMap.id_apply] using
    coeFn_poissonDilationLp (𝕜 := 𝕜) (p := p) 1 f

end TauCeti

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The Fourier modes with vector coefficients are eigenvectors of the Poisson operator
on Bochner `Lᵖ`, with multiplier `ρ ^ |n|`. -/
@[simp] theorem poissonDilationLp_fourierModeLp (ρ : Set.Icc (0 : ℝ) 1) (n : ℤ) (v : E) :
    poissonDilationLp ℂ p ρ (fourierModeLp p n v) =
      (ρ.val : ℂ) ^ n.natAbs • fourierModeLp (T := (1 : ℝ)) p n v := by
  have hf : Integrable (AddCircle.fourier (T := (1 : ℝ)) n : UnitAddCircle → ℂ)
      AddCircle.haarAddCircle :=
    (AddCircle.fourier (T := (1 : ℝ)) n).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hcomp : poissonDilation ρ (fun t ↦ AddCircle.fourier n t • v) =
      fun x ↦ (ρ.val : ℂ) ^ n.natAbs • AddCircle.fourier n x • v := by
    have h := ((ContinuousLinearMap.toSpanSingleton ℂ v).restrictScalars ℝ).poissonDilation_comp
      ρ.property.1 ρ.property.2 hf
    rw [poissonDilation_fourier ρ.property.1 ρ.property.2] at h
    ext x
    simpa [Function.comp_def, mul_smul] using congrFun h x
  apply Lp.ext
  filter_upwards [coeFn_poissonDilationLp (𝕜 := ℂ) ρ (fourierModeLp p n v),
    poissonDilation_congr_ae ρ (coeFn_fourierModeLp (T := (1 : ℝ)) (p := p) n v),
    Lp.coeFn_smul ((ρ.val : ℂ) ^ n.natAbs) (fourierModeLp (T := (1 : ℝ)) p n v),
    coeFn_fourierModeLp (T := (1 : ℝ)) (p := p) n v] with x h1 h2 h3 h4
  rw [h1, h2, hcomp, h3, Pi.smul_apply, h4]

/-- Poisson dilation is strongly continuous in its radius on each finite Bochner `Lᵖ`
space with complex Banach target, including the averaging and identity endpoints. -/
theorem continuous_poissonDilationLp_apply (hp : p ≠ ∞)
    (f : Lp E p (AddCircle.haarAddCircle (T := (1 : ℝ)))) :
    Continuous (fun ρ : Set.Icc (0 : ℝ) 1 ↦ poissonDilationLp ℂ p ρ f) := by
  apply ContinuousLinearMap.continuous_apply_of_dense_span
    (dense_span_fourierModeLp (T := (1 : ℝ)) (E := E) hp) (fun ρ ↦ norm_poissonDilationLp_le ρ)
  rintro _ ⟨n, v, rfl⟩
  simp_rw [poissonDilationLp_fourierModeLp]
  exact (Complex.continuous_ofReal.comp continuous_subtypeVal).pow n.natAbs |>.smul
    continuous_const

end TauCeti

namespace MeasureTheory.MemLp

open TauCeti

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Poisson averages recover complex Banach-valued boundary data in every finite `Lᵖ`
seminorm as the radius approaches one inside the closed unit interval. -/
theorem tendsto_eLpNorm_poissonDilation_sub {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {f : UnitAddCircle → E}
    (hf : MemLp f p AddCircle.haarAddCircle) (hp : p ≠ ∞) :
    Tendsto (fun ρ : Set.Icc (0 : ℝ) 1 ↦ eLpNorm (poissonDilation ρ f - f) p
      AddCircle.haarAddCircle) (𝓝 1) (𝓝 0) := by
  have ht := (continuous_poissonDilationLp_apply hp (hf.toLp f)).continuousAt.tendsto
    (x := (1 : Set.Icc (0 : ℝ) 1))
  simp only [poissonDilationLp_one, ContinuousLinearMap.id_apply] at ht
  have h := (Lp.tendsto_Lp_iff_tendsto_eLpNorm _ f hf).1 ht
  apply h.congr'
  exact .of_forall fun ρ ↦ eLpNorm_congr_ae <|
    ((coeFn_poissonDilationLp ρ (hf.toLp f)).trans
      (poissonDilation_congr_ae _ hf.coeFn_toLp)).sub .rfl

/-- Poisson averages recover real scalar boundary data in every finite `Lᵖ` seminorm. -/
theorem tendsto_eLpNorm_poissonDilation_sub_real {f : UnitAddCircle → ℝ}
    (hf : MemLp f p AddCircle.haarAddCircle) (hp : p ≠ ∞) :
    Tendsto (fun ρ : Set.Icc (0 : ℝ) 1 ↦ eLpNorm (poissonDilation ρ f - f) p
      AddCircle.haarAddCircle) (𝓝 1) (𝓝 0) := by
  have h := (Complex.ofRealCLM.comp_memLp' hf).tendsto_eLpNorm_poissonDilation_sub hp
  apply h.congr'
  refine .of_forall fun ρ ↦ ?_
  dsimp only
  have hsub : poissonDilation ρ (Complex.ofRealCLM ∘ f) - Complex.ofRealCLM ∘ f =
      fun x ↦ Complex.ofRealLI ((poissonDilation ρ f - f) x) := by
    rw [Complex.ofRealCLM.poissonDilation_comp ρ.property.1 ρ.property.2
      (hf.integrable (Fact.out))]
    ext x
    simp
  rw [hsub, Complex.ofRealLI.eLpNorm_comp]

end MeasureTheory.MemLp
