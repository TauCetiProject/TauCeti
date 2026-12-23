/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Analysis.Complex.Poisson.Fourier
import TauCeti.Analysis.Normed.Operator.Dense
import TauCeti.Analysis.Fourier.AddCircle.VectorValued
import TauCeti.MeasureTheory.Function.LpSeminorm.Comp

/-!
# Strong continuity of Poisson dilation

Poisson dilation induces a contraction on each Bochner `Lᵖ` space for `1 ≤ p ≤ ∞`.
For complex Banach-valued functions and real scalar functions with finite `p`,
the dilates converge in `Lᵖ` to the boundary data as the radius tends to one from below.
This approximation permits estimates for regular
Poisson averages to pass to arbitrary boundary data.

The argument combines `AddCircle.span_fourier_smul_const_closure_eq_top`, the Fourier
multipliers `ρ ^ |n|`, and `ContinuousLinearMap.continuous_apply_of_dense_span`.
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
  unfold poissonDilationLp
  exact MemLp.coeFn_toLp (memLp_poissonDilation ρ.property.1 ρ.property.2
    (Lp.memLp f) (Fact.out))

/-- The operator norm of Poisson dilation is at most one. -/
theorem norm_poissonDilationLp_le (ρ : Set.Icc (0 : ℝ) 1) :
    ‖poissonDilationLp 𝕜 (E := E) p ρ‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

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
@[simp] theorem poissonDilationLp_fourier_smul (ρ : Set.Icc (0 : ℝ) 1) (n : ℤ) (v : E) :
    poissonDilationLp ℂ p ρ
      (ContinuousMap.toLp p (AddCircle.haarAddCircle (T := (1 : ℝ))) ℂ
        (AddCircle.fourier (T := (1 : ℝ)) n • ContinuousMap.const UnitAddCircle v)) =
      (ρ.val : ℂ) ^ n.natAbs •
        ContinuousMap.toLp p (AddCircle.haarAddCircle (T := (1 : ℝ))) ℂ
          (AddCircle.fourier (T := (1 : ℝ)) n • ContinuousMap.const UnitAddCircle v) := by
  let f : C(UnitAddCircle, E) :=
    AddCircle.fourier (T := (1 : ℝ)) n • ContinuousMap.const UnitAddCircle v
  have hf : Integrable (AddCircle.fourier (T := (1 : ℝ)) n : UnitAddCircle → ℂ)
      AddCircle.haarAddCircle :=
    (AddCircle.fourier (T := (1 : ℝ)) n).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have heq := ((ContinuousLinearMap.toSpanSingleton ℂ v).restrictScalars ℝ).poissonDilation_comp
    ρ.property.1 ρ.property.2 hf
  have heq' : poissonDilation ρ f = fun x ↦
      (ρ.val : ℂ) ^ n.natAbs • f x := by
    simpa only [ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.toSpanSingleton_apply,
      Function.comp_def, poissonDilation_fourier ρ.property.1 ρ.property.2, f,
      ContinuousMap.coe_smul', ContinuousMap.coe_const, Pi.smul_def', Pi.smul_apply',
      Function.const_apply, ContinuousMap.smul_apply', ContinuousMap.const_apply,
      mul_smul] using heq
  apply Lp.ext
  exact (coeFn_poissonDilationLp ρ _).trans <|
    (poissonDilation_congr_ae _ (ContinuousMap.coeFn_toLp AddCircle.haarAddCircle f)).trans <| by
      rw [heq']
      exact ((ContinuousMap.coeFn_toLp AddCircle.haarAddCircle f).const_smul _).symm.trans
        (Lp.coeFn_smul _ _).symm

/-- Poisson dilation is strongly continuous in its radius on each finite Bochner `Lᵖ`
space with complex Banach target, including the averaging and identity endpoints. -/
theorem continuous_poissonDilationLp_apply (hp : p ≠ ∞)
    (f : Lp E p (AddCircle.haarAddCircle (T := (1 : ℝ)))) :
    Continuous (fun ρ : Set.Icc (0 : ℝ) 1 ↦ poissonDilationLp ℂ p ρ f) := by
  let D : Set (Lp E p (AddCircle.haarAddCircle (T := (1 : ℝ)))) :=
    Set.range fun q : ℤ × E ↦ ContinuousMap.toLp p (AddCircle.haarAddCircle (T := (1 : ℝ))) ℂ
      (AddCircle.fourier (T := (1 : ℝ)) q.1 • ContinuousMap.const UnitAddCircle q.2)
  have hD : Dense (Submodule.span ℂ D : Set (Lp E p (AddCircle.haarAddCircle (T := (1 : ℝ))))) := by
    apply Submodule.dense_iff_topologicalClosure_eq_top.2
    have hd := ContinuousMap.toLp_denseRange E
      (AddCircle.haarAddCircle (T := (1 : ℝ))) ℂ hp
    have h := hd.topologicalClosure_map_submodule
        (AddCircle.span_fourier_smul_const_closure_eq_top (T := (1 : ℝ)) (E := E))
    simpa only [D, Submodule.map_span, ← Set.range_comp', Function.comp_def,
      ContinuousLinearMap.coe_coe] using h
  apply ContinuousLinearMap.continuous_apply_of_dense_span hD
    (fun ρ ↦ norm_poissonDilationLp_le ρ)
  rintro _ ⟨⟨n, v⟩, rfl⟩
  simp_rw [poissonDilationLp_fourier_smul]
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
  rw [Complex.ofRealCLM.poissonDilation_comp ρ.property.1 ρ.property.2
    (hf.integrable (Fact.out))]
  simp only [Pi.sub_def]
  simpa only [Function.comp_def, Complex.ofRealCLM_apply, Pi.sub_apply,
    Complex.ofRealLI_apply, Complex.ofReal_sub, Pi.sub_def]
    using (Complex.ofRealLI.eLpNorm_comp (poissonDilation ρ f - f) p
      AddCircle.haarAddCircle)

end MeasureTheory.MemLp
