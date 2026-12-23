/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Analysis.Complex.Poisson.Fourier
public import TauCeti.Analysis.Fourier.AddCircle
import TauCeti.Analysis.Complex.Poisson.Semigroup
import TauCeti.Analysis.Fourier.Multiplier.Periodic
import TauCeti.Analysis.Normed.Operator.Dense
import TauCeti.MeasureTheory.Function.Lp.Young

/-!
# Strong continuity of Poisson dilation

Poisson dilation induces a contraction on each Bochner `Lᵖ` space for `1 ≤ p ≤ ∞`.
For functions into any real Banach space with finite `p`,
the dilates converge in `Lᵖ` to the boundary data as the radius tends to one from below.
This approximation permits estimates for regular
Poisson averages to pass to arbitrary boundary data.

The argument combines the density `TauCeti.dense_span_fourierModeLp` of vector-valued
Fourier modes, the Fourier multipliers `ρ ^ |n|`, and
`ContinuousLinearMap.continuous_apply_of_dense_span`.
The latter extends continuity from the dense span using the uniform contraction bound.
Scalar continuity transfers to real data, then to arbitrary real Banach targets using
`MeasureTheory.Lp.topologicalClosure_span_compLp_toSpanSingleton_eq_top`.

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
  have := SMulCommClass.symm ℝ 𝕜 E
  if hρ : (ρ : ℝ) = 1 then ContinuousLinearMap.id 𝕜 _ else
    have hr : ‖(ρ : ℂ)‖ < 1 :=
      (Complex.norm_of_nonneg ρ.property.1).trans_lt (lt_of_le_of_ne ρ.property.2 hρ)
    have hk : MemLp (fun t : UnitAddCircle ↦
        poissonKernel 0 (ρ : ℂ) (AddCircle.toCircle t) • ContinuousLinearMap.id 𝕜 E)
        1 AddCircle.haarAddCircle :=
      ((continuous_poissonKernel_toCircle hr).smul continuous_const).memLp_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    hk.convolutionLpL le_rfl (by simp)

/-- The Poisson operator on `Lᵖ` is represented by the dilation of its input representative. -/
theorem coeFn_poissonDilationLp (ρ : Set.Icc (0 : ℝ) 1)
    (f : Lp E p (AddCircle.haarAddCircle (T := (1 : ℝ)))) :
    poissonDilationLp 𝕜 p ρ f =ᵐ[AddCircle.haarAddCircle] poissonDilation ρ f := by
  by_cases hρ : (ρ : ℝ) = 1
  · simp [poissonDilationLp, hρ]
  · rw [poissonDilationLp, dite_eq_right hρ]
    refine (MemLp.coeFn_convolutionLpL _ _ _ f).trans (.of_forall fun x ↦ ?_)
    simp only [convolution_def, ContinuousLinearMap.id_apply, smul_apply,
      poissonDilation_apply hρ]

/-- The operator norm of Poisson dilation is at most one. -/
theorem norm_poissonDilationLp_le (ρ : Set.Icc (0 : ℝ) 1) :
    ‖poissonDilationLp 𝕜 (E := E) p ρ‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ ?_
  rw [one_mul, Lp.norm_def, Lp.norm_def,
    eLpNorm_congr_ae (coeFn_poissonDilationLp (𝕜 := 𝕜) ρ f)]
  exact ENNReal.toReal_mono (Lp.memLp f).eLpNorm_ne_top
    (eLpNorm_poissonDilation_le ρ.property.1 ρ.property.2 (Lp.memLp f).aestronglyMeasurable
      (Fact.out))

/-- The Poisson operator on `Lᵖ` has the same underlying map over every compatible
coefficient field. -/
theorem coeFn_poissonDilationLp_eq (𝕜' : Type*) [NontriviallyNormedField 𝕜'] [NormedSpace 𝕜' E]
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

/-- The Poisson operator fixes constant `Lᵖ` functions at every radius. -/
@[simp] theorem poissonDilationLp_const [CompleteSpace E] (ρ : Set.Icc (0 : ℝ) 1) (v : E) :
    poissonDilationLp 𝕜 p ρ (Lp.const p AddCircle.haarAddCircle v) =
      Lp.const p AddCircle.haarAddCircle v := by
  apply Lp.ext
  refine (coeFn_poissonDilationLp (𝕜 := 𝕜) ρ _).trans ?_
  refine (poissonDilation_congr_ae ρ (Lp.coeFn_const p AddCircle.haarAddCircle v)).trans ?_
  exact (EventuallyEq.of_eq (poissonDilation_const ρ.property.1 ρ.property.2 v)).trans
    (Lp.coeFn_const p AddCircle.haarAddCircle v).symm

/-- At the boundary radius, the Poisson operator on `Lᵖ` is the identity. -/
@[simp] theorem poissonDilationLp_one :
    poissonDilationLp 𝕜 (E := E) p 1 = ContinuousLinearMap.id 𝕜 _ := by
  apply ContinuousLinearMap.ext
  intro f
  apply Lp.ext
  simpa only [Set.Icc.coe_one, poissonDilation_one, ContinuousLinearMap.id_apply] using
    coeFn_poissonDilationLp (𝕜 := 𝕜) (p := p) 1 f

/-- Composing Poisson operators on `Lᵖ` multiplies their radii, including both endpoints. -/
@[simp] theorem poissonDilationLp_poissonDilationLp [CompleteSpace E]
    (ρ σ : Set.Icc (0 : ℝ) 1) (f : Lp E p (AddCircle.haarAddCircle (T := (1 : ℝ)))) :
    poissonDilationLp 𝕜 p ρ (poissonDilationLp 𝕜 p σ f) =
      poissonDilationLp 𝕜 p (ρ * σ) f := by
  apply Lp.ext
  refine (coeFn_poissonDilationLp (𝕜 := 𝕜) ρ _).trans ?_
  refine (poissonDilation_congr_ae ρ (coeFn_poissonDilationLp (𝕜 := 𝕜) σ f)).trans ?_
  rw [poissonDilation_poissonDilation ρ.property.1 ρ.property.2 σ.property.1 σ.property.2
    ((Lp.memLp f).integrable Fact.out), ← Set.Icc.coe_mul]
  exact (coeFn_poissonDilationLp (𝕜 := 𝕜) (ρ * σ) f).symm

end TauCeti

namespace ContinuousLinearMap

open TauCeti

/-- Poisson dilation on `Lᵖ` commutes with continuous real linear maps of Banach targets. -/
theorem poissonDilationLp_compLp {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (L : E →L[ℝ] F) (ρ : Set.Icc (0 : ℝ) 1)
    (f : Lp E p (AddCircle.haarAddCircle (T := (1 : ℝ)))) :
    poissonDilationLp ℝ p ρ (L.compLp f) = L.compLp (poissonDilationLp ℝ p ρ f) := by
  apply Lp.ext
  refine (coeFn_poissonDilationLp (𝕜 := ℝ) ρ _).trans ?_
  refine (poissonDilation_congr_ae ρ (L.coeFn_compLp f)).trans ?_
  -- The integral API uses composition; express the pointwise lambda in that form.
  change poissonDilation ρ (L ∘ f) =ᵐ[AddCircle.haarAddCircle] _
  rw [L.poissonDilation_comp ρ.property.1 ρ.property.2 ((Lp.memLp f).integrable Fact.out)]
  filter_upwards [coeFn_poissonDilationLp (𝕜 := ℝ) ρ f,
    L.coeFn_compLp (poissonDilationLp ℝ p ρ f)] with x hx hL
  exact (congrArg L hx).symm.trans hL.symm

end ContinuousLinearMap

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The Fourier modes with vector coefficients are eigenvectors of the Poisson operator
on Bochner `Lᵖ`, with multiplier `ρ ^ |n|`. -/
@[simp] theorem poissonDilationLp_fourierModeLp (ρ : Set.Icc (0 : ℝ) 1) (n : ℤ) (v : E) :
    poissonDilationLp ℂ p ρ (fourierModeLp p n v) =
      (ρ.val : ℂ) ^ n.natAbs • fourierModeLp (T := (1 : ℝ)) p n v := by
  have hcoeff (f : Lp E p (AddCircle.haarAddCircle (T := (1 : ℝ)))) (k : ℤ) :
      AddCircle.fourierCoeff (poissonDilationLp ℂ p ρ f) k =
        ((ρ.val : ℂ) ^ k.natAbs • ContinuousLinearMap.id ℂ E) (AddCircle.fourierCoeff f k) := by
    rw [AddCircle.fourierCoeff_congr_ae (coeFn_poissonDilationLp (𝕜 := ℂ) ρ f),
      fourierCoeff_poissonDilation ρ.property.1 ρ.property.2 ((Lp.memLp f).integrable Fact.out)]
    simp only [smul_apply, ContinuousLinearMap.id_apply]
  simpa only [ContinuousLinearMap.coe_coe, smul_apply, ContinuousLinearMap.id_apply, map_smul] using
    (poissonDilationLp ℂ p ρ).toLinearMap.apply_fourierModeLp_of_fourierCoeff hcoeff n v

private theorem continuous_poissonDilationLp_apply_complex (hp : p ≠ ∞)
    (f : Lp ℂ p (AddCircle.haarAddCircle (T := (1 : ℝ)))) :
    Continuous (fun ρ : Set.Icc (0 : ℝ) 1 ↦ poissonDilationLp ℂ p ρ f) := by
  apply ContinuousLinearMap.continuous_apply_of_dense_span
    (dense_span_fourierModeLp (T := (1 : ℝ)) (E := ℂ) hp)
    (fun ρ ↦ norm_poissonDilationLp_le ρ)
  rintro _ ⟨n, v, rfl⟩
  simp_rw [poissonDilationLp_fourierModeLp]
  exact (Complex.continuous_ofReal.comp continuous_subtypeVal).pow n.natAbs |>.smul
    continuous_const

end TauCeti

namespace TauCeti

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedSpace ℝ E] [SMulCommClass ℝ 𝕜 E] [CompleteSpace E]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Poisson dilation is strongly continuous in its radius on each finite Bochner `Lᵖ`
space with real Banach target, including the averaging and identity endpoints. -/
theorem continuous_poissonDilationLp_apply (hp : p ≠ ∞)
    (f : Lp E p (AddCircle.haarAddCircle (T := (1 : ℝ)))) :
    Continuous (fun ρ : Set.Icc (0 : ℝ) 1 ↦ poissonDilationLp 𝕜 p ρ f) := by
  have hreal (φ : Lp ℝ p (AddCircle.haarAddCircle (T := (1 : ℝ)))) :
      Continuous (fun ρ : Set.Icc (0 : ℝ) 1 ↦ poissonDilationLp ℝ p ρ φ) := by
    have hc := (Complex.reCLM.compLpL p AddCircle.haarAddCircle).continuous.comp
      (continuous_poissonDilationLp_apply_complex hp (Complex.ofRealCLM.compLp φ))
    have hre : Complex.reCLM.comp Complex.ofRealCLM = ContinuousLinearMap.id ℝ ℝ := by
      apply ContinuousLinearMap.ext
      intro x
      simp
    refine hc.congr fun ρ ↦ ?_
    rw [Function.comp_apply, ContinuousLinearMap.compLpL_apply,
      coeFn_poissonDilationLp_eq (𝕜 := ℂ) ℝ,
      ← Complex.reCLM.poissonDilationLp_compLp, ContinuousLinearMap.compLp_compLp,
      hre, ContinuousLinearMap.id_compLp]
  simp_rw [coeFn_poissonDilationLp_eq (𝕜 := 𝕜) ℝ]
  apply ContinuousLinearMap.continuous_apply_of_dense_span
    (Submodule.dense_iff_topologicalClosure_eq_top.mpr
      (Lp.topologicalClosure_span_compLp_toSpanSingleton_eq_top (𝕜 := ℝ) (E := E)
        (μ := AddCircle.haarAddCircle (T := (1 : ℝ))) hp))
    (fun ρ ↦ norm_poissonDilationLp_le (𝕜 := ℝ) (E := E) ρ)
  rintro _ ⟨φ, v, rfl⟩
  simp_rw [(ContinuousLinearMap.toSpanSingleton ℝ v).poissonDilationLp_compLp]
  simpa only [Function.comp_def, ContinuousLinearMap.compLpL_apply] using
    ((ContinuousLinearMap.toSpanSingleton ℝ v).compLpL p
      AddCircle.haarAddCircle).continuous.comp (hreal φ)

end TauCeti

namespace MeasureTheory.MemLp

open TauCeti

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Poisson averages recover real Banach-valued boundary data in every finite `Lᵖ`
seminorm as the radius approaches one inside the closed unit interval. -/
theorem tendsto_eLpNorm_poissonDilation_sub {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {f : UnitAddCircle → E}
    (hf : MemLp f p AddCircle.haarAddCircle) (hp : p ≠ ∞) :
    Tendsto (fun ρ : Set.Icc (0 : ℝ) 1 ↦ eLpNorm (poissonDilation ρ f - f) p
      AddCircle.haarAddCircle) (𝓝 1) (𝓝 0) := by
  have ht := (continuous_poissonDilationLp_apply (𝕜 := ℝ) hp (hf.toLp f)).continuousAt.tendsto
    (x := (1 : Set.Icc (0 : ℝ) 1))
  simp only [poissonDilationLp_one, ContinuousLinearMap.id_apply] at ht
  have h := (Lp.tendsto_Lp_iff_tendsto_eLpNorm _ f hf).1 ht
  apply h.congr'
  exact .of_forall fun ρ ↦ eLpNorm_congr_ae <|
    ((coeFn_poissonDilationLp (𝕜 := ℝ) ρ (hf.toLp f)).trans
      (poissonDilation_congr_ae _ hf.coeFn_toLp)).sub .rfl

end MeasureTheory.MemLp
