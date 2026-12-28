/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.ConditionalExpectation.Relative
import TauCeti.Topology.Instances.RealVectorSpace

/-!
# Relative conditional expectation on Bochner Lᵖ

Relative conditional expectation defines a contractive projection on Bochner Lᵖ whenever
the conditioning measure is sigma-finite and `1 ≤ p ≤ ∞`. Unlike conditional expectation
defined only on integrable functions, this operator also applies to nonintegrable Lᵖ functions
on infinite measure spaces. Its tower laws allow successive conditional differences to be
treated as continuous linear projections.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §§2.6 and 3.1.
-/

public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace TauCeti

variable {Ω E : Type*} {m m₀ : MeasurableSpace Ω} {μ : Measure Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  (𝕜 : Type*) [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 E]
  (p : ℝ≥0∞) [Fact (1 ≤ p)] (hm : m ≤ m₀) [SigmaFinite (μ.trim hm)]

/-- Relative conditional expectation as a contractive continuous linear operator on Lᵖ.
It is characterized by `isRelativeCondExp_relativeCondExpLpCLM`. -/
def relativeCondExpLpCLM : Lp E p μ →L[𝕜] Lp E p μ := by
  have := (ContinuousConstSMul.smulCommClass_real 𝕜 E).symm
  let g (f : Lp E p μ) := ((Lp.memLp f).sigmaIntegrable hm Fact.out).exists_isRelativeCondExp hm
  let T (f : Lp E p μ) := ((g f).choose_spec.memLp Fact.out (Lp.memLp f)).toLp (g f).choose
  have hT (f : Lp E p μ) : IsRelativeCondExp hm μ f (T f) :=
    (g f).choose_spec.congr_right (MemLp.coeFn_toLp _).symm
  have hσ (f : Lp E p μ) := (Lp.memLp f).sigmaIntegrable hm Fact.out
  exact LinearMap.mkContinuous
    { toFun := T
      map_add' f g := by
        apply Lp.ext
        exact ((hT (f + g)).congr_left (Lp.coeFn_add f g)).ae_eq
          (((hT f).add (hT g) (hσ f) (hσ g)).congr_right (Lp.coeFn_add _ _).symm)
          ((hσ f).add (hσ g))
      map_smul' c f := by
        apply Lp.ext
        exact ((hT (c • f)).congr_left (Lp.coeFn_smul c f)).ae_eq
          (((hT f).smul c).congr_right (Lp.coeFn_smul c _).symm) ((hσ f).smul c) }
    1 fun f ↦ by
      simp only [one_mul, Lp.norm_def]
      exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f) ((hT f).eLpNorm_le Fact.out)

variable {𝕜 p}

/-- The Lᵖ operator is represented by a relative conditional expectation of its input. -/
theorem isRelativeCondExp_relativeCondExpLpCLM (f : Lp E p μ) :
    IsRelativeCondExp hm μ f (relativeCondExpLpCLM 𝕜 p hm f) := by
  let h := ((Lp.memLp f).sigmaIntegrable hm Fact.out).exists_isRelativeCondExp hm
  exact h.choose_spec.congr_right
    (MemLp.coeFn_toLp (h.choose_spec.memLp Fact.out (Lp.memLp f))).symm

/-- Every relative conditional expectation of an Lᵖ class represents the operator's value. -/
theorem relativeCondExpLpCLM_ae_eq {f : Lp E p μ} {g : Ω → E}
    (hg : IsRelativeCondExp hm μ f g) : relativeCondExpLpCLM 𝕜 p hm f =ᵐ[μ] g :=
  (isRelativeCondExp_relativeCondExpLpCLM (𝕜 := 𝕜) hm f).ae_eq hg
    ((Lp.memLp f).sigmaIntegrable hm Fact.out)

/-- The fixed points of relative conditional expectation are exactly the classes
measurable at the conditioning level. -/
@[simp]
theorem relativeCondExpLpCLM_eq_self_iff {f : Lp E p μ} :
    relativeCondExpLpCLM 𝕜 p hm f = f ↔ AEStronglyMeasurable[m] f μ := by
  constructor
  · intro h
    rw [← h]
    exact (isRelativeCondExp_relativeCondExpLpCLM (𝕜 := 𝕜) hm f).aestronglyMeasurable
  · intro hf
    exact Lp.ext (relativeCondExpLpCLM_ae_eq hm
      (((Lp.memLp f).sigmaIntegrable hm Fact.out).isRelativeCondExp_self hf))

/-- The only relative conditional expectation in `Lᵖ` of a class measurable at the conditioning
level is the class itself. -/
theorem IsRelativeCondExp.eq_of_aestronglyMeasurable {hm : m ≤ m₀} [SigmaFinite (μ.trim hm)]
    {f g : Lp E p μ} (h : IsRelativeCondExp hm μ f g) (hf : AEStronglyMeasurable[m] f μ) :
    g = f :=
  Lp.ext <| h.ae_eq (((Lp.memLp f).sigmaIntegrable hm Fact.out).isRelativeCondExp_self hf)
    ((Lp.memLp f).sigmaIntegrable hm Fact.out)

/-- Relative conditional expectation has operator norm at most one. -/
theorem norm_relativeCondExpLpCLM_le :
    ‖(relativeCondExpLpCLM 𝕜 p hm : Lp E p μ →L[𝕜] Lp E p μ)‖ ≤ 1 := by
  unfold relativeCondExpLpCLM
  exact LinearMap.mkContinuous_norm_le _ zero_le_one _

variable {m₁ : MeasurableSpace Ω} (hm₁ : m₁ ≤ m₀) [SigmaFinite (μ.trim hm₁)]

/-- Conditioning first on a finer level and then on a coarser one gives the coarser
relative conditional expectation. -/
theorem relativeCondExpLpCLM_comp_of_le (h : m₁ ≤ m) :
    (relativeCondExpLpCLM 𝕜 p hm₁ : Lp E p μ →L[𝕜] Lp E p μ).comp
      (relativeCondExpLpCLM 𝕜 p hm) = relativeCondExpLpCLM 𝕜 p hm₁ := by
  apply ContinuousLinearMap.ext
  intro f
  apply Lp.ext
  exact ((isRelativeCondExp_relativeCondExpLpCLM (𝕜 := 𝕜) hm f).trans
    (isRelativeCondExp_relativeCondExpLpCLM (𝕜 := 𝕜) hm₁ _) h).ae_eq
    (isRelativeCondExp_relativeCondExpLpCLM (𝕜 := 𝕜) hm₁ f)
    ((Lp.memLp f).sigmaIntegrable hm₁ Fact.out)

/-- Conditioning a coarser relative conditional expectation on a finer level fixes it. -/
theorem relativeCondExpLpCLM_comp_of_ge (h : m₁ ≤ m) :
    (relativeCondExpLpCLM 𝕜 p hm : Lp E p μ →L[𝕜] Lp E p μ).comp
      (relativeCondExpLpCLM 𝕜 p hm₁) = relativeCondExpLpCLM 𝕜 p hm₁ := by
  apply ContinuousLinearMap.ext
  intro f
  exact (relativeCondExpLpCLM_eq_self_iff (𝕜 := 𝕜) hm).mpr
    ((isRelativeCondExp_relativeCondExpLpCLM (𝕜 := 𝕜) hm₁ f).aestronglyMeasurable.mono h)

end TauCeti
