/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.RademacherSum.Maximal
public import TauCeti.Probability.Martingale.MaximalInequality.Lp
import TauCeti.MeasureTheory.Function.StronglyMeasurable.PartialSups
import TauCeti.MeasureTheory.Function.StronglyMeasurable.Pi

/-!
# The Rademacher maximal function of a discrete path

For a sequence of functions `f : ℕ → Ω → E` and a horizon `N`, the Rademacher maximal function
`R_N f (ω) = TauCeti.rademacherMaximalNorm 𝕜 (f₀(ω), …, f_N(ω))`
is the largest quadratic Rademacher average `(𝔼_ε ‖∑ j ≤ N, εⱼ aⱼ fⱼ(ω)‖²)^(1/2)` over scalar
coefficients with `∑ j, ‖aⱼ‖² ≤ 1`. It was introduced by Hytönen, McIntosh and Portal and studied
further by Kemppainen. A Banach space has the Rademacher maximal function (RMF) property when this
function is bounded on `Lᵖ` martingales, `‖sup_N R_N f‖_p ≤ C sup_N ‖f_N‖_p`, that is, when Doob's
maximal inequality continues to hold with `R_N f` in place of the running maximum
`f_N★ = max_(j ≤ N) ‖fⱼ‖`.

This file records the measure-theoretic facts used in the theory of the Rademacher maximal
function property. The function `R_N f` is strongly measurable whenever `f₀, …, f_N` are, so it is
strongly adapted to any filtration to which `f` is. It is monotone in the horizon and dominates the
running maximum, pointwise and hence in every `eLpNorm`. In an inner product space it equals the
running maximum, so Doob's maximal inequality bounds its `Lᵖ` norm by `p / (p - 1)` times that of
the terminal value of a martingale with values in a complete inner product space on a finite
measure space, for `1 < p < ∞`.

## Main declarations

* `TauCeti.rademacherMaximalFunction`: the Rademacher maximal function `R_N f`.
* `TauCeti.rademacherMaximalFunction_monotone`: `R_N f` increases with the horizon `N`.
* `TauCeti.partialSups_norm_le_rademacherMaximalFunction` and
  `TauCeti.eLpNorm_partialSups_norm_le_eLpNorm_rademacherMaximalFunction`: domination of the
  running maximum.
* `TauCeti.rademacherMaximalFunction_eq_partialSups_norm`: in an inner product space `R_N f` is
  the running maximum.
* `TauCeti.stronglyMeasurable_rademacherMaximalFunction`,
  `TauCeti.aestronglyMeasurable_rademacherMaximalFunction` and
  `MeasureTheory.StronglyAdapted.rademacherMaximalFunction`: measurability.
* `TauCeti.memLp_rademacherMaximalFunction`: the Rademacher maximal function of a path in `Lᵖ` is
  in `Lᵖ`.
* `MeasureTheory.Martingale.eLpNorm_rademacherMaximalFunction_le`: Doob's inequality for the
  Rademacher maximal function of a martingale with values in a complete inner product space on a
  finite measure space.

## References

* T. Hytönen, A. McIntosh and P. Portal, *Kato's square root problem in Banach spaces*,
  J. Funct. Anal. 254 (2008), 675–726.
* M. Kemppainen, *On the Rademacher maximal function*, Studia Math. 203 (2011), 1–31.
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*, Springer, 2016,
  §3.6.b.
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace TauCeti

variable {Ω : Type*}

section NormedSpace

variable {𝕜 E : Type*} [NormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

variable (𝕜) in
/-- The Rademacher maximal function `R_N f (ω)` of the path `f₀(ω), …, f_N(ω)`: the Rademacher
maximal norm of the family `(f j ω)` indexed by `j ≤ N`. -/
def rademacherMaximalFunction (f : ℕ → Ω → E) (N : ℕ) (ω : Ω) : ℝ :=
  rademacherMaximalNorm 𝕜 fun j : Fin (N + 1) ↦ f j ω

variable (𝕜) in
/-- The Rademacher maximal function is the Rademacher maximal norm of the path up to time `N`. -/
theorem rademacherMaximalFunction_def (f : ℕ → Ω → E) (N : ℕ) (ω : Ω) :
    rademacherMaximalFunction 𝕜 f N ω = rademacherMaximalNorm 𝕜 fun j : Fin (N + 1) ↦ f j ω :=
  (rfl)

/-- The Rademacher maximal function is nonnegative. -/
theorem rademacherMaximalFunction_nonneg (f : ℕ → Ω → E) (N : ℕ) (ω : Ω) :
    0 ≤ rademacherMaximalFunction 𝕜 f N ω :=
  rademacherMaximalNorm_nonneg _

/-- Every value of the path up to time `N` has norm at most the Rademacher maximal function. -/
theorem norm_le_rademacherMaximalFunction (f : ℕ → Ω → E) {j N : ℕ} (hj : j ≤ N) (ω : Ω) :
    ‖f j ω‖ ≤ rademacherMaximalFunction 𝕜 f N ω :=
  norm_le_rademacherMaximalNorm (fun i : Fin (N + 1) ↦ f i ω) ⟨j, Nat.lt_succ_of_le hj⟩

/-- The Rademacher maximal function increases with the horizon. -/
theorem rademacherMaximalFunction_monotone (f : ℕ → Ω → E) (ω : Ω) :
    Monotone fun N ↦ rademacherMaximalFunction 𝕜 f N ω := fun _ _ hMN ↦
  rademacherMaximalNorm_comp_le (Fin.castLE_injective (Nat.succ_le_succ hMN))
    (fun j : Fin (_ + 1) ↦ f j ω)

/-- The running maximum `max_(j ≤ N) ‖fⱼ‖` is at most the Rademacher maximal function. -/
theorem partialSups_norm_le_rademacherMaximalFunction (f : ℕ → Ω → E) (N : ℕ) :
    partialSups (fun j ω ↦ ‖f j ω‖) N ≤ rademacherMaximalFunction 𝕜 f N :=
  partialSups_le _ _ _ fun _ hj ω ↦ norm_le_rademacherMaximalFunction f hj ω

/-- The `eLpNorm` of the running maximum is at most that of the Rademacher maximal function. -/
theorem eLpNorm_partialSups_norm_le_eLpNorm_rademacherMaximalFunction [MeasurableSpace Ω]
    {μ : Measure Ω} {f : ℕ → Ω → E} {N : ℕ} (hf : ∀ j ≤ N, AEStronglyMeasurable (f j) μ)
    (p : ℝ≥0∞) :
    eLpNorm (partialSups (fun j ω ↦ ‖f j ω‖) N) p μ ≤
      eLpNorm (rademacherMaximalFunction 𝕜 f N) p μ := by
  refine eLpNorm_mono_real (aestronglyMeasurable_partialSups fun j hj ↦ (hf j hj).norm)
    fun ω ↦ ?_
  have h0 : 0 ≤ partialSups (fun j ω ↦ ‖f j ω‖) N ω :=
    (norm_nonneg _).trans (le_partialSups_of_le (fun j ω ↦ ‖f j ω‖) (Nat.zero_le N) ω)
  rw [Real.norm_of_nonneg h0]
  exact partialSups_norm_le_rademacherMaximalFunction f N ω

end NormedSpace

/-- In an inner product space the Rademacher maximal function is the running maximum
`max_(j ≤ N) ‖fⱼ‖`. -/
theorem rademacherMaximalFunction_eq_partialSups_norm {𝕜 H : Type*} [RCLike 𝕜]
    [SeminormedAddCommGroup H] [InnerProductSpace 𝕜 H] (f : ℕ → Ω → H) (N : ℕ) :
    rademacherMaximalFunction 𝕜 f N = partialSups (fun j ω ↦ ‖f j ω‖) N := by
  refine le_antisymm (fun ω ↦ ?_) (partialSups_norm_le_rademacherMaximalFunction f N)
  rw [rademacherMaximalFunction_def, rademacherMaximalNorm_eq_iSup_norm]
  have hle (j : Fin (N + 1)) : ‖f j ω‖ ≤ partialSups (fun j ω ↦ ‖f j ω‖) N ω :=
    le_partialSups_of_le (fun j ω ↦ ‖f j ω‖) (Nat.le_of_lt_succ j.isLt) ω
  exact Real.iSup_le hle ((norm_nonneg _).trans (hle 0))

section Measurability

variable {m : MeasurableSpace Ω} {μ : Measure Ω}

section SeminormedAddCommGroup

variable {𝕜 E : Type*} [NormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  {f : ℕ → Ω → E} {N : ℕ}

/-- The Rademacher maximal function of strongly measurable functions is strongly measurable. -/
theorem stronglyMeasurable_rademacherMaximalFunction
    (hf : ∀ j ≤ N, StronglyMeasurable (f j)) :
    StronglyMeasurable (rademacherMaximalFunction 𝕜 f N) :=
  (continuous_rademacherMaximalNorm 𝕜).comp_stronglyMeasurable <|
    StronglyMeasurable.of_eval fun j ↦ hf j (Nat.le_of_lt_succ j.isLt)

/-- The Rademacher maximal function of a.e. strongly measurable functions is a.e. strongly
measurable. -/
theorem aestronglyMeasurable_rademacherMaximalFunction
    (hf : ∀ j ≤ N, AEStronglyMeasurable (f j) μ) :
    AEStronglyMeasurable (rademacherMaximalFunction 𝕜 f N) μ :=
  (continuous_rademacherMaximalNorm 𝕜).comp_aestronglyMeasurable <|
    AEStronglyMeasurable.of_eval fun j ↦ hf j (Nat.le_of_lt_succ j.isLt)

end SeminormedAddCommGroup

/-- The Rademacher maximal function of a path in `Lᵖ` is in `Lᵖ`. -/
theorem memLp_rademacherMaximalFunction {𝕜 E : Type*} [NormedField 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] {f : ℕ → Ω → E} {N : ℕ} {p : ℝ≥0∞} (hf : ∀ j ≤ N, MemLp (f j) p μ) :
    MemLp (rademacherMaximalFunction 𝕜 f N) p μ := by
  have hsum : MemLp (fun ω ↦ ∑ j : Fin (N + 1), ‖f j ω‖) p μ :=
    memLp_finsetSum _ fun j _ ↦ (hf j (Nat.le_of_lt_succ j.isLt)).norm
  refine hsum.of_le (aestronglyMeasurable_rademacherMaximalFunction fun j hj ↦
    (hf j hj).aestronglyMeasurable) (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (rademacherMaximalFunction_nonneg f N ω),
    Real.norm_of_nonneg (Finset.sum_nonneg fun j _ ↦ norm_nonneg _)]
  exact rademacherMaximalNorm_le_sum_norm _

end Measurability

end TauCeti

namespace MeasureTheory

open TauCeti

variable {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω}

/-- The Rademacher maximal function of a strongly adapted sequence is strongly adapted. -/
theorem StronglyAdapted.rademacherMaximalFunction {𝕜 E : Type*} [NormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] {f : ℕ → Ω → E} {ℱ : Filtration ℕ m}
    (hf : StronglyAdapted ℱ f) : StronglyAdapted ℱ (TauCeti.rademacherMaximalFunction 𝕜 f) :=
  fun _ ↦ stronglyMeasurable_rademacherMaximalFunction fun j hj ↦ (hf j).mono (ℱ.mono hj)

/-- **Doob's inequality for the Rademacher maximal function in an inner product space.** For a
martingale with values in a complete inner product space on a finite measure space and
`1 < p < ∞`, the `Lᵖ` norm of the Rademacher maximal function up to time `N` is at most
`p / (p - 1)` times the `Lᵖ` norm of the value at time `N`. -/
theorem Martingale.eLpNorm_rademacherMaximalFunction_le {𝕜 H : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [NormedSpace ℝ H] [CompleteSpace H]
    [IsFiniteMeasure μ] {ℱ : Filtration ℕ m}
    {f : ℕ → Ω → H} (hf : Martingale f ℱ μ) (N : ℕ) {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ∞) :
    eLpNorm (TauCeti.rademacherMaximalFunction 𝕜 f N) p μ ≤ p / (p - 1) * eLpNorm (f N) p μ := by
  rw [rademacherMaximalFunction_eq_partialSups_norm]
  exact hf.eLpNorm_partialSups_norm_le N hp hp_top

end MeasureTheory
