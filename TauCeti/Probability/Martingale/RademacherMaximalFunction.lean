/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.RademacherSum.Maximal
public import TauCeti.Probability.Martingale.MaximalInequality.Lp
import TauCeti.Data.ENNReal.Mul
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
measure space, for `1 < p < ∞`. If two paths are within `δ` of each other in `Lᵖ` up to time `N`,
then the `Lᵖ` norm of the Rademacher maximal function of the first exceeds that of the second by
at most `(N + 1) δ`. Consequently a bound `‖R_N g‖_p ≤ C ‖g N‖_p` that holds for paths `g`
approximating `f` arbitrarily well in `Lᵖ` up to time `N` holds for `f` itself.

The predicate `TauCeti.RMFBound 𝕜 X p C` records the RMF property of `X` with exponent `p` and
constant `C`, tested on martingales on finite probability spaces. For a positive exponent its
constant is at least `1` on a nontrivial space, and for `1 < p` complete inner product spaces
satisfy it with Doob's constant `p / (p - 1)`. The extension to general filtrations, to all
horizons and to two-sided paths is in
`TauCeti.Probability.Martingale.RademacherMaximalFunction.OnCover`.

## Main declarations

* `TauCeti.rademacherMaximalFunction`: the Rademacher maximal function `R_N f`.
* `TauCeti.rademacherMaximalFunction_congr`: `R_N f (ω)` depends only on `f₀(ω), …, f_N(ω)`.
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
* `TauCeti.eLpNorm_rademacherMaximalFunction_le_add`: perturbing the path by at most `δ` in `Lᵖ`
  up to the horizon `N` raises the `Lᵖ` norm of its Rademacher maximal function by at most
  `(N + 1) δ`.
* `TauCeti.eLpNorm_rademacherMaximalFunction_le_of_forall_approx`: a bound on the Rademacher
  maximal function by the terminal value passes to `Lᵖ` limits of paths.
* `MeasureTheory.Martingale.eLpNorm_rademacherMaximalFunction_le`: Doob's inequality for the
  Rademacher maximal function of a martingale with values in a complete inner product space on a
  finite measure space.
* `TauCeti.RMFBound`: the RMF property with exponent `p` and constant `C`.
* `TauCeti.RMFBound.one_le`, `TauCeti.rmfBound_of_innerProductSpace`: for a positive exponent
  the constant is at least `1`, and complete inner product spaces have the RMF property with
  constant `p / (p - 1)` for `1 < p`.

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
open scoped ENNReal NNReal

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

/-- The Rademacher maximal function of a path at `ω` depends only on the values of the path at
`ω` up to time `N`: paths agreeing there, possibly at points of different spaces, have the same
Rademacher maximal function. -/
theorem rademacherMaximalFunction_congr {Ω' : Type*} {f : ℕ → Ω → E} {g : ℕ → Ω' → E} {N : ℕ}
    {ω : Ω} {ω' : Ω'} (h : ∀ j ≤ N, f j ω = g j ω') :
    rademacherMaximalFunction 𝕜 f N ω = rademacherMaximalFunction 𝕜 g N ω' :=
  congrArg (rademacherMaximalNorm 𝕜) (funext fun j ↦ h j (Nat.le_of_lt_succ j.isLt))

/-- Every value of the path up to time `N` has norm at most the Rademacher maximal function. -/
theorem norm_le_rademacherMaximalFunction (f : ℕ → Ω → E) {j N : ℕ} (hj : j ≤ N) (ω : Ω) :
    ‖f j ω‖ ≤ rademacherMaximalFunction 𝕜 f N ω :=
  norm_le_rademacherMaximalNorm (fun i : Fin (N + 1) ↦ f i ω) ⟨j, Nat.lt_succ_of_le hj⟩

/-- The Rademacher maximal function increases with the horizon. -/
theorem rademacherMaximalFunction_monotone (f : ℕ → Ω → E) (ω : Ω) :
    Monotone fun N ↦ rademacherMaximalFunction 𝕜 f N ω := fun _ _ hMN ↦
  (Fin.castLE_injective (Nat.succ_le_succ hMN)).rademacherMaximalNorm_comp_le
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

/-- If two paths are within `δ` of each other in `Lᵖ` up to time `N`, `1 ≤ p`, then the `Lᵖ`
norm of the Rademacher maximal function of the first is at most that of the second plus
`(N + 1) δ`. -/
theorem eLpNorm_rademacherMaximalFunction_le_add {𝕜 E : Type*} [NormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] {f g : ℕ → Ω → E} {N : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hf : ∀ j ≤ N, AEStronglyMeasurable (f j) μ) (hg : ∀ j ≤ N, AEStronglyMeasurable (g j) μ)
    {δ : ℝ≥0∞} (hfg : ∀ j ≤ N, eLpNorm (f j - g j) p μ ≤ δ) :
    eLpNorm (rademacherMaximalFunction 𝕜 f N) p μ ≤
      eLpNorm (rademacherMaximalFunction 𝕜 g N) p μ + (N + 1) * δ := by
  -- Pointwise, `R f ≤ R g + R (f - g) ≤ R g + ∑ j ≤ N, ‖f j - g j‖`.
  have hpt (ω : Ω) : rademacherMaximalFunction 𝕜 f N ω ≤
      rademacherMaximalFunction 𝕜 g N ω + ∑ j : Fin (N + 1), ‖(f j - g j) ω‖ := by
    have h := rademacherMaximalNorm_add_le (𝕜 := 𝕜) (fun j : Fin (N + 1) ↦ g j ω)
      (fun j : Fin (N + 1) ↦ f j ω - g j ω)
    -- The sum of the two families is `j ↦ f j ω`.
    simp only [Pi.add_def, add_sub_cancel] at h
    exact h.trans (add_le_add le_rfl (rademacherMaximalNorm_le_sum_norm _))
  calc eLpNorm (rademacherMaximalFunction 𝕜 f N) p μ
      ≤ eLpNorm (rademacherMaximalFunction 𝕜 g N +
          ∑ j : Fin (N + 1), fun ω ↦ ‖(f j - g j) ω‖) p μ := by
        refine eLpNorm_mono_real (aestronglyMeasurable_rademacherMaximalFunction hf) fun ω ↦ ?_
        rw [Real.norm_of_nonneg (rademacherMaximalFunction_nonneg f N ω)]
        simpa [Finset.sum_apply] using hpt ω
    _ ≤ eLpNorm (rademacherMaximalFunction 𝕜 g N) p μ +
          ∑ j : Fin (N + 1), eLpNorm (fun ω ↦ ‖(f j - g j) ω‖) p μ :=
        (eLpNorm_add_le hp).trans (add_le_add le_rfl (eLpNorm_sum_le hp))
    _ ≤ eLpNorm (rademacherMaximalFunction 𝕜 g N) p μ + ∑ _j : Fin (N + 1), δ := by
        gcongr with j
        have hj := Nat.le_of_lt_succ j.isLt
        have hd := (hf j hj).sub (hg j hj)
        exact (eLpNorm_congr_eNorm_ae hd.norm hd (.of_forall fun _ ↦ eNorm_norm _)).trans_le
          (hfg j hj)
    _ = eLpNorm (rademacherMaximalFunction 𝕜 g N) p μ + (N + 1) * δ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring

/-- **Rademacher maximal bounds pass to `Lᵖ` limits of paths.** Let `1 ≤ p`. If for every `δ > 0`
some path `g` lies within `δ` of the path `f` in `Lᵖ` up to time `N` and satisfies
`‖R_N g‖_p ≤ C ‖g N‖_p`, then `‖R_N f‖_p ≤ C ‖f N‖_p`. -/
theorem eLpNorm_rademacherMaximalFunction_le_of_forall_approx {𝕜 E : Type*} [NormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] {f : ℕ → Ω → E} {N : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {C : ℝ≥0} (hf : ∀ j ≤ N, AEStronglyMeasurable (f j) μ)
    (happrox : ∀ δ : ℝ≥0, 0 < δ → ∃ g : ℕ → Ω → E, (∀ j ≤ N, AEStronglyMeasurable (g j) μ) ∧
      (∀ j ≤ N, eLpNorm (f j - g j) p μ ≤ δ) ∧
      eLpNorm (rademacherMaximalFunction 𝕜 g N) p μ ≤ C * eLpNorm (g N) p μ) :
    eLpNorm (rademacherMaximalFunction 𝕜 f N) p μ ≤ C * eLpNorm (f N) p μ := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  -- Approximate within `δ`, where `(C + N + 1) δ < ε`.
  have hK : (C : ℝ≥0∞) + (N + 1) ≠ ∞ := by finiteness
  obtain ⟨δ, hδ, hδε⟩ := ENNReal.exists_nnreal_pos_mul_lt hK (ENNReal.coe_ne_zero.2 hε.ne')
  obtain ⟨g, hg, hfg, hgC⟩ := happrox δ hδ
  calc eLpNorm (rademacherMaximalFunction 𝕜 f N) p μ
      ≤ eLpNorm (rademacherMaximalFunction 𝕜 g N) p μ + (N + 1) * δ :=
        eLpNorm_rademacherMaximalFunction_le_add hp hf hg hfg
    _ ≤ C * (eLpNorm (f N) p μ + δ) + (N + 1) * δ := by
        gcongr
        refine hgC.trans (mul_le_mul_right ?_ _)
        calc eLpNorm (g N) p μ
            ≤ eLpNorm (f N) p μ + eLpNorm (g N - f N) p μ := by
              simpa using eLpNorm_add_le (f := f N) (g := g N - f N) hp
          _ ≤ eLpNorm (f N) p μ + δ := by
              refine add_le_add le_rfl (le_of_eq_of_le ?_ (hfg N le_rfl))
              exact eLpNorm_congr_eNorm_ae ((hg N le_rfl).sub (hf N le_rfl))
                ((hf N le_rfl).sub (hg N le_rfl)) (.of_forall fun _ ↦ eNorm_sub_rev _ _)
    _ = C * eLpNorm (f N) p μ + (C + (N + 1)) * δ := by ring
    _ ≤ C * eLpNorm (f N) p μ + ε := by
        gcongr
        rw [mul_comm]
        exact hδε.le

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

namespace TauCeti

section RMF

variable (𝕜 X : Type*) [NormedField 𝕜] [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedSpace 𝕜 X]

/-- `X` has the *Rademacher maximal function property* (RMF) over `𝕜` with exponent `p` and
constant `C`: for every martingale `f` on a finite probability space and every horizon `N`,
`‖R_N f‖_{Lᵖ} ≤ C ‖f N‖_{Lᵖ}`, where `R_N f` is `TauCeti.rademacherMaximalFunction`.

The exponent is meant to be at least `1` and `X` complete. For `p ≤ 0` both sides are
`eLpNorm _ 0 _ = 0`, so the predicate holds trivially. For an incomplete `X`, `Martingale` uses
Mathlib's conditional expectation, which degenerates there (its `L¹` part is `0`), so the
predicate tests a different class of sequences and is only a junk value. Theorems about it
assume what they need. -/
def RMFBound (p : ℝ) (C : ℝ≥0) : Prop :=
  ∀ (S : Type) [Fintype S] [a : MeasurableSpace S] (ν : Measure S) [IsProbabilityMeasure ν]
    (F : Filtration ℕ a) (f : ℕ → S → X), Martingale f F ν → ∀ N : ℕ,
    eLpNorm (rademacherMaximalFunction 𝕜 f N) (.ofReal p) ν ≤ C * eLpNorm (f N) (.ofReal p) ν

variable {𝕜 X} {p : ℝ} {C : ℝ≥0}

/-- Characterization of `TauCeti.RMFBound` by its defining inequality. -/
theorem rmfBound_iff : RMFBound 𝕜 X p C ↔
    ∀ (S : Type) [Fintype S] [a : MeasurableSpace S] (ν : Measure S) [IsProbabilityMeasure ν]
      (F : Filtration ℕ a) (f : ℕ → S → X), Martingale f F ν → ∀ N : ℕ,
      eLpNorm (rademacherMaximalFunction 𝕜 f N) (.ofReal p) ν ≤
        C * eLpNorm (f N) (.ofReal p) ν :=
  Iff.rfl

/-- An RMF bound applied to a martingale on a finite probability space. -/
theorem RMFBound.eLpNorm_le (h : RMFBound 𝕜 X p C) {S : Type} [Finite S] [a : MeasurableSpace S]
    {ν : Measure S} [IsProbabilityMeasure ν] {F : Filtration ℕ a} {f : ℕ → S → X}
    (hf : Martingale f F ν) (N : ℕ) :
    eLpNorm (rademacherMaximalFunction 𝕜 f N) (.ofReal p) ν ≤ C * eLpNorm (f N) (.ofReal p) ν :=
  have := Fintype.ofFinite S
  h S ν F f hf N

/-- An RMF bound holds for every larger constant. -/
theorem RMFBound.mono (h : RMFBound 𝕜 X p C) {D : ℝ≥0} (hCD : C ≤ D) : RMFBound 𝕜 X p D :=
  fun S _ _ ν _ F f hf N ↦ (h S ν F f hf N).trans (mul_le_mul' (by exact_mod_cast hCD) le_rfl)

/-- An RMF bound of a nontrivial space with positive exponent has constant at least `1`, as the
constant martingales show. -/
theorem RMFBound.one_le [Nontrivial X] (h : RMFBound 𝕜 X p C) (hp : 0 < p) : 1 ≤ C := by
  obtain ⟨x, hx⟩ := exists_ne (0 : X)
  have hp' : ENNReal.ofReal p ≠ 0 := by simpa using hp
  have hR : eLpNorm (fun _ : Unit ↦ x) (.ofReal p) (Measure.dirac ()) ≤
      eLpNorm (rademacherMaximalFunction 𝕜 (fun _ _ ↦ x) 0) (.ofReal p) (Measure.dirac ()) :=
    eLpNorm_mono aestronglyMeasurable_const fun ω ↦
      (norm_le_rademacherMaximalFunction (𝕜 := 𝕜) (fun _ _ ↦ x) le_rfl ω).trans
        (Real.le_norm_self _)
  have hb : ‖x‖ₑ ≤ C * ‖x‖ₑ := by
    have := hR.trans (h.eLpNorm_le (martingale_const (Filtration.const ℕ _ le_rfl) _ x) 0)
    simpa [eLpNorm_const _ hp' (NeZero.ne _)] using this
  exact_mod_cast ENNReal.one_le_of_le_mul_left (by simpa using hx) eNorm_ne_top hb

/-- **Inner product spaces have the RMF property.** For `1 < p`, a complete inner product space
over `𝕜` has the RMF property with exponent `p` and Doob's constant `p / (p - 1)`, since there the
Rademacher maximal function is the running maximum. -/
theorem rmfBound_of_innerProductSpace {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [NormedSpace ℝ H] [CompleteSpace H] (hp : 1 < p) :
    RMFBound 𝕜 H p (p / (p - 1)).toNNReal := by
  intro S _ _ ν _ F f hf N
  have hp' : 1 < ENNReal.ofReal p := by simpa using hp
  refine (hf.eLpNorm_rademacherMaximalFunction_le N hp' ENNReal.ofReal_ne_top).trans_eq ?_
  -- `ENNReal.ofReal p / (ENNReal.ofReal p - 1) = ENNReal.ofReal (p / (p - 1))`, and
  -- `ENNReal.ofReal x` is by definition the coercion of `x.toNNReal`.
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ zero_le_one,
    ← ENNReal.ofReal_div_of_pos (sub_pos.2 hp), ENNReal.ofReal]

end RMF

end TauCeti
