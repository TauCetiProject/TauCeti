/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Probability.Process.Filtration
public import TauCeti.MeasureTheory.Function.ConditionalExpectation.Relative
import TauCeti.MeasureTheory.Function.LpSeminorm.Count
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral
import TauCeti.MeasureTheory.Function.StronglyMeasurable.SequenceValued
import TauCeti.Probability.Martingale.Difference.Projection

/-!
# The conditional difference projection on `Lʳ(ℓˢ(E))`

Let `ℱ` be a filtration indexed by `ℕ` such that the restriction of `μ` to each `ℱ j` is
σ-finite, and write `Eⱼ` for the relative conditional expectation with respect to `ℱ j`
(`TauCeti.IsRelativeCondExp`). For a Banach space `E` and finite exponents `1 ≤ s ≤ r < ∞` or
`1 < r ≤ s < ∞`, the coordinatewise conditional differences

`(u₀, u₁, u₂, …) ↦ (E₀ u₀, (E₁ - E₀) u₁, (E₂ - E₁) u₂, …)`

define a bounded linear projection `P` of the Bochner space `Lʳ(μ; ℓˢ(E))`. For `s ≤ r` its norm
is at most `2 (r / s) ^ (1 / s)` (`TauCeti.exists_conditionalDifference_projection`), by the
mixed-norm estimate `TauCeti.eLpNorm_rpow_add_tsum_rpow_sub_le_of_isRelativeCondExp`. For
`1 < r ≤ s` and Hölder conjugate exponents `r'` and `s'` it is at most `2 (r' / s') ^ (1 / s')`
(`TauCeti.exists_conditionalDifference_projection_of_le_exponent`), by the dual estimate
`TauCeti.eLpNorm_rpow_add_tsum_rpow_sub_le_of_isRelativeCondExp_of_le_exponent`. In both ranges `P`
is idempotent by the tower property: each coordinate of `P u` is already a conditional
difference, which `P` leaves unchanged. The measure may be infinite, and the coordinates of an
element of `Lʳ(μ; ℓˢ(E))` need not be integrable. The two ranges cover every pair of finite
exponents except `r = 1 < s`, where the conditional differences are unbounded in general.

Up to null sets, the coordinates of each output `P u` are the differences of the partial sums
`j ↦ E₀ u₀ + ∑ₖ₌₁ʲ (Eₖ - Eₖ₋₁) uₖ`, with the initial value in coordinate zero. These partial
sums need not be integrable, so they form a martingale only in the relative sense of
`TauCeti.MartingaleOnCover`, after choosing adapted representatives. Bounds for the difference
sequences of martingales on a cover thus pass through `P` to arbitrary inputs of
`Lʳ(μ; ℓˢ(E))`, at the cost of the norm of `P`; martingale type and cotype inequalities transfer
in this way only in a form that holds for that class. This is how the projection enters the
comparison of martingale type and cotype at different exponents and under duality.

## Main results

* `TauCeti.exists_conditionalDifference_projection`: for `1 ≤ s ≤ r < ∞`, a continuous linear
  idempotent `P` on `Lʳ(μ; ℓˢ(E))` of norm at most `2 (r / s) ^ (1 / s)`, whose coordinate zero
  is a relative conditional expectation of coordinate zero of the input on `ℱ 0`, and whose
  coordinate `j + 1` is `(Eⱼ₊₁ - Eⱼ)` applied to coordinate `j + 1` of the input.
* `TauCeti.exists_conditionalDifference_projection_of_le_exponent`: the same projection for
  `1 < r ≤ s < ∞`, of norm at most `2 (r' / s') ^ (1 / s')`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*, Volume I,
  Springer, 2016, §3.5, pp. 238–244 (martingale type and cotype).
-/

public section

noncomputable section

open Filter MeasureTheory
open scoped ENNReal

namespace TauCeti

variable {Ω E : Type*} {m₀ : MeasurableSpace Ω} {ℱ : Filtration ℕ m₀} {μ : Measure Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [SigmaFiniteFiltration μ ℱ]

/-! ### A choice of relative conditional expectations -/

variable (ℱ μ) in
/-- A relative conditional expectation of `f` with respect to `ℱ i`, chosen when `f` is
σ-integrable with respect to `ℱ i`, and `0` otherwise. -/
private def relCondExp (i : ℕ) (f : Ω → E) : Ω → E := by
  classical
  exact if h : SigmaIntegrable (ℱ i) f μ then (h.exists_isRelativeCondExp (ℱ.le i)).choose
    else 0

private theorem isRelativeCondExp_relCondExp {i : ℕ} {f : Ω → E}
    (h : SigmaIntegrable (ℱ i) f μ) : IsRelativeCondExp (ℱ.le i) μ f (relCondExp ℱ μ i f) := by
  simpa only [relCondExp, h, ↓reduceDIte] using (h.exists_isRelativeCondExp (ℱ.le i)).choose_spec

/-- The chosen relative conditional expectation agrees almost everywhere with every other one. -/
private theorem relCondExp_ae_eq {i : ℕ} {f g : Ω → E} (h : IsRelativeCondExp (ℱ.le i) μ f g)
    (hf : SigmaIntegrable (ℱ i) f μ) : relCondExp ℱ μ i f =ᵐ[μ] g :=
  (isRelativeCondExp_relCondExp hf).ae_eq h hf

private theorem aestronglyMeasurable_relCondExp (i : ℕ) (f : Ω → E) :
    AEStronglyMeasurable (relCondExp ℱ μ i f) μ := by
  by_cases h : SigmaIntegrable (ℱ i) f μ
  · exact (isRelativeCondExp_relCondExp h).aestronglyMeasurable.mono (ℱ.le i)
  · simpa only [relCondExp, h, ↓reduceDIte]
      using (stronglyMeasurable_zero (α := Ω) (β := E)).aestronglyMeasurable

/-! ### Conditional differences of the coordinates -/

variable {s r : ℝ≥0∞}

variable (ℱ μ) in
/-- The conditional differences `E₀ u₀, (E₁ - E₀) u₁, (E₂ - E₁) u₂, …` of the coordinates of a
function `u` with values in `ℓˢ(E)`. -/
private def condDiff (u : Ω → lp (fun _ : ℕ ↦ E) s) : ℕ → Ω → E
  | 0 => relCondExp ℱ μ 0 fun ω ↦ u ω 0
  | j + 1 => relCondExp ℱ μ (j + 1) (fun ω ↦ u ω (j + 1)) - relCondExp ℱ μ j fun ω ↦ u ω (j + 1)

private theorem aestronglyMeasurable_condDiff (u : Ω → lp (fun _ : ℕ ↦ E) s) (j : ℕ) :
    AEStronglyMeasurable (condDiff ℱ μ u j) μ := by
  cases j with
  | zero => exact aestronglyMeasurable_relCondExp 0 _
  | succ j => exact (aestronglyMeasurable_relCondExp _ _).sub (aestronglyMeasurable_relCondExp _ _)

variable [Fact (1 ≤ s)]

omit [CompleteSpace E] in
/-- The coordinates of a function in `Lʳ(μ; ℓˢ(E))` lie in `Lʳ(μ; E)`. -/
private theorem memLp_apply {u : Ω → lp (fun _ : ℕ ↦ E) s} (hu : MemLp u r μ) (j : ℕ) :
    MemLp (fun ω ↦ u ω j) r μ :=
  hu.of_le ((lp.evalCLM ℝ (fun _ : ℕ ↦ E) s j).continuous.comp_aestronglyMeasurable
    hu.aestronglyMeasurable)
    (.of_forall fun ω ↦ lp.norm_apply_le_norm (zero_lt_one.trans_le Fact.out).ne' (u ω) j)

variable [Fact (1 ≤ r)]

omit [CompleteSpace E] in
private theorem sigmaIntegrable_apply {u : Ω → lp (fun _ : ℕ ↦ E) s} (hu : MemLp u r μ)
    (i j : ℕ) : SigmaIntegrable (ℱ i) (fun ω ↦ u ω j) μ :=
  (memLp_apply hu j).sigmaIntegrable (ℱ.le i) Fact.out

omit [Fact (1 ≤ r)] in
/-- A bound for the conditional differences in terms of the chosen relative conditional
expectations of the coordinates is a bound for the `ℓˢ` norms of `condDiff`. -/
private theorem eLpNorm_condDiff_le_of_relCondExp {u : Ω → lp (fun _ : ℕ ↦ E) s}
    (hu : AEStronglyMeasurable u μ) (hs : s ≠ ∞) {C : ℝ≥0∞}
    (h : eLpNorm (fun ω ↦ (‖relCondExp ℱ μ 0 (fun ω ↦ u ω 0) ω‖ₑ ^ s.toReal +
        ∑' j, ‖relCondExp ℱ μ (j + 1) (fun ω ↦ u ω (j + 1)) ω -
          relCondExp ℱ μ j (fun ω ↦ u ω (j + 1)) ω‖ₑ ^ s.toReal) ^ (1 / s.toReal)) r μ ≤
      C * eLpNorm (fun ω ↦ (∑' j, ‖u ω j‖ₑ ^ s.toReal) ^ (1 / s.toReal)) r μ) :
    eLpNorm (fun ω ↦ (∑' j, ‖condDiff ℱ μ u j ω‖ₑ ^ s.toReal) ^ (1 / s.toReal)) r μ ≤
      C * eLpNorm u r μ := by
  convert h using 2
  · -- Split off the initial coordinate.
    ext ω
    rw [tsum_eq_zero_add' CompleteLattice.summable]
    simp only [condDiff, Pi.sub_apply]
  · -- The `ℓˢ` norm of `u ω` is the `1 / s`-th power of the sum of `s`-th powers.
    rw [← eLpNorm_eNorm u hu]
    congr 1
    ext ω
    exact (lp.eLpNorm_count (u ω)).symm.trans
      (eLpNorm_count_eq_tsum (zero_lt_one.trans_le Fact.out).ne' hs _)

/-- **The conditional differences on `Lʳ(ℓˢ)`.** For `1 ≤ s ≤ r`, the `ℓˢ` norms of the
conditional differences of `u` have `Lʳ` norm at most `2 (r / s) ^ (1 / s)` times that of `u`. -/
private theorem eLpNorm_condDiff_le {u : Ω → lp (fun _ : ℕ ↦ E) s} (hu : MemLp u r μ)
    (hs : s ≠ ∞) (hsr : s ≤ r) :
    eLpNorm (fun ω ↦ (∑' j, ‖condDiff ℱ μ u j ω‖ₑ ^ s.toReal) ^ (1 / s.toReal)) r μ ≤
      2 * (r / s) ^ (1 / s.toReal) * eLpNorm u r μ := by
  have hs1 : 1 ≤ s.toReal := by
    simpa using ENNReal.toReal_mono hs (Fact.out : 1 ≤ s)
  have hsr' : ENNReal.ofReal s.toReal ≤ r := by rwa [ENNReal.ofReal_toReal hs]
  have h := eLpNorm_rpow_add_tsum_rpow_sub_le_of_isRelativeCondExp
    (fun j ↦ (memLp_apply hu j).aestronglyMeasurable)
    (fun j ↦ isRelativeCondExp_relCondExp (ℱ := ℱ) (sigmaIntegrable_apply hu j j))
    (fun j ↦ isRelativeCondExp_relCondExp (ℱ := ℱ) (sigmaIntegrable_apply hu j (j + 1)))
    hs1 hsr'
  rw [ENNReal.ofReal_toReal hs] at h
  exact eLpNorm_condDiff_le_of_relCondExp hu.aestronglyMeasurable hs h

/-- **The conditional differences on `Lʳ(ℓˢ)` below the diagonal.** For Hölder conjugate pairs
`(r, r')` and `(s, s')` with `1 < r ≤ s < ∞`, the `ℓˢ` norms of the conditional differences of `u`
have `Lʳ` norm at most `2 (r' / s') ^ (1 / s')` times that of `u`. -/
private theorem eLpNorm_condDiff_le_of_le_exponent {u : Ω → lp (fun _ : ℕ ↦ E) s}
    (hu : MemLp u r μ) (hr : 1 < r) (hs : s ≠ ∞) (hrs : r ≤ s) {r' s' : ℝ≥0∞}
    [r.HolderConjugate r'] [s.HolderConjugate s'] :
    eLpNorm (fun ω ↦ (∑' j, ‖condDiff ℱ μ u j ω‖ₑ ^ s.toReal) ^ (1 / s.toReal)) r μ ≤
      2 * (r' / s') ^ (1 / s'.toReal) * eLpNorm u r μ := by
  have hr₀ : r ≠ ∞ := ne_top_of_le_ne_top hs hrs
  have hr₁ : 1 < r.toReal := by
    simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hr₀).2 hr
  have h := eLpNorm_rpow_add_tsum_rpow_sub_le_of_isRelativeCondExp_of_le_exponent
    (fun j ↦ (memLp_apply hu j).aestronglyMeasurable)
    (fun j ↦ isRelativeCondExp_relCondExp (ℱ := ℱ) (sigmaIntegrable_apply hu j j))
    (fun j ↦ isRelativeCondExp_relCondExp (ℱ := ℱ) (sigmaIntegrable_apply hu j (j + 1)))
    (ENNReal.HolderConjugate.toReal (q := r') hr₁)
    (ENNReal.HolderConjugate.toReal (q := s') (hr₁.trans_le (ENNReal.toReal_mono hs hrs)))
    (ENNReal.toReal_mono hs hrs)
  rw [ENNReal.ofReal_toReal hr₀,
    ENNReal.ofReal_toReal ((ENNReal.HolderConjugate.lt_top_iff_one_lt r' r).2 hr).ne,
    ENNReal.ofReal_toReal
      ((ENNReal.HolderConjugate.lt_top_iff_one_lt s' s).2 (hr.trans_le hrs)).ne] at h
  exact eLpNorm_condDiff_le_of_relCondExp hu.aestronglyMeasurable hs h

/-- If `s ≤ r` or `1 < r`, the conditional differences are bounded on `Lʳ(μ; ℓˢ(E))`. -/
private theorem exists_eLpNorm_condDiff_le (hr : r ≠ ∞) (hs : s ≠ ∞) (hrs : s ≤ r ∨ 1 < r) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ u : Ω → lp (fun _ : ℕ ↦ E) s, MemLp u r μ →
      eLpNorm (fun ω ↦ (∑' j, ‖condDiff ℱ μ u j ω‖ₑ ^ s.toReal) ^ (1 / s.toReal)) r μ ≤
        C * eLpNorm u r μ := by
  rcases le_or_gt s r with hsr | hrs'
  · exact ⟨_, ENNReal.mul_ne_top ENNReal.ofNat_ne_top (ENNReal.rpow_ne_top_of_nonneg
      (by positivity) (ENNReal.div_ne_top hr (zero_lt_one.trans_le Fact.out).ne')),
      fun u hu ↦ eLpNorm_condDiff_le hu hs hsr⟩
  · have hr₁ := hrs.resolve_left hrs'.not_ge
    refine ⟨_, ENNReal.mul_ne_top ENNReal.ofNat_ne_top (ENNReal.rpow_ne_top_of_nonneg
      (by positivity) (ENNReal.div_ne_top ((ENNReal.HolderConjugate.lt_top_iff_one_lt _ r).2
        hr₁).ne (ENNReal.HolderConjugate.ne_zero _ s))),
      fun u hu ↦ eLpNorm_condDiff_le_of_le_exponent (r' := r.conjExponent)
        (s' := s.conjExponent) hu hr₁ hs hrs'.le⟩

private theorem eLpNorm_condDiff_lt_top {u : Ω → lp (fun _ : ℕ ↦ E) s} (hu : MemLp u r μ)
    (hr : r ≠ ∞) (hs : s ≠ ∞) (hrs : s ≤ r ∨ 1 < r) :
    eLpNorm (fun ω ↦ (∑' j, ‖condDiff ℱ μ u j ω‖ₑ ^ s.toReal) ^ (1 / s.toReal)) r μ < ∞ := by
  obtain ⟨C, hC, h⟩ := exists_eLpNorm_condDiff_le (ℱ := ℱ) (μ := μ) (E := E) hr hs hrs
  exact (h u hu).trans_lt (ENNReal.mul_lt_top hC.lt_top hu.eLpNorm_lt_top)

/-- Almost every conditional difference sequence of a function in `Lʳ(μ; ℓˢ(E))` lies in
`ℓˢ(E)`. -/
private theorem ae_memℓp_condDiff {u : Ω → lp (fun _ : ℕ ↦ E) s} (hu : MemLp u r μ)
    (hr : r ≠ ∞) (hs : s ≠ ∞) (hrs : s ≤ r ∨ 1 < r) :
    ∀ᵐ ω ∂μ, Memℓp (fun j ↦ condDiff ℱ μ u j ω) s := by
  have hs0 : s ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  set G : Ω → ℝ≥0∞ := fun ω ↦ (∑' j, ‖condDiff ℱ μ u j ω‖ₑ ^ s.toReal) ^ (1 / s.toReal)
  have hG : MemLp G r μ := (memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans_le Fact.out).ne').2 <|
    eLpNorm_condDiff_lt_top hu hr hs hrs
  filter_upwards [hG.ae_enorm_lt_top (zero_lt_one.trans_le Fact.out).ne'] with ω hω
  rw [eNorm_eq_self] at hω
  exact (memℓp_iff_eLpNorm_count_lt_top hs0).2 (by rwa [eLpNorm_count_eq_tsum hs0 hs])

variable (ℱ μ) in
/-- The conditional difference sequence of `u` as an element of `ℓˢ(E)`, where it lies in
`ℓˢ(E)`, and `0` elsewhere. -/
private def condDiffLp (u : Ω → lp (fun _ : ℕ ↦ E) s) (ω : Ω) : lp (fun _ : ℕ ↦ E) s := by
  classical
  exact if h : Memℓp (fun j ↦ condDiff ℱ μ u j ω) s then ⟨fun j ↦ condDiff ℱ μ u j ω, h⟩ else 0

private theorem ae_condDiffLp_apply {u : Ω → lp (fun _ : ℕ ↦ E) s} (hu : MemLp u r μ)
    (hr : r ≠ ∞) (hs : s ≠ ∞) (hrs : s ≤ r ∨ 1 < r) :
    ∀ᵐ ω ∂μ, ∀ j, condDiffLp ℱ μ u ω j = condDiff ℱ μ u j ω := by
  filter_upwards [ae_memℓp_condDiff (ℱ := ℱ) hu hr hs hrs] with ω hω j
  simp only [condDiffLp, hω, ↓reduceDIte]

private theorem aestronglyMeasurable_condDiffLp {u : Ω → lp (fun _ : ℕ ↦ E) s}
    (hu : MemLp u r μ) (hr : r ≠ ∞) (hs : s ≠ ∞) (hrs : s ≤ r ∨ 1 < r) :
    AEStronglyMeasurable (condDiffLp ℱ μ u) μ :=
  (aestronglyMeasurable_lp_iff hs).2 fun j ↦
    (aestronglyMeasurable_condDiff u j).congr
      ((ae_condDiffLp_apply hu hr hs hrs).mono fun _ h ↦ (h j).symm)

private theorem eLpNorm_condDiffLp_eq {u : Ω → lp (fun _ : ℕ ↦ E) s} (hu : MemLp u r μ)
    (hr : r ≠ ∞) (hs : s ≠ ∞) (hrs : s ≤ r ∨ 1 < r) :
    eLpNorm (condDiffLp ℱ μ u) r μ =
      eLpNorm (fun ω ↦ (∑' j, ‖condDiff ℱ μ u j ω‖ₑ ^ s.toReal) ^ (1 / s.toReal)) r μ := by
  refine eLpNorm_congr_eNorm_ae (aestronglyMeasurable_condDiffLp (ℱ := ℱ) hu hr hs hrs)
    ((AEMeasurable.tsum fun j ↦ (aestronglyMeasurable_condDiff (ℱ := ℱ) u j).eNorm.pow_const
      _).pow_const _).aestronglyMeasurable ?_
  filter_upwards [ae_condDiffLp_apply (ℱ := ℱ) hu hr hs hrs] with ω hω
  rw [eNorm_eq_self, ← lp.eLpNorm_count,
    eLpNorm_count_eq_tsum (zero_lt_one.trans_le Fact.out).ne' hs]
  simp only [hω]

private theorem memLp_condDiffLp {u : Ω → lp (fun _ : ℕ ↦ E) s} (hu : MemLp u r μ)
    (hr : r ≠ ∞) (hs : s ≠ ∞) (hrs : s ≤ r ∨ 1 < r) : MemLp (condDiffLp ℱ μ u) r μ :=
  (memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans_le Fact.out).ne').2 <| by
    rw [eLpNorm_condDiffLp_eq hu hr hs hrs]
    exact eLpNorm_condDiff_lt_top hu hr hs hrs

/-- A function whose coordinates agree almost everywhere with the conditional differences of `u`
agrees almost everywhere with their sequence. -/
private theorem condDiffLp_ae_eq {u : Ω → lp (fun _ : ℕ ↦ E) s} (hu : MemLp u r μ) (hr : r ≠ ∞)
    (hs : s ≠ ∞) (hrs : s ≤ r ∨ 1 < r) {v : Ω → lp (fun _ : ℕ ↦ E) s}
    (hv : ∀ j, (fun ω ↦ v ω j) =ᵐ[μ] condDiff ℱ μ u j) : condDiffLp ℱ μ u =ᵐ[μ] v := by
  filter_upwards [ae_condDiffLp_apply (ℱ := ℱ) hu hr hs hrs, ae_all_iff.2 hv] with ω h₁ h₂
  exact lp.ext (funext fun j ↦ (h₁ j).trans (h₂ j).symm)

/-! ### Linearity -/

private theorem relCondExp_congr {i : ℕ} {f g : Ω → E} (hf : SigmaIntegrable (ℱ i) f μ)
    (hfg : f =ᵐ[μ] g) : relCondExp ℱ μ i f =ᵐ[μ] relCondExp ℱ μ i g :=
  relCondExp_ae_eq ((isRelativeCondExp_relCondExp (hf.congr hfg)).congr_left hfg.symm) hf

private theorem relCondExp_add {i : ℕ} {f g : Ω → E} (hf : SigmaIntegrable (ℱ i) f μ)
    (hg : SigmaIntegrable (ℱ i) g μ) :
    relCondExp ℱ μ i (f + g) =ᵐ[μ] relCondExp ℱ μ i f + relCondExp ℱ μ i g :=
  relCondExp_ae_eq ((isRelativeCondExp_relCondExp hf).add (isRelativeCondExp_relCondExp hg) hf hg)
    (hf.add hg)

private theorem relCondExp_smul {i : ℕ} {f : Ω → E} (hf : SigmaIntegrable (ℱ i) f μ) (c : ℝ) :
    relCondExp ℱ μ i (c • f) =ᵐ[μ] c • relCondExp ℱ μ i f :=
  relCondExp_ae_eq ((isRelativeCondExp_relCondExp hf).smul c) (hf.smul c)

/-- The conditional differences of almost everywhere equal functions agree almost everywhere. -/
private theorem condDiff_congr {u v : Ω → lp (fun _ : ℕ ↦ E) s} (hu : MemLp u r μ)
    (huv : u =ᵐ[μ] v) (j : ℕ) : condDiff ℱ μ u j =ᵐ[μ] condDiff ℱ μ v j := by
  have hc (k : ℕ) : (fun ω ↦ u ω k) =ᵐ[μ] fun ω ↦ v ω k := huv.mono fun ω h ↦ by simp only [h]
  cases j with
  | zero => exact relCondExp_congr (sigmaIntegrable_apply hu 0 0) (hc 0)
  | succ j =>
    exact (relCondExp_congr (sigmaIntegrable_apply hu _ _) (hc _)).sub
      (relCondExp_congr (sigmaIntegrable_apply hu _ _) (hc _))

private theorem condDiff_add {u v : Ω → lp (fun _ : ℕ ↦ E) s} (hu : MemLp u r μ)
    (hv : MemLp v r μ) (j : ℕ) :
    condDiff ℱ μ (u + v) j =ᵐ[μ] condDiff ℱ μ u j + condDiff ℱ μ v j := by
  cases j with
  | zero => exact relCondExp_add (sigmaIntegrable_apply hu 0 0) (sigmaIntegrable_apply hv 0 0)
  | succ j =>
    exact ((relCondExp_add (ℱ := ℱ) (sigmaIntegrable_apply hu (j + 1) (j + 1))
      (sigmaIntegrable_apply hv (j + 1) (j + 1))).sub (relCondExp_add (ℱ := ℱ)
        (sigmaIntegrable_apply hu j (j + 1)) (sigmaIntegrable_apply hv j (j + 1)))).trans
      (.of_forall fun ω ↦ by simp only [condDiff, Pi.add_apply, Pi.sub_apply]; abel)

private theorem condDiff_smul {u : Ω → lp (fun _ : ℕ ↦ E) s} (hu : MemLp u r μ) (c : ℝ)
    (j : ℕ) : condDiff ℱ μ (c • u) j =ᵐ[μ] c • condDiff ℱ μ u j := by
  cases j with
  | zero => exact relCondExp_smul (sigmaIntegrable_apply hu 0 0) c
  | succ j =>
    exact ((relCondExp_smul (ℱ := ℱ) (sigmaIntegrable_apply hu (j + 1) (j + 1)) c).sub
      (relCondExp_smul (ℱ := ℱ) (sigmaIntegrable_apply hu j (j + 1)) c)).trans
      (.of_forall fun ω ↦ by simp only [condDiff, Pi.smul_apply, Pi.sub_apply, smul_sub])

private theorem condDiffLp_congr {u v : Ω → lp (fun _ : ℕ ↦ E) s} (hu : MemLp u r μ)
    (hr : r ≠ ∞) (hs : s ≠ ∞) (hrs : s ≤ r ∨ 1 < r) (huv : u =ᵐ[μ] v) :
    condDiffLp ℱ μ u =ᵐ[μ] condDiffLp ℱ μ v :=
  condDiffLp_ae_eq hu hr hs hrs fun j ↦ by
    filter_upwards [ae_condDiffLp_apply (ℱ := ℱ) (hu.ae_eq huv) hr hs hrs,
      condDiff_congr (ℱ := ℱ) hu huv j] with ω h₁ h₂
    rw [h₁, h₂]

private theorem condDiffLp_add {u v : Ω → lp (fun _ : ℕ ↦ E) s} (hu : MemLp u r μ)
    (hv : MemLp v r μ) (hr : r ≠ ∞) (hs : s ≠ ∞) (hrs : s ≤ r ∨ 1 < r) :
    condDiffLp ℱ μ (u + v) =ᵐ[μ] condDiffLp ℱ μ u + condDiffLp ℱ μ v :=
  condDiffLp_ae_eq (hu.add hv) hr hs hrs fun j ↦ by
    filter_upwards [ae_condDiffLp_apply (ℱ := ℱ) hu hr hs hrs,
      ae_condDiffLp_apply (ℱ := ℱ) hv hr hs hrs, condDiff_add (ℱ := ℱ) hu hv j] with ω h₁ h₂ h₃
    simp only [Pi.add_apply, lp.coeFn_add] at h₃ ⊢
    rw [h₁, h₂, h₃]

private theorem condDiffLp_smul {u : Ω → lp (fun _ : ℕ ↦ E) s} (hu : MemLp u r μ)
    (hr : r ≠ ∞) (hs : s ≠ ∞) (hrs : s ≤ r ∨ 1 < r) (c : ℝ) :
    condDiffLp ℱ μ (c • u) =ᵐ[μ] c • condDiffLp ℱ μ u :=
  condDiffLp_ae_eq (hu.const_smul c) hr hs hrs fun j ↦ by
    filter_upwards [ae_condDiffLp_apply (ℱ := ℱ) hu hr hs hrs,
      condDiff_smul (ℱ := ℱ) hu c j] with ω h₁ h₂
    simp only [Pi.smul_apply, lp.coeFn_smul] at h₂ ⊢
    rw [h₁, h₂]

/-! ### The projection -/

variable (ℱ μ s r) in
/-- The conditional difference map on `Lʳ(μ; ℓˢ(E))` for `1 ≤ s ≤ r < ∞`. -/
private def condDiffCLM (hr : r ≠ ∞) (hs : s ≠ ∞) (hrs : s ≤ r ∨ 1 < r) :
    Lp (lp (fun _ : ℕ ↦ E) s) r μ →L[ℝ] Lp (lp (fun _ : ℕ ↦ E) s) r μ :=
  LinearMap.mkContinuousOfExistsBound
    { toFun u := (memLp_condDiffLp (ℱ := ℱ) (Lp.memLp u) hr hs hrs).toLp _
      map_add' u v := by
        refine Lp.ext ?_
        have hu := Lp.memLp u
        have hv := Lp.memLp v
        filter_upwards [MemLp.coeFn_toLp (memLp_condDiffLp (ℱ := ℱ) (Lp.memLp (u + v)) hr hs hrs),
          Lp.coeFn_add ((memLp_condDiffLp (ℱ := ℱ) hu hr hs hrs).toLp _)
            ((memLp_condDiffLp (ℱ := ℱ) hv hr hs hrs).toLp _),
          MemLp.coeFn_toLp (memLp_condDiffLp (ℱ := ℱ) hu hr hs hrs),
          MemLp.coeFn_toLp (memLp_condDiffLp (ℱ := ℱ) hv hr hs hrs),
          condDiffLp_congr (ℱ := ℱ) (Lp.memLp (u + v)) hr hs hrs (Lp.coeFn_add u v),
          condDiffLp_add (ℱ := ℱ) hu hv hr hs hrs] with ω h₁ h₂ h₃ h₄ h₅ h₆
        simp only [Pi.add_apply] at h₂ h₆ ⊢
        rw [h₁, h₅, h₆, h₂, h₃, h₄]
      map_smul' c u := by
        refine Lp.ext ?_
        have hu := Lp.memLp u
        filter_upwards [MemLp.coeFn_toLp (memLp_condDiffLp (ℱ := ℱ) (Lp.memLp (c • u)) hr hs hrs),
          Lp.coeFn_smul c ((memLp_condDiffLp (ℱ := ℱ) hu hr hs hrs).toLp _),
          MemLp.coeFn_toLp (memLp_condDiffLp (ℱ := ℱ) hu hr hs hrs),
          condDiffLp_congr (ℱ := ℱ) (Lp.memLp (c • u)) hr hs hrs (Lp.coeFn_smul c u),
          condDiffLp_smul (ℱ := ℱ) hu hr hs hrs c] with ω h₁ h₂ h₃ h₄ h₅
        simp only [Pi.smul_apply, RingHom.id_apply] at h₂ h₅ ⊢
        rw [h₁, h₄, h₅, h₂, h₃] }
    (by
      obtain ⟨C, hC, h⟩ := exists_eLpNorm_condDiff_le (ℱ := ℱ) (μ := μ) (E := E) hr hs hrs
      refine ⟨C.toReal, fun u ↦ ?_⟩
      simp only [LinearMap.coe_mk, AddHom.coe_mk, Lp.norm_def]
      rw [← ENNReal.toReal_mul]
      refine ENNReal.toReal_mono (ENNReal.mul_ne_top hC (Lp.memLp u).eLpNorm_ne_top) ?_
      rw [eLpNorm_congr_ae (MemLp.coeFn_toLp _), eLpNorm_condDiffLp_eq (Lp.memLp u) hr hs hrs]
      exact h u (Lp.memLp u))

private theorem coeFn_condDiffCLM (hr : r ≠ ∞) (hs : s ≠ ∞) (hrs : s ≤ r ∨ 1 < r)
    (u : Lp (lp (fun _ : ℕ ↦ E) s) r μ) :
    condDiffCLM ℱ μ s r hr hs hrs u =ᵐ[μ] condDiffLp ℱ μ u :=
  MemLp.coeFn_toLp (memLp_condDiffLp (ℱ := ℱ) (Lp.memLp u) hr hs hrs)

private theorem ae_condDiffCLM_apply (hr : r ≠ ∞) (hs : s ≠ ∞) (hrs : s ≤ r ∨ 1 < r)
    (u : Lp (lp (fun _ : ℕ ↦ E) s) r μ) :
    ∀ᵐ ω ∂μ, ∀ j, condDiffCLM ℱ μ s r hr hs hrs u ω j = condDiff ℱ μ u j ω := by
  filter_upwards [coeFn_condDiffCLM (ℱ := ℱ) hr hs hrs u,
    ae_condDiffLp_apply (ℱ := ℱ) (Lp.memLp u) hr hs hrs] with ω h₁ h₂ j
  rw [h₁, h₂ j]

/-- A relative conditional expectation with respect to `ℱ i` is its own relative conditional
expectation. -/
private theorem relCondExp_ae_eq_self {i : ℕ} {f g : Ω → E}
    (h : IsRelativeCondExp (ℱ.le i) μ f g) : relCondExp ℱ μ i g =ᵐ[μ] g :=
  relCondExp_ae_eq (h.sigmaIntegrable.isRelativeCondExp_self h.aestronglyMeasurable)
    h.sigmaIntegrable

/-- The conditional differences of a conditional difference sequence are the sequence itself. -/
private theorem condDiff_condDiffCLM (hr : r ≠ ∞) (hs : s ≠ ∞) (hrs : s ≤ r ∨ 1 < r)
    (u : Lp (lp (fun _ : ℕ ↦ E) s) r μ) (j : ℕ) :
    condDiff ℱ μ (condDiffCLM ℱ μ s r hr hs hrs u) j =ᵐ[μ] condDiff ℱ μ u j := by
  have hu := Lp.memLp u
  have hw := Lp.memLp (condDiffCLM ℱ μ s r hr hs hrs u)
  have hc (k : ℕ) : (fun ω ↦ condDiffCLM ℱ μ s r hr hs hrs u ω k) =ᵐ[μ] condDiff ℱ μ u k :=
    (ae_condDiffCLM_apply (ℱ := ℱ) hr hs hrs u).mono fun ω h ↦ h k
  have hr1 : (1 : ℝ≥0∞) ≤ r := Fact.out
  cases j with
  | zero =>
    exact (relCondExp_congr (sigmaIntegrable_apply hw 0 0) (hc 0)).trans
      (relCondExp_ae_eq_self (isRelativeCondExp_relCondExp (sigmaIntegrable_apply hu 0 0)))
  | succ j =>
    -- `h = Eⱼ₊₁ uⱼ₊₁` and `k = Eⱼ uⱼ₊₁`; then `Eⱼ₊₁ (h - k) = h - k` and `Eⱼ (h - k) = 0`.
    have hh := isRelativeCondExp_relCondExp (ℱ := ℱ) (sigmaIntegrable_apply hu (j + 1) (j + 1))
    have hk := isRelativeCondExp_relCondExp (ℱ := ℱ) (sigmaIntegrable_apply hu j (j + 1))
    have hhσ := (hh.memLp hr1 (memLp_apply hu (j + 1))).sigmaIntegrable (ℱ.le j) hr1
    have hkσ := (hk.memLp hr1 (memLp_apply hu (j + 1))).sigmaIntegrable (ℱ.le j) hr1
    have hjj : ℱ j ≤ ℱ (j + 1) := ℱ.mono (Nat.le_succ j)
    have hself : IsRelativeCondExp (ℱ.le (j + 1)) μ (condDiff ℱ μ u (j + 1))
        (condDiff ℱ μ u (j + 1)) :=
      (hh.sigmaIntegrable.sub (hkσ.mono_measurableSpace hjj)).isRelativeCondExp_self
        (hh.aestronglyMeasurable.sub (hk.aestronglyMeasurable.mono hjj))
    have hzero : IsRelativeCondExp (ℱ.le j) μ (condDiff ℱ μ u (j + 1)) 0 := by
      have h0 := (hh.isRelativeCondExp_of_le hk hjj (sigmaIntegrable_apply hu j (j + 1))).sub
        (hkσ.isRelativeCondExp_self hk.aestronglyMeasurable) hhσ hkσ
      rwa [sub_self] at h0
    filter_upwards [(relCondExp_congr (sigmaIntegrable_apply hw (j + 1) (j + 1))
        (hc (j + 1))).trans (relCondExp_ae_eq hself hself.sigmaIntegrable),
      (relCondExp_congr (sigmaIntegrable_apply hw j (j + 1)) (hc (j + 1))).trans
        (relCondExp_ae_eq hzero (hhσ.sub hkσ))] with ω h₁ h₂
    simp only [condDiff, Pi.sub_apply] at h₁ h₂ ⊢
    rw [h₁, h₂, Pi.zero_apply, sub_zero]

/-- The conditional difference map is idempotent. -/
private theorem condDiffCLM_condDiffCLM (hr : r ≠ ∞) (hs : s ≠ ∞) (hrs : s ≤ r ∨ 1 < r)
    (u : Lp (lp (fun _ : ℕ ↦ E) s) r μ) :
    condDiffCLM ℱ μ s r hr hs hrs (condDiffCLM ℱ μ s r hr hs hrs u) =
      condDiffCLM ℱ μ s r hr hs hrs u := by
  refine Lp.ext ((coeFn_condDiffCLM (ℱ := ℱ) hr hs hrs _).trans ?_)
  refine (condDiffLp_ae_eq (Lp.memLp _) hr hs hrs fun j ↦ ?_)
  filter_upwards [ae_condDiffCLM_apply (ℱ := ℱ) hr hs hrs u,
    condDiff_condDiffCLM (ℱ := ℱ) hr hs hrs u j] with ω h₁ h₂
  rw [h₁, h₂]

/-- The conditional difference map is idempotent, and its coordinates are the conditional
differences of the coordinates of the input. -/
private theorem condDiffCLM_spec (hr : r ≠ ∞) (hs : s ≠ ∞) (hrs : s ≤ r ∨ 1 < r) :
    IsIdempotentElem (condDiffCLM (E := E) ℱ μ s r hr hs hrs) ∧
      ∀ u : Lp (lp (fun _ : ℕ ↦ E) s) r μ,
        IsRelativeCondExp (ℱ.le 0) μ (fun ω ↦ u ω 0)
          (fun ω ↦ condDiffCLM ℱ μ s r hr hs hrs u ω 0) ∧
        ∀ (j : ℕ) (h g : Ω → E), IsRelativeCondExp (ℱ.le (j + 1)) μ (fun ω ↦ u ω (j + 1)) h →
          IsRelativeCondExp (ℱ.le j) μ (fun ω ↦ u ω (j + 1)) g →
            (fun ω ↦ condDiffCLM ℱ μ s r hr hs hrs u ω (j + 1)) =ᵐ[μ] h - g := by
  refine ⟨?_, fun u ↦ ⟨?_, fun j h g hh hg ↦ ?_⟩⟩
  · rw [IsIdempotentElem, ContinuousLinearMap.mul_def, ContinuousLinearMap.ext_iff]
    intro u
    rw [ContinuousLinearMap.comp_apply]
    exact condDiffCLM_condDiffCLM hr hs hrs u
  · exact (isRelativeCondExp_relCondExp (sigmaIntegrable_apply (Lp.memLp u) 0 0)).congr_right
      ((ae_condDiffCLM_apply (ℱ := ℱ) hr hs hrs u).mono fun ω h ↦ (h 0).symm)
  · filter_upwards [ae_condDiffCLM_apply (ℱ := ℱ) hr hs hrs u,
      relCondExp_ae_eq hh (sigmaIntegrable_apply (Lp.memLp u) (j + 1) (j + 1)),
      relCondExp_ae_eq hg (sigmaIntegrable_apply (Lp.memLp u) j (j + 1))] with ω h₁ h₂ h₃
    simp only [h₁, condDiff, Pi.sub_apply, h₂, h₃]

/-- The `Lʳ(μ; ℓˢ(E))` operator norm of the conditional difference map is at most any bound for
the `ℓˢ` norms of the conditional differences. -/
private theorem opENorm_condDiffCLM_le (hr : r ≠ ∞) (hs : s ≠ ∞) (hrs : s ≤ r ∨ 1 < r)
    {C : ℝ≥0∞} (h : ∀ u : Ω → lp (fun _ : ℕ ↦ E) s, MemLp u r μ →
      eLpNorm (fun ω ↦ (∑' j, ‖condDiff ℱ μ u j ω‖ₑ ^ s.toReal) ^ (1 / s.toReal)) r μ ≤
        C * eLpNorm u r μ) :
    ‖condDiffCLM (E := E) ℱ μ s r hr hs hrs‖ₑ ≤ C := by
  refine ContinuousLinearMap.opENorm_le_bound _ fun u ↦ ?_
  rw [Lp.eNorm_def, Lp.eNorm_def, eLpNorm_congr_ae (coeFn_condDiffCLM (ℱ := ℱ) hr hs hrs u),
    eLpNorm_condDiffLp_eq (Lp.memLp u) hr hs hrs]
  exact h u (Lp.memLp u)

variable (E ℱ μ) in
/-- **The conditional difference projection.** Let `ℱ` be a filtration indexed by `ℕ` on whose
levels `μ` is σ-finite, and let `1 ≤ s ≤ r < ∞`. There is a continuous linear idempotent `P` on
`Lʳ(μ; ℓˢ(E))`, of norm at most `2 (r / s) ^ (1 / s)`, which sends `u = (u₀, u₁, …)` to the
sequence of conditional differences `(E₀ u₀, (E₁ - E₀) u₁, (E₂ - E₁) u₂, …)`: coordinate zero of
`P u` is a relative conditional expectation of `u₀` with respect to `ℱ 0`, and coordinate `j + 1`
of `P u` is `h - g` for any relative conditional expectations `h` and `g` of `uⱼ₊₁` with respect to
`ℱ (j + 1)` and `ℱ j`. The measure may be infinite.

For `1 < r ≤ s < ∞` see `TauCeti.exists_conditionalDifference_projection_of_le_exponent`. -/
theorem exists_conditionalDifference_projection (hr : r ≠ ∞) (hsr : s ≤ r) :
    ∃ P : Lp (lp (fun _ : ℕ ↦ E) s) r μ →L[ℝ] Lp (lp (fun _ : ℕ ↦ E) s) r μ,
      ‖P‖ₑ ≤ 2 * (r / s) ^ (1 / s.toReal) ∧ IsIdempotentElem P ∧
      ∀ u : Lp (lp (fun _ : ℕ ↦ E) s) r μ,
        IsRelativeCondExp (ℱ.le 0) μ (fun ω ↦ u ω 0) (fun ω ↦ P u ω 0) ∧
        ∀ (j : ℕ) (h g : Ω → E), IsRelativeCondExp (ℱ.le (j + 1)) μ (fun ω ↦ u ω (j + 1)) h →
          IsRelativeCondExp (ℱ.le j) μ (fun ω ↦ u ω (j + 1)) g →
            (fun ω ↦ P u ω (j + 1)) =ᵐ[μ] h - g := by
  have hs := ne_top_of_le_ne_top hr hsr
  exact ⟨_, opENorm_condDiffCLM_le hr hs (.inl hsr) fun _ hu ↦ eLpNorm_condDiff_le hu hs hsr,
    condDiffCLM_spec hr hs (.inl hsr)⟩

variable (E ℱ μ) in
/-- **The conditional difference projection below the diagonal.** Let `ℱ` be a filtration indexed
by `ℕ` on whose levels `μ` is σ-finite, and let `(r, r')` and `(s, s')` be Hölder conjugate pairs
with `1 < r ≤ s < ∞`. There is a continuous linear idempotent `P` on `Lʳ(μ; ℓˢ(E))`, of norm at
most `2 (r' / s') ^ (1 / s')`, which sends `u = (u₀, u₁, …)` to the sequence of conditional
differences `(E₀ u₀, (E₁ - E₀) u₁, (E₂ - E₁) u₂, …)`, with coordinates described as in
`TauCeti.exists_conditionalDifference_projection`. The measure may be infinite.

The condition `1 < r` cannot be dropped for `s > 1`. On the dyadic filtration of `[0, 1)`, the
conditional differences `(Eⱼ - Eⱼ₋₁) 1_[2⁻ʲ⁻¹, 2⁻ʲ)`, `j ≥ 1`, of the indicators of these disjoint
intervals equal `1 / 4` on `[0, 2⁻ʲ)`, so the conditional differences are unbounded on
`L^∞(ℓ^{s'})` for `s' < ∞`, and by duality on `L¹(ℓˢ)`. -/
theorem exists_conditionalDifference_projection_of_le_exponent (hr : 1 < r) (hs : s ≠ ∞)
    (hrs : r ≤ s) {r' s' : ℝ≥0∞} [r.HolderConjugate r'] [s.HolderConjugate s'] :
    ∃ P : Lp (lp (fun _ : ℕ ↦ E) s) r μ →L[ℝ] Lp (lp (fun _ : ℕ ↦ E) s) r μ,
      ‖P‖ₑ ≤ 2 * (r' / s') ^ (1 / s'.toReal) ∧ IsIdempotentElem P ∧
      ∀ u : Lp (lp (fun _ : ℕ ↦ E) s) r μ,
        IsRelativeCondExp (ℱ.le 0) μ (fun ω ↦ u ω 0) (fun ω ↦ P u ω 0) ∧
        ∀ (j : ℕ) (h g : Ω → E), IsRelativeCondExp (ℱ.le (j + 1)) μ (fun ω ↦ u ω (j + 1)) h →
          IsRelativeCondExp (ℱ.le j) μ (fun ω ↦ u ω (j + 1)) g →
            (fun ω ↦ P u ω (j + 1)) =ᵐ[μ] h - g := by
  have hr₀ := ne_top_of_le_ne_top hs hrs
  exact ⟨_, opENorm_condDiffCLM_le hr₀ hs (.inr hr) fun _ hu ↦
    eLpNorm_condDiff_le_of_le_exponent hu hr hs hrs, condDiffCLM_spec hr₀ hs (.inr hr)⟩

end TauCeti
