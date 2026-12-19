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
import TauCeti.Data.ENNReal.Holder
import TauCeti.MeasureTheory.Function.LpSeminorm.Count
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral
import TauCeti.MeasureTheory.Function.StronglyMeasurable.SequenceValued
import TauCeti.Probability.Martingale.Difference.Projection

/-!
# The conditional difference projection on `Lʳ(ℓˢ(E))`

Let `ℱ` be a filtration indexed by `ℕ` such that the restriction of `μ` to each `ℱ j` is
σ-finite, and write `Eⱼ` for the relative conditional expectation with respect to `ℱ j`
(`TauCeti.IsRelativeCondExp`). For a Banach space `E` and finite exponents `1 ≤ s < ∞` and
`1 ≤ r < ∞`, the coordinatewise conditional differences

`(u₀, u₁, u₂, …) ↦ (E₀ u₀, (E₁ - E₀) u₁, (E₂ - E₁) u₂, …)`

define a bounded linear projection `P` of the Bochner space `Lʳ(μ; ℓˢ(E))` whenever `s ≤ r` or
`1 < r`. For `s ≤ r` its norm is at most `2 (r / s) ^ (1 / s)`
(`TauCeti.exists_conditionalDifference_projection`), by the mixed-norm estimate
`TauCeti.eLpNorm_rpow_add_tsum_rpow_sub_le_of_isRelativeCondExp`. For `1 < r ≤ s` its norm is at
most `2 (r' / s') ^ (1 / s')`, with `r'` and `s'` the conjugate exponents
(`TauCeti.exists_conditionalDifference_projection_of_le_exponent`), by the dual estimate
`TauCeti.eLpNorm_rpow_add_tsum_rpow_sub_le_of_isRelativeCondExp_of_le_exponent`. In both ranges
`P` is idempotent by the tower property: each coordinate of `P u` is already a conditional
difference, which `P` leaves unchanged. The measure may be infinite, and the coordinates of an
element of `Lʳ(μ; ℓˢ(E))` need not be integrable.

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
/-- The `Lʳ` norm of the `ℓˢ` norms of the conditional differences of `u` is bounded by `C` times
the `Lʳ` norm of `u`, as soon as the mixed-norm estimate for conditional differences of
`TauCeti.eLpNorm_rpow_add_tsum_rpow_sub_le_of_isRelativeCondExp` holds with the constant `C` for
the chosen relative conditional expectations of the coordinates of `u`. -/
private theorem eLpNorm_condDiff_le_of_le {u : Ω → lp (fun _ : ℕ ↦ E) s} (hu : MemLp u r μ)
    (hs : s ≠ ∞) {C : ℝ≥0∞}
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
    rw [← eLpNorm_eNorm u hu.aestronglyMeasurable]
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
  exact eLpNorm_condDiff_le_of_le hu hs h

/-- **The conditional differences on `Lʳ(ℓˢ)` below the diagonal.** For `1 < r ≤ s < ∞`, the
`ℓˢ` norms of the conditional differences of `u` have `Lʳ` norm at most
`2 (r' / s') ^ (1 / s')` times that of `u`, where `r'` and `s'` are the conjugate exponents. -/
private theorem eLpNorm_condDiff_le_of_le_exponent {u : Ω → lp (fun _ : ℕ ↦ E) s}
    (hu : MemLp u r μ) (hr : 1 < r) (hrs : r ≤ s) (hs : s ≠ ∞) :
    eLpNorm (fun ω ↦ (∑' j, ‖condDiff ℱ μ u j ω‖ₑ ^ s.toReal) ^ (1 / s.toReal)) r μ ≤
      2 * (r.conjExponent / s.conjExponent) ^ (1 / s.conjExponent.toReal) * eLpNorm u r μ := by
  have hrtop := ne_top_of_le_ne_top hs hrs
  have hrtop' := ENNReal.conjExponent_ne_top hr
  have hstop' := ENNReal.conjExponent_ne_top (hr.trans_le hrs)
  have : r.HolderConjugate r.conjExponent := .conjExponent hr.le
  have : s.HolderConjugate s.conjExponent := .conjExponent (hr.trans_le hrs).le
  have h := eLpNorm_rpow_add_tsum_rpow_sub_le_of_isRelativeCondExp_of_le_exponent
    (fun j ↦ (memLp_apply hu j).aestronglyMeasurable)
    (fun j ↦ isRelativeCondExp_relCondExp (ℱ := ℱ) (sigmaIntegrable_apply hu j j))
    (fun j ↦ isRelativeCondExp_relCondExp (ℱ := ℱ) (sigmaIntegrable_apply hu j (j + 1)))
    (ENNReal.HolderConjugate.toReal_of_ne_top hrtop hrtop')
    (ENNReal.HolderConjugate.toReal_of_ne_top hs hstop') (ENNReal.toReal_mono hs hrs)
  rw [ENNReal.ofReal_toReal hrtop, ENNReal.ofReal_toReal hrtop',
    ENNReal.ofReal_toReal hstop'] at h
  exact eLpNorm_condDiff_le_of_le hu hs h

variable (E ℱ μ s r) in
/-- A finite constant `C` bounding the `Lʳ` norm of the `ℓˢ` norms of the conditional differences
of every `u` in `Lʳ(μ; ℓˢ(E))` by `C` times the `Lʳ` norm of `u`, for a finite inner exponent
`s`. This is all the construction of the projection uses. -/
private structure CondDiffBound (C : ℝ≥0∞) : Prop where
  ne_top : s ≠ ∞
  lt_top : C < ∞
  eLpNorm_le : ∀ u : Ω → lp (fun _ : ℕ ↦ E) s, MemLp u r μ →
    eLpNorm (fun ω ↦ (∑' j, ‖condDiff ℱ μ u j ω‖ₑ ^ s.toReal) ^ (1 / s.toReal)) r μ ≤
      C * eLpNorm u r μ

variable {C : ℝ≥0∞}

omit [Fact (1 ≤ r)] in
private theorem CondDiffBound.mul_eLpNorm_lt_top (hB : CondDiffBound E ℱ μ s r C)
    {u : Ω → lp (fun _ : ℕ ↦ E) s} (hu : MemLp u r μ) : C * eLpNorm u r μ < ∞ :=
  ENNReal.mul_lt_top hB.lt_top hu.eLpNorm_lt_top

/-- Almost every conditional difference sequence of a function in `Lʳ(μ; ℓˢ(E))` lies in
`ℓˢ(E)`. -/
private theorem ae_memℓp_condDiff {u : Ω → lp (fun _ : ℕ ↦ E) s} (hu : MemLp u r μ)
    (hB : CondDiffBound E ℱ μ s r C) :
    ∀ᵐ ω ∂μ, Memℓp (fun j ↦ condDiff ℱ μ u j ω) s := by
  have hs0 : s ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  set G : Ω → ℝ≥0∞ := fun ω ↦ (∑' j, ‖condDiff ℱ μ u j ω‖ₑ ^ s.toReal) ^ (1 / s.toReal)
  have hG : MemLp G r μ := (memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans_le Fact.out).ne').2 <|
    (hB.eLpNorm_le u hu).trans_lt (hB.mul_eLpNorm_lt_top hu)
  filter_upwards [hG.ae_enorm_lt_top (zero_lt_one.trans_le Fact.out).ne'] with ω hω
  rw [eNorm_eq_self] at hω
  exact (memℓp_iff_eLpNorm_count_lt_top hs0).2 (by rwa [eLpNorm_count_eq_tsum hs0 hB.ne_top])

variable (ℱ μ) in
/-- The conditional difference sequence of `u` as an element of `ℓˢ(E)`, where it lies in
`ℓˢ(E)`, and `0` elsewhere. -/
private def condDiffLp (u : Ω → lp (fun _ : ℕ ↦ E) s) (ω : Ω) : lp (fun _ : ℕ ↦ E) s := by
  classical
  exact if h : Memℓp (fun j ↦ condDiff ℱ μ u j ω) s then ⟨fun j ↦ condDiff ℱ μ u j ω, h⟩ else 0

private theorem ae_condDiffLp_apply {u : Ω → lp (fun _ : ℕ ↦ E) s} (hu : MemLp u r μ)
    (hB : CondDiffBound E ℱ μ s r C) :
    ∀ᵐ ω ∂μ, ∀ j, condDiffLp ℱ μ u ω j = condDiff ℱ μ u j ω := by
  filter_upwards [ae_memℓp_condDiff (ℱ := ℱ) hu hB] with ω hω j
  simp only [condDiffLp, hω, ↓reduceDIte, lp.coe_mk]

private theorem aestronglyMeasurable_condDiffLp {u : Ω → lp (fun _ : ℕ ↦ E) s}
    (hu : MemLp u r μ) (hB : CondDiffBound E ℱ μ s r C) :
    AEStronglyMeasurable (condDiffLp ℱ μ u) μ :=
  (aestronglyMeasurable_lp_iff hB.ne_top).2 fun j ↦
    (aestronglyMeasurable_condDiff u j).congr
      ((ae_condDiffLp_apply hu hB).mono fun _ h ↦ (h j).symm)

private theorem eLpNorm_condDiffLp_le {u : Ω → lp (fun _ : ℕ ↦ E) s} (hu : MemLp u r μ)
    (hB : CondDiffBound E ℱ μ s r C) :
    eLpNorm (condDiffLp ℱ μ u) r μ ≤ C * eLpNorm u r μ := by
  refine le_of_eq_of_le (eLpNorm_congr_eNorm_ae
    (aestronglyMeasurable_condDiffLp (ℱ := ℱ) hu hB) ((AEMeasurable.tsum fun j ↦
      (aestronglyMeasurable_condDiff (ℱ := ℱ) u j).eNorm.pow_const _).pow_const
        _).aestronglyMeasurable ?_) (hB.eLpNorm_le u hu)
  filter_upwards [ae_condDiffLp_apply (ℱ := ℱ) hu hB] with ω hω
  rw [eNorm_eq_self, ← lp.eLpNorm_count,
    eLpNorm_count_eq_tsum (zero_lt_one.trans_le Fact.out).ne' hB.ne_top]
  simp only [hω]

private theorem memLp_condDiffLp {u : Ω → lp (fun _ : ℕ ↦ E) s} (hu : MemLp u r μ)
    (hB : CondDiffBound E ℱ μ s r C) : MemLp (condDiffLp ℱ μ u) r μ :=
  (memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans_le Fact.out).ne').2 <|
    (eLpNorm_condDiffLp_le (ℱ := ℱ) hu hB).trans_lt (hB.mul_eLpNorm_lt_top hu)

/-- A function whose coordinates agree almost everywhere with the conditional differences of `u`
agrees almost everywhere with their sequence. -/
private theorem condDiffLp_ae_eq {u : Ω → lp (fun _ : ℕ ↦ E) s} (hu : MemLp u r μ)
    (hB : CondDiffBound E ℱ μ s r C) {v : Ω → lp (fun _ : ℕ ↦ E) s}
    (hv : ∀ j, (fun ω ↦ v ω j) =ᵐ[μ] condDiff ℱ μ u j) : condDiffLp ℱ μ u =ᵐ[μ] v := by
  filter_upwards [ae_condDiffLp_apply (ℱ := ℱ) hu hB, ae_all_iff.2 hv] with ω h₁ h₂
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
    (hB : CondDiffBound E ℱ μ s r C) (huv : u =ᵐ[μ] v) :
    condDiffLp ℱ μ u =ᵐ[μ] condDiffLp ℱ μ v :=
  condDiffLp_ae_eq hu hB fun j ↦ by
    filter_upwards [ae_condDiffLp_apply (ℱ := ℱ) (hu.ae_eq huv) hB,
      condDiff_congr (ℱ := ℱ) hu huv j] with ω h₁ h₂
    rw [h₁, h₂]

private theorem condDiffLp_add {u v : Ω → lp (fun _ : ℕ ↦ E) s} (hu : MemLp u r μ)
    (hv : MemLp v r μ) (hB : CondDiffBound E ℱ μ s r C) :
    condDiffLp ℱ μ (u + v) =ᵐ[μ] condDiffLp ℱ μ u + condDiffLp ℱ μ v :=
  condDiffLp_ae_eq (hu.add hv) hB fun j ↦ by
    filter_upwards [ae_condDiffLp_apply (ℱ := ℱ) hu hB,
      ae_condDiffLp_apply (ℱ := ℱ) hv hB, condDiff_add (ℱ := ℱ) hu hv j] with ω h₁ h₂ h₃
    simp only [Pi.add_apply, FunLike.coe_add] at h₃ ⊢
    rw [h₁, h₂, h₃]

private theorem condDiffLp_smul {u : Ω → lp (fun _ : ℕ ↦ E) s} (hu : MemLp u r μ)
    (hB : CondDiffBound E ℱ μ s r C) (c : ℝ) :
    condDiffLp ℱ μ (c • u) =ᵐ[μ] c • condDiffLp ℱ μ u :=
  condDiffLp_ae_eq (hu.const_smul c) hB fun j ↦ by
    filter_upwards [ae_condDiffLp_apply (ℱ := ℱ) hu hB,
      condDiff_smul (ℱ := ℱ) hu c j] with ω h₁ h₂
    simp only [Pi.smul_apply, FunLike.coe_smul] at h₂ ⊢
    rw [h₁, h₂]

/-! ### The projection -/

/-- The conditional difference map on `Lʳ(μ; ℓˢ(E))`, bounded by `C`. -/
private def condDiffCLM (hB : CondDiffBound E ℱ μ s r C) :
    Lp (lp (fun _ : ℕ ↦ E) s) r μ →L[ℝ] Lp (lp (fun _ : ℕ ↦ E) s) r μ :=
  LinearMap.mkContinuous
    { toFun u := (memLp_condDiffLp (ℱ := ℱ) (Lp.memLp u) hB).toLp _
      map_add' u v := by
        refine Lp.ext ?_
        have hu := Lp.memLp u
        have hv := Lp.memLp v
        filter_upwards [MemLp.coeFn_toLp (memLp_condDiffLp (ℱ := ℱ) (Lp.memLp (u + v)) hB),
          Lp.coeFn_add ((memLp_condDiffLp (ℱ := ℱ) hu hB).toLp _)
            ((memLp_condDiffLp (ℱ := ℱ) hv hB).toLp _),
          MemLp.coeFn_toLp (memLp_condDiffLp (ℱ := ℱ) hu hB),
          MemLp.coeFn_toLp (memLp_condDiffLp (ℱ := ℱ) hv hB),
          condDiffLp_congr (ℱ := ℱ) (Lp.memLp (u + v)) hB (Lp.coeFn_add u v),
          condDiffLp_add (ℱ := ℱ) hu hv hB] with ω h₁ h₂ h₃ h₄ h₅ h₆
        simp only [Pi.add_apply] at h₂ h₆ ⊢
        rw [h₁, h₅, h₆, h₂, h₃, h₄]
      map_smul' c u := by
        refine Lp.ext ?_
        have hu := Lp.memLp u
        filter_upwards [MemLp.coeFn_toLp (memLp_condDiffLp (ℱ := ℱ) (Lp.memLp (c • u)) hB),
          Lp.coeFn_smul c ((memLp_condDiffLp (ℱ := ℱ) hu hB).toLp _),
          MemLp.coeFn_toLp (memLp_condDiffLp (ℱ := ℱ) hu hB),
          condDiffLp_congr (ℱ := ℱ) (Lp.memLp (c • u)) hB (Lp.coeFn_smul c u),
          condDiffLp_smul (ℱ := ℱ) hu hB c] with ω h₁ h₂ h₃ h₄ h₅
        simp only [Pi.smul_apply, RingHom.id_apply] at h₂ h₅ ⊢
        rw [h₁, h₄, h₅, h₂, h₃] }
    C.toReal fun u ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, Lp.norm_def]
      rw [← ENNReal.toReal_mul]
      refine ENNReal.toReal_mono (hB.mul_eLpNorm_lt_top (Lp.memLp u)).ne ?_
      rw [eLpNorm_congr_ae (MemLp.coeFn_toLp _)]
      exact eLpNorm_condDiffLp_le (Lp.memLp u) hB

private theorem coeFn_condDiffCLM (hB : CondDiffBound E ℱ μ s r C)
    (u : Lp (lp (fun _ : ℕ ↦ E) s) r μ) :
    condDiffCLM hB u =ᵐ[μ] condDiffLp ℱ μ u :=
  MemLp.coeFn_toLp (memLp_condDiffLp (ℱ := ℱ) (Lp.memLp u) hB)

private theorem ae_condDiffCLM_apply (hB : CondDiffBound E ℱ μ s r C)
    (u : Lp (lp (fun _ : ℕ ↦ E) s) r μ) :
    ∀ᵐ ω ∂μ, ∀ j, condDiffCLM hB u ω j = condDiff ℱ μ u j ω := by
  filter_upwards [coeFn_condDiffCLM (ℱ := ℱ) hB u,
    ae_condDiffLp_apply (ℱ := ℱ) (Lp.memLp u) hB] with ω h₁ h₂ j
  rw [h₁, h₂ j]

/-- A relative conditional expectation with respect to `ℱ i` is its own relative conditional
expectation. -/
private theorem relCondExp_ae_eq_self {i : ℕ} {f g : Ω → E}
    (h : IsRelativeCondExp (ℱ.le i) μ f g) : relCondExp ℱ μ i g =ᵐ[μ] g :=
  relCondExp_ae_eq (h.sigmaIntegrable.isRelativeCondExp_self h.aestronglyMeasurable)
    h.sigmaIntegrable

/-- The conditional differences of a conditional difference sequence are the sequence itself. -/
private theorem condDiff_condDiffCLM (hB : CondDiffBound E ℱ μ s r C)
    (u : Lp (lp (fun _ : ℕ ↦ E) s) r μ) (j : ℕ) :
    condDiff ℱ μ (condDiffCLM hB u) j =ᵐ[μ] condDiff ℱ μ u j := by
  have hu := Lp.memLp u
  have hw := Lp.memLp (condDiffCLM hB u)
  have hc (k : ℕ) : (fun ω ↦ condDiffCLM hB u ω k) =ᵐ[μ] condDiff ℱ μ u k :=
    (ae_condDiffCLM_apply (ℱ := ℱ) hB u).mono fun ω h ↦ h k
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
private theorem condDiffCLM_condDiffCLM (hB : CondDiffBound E ℱ μ s r C)
    (u : Lp (lp (fun _ : ℕ ↦ E) s) r μ) :
    condDiffCLM hB (condDiffCLM hB u) =
      condDiffCLM hB u := by
  refine Lp.ext ((coeFn_condDiffCLM (ℱ := ℱ) hB _).trans ?_)
  refine (condDiffLp_ae_eq (Lp.memLp _) hB fun j ↦ ?_)
  filter_upwards [ae_condDiffCLM_apply (ℱ := ℱ) hB u,
    condDiff_condDiffCLM (ℱ := ℱ) hB u j] with ω h₁ h₂
  rw [h₁, h₂]

/-- The conditional difference map is a projection of norm at most `C`, with the stated
coordinates. -/
private theorem exists_conditionalDifference_projection_of_bound
    (hB : CondDiffBound E ℱ μ s r C) :
    ∃ P : Lp (lp (fun _ : ℕ ↦ E) s) r μ →L[ℝ] Lp (lp (fun _ : ℕ ↦ E) s) r μ,
      ‖P‖ₑ ≤ C ∧ IsIdempotentElem P ∧
      ∀ u : Lp (lp (fun _ : ℕ ↦ E) s) r μ,
        IsRelativeCondExp (ℱ.le 0) μ (fun ω ↦ u ω 0) (fun ω ↦ P u ω 0) ∧
        ∀ (j : ℕ) (h g : Ω → E), IsRelativeCondExp (ℱ.le (j + 1)) μ (fun ω ↦ u ω (j + 1)) h →
          IsRelativeCondExp (ℱ.le j) μ (fun ω ↦ u ω (j + 1)) g →
            (fun ω ↦ P u ω (j + 1)) =ᵐ[μ] h - g := by
  refine ⟨condDiffCLM hB, ?_, ?_, fun u ↦ ⟨?_, fun j h g hh hg ↦ ?_⟩⟩
  · refine ContinuousLinearMap.opENorm_le_bound _ fun u ↦ ?_
    rw [Lp.eNorm_def, Lp.eNorm_def, eLpNorm_congr_ae (coeFn_condDiffCLM (ℱ := ℱ) hB u)]
    exact eLpNorm_condDiffLp_le (Lp.memLp u) hB
  · rw [IsIdempotentElem, ContinuousLinearMap.mul_def, ContinuousLinearMap.ext_iff]
    intro u
    rw [ContinuousLinearMap.comp_apply]
    exact condDiffCLM_condDiffCLM hB u
  · exact (isRelativeCondExp_relCondExp (sigmaIntegrable_apply (Lp.memLp u) 0 0)).congr_right
      ((ae_condDiffCLM_apply (ℱ := ℱ) hB u).mono fun ω h ↦ (h 0).symm)
  · filter_upwards [ae_condDiffCLM_apply (ℱ := ℱ) hB u,
      relCondExp_ae_eq hh (sigmaIntegrable_apply (Lp.memLp u) (j + 1) (j + 1)),
      relCondExp_ae_eq hg (sigmaIntegrable_apply (Lp.memLp u) j (j + 1))] with ω h₁ h₂ h₃
    simp only [h₁, condDiff, Pi.sub_apply, h₂, h₃]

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
  refine exists_conditionalDifference_projection_of_bound
    ⟨hs, ENNReal.mul_lt_top ENNReal.ofNat_lt_top (ENNReal.rpow_lt_top_of_nonneg (by positivity)
      (ENNReal.div_ne_top hr (zero_lt_one.trans_le Fact.out).ne')),
      fun _ hu ↦ eLpNorm_condDiff_le hu hs hsr⟩

variable (E ℱ μ) in
/-- **The conditional difference projection below the diagonal.** Let `ℱ` be a filtration indexed
by `ℕ` on whose levels `μ` is σ-finite, and let `1 < r ≤ s < ∞`, with conjugate exponents `r'`
and `s'`. There is a continuous linear idempotent `P` on `Lʳ(μ; ℓˢ(E))`, of norm at most
`2 (r' / s') ^ (1 / s')`, which sends `u = (u₀, u₁, …)` to the sequence of conditional differences
`(E₀ u₀, (E₁ - E₀) u₁, (E₂ - E₁) u₂, …)`: coordinate zero of `P u` is a relative conditional
expectation of `u₀` with respect to `ℱ 0`, and coordinate `j + 1` of `P u` is `h - g` for any
relative conditional expectations `h` and `g` of `uⱼ₊₁` with respect to `ℱ (j + 1)` and `ℱ j`.
The measure may be infinite.

For `1 ≤ s ≤ r < ∞` see `TauCeti.exists_conditionalDifference_projection`. -/
theorem exists_conditionalDifference_projection_of_le_exponent (hr : 1 < r) (hrs : r ≤ s)
    (hs : s ≠ ∞) :
    ∃ P : Lp (lp (fun _ : ℕ ↦ E) s) r μ →L[ℝ] Lp (lp (fun _ : ℕ ↦ E) s) r μ,
      ‖P‖ₑ ≤ 2 * (r.conjExponent / s.conjExponent) ^ (1 / s.conjExponent.toReal) ∧
      IsIdempotentElem P ∧
      ∀ u : Lp (lp (fun _ : ℕ ↦ E) s) r μ,
        IsRelativeCondExp (ℱ.le 0) μ (fun ω ↦ u ω 0) (fun ω ↦ P u ω 0) ∧
        ∀ (j : ℕ) (h g : Ω → E), IsRelativeCondExp (ℱ.le (j + 1)) μ (fun ω ↦ u ω (j + 1)) h →
          IsRelativeCondExp (ℱ.le j) μ (fun ω ↦ u ω (j + 1)) g →
            (fun ω ↦ P u ω (j + 1)) =ᵐ[μ] h - g :=
  exists_conditionalDifference_projection_of_bound
    ⟨hs, ENNReal.mul_lt_top ENNReal.ofNat_lt_top (ENNReal.rpow_lt_top_of_nonneg (by positivity)
      (ENNReal.div_ne_top (ENNReal.conjExponent_ne_top hr)
        (zero_lt_one.trans (ENNReal.one_lt_conjExponent hs)).ne')),
      fun _ hu ↦ eLpNorm_condDiff_le_of_le_exponent hu hr hrs hs⟩

end TauCeti
