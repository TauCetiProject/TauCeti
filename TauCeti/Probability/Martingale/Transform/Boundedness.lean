/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.Transform.Maximal.Normalized
import TauCeti.Data.Int.Interval
import TauCeti.Probability.Martingale.Transform.Maximal.WeakOne.TwoSided
import TauCeti.Probability.Martingale.MaximalInequality.Weighted

/-!
# Equivalent bounds for martingale transforms on finite tests

Fix a predictable operator field on an integer-indexed filtration with σ-finite levels.
A terminal weak Hardy bound at one finite exponent is equivalent to each of the following
uniform bounds on finite martingale tests: strong maximal bounds at every interior exponent,
the strong maximal Hardy endpoint, and the maximal weak `L¹` endpoint. The constants are
independent of the test window. The initial value is included in every transform.

The statements concern finite tests, including their initial values, on arbitrary measure spaces.
They supply the boundedness criteria before extending transforms to infinite paths. No generation
assumption on the filtration or separate uniform bound on the coefficient norms is needed.

A strong bound `‖T g‖_q ≤ K ‖g b‖_q` on finite tests `g`, at one exponent `1 ≤ q < ∞`, is in
particular a weak Hardy bound, so
`TauCeti.MartingaleOnCover.eLpNorm_martingaleTransform_le_of_finiteTest_bound` gives
`‖T f‖_p ≤ 113 p (1 + p / q) p' K ‖f b‖_p`, where `p' = p / (p - 1)`, at every `1 < p < ∞`, for
every martingale on a cover `f` that is almost everywhere constant up to its starting time.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I: Martingales
  and Littlewood–Paley Theory*, Springer, 2016, Theorem 3.5.4 and §§3.5.b–3.5.c.
-/

public section

open MeasureTheory Finset
open scoped ENNReal NNReal

namespace TauCeti

/-- Clamping a martingale and its filtration to `[a, b]` gives a finite test on a σ-finite
filtration whenever the initial level is σ-finite. The terminal input and both window
maxima are preserved for arbitrary initial and difference coefficients. -/
theorem MartingaleOnCover.exists_martingaleTransform_window
    {Ω 𝕜 E Y : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω} [NormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace 𝕜 E]
    [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    {F : Filtration ℤ m} {f : ℤ → Ω → E} {a b : ℤ} [SigmaFinite (μ.trim (F.le a))]
    (hf : MartingaleOnCover f F μ) (hab : a ≤ b)
    (z : Ω → E →L[𝕜] Y) (v : ℤ → Ω → E →L[𝕜] Y) :
    ∃ (G : Filtration ℤ m) (g : ℤ → Ω → E),
      SigmaFiniteFiltration μ G ∧ MartingaleOnCover g G μ ∧
      (∀ j ≤ a, g j =ᵐ[μ] g a) ∧ (∀ j, b ≤ j → g j =ᵐ[μ] g b) ∧ g b = f b ∧
      (fun ω ↦ ⨆ j ∈ Icc a b, ‖g j ω‖ₑ) = (fun ω ↦ ⨆ j ∈ Icc a b, ‖f j ω‖ₑ) ∧
      (fun ω ↦ ⨆ j ∈ Icc a b, ‖martingaleTransform z v a g j ω‖ₑ) =
      (fun ω ↦ ⨆ j ∈ Icc a b, ‖martingaleTransform z v a f j ω‖ₑ) := by
  let t (j : ℤ) := max a (min j b)
  have ht : Monotone t := monotone_const.max (monotone_id.min monotone_const)
  have he (j : ℤ) (hj : j ∈ Icc a b) : t j = j := by
    obtain ⟨hl, hr⟩ := mem_Icc.1 hj
    exact (congrArg (max a) (min_eq_left hr)).trans (max_eq_right hl)
  refine ⟨F.comp ht, fun j ↦ f (t j),
    Filtration.sigmaFiniteFiltration_comp_of_le (n := a) ht (fun _ ↦ le_max_left _ _),
    hf.comp ht, ?_, ?_, congrArg f (he b (right_mem_Icc.2 hab)), ?_, ?_⟩
  · intro j hj
    exact .of_eq (congrArg f (by unfold t; omega))
  · intro j hj
    exact .of_eq (congrArg f (by unfold t; omega))
  · exact funext fun ω ↦ biSup_congr fun j hj ↦ by simp only [he j hj]
  · funext ω
    refine biSup_congr fun j hj ↦ ?_
    rw [martingaleTransform_apply, martingaleTransform_apply, he a (left_mem_Icc.2 hab)]
    congr 2
    refine sum_congr rfl fun k hk ↦ ?_
    have hk' := Ioc_subset_Ioc_right (mem_Icc.1 hj).2 hk
    rw [he k (Ioc_subset_Icc_self hk'), he (k - 1) (sub_one_mem_Icc_of_mem_Ioc hk')]

variable {Ω E Y : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {ℱ : Filtration ℤ m} [SigmaFiniteFiltration μ ℱ]
  {z : Ω → E →L[ℝ] Y} {v : ℤ → Ω → E →L[ℝ] Y}

/-- A weak Hardy bound at exponent `q` gives a strong maximal bound relative to the terminal
`Lᵖ` norm for every `1 < p < ∞`, with factor `113 p (1 + p / q) p′`. -/
theorem MartingaleOnCover.eLpNorm_iSup_eNorm_martingaleTransform_le_eLpNorm_terminal_of_weak_hardy
    {q : ℝ≥0∞} (hq : 1 ≤ q) (hq_top : q ≠ ∞) {p : ℝ} (hp : 1 < p) {K : ℝ≥0}
    (hz : ∀ x, StronglyMeasurable[⨅ j, ℱ j] fun ω ↦ z ω x)
    (hv : ∀ j x, StronglyMeasurable[ℱ (j - 1)] fun ω ↦ v j ω x)
    (hK : ∀ ⦃a b : ℤ⦄, a ≤ b → ∀ ⦃g : ℤ → Ω → E⦄, MartingaleOnCover g ℱ μ →
      (∀ j ≤ a, g j = g a) → (∀ j, b ≤ j → g j = g b) → MemLp (g b) q μ →
      eLorentzNorm (martingaleTransform z v a g b) q ∞ μ ≤
        K * eLpNorm (runningMax g b) q μ)
    {f : ℤ → Ω → E} (hf : MartingaleOnCover f ℱ μ) {a b : ℤ} (hab : a ≤ b)
    (ha : ∀ j ≤ a, f j =ᵐ[μ] f a) (hb : ∀ j, b ≤ j → f j =ᵐ[μ] f b)
    (hfp : MemLp (f b) (.ofReal p) μ) :
    eLpNorm (fun ω ↦ ⨆ n ∈ Icc a b, ‖martingaleTransform z v a f n ω‖ₑ) (.ofReal p) μ ≤
      ENNReal.ofReal (113 * p * (1 + p / q.toReal) * (p / (p - 1))) * K *
        eLpNorm (f b) (.ofReal p) μ := by
  have hmax := hf.eLpNorm_iSup_eNorm_martingaleTransform_le_of_weak_hardy hq hq_top
    (ENNReal.one_le_ofReal.2 hp.le) ENNReal.ofReal_ne_top hz hv hK hab ha hb hfp
  rw [ENNReal.toReal_ofReal (by linarith)] at hmax
  have hinput : eLpNorm (fun ω ↦ ⨆ j ∈ Icc a b, ‖f j ω‖ₑ) (.ofReal p) μ ≤
      ENNReal.ofReal (p / (p - 1)) * eLpNorm (f b) (.ofReal p) μ := by
    refine (eLpNorm_mono_eNorm (measurable_iSup_enorm
      (fun j _ ↦ hf.stronglyAdapted j)).aestronglyMeasurable fun ω ↦ ?_).trans
        (hf.eLpNorm_biSup_eNorm_le hp)
    simp only [eNorm_eq_self]
    exact biSup_mono fun j hj ↦ (mem_Icc.1 hj).2
  refine hmax.trans ((mul_le_mul_right hinput _).trans_eq ?_)
  rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 113 * p * (1 + p / q.toReal))]
  ring

omit [CompleteSpace E] [SigmaFiniteFiltration μ ℱ] in
/-- Measurability of a finite-test terminal transform for the coefficient hypotheses here. -/
private theorem stronglyMeasurable_terminal_transform
    (hz : ∀ x, StronglyMeasurable[⨅ j, ℱ j] fun ω ↦ z ω x)
    (hv : ∀ j x, StronglyMeasurable[ℱ (j - 1)] fun ω ↦ v j ω x)
    {f : ℤ → Ω → E} (hf : MartingaleOnCover f ℱ μ) {a b : ℤ} (hab : a ≤ b) :
    StronglyMeasurable (martingaleTransform z v a f b) :=
  (stronglyMeasurable_martingaleTransform (fun j _ ↦ hf.stronglyAdapted j) hab
    (fun x ↦ (hz x).mono (iInf_le _ a))
    (fun j _ x ↦ (hv j x).mono (ℱ.mono (by omega)))).mono (ℱ.le b)

omit [CompleteSpace E] [SigmaFiniteFiltration μ ℱ] in
/-- The terminal `Lᵖ` norm of a finite-test transform is controlled by the `Lᵖ` norm of its
finite-window maximum. -/
theorem MartingaleOnCover.eLpNorm_martingaleTransform_le_eLpNorm_iSup
    (hz : ∀ x, StronglyMeasurable[⨅ j, ℱ j] fun ω ↦ z ω x)
    (hv : ∀ j x, StronglyMeasurable[ℱ (j - 1)] fun ω ↦ v j ω x)
    {f : ℤ → Ω → E} (hf : MartingaleOnCover f ℱ μ) {a b : ℤ} (hab : a ≤ b)
    (p : ℝ≥0∞) : eLpNorm (martingaleTransform z v a f b) p μ ≤
      eLpNorm (fun ω ↦ ⨆ j ∈ Icc a b, ‖martingaleTransform z v a f j ω‖ₑ) p μ := by
  refine eLpNorm_mono_eNorm
    (stronglyMeasurable_terminal_transform hz hv hf hab).aestronglyMeasurable fun ω ↦ ?_
  rw [eNorm_eq_self]
  exact le_iSup₂_of_le b (right_mem_Icc.2 hab) le_rfl

/-- **Terminal bounds from a strong bound on finite tests.** A strong bound `K` at `1 ≤ q < ∞` on
finite tests gives `‖T f‖_p ≤ 113 p (1 + p / q) p' K ‖f b‖_p`, where `p' = p / (p - 1)`, for every
`1 < p < ∞` and every martingale on a cover `f` almost everywhere constant up to time `a`, with
`f b ∈ Lᵖ`. No order between `a` and `b`, no bound on the coefficients and no measurability of
their adjoints is assumed. -/
theorem MartingaleOnCover.eLpNorm_martingaleTransform_le_of_finiteTest_bound
    (hz : ∀ x, StronglyMeasurable[⨅ j, ℱ j] fun ω ↦ z ω x)
    (hv : ∀ j x, StronglyMeasurable[ℱ (j - 1)] fun ω ↦ v j ω x)
    {q : ℝ≥0∞} (hq : 1 ≤ q) (hq_top : q ≠ ∞) {K : ℝ≥0}
    (hK : ∀ ⦃a b : ℤ⦄, a ≤ b → ∀ ⦃g : ℤ → Ω → E⦄, MartingaleOnCover g ℱ μ →
      (∀ j ≤ a, g j = g a) → (∀ j, b ≤ j → g j = g b) → MemLp (g b) q μ →
      eLpNorm (martingaleTransform z v a g b) q μ ≤ K * eLpNorm (g b) q μ)
    {p : ℝ} (hp : 1 < p) {a b : ℤ} {f : ℤ → Ω → E} (hf : MartingaleOnCover f ℱ μ)
    (hfa : ∀ j ≤ a, f j =ᵐ[μ] f a) (hfp : MemLp (f b) (.ofReal p) μ) :
    eLpNorm (martingaleTransform z v a f b) (.ofReal p) μ ≤
      ENNReal.ofReal (113 * p * (1 + p / q.toReal) * (p / (p - 1))) * K *
        eLpNorm (f b) (.ofReal p) μ := by
  -- The transform at time `b < a` is `z (f a) = z (f b)`, so the start can be moved to `min a b`.
  rw [eLpNorm_congr_ae (martingaleTransform_ae_eq_of_constant_before (min_le_left a b)
    fun j hj ↦ hfa j (mem_Icc.1 hj).2).symm]
  have hab : min a b ≤ b := min_le_right a b
  have hfa' (j : ℤ) (hj : j ≤ min a b) : f j =ᵐ[μ] f (min a b) :=
    (hfa j (hj.trans (min_le_left a b))).trans (hfa _ (min_le_left a b)).symm
  -- The strong bound is a weak Hardy bound.
  have hweak : ∀ ⦃a b : ℤ⦄, a ≤ b → ∀ ⦃g : ℤ → Ω → E⦄, MartingaleOnCover g ℱ μ →
      (∀ j ≤ a, g j = g a) → (∀ j, b ≤ j → g j = g b) → MemLp (g b) q μ →
      eLorentzNorm (martingaleTransform z v a g b) q ∞ μ ≤
        K * eLpNorm (runningMax g b) q μ := fun a b hab g hg hga hgb hgq ↦
    eLorentzNorm_top_le_eLpNorm.trans ((hK hab hg hga hgb hgq).trans (by
      gcongr
      exact eLpNorm_le_eLpNorm_runningMax le_rfl hgq.aestronglyMeasurable))
  -- Stop `f` at time `b`, which does not change its transform up to time `b`.
  have hf' := hf.min_const b
  have h := (hf'.eLpNorm_martingaleTransform_le_eLpNorm_iSup hz hv hab _).trans
    (hf'.eLpNorm_iSup_eNorm_martingaleTransform_le_eLpNorm_terminal_of_weak_hardy hq hq_top hp hz
      hv hweak hab
      (fun j hj ↦ by simpa [min_eq_left (hj.trans hab), min_eq_left hab] using hfa' j hj)
      (fun j hj ↦ .of_eq (by simp [min_eq_right hj])) (by simpa using hfp))
  have heq : martingaleTransform z v (min a b) (fun n ↦ f (min n b)) b =ᵐ[μ]
      martingaleTransform z v (min a b) f b :=
    martingaleTransform_congr_ae (.of_eq (by simp))
      fun j hj ↦ .of_eq (by simp [min_eq_left (mem_Ioc.1 hj).2])
  simpa [eLpNorm_congr_ae heq] using h

omit [CompleteSpace E] [SigmaFiniteFiltration μ ℱ] in
/-- The terminal weak norm is controlled by the strong finite-window maximum. -/
private theorem eLorentzNorm_transform_le_eLpNorm_iSup
    (hz : ∀ x, StronglyMeasurable[⨅ j, ℱ j] fun ω ↦ z ω x)
    (hv : ∀ j x, StronglyMeasurable[ℱ (j - 1)] fun ω ↦ v j ω x)
    {f : ℤ → Ω → E} (hf : MartingaleOnCover f ℱ μ) {a b : ℤ} (hab : a ≤ b)
    (p : ℝ≥0∞) : eLorentzNorm (martingaleTransform z v a f b) p ∞ μ ≤
      eLpNorm (fun ω ↦ ⨆ j ∈ Icc a b, ‖martingaleTransform z v a f j ω‖ₑ) p μ :=
  eLorentzNorm_top_le_eLpNorm.trans (hf.eLpNorm_martingaleTransform_le_eLpNorm_iSup hz hv hab p)

/-- A terminal weak Hardy bound at one finite exponent gives a maximal weak `L¹` bound
relative to the terminal `L¹` norm, uniformly over finite windows. -/
theorem MartingaleOnCover.eLorentzNorm_iSup_transform_le_of_weak_hardy
    {q : ℝ≥0∞} (hq : 1 ≤ q) (hq_top : q ≠ ∞) {K : ℝ≥0}
    (hz : ∀ x, StronglyMeasurable[⨅ j, ℱ j] fun ω ↦ z ω x)
    (hv : ∀ j x, StronglyMeasurable[ℱ (j - 1)] fun ω ↦ v j ω x)
    (hK : ∀ ⦃a b : ℤ⦄, a ≤ b → ∀ ⦃g : ℤ → Ω → E⦄, MartingaleOnCover g ℱ μ →
      (∀ j ≤ a, g j = g a) → (∀ j, b ≤ j → g j = g b) → MemLp (g b) q μ →
      eLorentzNorm (martingaleTransform z v a g b) q ∞ μ ≤
        K * eLpNorm (runningMax g b) q μ)
    {f : ℤ → Ω → E} (hf : MartingaleOnCover f ℱ μ) {a b : ℤ} (hab : a ≤ b)
    (ha : ∀ j ≤ a, f j =ᵐ[μ] f a) (hfb : Integrable (f b) μ) :
    eLorentzNorm
        (fun ω ↦ ⨆ j ≤ b, ‖martingaleTransform z v a f j ω‖ₑ) 1 ∞ μ ≤
      1632 * (ENNReal.ofReal (452 * (1 + 2 / q.toReal)) * K) * eLpNorm (f b) 1 μ := by
  let L : ℝ≥0 := NNReal.mk (452 * (1 + 2 / q.toReal)) (by positivity) * K
  have hL : (L : ℝ≥0∞) = ENNReal.ofReal (452 * (1 + 2 / q.toReal)) * K := by
    exact congrArg (fun r : ℝ≥0∞ ↦ r * (K : ℝ≥0∞))
      (ENNReal.coe_nnreal_eq (NNReal.mk (452 * (1 + 2 / q.toReal)) (by positivity)))
  have htwo : ∀ ⦃c d : ℤ⦄, c ≤ d → ∀ ⦃g : ℤ → Ω → E⦄, MartingaleOnCover g ℱ μ →
      (∀ j ≤ c, g j = g c) → (∀ j, d ≤ j → g j = g d) → MemLp (g d) (.ofReal 2) μ →
      eLorentzNorm (martingaleTransform z v c g d) (.ofReal 2) ∞ μ ≤
        L * eLpNorm (g d) (.ofReal 2) μ := by
    intro c d hcd g hg hgc hgd hgp
    have h := hg.eLpNorm_iSup_eNorm_martingaleTransform_le_eLpNorm_terminal_of_weak_hardy
      hq hq_top (by norm_num : (1 : ℝ) < 2) hz hv hK hcd
      (fun j hj ↦ .of_eq (hgc j hj)) (fun j hj ↦ .of_eq (hgd j hj)) hgp
    have hfactor : (113 : ℝ) * 2 * (1 + 2 / q.toReal) * (2 / (2 - 1)) =
        452 * (1 + 2 / q.toReal) := by ring
    exact (eLorentzNorm_transform_le_eLpNorm_iSup hz hv hg hcd _).trans
      (by simpa only [hL, hfactor] using h)
  have h := hf.eLorentzNorm_iSup_transform_le hab ha hfb
    (fun x ↦ (hz x).mono (iInf_le _ a)) hv (by norm_num : (1 : ℝ) ≤ 2)
    (K := L) (by
      intro c d hcd g hg hgc hgd hgp
      simpa only [← martingaleTransform_apply] using htwo hcd hg hgc hgd hgp)
  have hne : (2 : ℝ) ≠ 1 := by norm_num
  simpa only [hne, ite_false, ← martingaleTransform_apply, hL] using h

/-- Packaging of the Hardy endpoint estimate with the running maximum as input norm. -/
private theorem exists_maximal_hardy_bound {q : ℝ≥0∞} (hq : 1 ≤ q) (hqt : q ≠ ∞)
    {K : ℝ≥0} (hz : ∀ x, StronglyMeasurable[⨅ j, ℱ j] fun ω ↦ z ω x)
    (hv : ∀ j x, StronglyMeasurable[ℱ (j - 1)] fun ω ↦ v j ω x)
    (hK : ∀ ⦃a b : ℤ⦄, a ≤ b → ∀ ⦃f : ℤ → Ω → E⦄, MartingaleOnCover f ℱ μ →
      (∀ j ≤ a, f j = f a) → (∀ j, b ≤ j → f j = f b) → MemLp (f b) q μ →
      eLorentzNorm (martingaleTransform z v a f b) q ∞ μ ≤
        K * eLpNorm (runningMax f b) q μ) :
    ∃ L : ℝ≥0, ∀ ⦃a b : ℤ⦄, a ≤ b → ∀ ⦃f : ℤ → Ω → E⦄, MartingaleOnCover f ℱ μ →
      (∀ j ≤ a, f j = f a) → (∀ j, b ≤ j → f j = f b) → MemLp (f b) 1 μ →
      eLpNorm (fun ω ↦ ⨆ j ∈ Icc a b, ‖martingaleTransform z v a f j ω‖ₑ) 1 μ ≤
        L * eLpNorm (runningMax f b) 1 μ := by
  refine ⟨NNReal.mk (113 * (1 + 1 / q.toReal)) (by positivity) * K, ?_⟩
  intro a b hab f hf ha hb hfp
  have h := hf.eLpNorm_iSup_eNorm_martingaleTransform_le_of_weak_hardy hq hqt
    le_rfl (by norm_num) hz hv hK hab (fun j hj ↦ .of_eq (ha j hj))
    (fun j hj ↦ .of_eq (hb j hj)) hfp
  refine h.trans ?_
  rw [ENNReal.coe_mul, ENNReal.coe_nnreal_eq (NNReal.mk _ _)]
  simp only [ENNReal.toReal_one, mul_one]
  apply mul_le_mul_right
  exact eLpNorm_mono_eNorm (measurable_iSup_enorm
    (fun j _ ↦ hf.stronglyAdapted j)).aestronglyMeasurable fun ω ↦ by
      rw [eNorm_eq_self]
      exact iSup₂_le fun j hj ↦ eNorm_le_runningMax (mem_Icc.1 hj).2

/-- On finite martingale tests, a terminal weak Hardy bound at one finite exponent is
equivalent to each of: strong maximal `Lᵖ` bounds for every `1 < p < ∞`, the strong maximal
Hardy endpoint, and the maximal weak `L¹` endpoint. Every bound includes the initial value and
has a constant uniform over the windows and tests. The weak endpoint tests every integrable
terminal value; it does not require the input maximal function to be integrable. -/
theorem transform_boundedness_finite_tests_iff
    (hz : ∀ x, StronglyMeasurable[⨅ j, ℱ j] fun ω ↦ z ω x)
    (hv : ∀ j x, StronglyMeasurable[ℱ (j - 1)] fun ω ↦ v j ω x) :
    let bound := fun (p : ℝ≥0∞) (input : (ℤ → Ω → E) → ℤ → ℝ≥0∞)
        (output : (ℤ → Ω → E) → ℤ → ℤ → ℝ≥0∞) ↦
      ∃ K : ℝ≥0, ∀ ⦃a b : ℤ⦄, a ≤ b → ∀ ⦃f : ℤ → Ω → E⦄, MartingaleOnCover f ℱ μ →
        (∀ j ≤ a, f j = f a) → (∀ j, b ≤ j → f j = f b) → MemLp (f b) p μ →
        output f a b ≤ K * input f b
    let hardy := fun p (f : ℤ → Ω → E) b ↦ eLpNorm (runningMax f b) p μ
    let terminal := fun p (f : ℤ → Ω → E) b ↦ eLpNorm (f b) p μ
    let maximal := fun p (f : ℤ → Ω → E) a b ↦
      eLpNorm (fun ω ↦ ⨆ j ∈ Icc a b, ‖martingaleTransform z v a f j ω‖ₑ) p μ
    let weakHardy := ∃ q : ℝ≥0∞, 1 ≤ q ∧ q ≠ ∞ ∧ bound q (hardy q)
      (fun f a b ↦ eLorentzNorm (martingaleTransform z v a f b) q ∞ μ)
    (weakHardy ↔ ∀ p : ℝ, 1 < p → bound (.ofReal p) (terminal (.ofReal p))
      (maximal (.ofReal p))) ∧
    (weakHardy ↔ bound 1 (hardy 1) (maximal 1)) ∧
    (weakHardy ↔ bound 1 (terminal 1) (fun f a b ↦
      eLorentzNorm (fun ω ↦ ⨆ j ≤ b, ‖martingaleTransform z v a f j ω‖ₑ) 1 ∞ μ)) := by
  dsimp only
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro ⟨q, hq, hqt, K, hK⟩ p hp
    refine ⟨NNReal.mk (113 * p * (1 + p / q.toReal) * (p / (p - 1))) (by positivity) * K, ?_⟩
    intro a b hab f hf ha hb hfp
    rw [ENNReal.coe_mul, ENNReal.coe_nnreal_eq (NNReal.mk _ _)]
    exact hf.eLpNorm_iSup_eNorm_martingaleTransform_le_eLpNorm_terminal_of_weak_hardy
      hq hqt hp hz hv hK hab
      (fun j hj ↦ .of_eq (ha j hj)) (fun j hj ↦ .of_eq (hb j hj)) hfp
  · intro H
    obtain ⟨K, hK⟩ := H 2 (by norm_num)
    refine ⟨.ofReal 2, by norm_num, ENNReal.ofReal_ne_top, K, ?_⟩
    intro a b hab f hf ha hb hfp
    exact (eLorentzNorm_transform_le_eLpNorm_iSup hz hv hf hab _).trans ((hK hab hf ha hb hfp).trans
      (mul_le_mul_right (eLpNorm_le_eLpNorm_runningMax le_rfl
        ((hf.stronglyAdapted b).mono (ℱ.le b)).aestronglyMeasurable) _))
  · rintro ⟨q, hq, hqt, K, hK⟩
    exact exists_maximal_hardy_bound hq hqt hz hv hK
  · rintro ⟨K, hK⟩
    refine ⟨1, le_rfl, by norm_num, K, ?_⟩
    intro a b hab f hf ha hb hfp
    exact (eLorentzNorm_transform_le_eLpNorm_iSup hz hv hf hab _).trans (hK hab hf ha hb hfp)
  · rintro ⟨q, hq, hqt, K, hK⟩
    refine ⟨1632 * (NNReal.mk (452 * (1 + 2 / q.toReal)) (by positivity) * K), ?_⟩
    intro a b hab f hf ha _ hfp
    rw [ENNReal.coe_mul, ENNReal.coe_mul, ENNReal.coe_ofNat,
      ENNReal.coe_nnreal_eq (NNReal.mk _ _)]
    exact hf.eLorentzNorm_iSup_transform_le_of_weak_hardy hq hqt hz hv hK hab
      (fun j hj ↦ .of_eq (ha j hj)) (memLp_one_iff_integrable.1 hfp)
  · rintro ⟨K, hK⟩
    refine ⟨1, le_rfl, by norm_num, K, ?_⟩
    intro a b hab f hf ha hb hfp
    refine (eLorentzNorm_mono_eNorm_ae
      (stronglyMeasurable_terminal_transform hz hv hf hab).aestronglyMeasurable
      (.of_forall fun ω ↦ ?_)).trans ((hK hab hf ha hb hfp).trans ?_)
    · rw [eNorm_eq_self]
      exact le_iSup₂_of_le b le_rfl le_rfl
    · exact mul_le_mul_right (eLpNorm_le_eLpNorm_runningMax le_rfl
        ((hf.stronglyAdapted b).mono (ℱ.le b)).aestronglyMeasurable) _

end TauCeti
