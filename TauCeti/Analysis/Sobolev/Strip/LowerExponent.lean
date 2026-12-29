/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Strip.Cutoff
public import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
import TauCeti.Analysis.Fredholm.Kernel.Tail
import TauCeti.Analysis.Sobolev.Strip.SlowWeight
import TauCeti.MeasureTheory.Function.Lp.Complete
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Lowering the exponent of a solution of a first-order equation on the strip

Let `S` be a space of sections over the strip `ℝ × [0, 1]`, such as the sections with prescribed
boundary conditions or the sections of period one in `t`, and let
`W^{1,p} = TauCeti.StripSobolev.jetClosure p S` be the closure of their jets in `Lᵖ`. Let `D` be the
first-order operator of an essentially bounded coefficient field `M` on jets
(`TauCeti.jetOperator`). The strip has infinite measure, so for `q < p` neither `Lᵖ` nor `W^{1,p}`
is contained in the space of exponent `q`, and an element of `W^{1,p}` may fail to lie in `W^{1,q}`
because it decays too slowly.

The main result, `TauCeti.StripSobolev.exists_mem_jetClosure_ae_eq_of_isFredholm`, says that this
does not happen for solutions: if `1 ≤ q ≤ p`, `q < ∞`, `D : W^{1,q} → L^q` is Fredholm,
`x ∈ W^{1,p}` and `D x ∈ L^q`, then `x ∈ W^{1,q}`. No property of `D` at the exponent `p` is used,
nor that `D` is elliptic.

The proof multiplies `x` by the weights `w_ε(s) = (1 + (ε s)²)⁻¹`
(`TauCeti.StripSobolev.slowWeight`).

* The weights are integrable with `|w_ε'| ≤ ε w_ε`, so `w_ε x ∈ W^{1,q}` by Hölder's inequality.
* Since the kernel of a Fredholm operator is finite dimensional, its elements have uniformly small
  tails, and `‖y‖ ≤ C (‖D y‖ + ‖y‖_{L^q(|s| < R)})` on `W^{1,q}` for some `C` and `R`
  (`ContinuousLinearMap.IsFredholm.exists_eventually_norm_le_mul_add_indicatorMultiplication`).
* `D (w_ε x) = w_ε D x + w_ε' M (0, x, 0)`, whose last term is at most `ε ‖M‖ ‖w_ε x‖` in `L^q`. For
  small `ε` it is absorbed by the left-hand side of the estimate, so `w_ε x` is bounded in `W^{1,q}`
  uniformly in `ε`.
* By Fatou's lemma the jet of `x` is in `L^q`, and `w_ε x` tends to it in `L^q` as `ε → 0`.

For a Fredholm operator on the cylinder with the principal part of an auxiliary operator that is an
isomorphism at the lower exponent and surjective at the higher one, this is one half of the
independence of the kernel and the cokernel from the exponent, in
`TauCeti.Analysis.Sobolev.Cylinder.ExponentIndependence`.

## References

* R. B. Lockhart and R. C. McOwen, *Elliptic differential operators on noncompact manifolds*, Ann.
  Scuola Norm. Sup. Pisa Cl. Sci. (4) **12** (1985), 409–447.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), 143–229, Lecture 2.
-/

public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace TauCeti.StripSobolev

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
  {S : Submodule ℝ (ℝ × ℝ → V)}

/-! ### Weighted sections at a lower exponent -/

private theorem abs_deriv_slowWeight_le_one {ε : ℝ} (hε : 0 ≤ ε) (hε₁ : ε ≤ 1) (s : ℝ) :
    |deriv (slowWeight ε) s| ≤ 1 :=
  (abs_deriv_slowWeight_le ε s).trans ((mul_le_of_le_one_right (abs_nonneg ε)
    (slowWeight_le_one ε s)).trans (by rwa [abs_of_nonneg hε]))

/-- Pointwise, the jet of `w ξ` for the slow weight `w` is at most `2 w` times the jet of `ξ`. -/
private theorem norm_cutoffCoeff_slowWeight_le {ε : ℝ} (hε : 0 ≤ ε) (hε₁ : ε ≤ 1) (z : ℝ × ℝ)
    (v : V × V × V) :
    ‖cutoffCoeff V (slowWeight ε) z v‖ ≤ 2 * ‖slowWeight ε z.1 • v‖ := by
  have hw := slowWeight_pos ε z.1
  refine ((cutoffCoeff V (slowWeight ε) z).le_of_opNorm_le (norm_cutoffCoeff_le _ z) v).trans ?_
  rw [norm_smul, Real.norm_eq_abs, ← mul_assoc]
  gcongr
  rw [abs_of_pos hw]
  have h := abs_deriv_slowWeight_le ε z.1
  rw [abs_of_nonneg hε] at h
  nlinarith

omit [Fact (1 ≤ p)] in
/-- Multiplication by a slow weight carries `Lᵖ` jets to `L^q` jets for `q ≤ p`, by Hölder's
inequality: the `L^q` norm of the weighted jet is at most a constant times the `Lᵖ` norm. -/
private theorem exists_eLpNorm_cutoffCoeff_slowWeight_le (hqp : q ≤ p) {ε : ℝ} (hε : 0 < ε)
    (hε₁ : ε ≤ 1) : ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ f : ℝ × ℝ → V × V × V,
      AEStronglyMeasurable f stripMeasure →
        eLpNorm (fun z ↦ cutoffCoeff V (slowWeight ε) z (f z)) q stripMeasure ≤
          C * eLpNorm f p stripMeasure := by
  have hq : 1 ≤ q := Fact.out
  set r : ℝ≥0∞ := (q⁻¹ - p⁻¹)⁻¹
  have hr : 1 ≤ r := ENNReal.one_le_inv.2 (tsub_le_self.trans (ENNReal.inv_le_one.2 hq))
  have : ENNReal.HolderTriple r p q :=
    ⟨by rw [inv_inv, tsub_add_cancel_of_le (ENNReal.inv_le_inv.2 hqp)]⟩
  have hw := memLp_slowWeight_fst hε.ne' hr
  refine ⟨2 * eLpNorm (fun z : ℝ × ℝ ↦ slowWeight ε z.1) r stripMeasure,
    ENNReal.mul_ne_top ENNReal.ofNat_ne_top hw.eLpNorm_ne_top, fun f hf ↦ ?_⟩
  have hm : AEStronglyMeasurable (fun z ↦ cutoffCoeff V (slowWeight ε) z (f z)) stripMeasure :=
    ContinuousLinearMap.aestronglyMeasurable_comp₂ (.id ℝ (V × V × V →L[ℝ] V × V × V))
      (memLp_cutoffCoeff (contDiff_slowWeight ε) (abs_slowWeight_le_one ε)
        (abs_deriv_slowWeight_le_one hε.le hε₁)).aestronglyMeasurable hf
  calc _ ≤ ENNReal.ofReal 2 *
        eLpNorm ((fun z : ℝ × ℝ ↦ slowWeight ε z.1) • f) q stripMeasure :=
        eLpNorm_le_mul_eLpNorm_of_ae_le_mul hm
          (ae_of_all _ fun z ↦ norm_cutoffCoeff_slowWeight_le hε.le hε₁ z (f z)) q
    _ ≤ _ := by
        rw [ENNReal.ofReal_ofNat, mul_assoc]
        gcongr
        exact eLpNorm_smul_le_mul_eLpNorm hw.aestronglyMeasurable hf

variable [HasLpJets p S] [HasLpJets q S] [IsCutoffInvariant S]

/-- For `q ≤ p`, multiplying an element of `W^{1,p}` by a slow weight gives an element of
`W^{1,q}`. -/
private theorem exists_ae_eq_cutoffCoeff_slowWeight (hqp : q ≤ p) {ε : ℝ} (hε : 0 < ε)
    (hε₁ : ε ≤ 1) (x : jetClosure p S) :
    ∃ y : jetClosure q S, (y : Lp (V × V × V) q stripMeasure) =ᵐ[stripMeasure]
      fun z ↦ cutoffCoeff V (slowWeight ε) z ((x : Lp (V × V × V) p stripMeasure) z) := by
  obtain ⟨C, hC, hCf⟩ := exists_eLpNorm_cutoffCoeff_slowWeight_le (V := V) hqp hε hε₁
  have hmem (f : Lp (V × V × V) p stripMeasure) :
      MemLp (fun z ↦ cutoffCoeff V (slowWeight ε) z (f z)) q stripMeasure :=
    (memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans_le Fact.out).ne').2
      ((hCf f (Lp.aestronglyMeasurable f)).trans_lt
        (ENNReal.mul_lt_top hC.lt_top (Lp.eLpNorm_lt_top f)))
  obtain ⟨ξ, hξ⟩ := exists_seq_tendsto_toJetClosure x
  have hξ' : Tendsto (fun n ↦ jetLp p S (ξ n)) atTop (𝓝 (x : Lp (V × V × V) p stripMeasure)) :=
    ((continuous_subtypeVal.tendsto x).comp hξ).congr fun n ↦ coe_toJetClosure (ξ n)
  refine ⟨⟨(hmem x).toLp _, (isClosed_jetClosure q S).mem_of_tendsto
    (f := fun n ↦ (hmem (jetLp p S (ξ n))).toLp _) (b := atTop) ?_ (.of_forall fun n ↦ ?_)⟩,
      (hmem x).coeFn_toLp⟩
  · -- The weighted jets converge in `L^q` by the weighted Hölder inequality.
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm'']
    have hlim := ENNReal.Tendsto.const_mul (a := C)
      ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).1 hξ') (.inr hC)
    rw [mul_zero] at hlim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ ↦ zero_le)
      fun n ↦ (eLpNorm_congr_ae (.of_forall fun z ↦ ?_)).trans_le (hCf _
        ((Lp.aestronglyMeasurable _).sub (Lp.aestronglyMeasurable _)))
    simp only [Pi.sub_apply, map_sub]
  · -- The weighted jet of a section of `S` is the jet of the weighted section.
    have h : (hmem (jetLp p S (ξ n))).toLp _ = jetLp q S
        ⟨_, IsCutoffInvariant.smul_fst_mem _ (ξ n).property _ (contDiff_slowWeight ε)⟩ := by
      refine Lp.ext ((hmem _).coeFn_toLp.trans ?_)
      have h₁ := coeFn_jetOperator (memLp_cutoffCoeff (V := V)
        (contDiff_slowWeight ε) (abs_slowWeight_le_one ε)
        (abs_deriv_slowWeight_le_one hε.le hε₁)) (jetLp p S (ξ n))
      rw [jetOperator_cutoffCoeff_jetLp p (contDiff_slowWeight ε) (abs_slowWeight_le_one ε)
        (abs_deriv_slowWeight_le_one hε.le hε₁)] at h₁
      exact h₁.symm.trans ((coeFn_jetLp p _).trans (coeFn_jetLp q _).symm)
    rw [h]
    exact jetLp_mem_jetClosure _

/-! ### Lowering the exponent -/

variable {M : ℝ × ℝ → V × V × V →L[ℝ] W}

omit [IsCutoffInvariant S] in
/-- **The uniform bound for the weighted sections.** Let `D`, the operator of `M` on `W^{1,q}`,
satisfy the semi-Fredholm estimate with constants `C` and `R`, let `x` be an `Lᵖ` jet with `M x`
represented by `g ∈ L^q` and with part on `{|s| < R}` represented by `h ∈ L^q`, and let
`y ∈ W^{1,q}` be `w x` for a slow weight `w` of slope `ε` with `C ε ‖M‖ ≤ 1 / 2`. Then `‖y‖` is
bounded independently of `ε`. -/
private theorem norm_le_of_ae_eq_cutoffCoeff_slowWeight (hM : MemLp M ∞ stripMeasure) {C : ℝ}
    (hC : 0 ≤ C) {A : Set (ℝ × ℝ)} (hA : MeasurableSet A)
    (hest : ∀ y : jetClosure q S, ‖y‖ ≤ C *
      (‖jetOperator q stripMeasure M (y : Lp (V × V × V) q stripMeasure)‖ +
        ‖Lp.indicatorMultiplication ℝ q hA (y : Lp (V × V × V) q stripMeasure)‖))
    {f : ℝ × ℝ → V × V × V} {g : Lp W q stripMeasure} (hg : g =ᵐ[stripMeasure] fun z ↦ M z (f z))
    {h : Lp (V × V × V) q stripMeasure} (hh : h =ᵐ[stripMeasure] A.indicator f) {ε : ℝ}
    (hε : 0 ≤ ε) (hε₁ : ε ≤ 1) (hεC : C * (ε * lpNorm M ∞ stripMeasure) ≤ 1 / 2)
    {y : jetClosure q S} (hy : (y : Lp (V × V × V) q stripMeasure) =ᵐ[stripMeasure]
      fun z ↦ cutoffCoeff V (slowWeight ε) z (f z)) :
    ‖y‖ ≤ 2 * C * (‖g‖ + 2 * ‖h‖) := by
  set K := lpNorm M ∞ stripMeasure
  have hK : 0 ≤ K := lpNorm_nonneg
  -- `D (w x) = w M x + w' M (0, x, 0)`, and `|w'| ≤ ε w`.
  have hD : ‖jetOperator q stripMeasure M (y : Lp (V × V × V) q stripMeasure)‖ ≤
      1 * ‖g‖ + ε * K * ‖(y : Lp (V × V × V) q stripMeasure)‖ := by
    refine Lp.norm_le_add_of_ae_norm_le zero_le_one (by positivity) ?_
    filter_upwards [coeFn_jetOperator hM (y : Lp (V × V × V) q stripMeasure), hy, hg,
      ae_le_lpNorm_exponent_top hM] with z h₁ h₂ h₃ h₄
    have hw := slowWeight_pos ε z.1
    have h₅ : ‖((0 : V), (f z).1, (0 : V))‖ = ‖(f z).1‖ := by simp [Prod.norm_def]
    have h₆ : slowWeight ε z.1 * ‖(f z).1‖ ≤ ‖cutoffCoeff V (slowWeight ε) z (f z)‖ := by
      refine Eq.trans_le ?_ (norm_fst_le _)
      rw [cutoffCoeff_apply, norm_smul, Real.norm_of_nonneg hw.le]
    rw [h₁, h₂, (M z).apply_cutoffCoeff, h₃]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Real.norm_of_nonneg hw.le]
      gcongr
      exact slowWeight_le_one ε z.1
    · calc ‖deriv (slowWeight ε) z.1 • M z (0, (f z).1, 0)‖
          ≤ (ε * slowWeight ε z.1) * (K * ‖(f z).1‖) := by
            rw [norm_smul, Real.norm_eq_abs, ← h₅]
            gcongr
            exacts [(abs_deriv_slowWeight_le ε z.1).trans_eq (by rw [abs_of_nonneg hε]),
              (M z).le_of_opNorm_le h₄ _]
        _ = ε * K * (slowWeight ε z.1 * ‖(f z).1‖) := by ring
        _ ≤ _ := by gcongr
  have hP : ‖Lp.indicatorMultiplication ℝ q hA (y : Lp (V × V × V) q stripMeasure)‖ ≤
      2 * ‖h‖ := by
    refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
    filter_upwards [Lp.indicatorMultiplication_ae (𝕜 := ℝ) hA
      (y : Lp (V × V × V) q stripMeasure), hy, hh] with z h₁ h₂ h₃
    rw [h₁, h₃]
    by_cases hz : z ∈ A
    · rw [indicator_of_mem hz, indicator_of_mem hz, h₂]
      refine (norm_cutoffCoeff_slowWeight_le hε hε₁ z (f z)).trans ?_
      gcongr
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) (abs_slowWeight_le_one ε z.1)
    · simp [indicator_of_notMem hz]
  rw [Submodule.norm_coe] at hD
  have h₁ := (hest y).trans (mul_le_mul_of_nonneg_left (add_le_add hD hP) hC)
  nlinarith [mul_le_mul_of_nonneg_right hεC (norm_nonneg y)]

omit [NormedSpace ℝ V] [Fact (1 ≤ p)] [Fact (1 ≤ q)] in
/-- An `Lᵖ` function on the strip is in `L^q` on `{|s| < R}` for `q ≤ p`, since this set has finite
measure. -/
private theorem memLp_indicator_abs_fst_lt (hqp : q ≤ p) {f : ℝ × ℝ → V}
    (hf : MemLp f p stripMeasure) (R : ℝ) :
    MemLp ({z : ℝ × ℝ | R ≤ |z.1|}ᶜ.indicator f) q stripMeasure := by
  have hA : MeasurableSet {z : ℝ × ℝ | R ≤ |z.1|}ᶜ := (measurableSet_le measurable_const
    (continuous_abs.measurable.comp measurable_fst)).compl
  have hA_fin : stripMeasure {z : ℝ × ℝ | R ≤ |z.1|}ᶜ ≠ ∞ := by
    rw [Measure.restrict_apply hA]
    refine ((measure_mono (t := Icc (-R) R ×ˢ Icc (0 : ℝ) 1) fun z hz ↦ ?_).trans_lt
      (isCompact_Icc.prod isCompact_Icc).measure_lt_top).ne
    have h : |z.1| < R := not_le.1 hz.1
    exact ⟨abs_le.1 h.le, hz.2.2⟩
  exact (hf.indicator hA.nullMeasurableSet).mono_exponent_of_measure_support_ne_top
    (fun z hz ↦ indicator_of_notMem hz _) hA_fin hqp

/-- A sequence of slopes in `(0, 1]` tending to zero with `C ε_n K ≤ 1 / 2`. -/
private theorem exists_seq_slope {C K : ℝ} (hC : 0 ≤ C) (hK : 0 ≤ K) :
    ∃ ε : ℕ → ℝ, (∀ n, 0 < ε n) ∧ (∀ n, ε n ≤ 1) ∧ (∀ n, C * (ε n * K) ≤ 1 / 2) ∧
      Tendsto ε atTop (𝓝 0) := by
  have hle (n : ℕ) : 1 / (2 * (C + 1) * (K + 1)) * (1 / ((n : ℝ) + 1)) ≤
      1 / (2 * (C + 1) * (K + 1)) :=
    mul_le_of_le_one_right (by positivity)
      ((div_le_one (by positivity)).2 (le_add_of_nonneg_left n.cast_nonneg))
  refine ⟨fun n ↦ 1 / (2 * (C + 1) * (K + 1)) * (1 / ((n : ℝ) + 1)), fun n ↦ by positivity,
    fun n ↦ (hle n).trans ((div_le_one (by positivity)).2 (by nlinarith [mul_nonneg hC hK])),
    fun n ↦ ?_, ?_⟩
  · calc _ ≤ C * (1 / (2 * (C + 1) * (K + 1)) * K) := by gcongr; exact hle n
      _ = C * K / (2 * (C + 1) * (K + 1)) := by ring
      _ ≤ 1 / 2 := by rw [div_le_iff₀ (by positivity)]; nlinarith [mul_nonneg hC hK]
  · simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (1 / (2 * (C + 1) * (K + 1)))

/-- The jets of the weighted sections converge pointwise to the jet of the section as the slope of
the weights tends to zero. -/
private theorem tendsto_cutoffCoeff_slowWeight {ε : ℕ → ℝ} (hεlim : Tendsto ε atTop (𝓝 0))
    (z : ℝ × ℝ) (v : V × V × V) :
    Tendsto (fun n ↦ cutoffCoeff V (slowWeight (ε n)) z v) atTop (𝓝 v) := by
  have h₁ : Tendsto (fun n ↦ slowWeight (ε n) z.1) atTop (𝓝 1) :=
    (tendsto_slowWeight_nhds_zero_nhds_one z.1).comp hεlim
  have h₂ : Tendsto (fun n ↦ deriv (slowWeight (ε n)) z.1) atTop (𝓝 0) :=
    squeeze_zero_norm (fun n ↦ (abs_deriv_slowWeight_le (ε n) z.1).trans
      (mul_le_of_le_one_right (abs_nonneg _) (slowWeight_le_one _ _)))
        (by simpa using hεlim.abs)
  simpa [cutoffCoeff_def] using (h₁.smul_const v).add (h₂.smul_const (sSlot V v))

/-- **Lowering the exponent.** Let `1 ≤ q ≤ p` with `q < ∞`, let `S` be a space of sections over
the strip with `Lᵖ` and `L^q` jets that is invariant under cutoffs in `s`, and let the first-order
operator `D` of an essentially bounded coefficient field `M` be Fredholm from `W^{1,q}` to `L^q`.
If `x ∈ W^{1,p}` and `D x ∈ L^q`, then `x ∈ W^{1,q}`. In particular the solutions of `D x = 0` in
`W^{1,p}` lie in `W^{1,q}`. -/
theorem exists_mem_jetClosure_ae_eq_of_isFredholm (hqp : q ≤ p) (hq : q ≠ ∞)
    (hM : MemLp M ∞ stripMeasure)
    (hD : ((jetOperator q stripMeasure M).comp (jetClosure q S).subtypeL).IsFredholm)
    (x : jetClosure p S) (hx : MemLp (jetOperator p stripMeasure M
      (x : Lp (V × V × V) p stripMeasure)) q stripMeasure) :
    ∃ y : jetClosure q S, (y : Lp (V × V × V) q stripMeasure) =ᵐ[stripMeasure]
      (x : Lp (V × V × V) p stripMeasure) := by
  -- The semi-Fredholm estimate, away from the tails `{R ≤ |s|}`.
  have hm (R : ℝ) : MeasurableSet {z : ℝ × ℝ | R ≤ |z.1|} :=
    measurableSet_le measurable_const (continuous_abs.measurable.comp measurable_fst)
  obtain ⟨C, hC, hest⟩ := hD.exists_eventually_norm_le_mul_add_indicatorMultiplication hq hm
    (fun a b hab z (hz : b ≤ |z.1|) ↦ hab.trans hz) (eq_empty_of_forall_notMem fun z hz ↦ by
      have := mem_iInter.1 hz (|z.1| + 1)
      simp only [mem_ofPred_eq] at this
      linarith)
  obtain ⟨R, hest⟩ := hest.exists
  set A : Set (ℝ × ℝ) := {z : ℝ × ℝ | R ≤ |z.1|}ᶜ
  have hA : MeasurableSet A := (hm R).compl
  set f : ℝ × ℝ → V × V × V := ⇑(x : Lp (V × V × V) p stripMeasure)
  set K := lpNorm M ∞ stripMeasure
  have hK : 0 ≤ K := lpNorm_nonneg
  have hAf : MemLp (A.indicator f) q stripMeasure := memLp_indicator_abs_fst_lt hqp (Lp.memLp _) R
  -- The weighted sections `w_n x` with weights `w_n → 1`, uniformly bounded in `W^{1,q}`.
  obtain ⟨ε, hε₀, hε₁, hεC, hεlim⟩ := exists_seq_slope hC hK
  choose y hy using fun n ↦ exists_ae_eq_cutoffCoeff_slowWeight (q := q) hqp (hε₀ n) (hε₁ n) x
  have hbound (n : ℕ) : ‖y n‖ ≤ 2 * C * (‖hx.toLp _‖ + 2 * ‖hAf.toLp _‖) :=
    norm_le_of_ae_eq_cutoffCoeff_slowWeight hM hC hA hest
      (hx.coeFn_toLp.trans (coeFn_jetOperator hM _)) hAf.coeFn_toLp (hε₀ n).le (hε₁ n) (hεC n)
      (hy n)
  have hlim : ∀ᵐ z ∂stripMeasure, Tendsto (fun n ↦ cutoffCoeff V (slowWeight (ε n)) z (f z))
      atTop (𝓝 (f z)) := .of_forall fun z ↦ tendsto_cutoffCoeff_slowWeight hεlim z (f z)
  -- By Fatou's lemma `f` lies in `L^q`, and the weighted sections converge to it in `L^q`.
  have hf : MemLp f q stripMeasure := by
    rw [memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans_le Fact.out).ne']
    refine (eLpNorm_le_of_ae_tendsto_of_frequently_le hlim
      (C := ENNReal.ofReal (2 * C * (‖hx.toLp _‖ + 2 * ‖hAf.toLp _‖)))
      (.of_forall fun n ↦ ?_)).trans_lt ENNReal.ofReal_lt_top
    rw [← eLpNorm_congr_ae (hy n), ← Lp.eNorm_def, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hbound n)
  refine ⟨⟨hf.toLp f, (isClosed_jetClosure q S).mem_of_tendsto (f := fun n ↦
    (y n : Lp (V × V × V) q stripMeasure)) (b := atTop) ?_ (.of_forall fun n ↦ (y n).property)⟩,
    hf.coeFn_toLp⟩
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
  refine (tendsto_eLpNorm_sub_of_ae_tendsto_of_eNorm_le hq (f := fun n ↦
    ⇑(y n : Lp (V × V × V) q stripMeasure)) (g := f) (.of_forall fun n ↦
      Lp.aestronglyMeasurable _) (M := fun z ↦ ‖(2 : ℝ) • f z‖ₑ)
        (hf.const_smul (2 : ℝ)).eNorm (.of_forall fun n ↦ ?_) ?_).congr
        fun n ↦ eLpNorm_congr_ae ((EventuallyEq.refl _ _).sub hf.coeFn_toLp.symm)
  · filter_upwards [hy n] with z hz
    rw [hz]
    refine eNorm_le_iff_norm_le.2 ((norm_cutoffCoeff_slowWeight_le (hε₀ n).le (hε₁ n) z _).trans ?_)
    rw [norm_smul, norm_smul, Real.norm_ofNat, Real.norm_eq_abs]
    gcongr
    exact mul_le_of_le_one_left (norm_nonneg _) (abs_slowWeight_le_one _ _)
  · filter_upwards [hlim, ae_all_iff.2 hy] with z hz hyz
    exact hz.congr fun n ↦ (hyz n).symm

end TauCeti.StripSobolev
