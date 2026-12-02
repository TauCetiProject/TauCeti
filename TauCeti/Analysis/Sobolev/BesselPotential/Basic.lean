/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Wkp.Basic
public import Mathlib.Analysis.Distribution.Sobolev
public import TauCeti.Analysis.Distribution.Sobolev
import TauCeti.Analysis.Calculus.IteratedFDeriv.Lp
import TauCeti.Analysis.Distribution.SchwartzSpace.Deriv
import TauCeti.Analysis.Sobolev.WeakDeriv.TemperedDistribution
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Basic
import TauCeti.MeasureTheory.Function.Lp.CastMeasure

/-!
# Bessel-potential and weak-derivative Sobolev spaces agree

This file proves that the Fourier-theoretic and weak-derivative definitions of integer-order
`Lᵖ` Sobolev regularity on the whole space agree for `1 < p < ∞` (Calderón's theorem): for every
natural number `k`, a real `Lᵖ` function lies in Mathlib's Bessel-potential space `H^{k,p}(ℝⁿ)`
exactly when it is the value of an element of the weak-derivative Sobolev space `W^{k,p}(ℝⁿ)`.
The two scales differ at `p = 1` and `p = ∞`.

Both scales are described by first derivatives. A tempered distribution lies in `H^{k+1,p}` when
it lies in `Lᵖ` and its directional derivatives lie in `H^{k,p}`
(`TemperedDistribution.memSobolev_natCast_add_one_iff`, which rests on the Mihlin–Hörmander
multiplier theorem when `p ≠ 2`), and a function lies in `W^{k+1,p}` when its directional weak
derivatives lie in `W^{k,p}` (`TauCeti.Wkp.exists_value_eq_iff_forall_exists_hasWeakLineDerivOn`).
On the whole space, weak derivatives are tempered-distributional derivatives
(`TauCeti.hasWeakLineDerivOn_iff_lineDerivOp_toTemperedDistribution_ofReal_eq`), and an `Lᵖ`
derivative of a real function has a real representative. Induction on `k` then matches the two
descriptions.

## Main declarations

* `MeasureTheory.Lp.exists_lineDerivOp_toTemperedDistribution_ofReal_eq_of_memSobolev_zero`:
  an order-zero Bessel-potential representative of a derivative of a real `Lᵖ` function may be
  chosen real.
* `MeasureTheory.Lp.memSobolev_natCast_iff_exists_wkp_value_eq`: `H^{k,p}(ℝⁿ) = W^{k,p}(ℝⁿ)` for
  every natural `k` and `1 < p < ∞`.
* `TemperedDistribution.exists_wkp_value_ae_eq_of_mem_realSobolevFunctions` and
  `TauCeti.Wkp.value_mem_realSobolevFunctions`: the same identification for real functions given
  up to null sets.
* `TemperedDistribution.exists_w1p_value_ae_eq_of_mem_realSobolevFunctions`: a real function in
  `H^{s,p}(ℝⁿ)`, `s ≥ 1`, is almost everywhere the value of an element of `W^{1,p}(ℝⁿ)`.
* `TemperedDistribution.fderiv_apply_mem_realSobolevFunctions`: the classical directional
  derivatives of a real `C¹` function in `H^{s+1,p}`, `s ≥ 0`, lie in `H^{s,p}`.
* `TemperedDistribution.mem_realSobolevFunctions_add_one_of_fderiv_apply`: conversely, a real `C¹`
  function in `H^{s,p}` whose classical directional derivatives lie in `H^{s,p}` lies in
  `H^{s+1,p}`.
* `TemperedDistribution.mem_realSobolevFunctions_natCast_of_memLp_iteratedFDeriv`: a real `Cᵏ`
  function whose classical derivatives through order `k` lie in `Lᵖ` lies in `H^{k,p}`.

## References

* A.-P. Calderón, *Lebesgue spaces of differentiable functions and distributions*, Proc. Sympos.
  Pure Math. **4** (1961), 33–49.
* E. M. Stein, *Singular Integrals and Differentiability Properties of Functions*, Chapter V, §3.
* L. C. Evans, *Partial Differential Equations*, Chapter 5, §5.8.
* M. Taylor, *Partial Differential Equations I*, Chapter 4.
-/

public section

noncomputable section

namespace MeasureTheory.Lp

open Module TauCeti TemperedDistribution TopologicalSpace
open scoped ENNReal LineDeriv SchwartzMap

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E]

/-- If the derivative in direction `v` of the tempered distribution associated to a real `Lᵖ`
function has Bessel-potential order zero, then it is represented by a real `Lᵖ` function.

This real representative makes the derivative available to the real weak-gradient interface. -/
theorem exists_lineDerivOp_toTemperedDistribution_ofReal_eq_of_memSobolev_zero
    {p : ENNReal} [Fact (1 ≤ p)]
    (u : Lp ℝ p (volume : Measure E)) (v : E)
    (h : MemSobolev 0 p
      (∂_{v} (Lp.toTemperedDistribution (Complex.ofRealCLM.compLp u)))) :
    ∃ u' : Lp ℝ p (volume : Measure E),
      ∂_{v} (Lp.toTemperedDistribution (Complex.ofRealCLM.compLp u)) =
        Lp.toTemperedDistribution (Complex.ofRealCLM.compLp u') := by
  obtain ⟨z, hz⟩ := memSobolev_zero_iff.mp h
  refine ⟨Complex.reCLM.compLp z,
    (hasWeakLineDerivOn_iff_lineDerivOp_toTemperedDistribution_ofReal_eq u _ v).mp ?_⟩
  have hw := ((hasWeakLineDerivOn_iff_lineDerivOp_toTemperedDistribution_eq _ z v).mpr
    hz).clm_comp Complex.reCLM
  refine (hw.congr_ae ?_).congr_ae_deriv ?_ <;> simp only [Opens.coe_top, Measure.restrict_univ]
  · filter_upwards [Complex.ofRealCLM.coeFn_compLp u] with x hx
    simp [hx]
  · filter_upwards [Complex.reCLM.coeFn_compLp z] with x hx
    simp [hx]

/-- **Weak-derivative and Bessel-potential Sobolev spaces agree** (Calderón). For `1 < p < ∞` and
every natural order `k`, a real `Lᵖ` function lies in Mathlib's Bessel-potential space
`H^{k,p}(ℝⁿ)` exactly when it is the value of an element of the weak-derivative Sobolev space
`W^{k,p}(ℝⁿ)`. -/
theorem memSobolev_natCast_iff_exists_wkp_value_eq {p : ENNReal} [Fact (1 ≤ p)] (hp : 1 < p)
    (hp_top : p ≠ ⊤) (k : ℕ) (u : Lp ℝ p (volume : Measure E)) :
    MemSobolev k p (Lp.toTemperedDistribution (Complex.ofRealCLM.compLp u)) ↔
      ∃ w : Wkp volume ⊤ p k, (Wkp.value k w : E → ℝ) =ᵐ[volume] u := by
  have hvolume : (volume : Measure E) = volume.restrict ((⊤ : Opens E) : Set E) := by simp
  induction k generalizing u with
  | zero =>
      simp only [CharP.cast_eq_zero]
      exact ⟨fun _ => ⟨castLpₗᵢ (𝕜 := ℝ) hvolume u, .of_forall fun x => by
          rw [Wkp.value_zero]
          exact coeFn_castLpₗᵢ _ _ x⟩,
        fun _ => memSobolev_zero_iff.mpr ⟨_, rfl⟩⟩
  | succ k ih =>
      -- Both sides are characterised by the directional derivatives of `u`: Bessel-potential
      -- regularity by `memSobolev_natCast_add_one_iff`, weak regularity by
      -- `Wkp.exists_value_eq_iff_forall_exists_hasWeakLineDerivOn`. The two notions of derivative
      -- agree by `hasWeakLineDerivOn_iff_lineDerivOp_toTemperedDistribution_ofReal_eq`.
      set uTop : Lp ℝ p (volume.restrict ((⊤ : Opens E) : Set E)) :=
        castLpₗᵢ (𝕜 := ℝ) hvolume u
      have hcoe : ∀ x, uTop x = u x := coeFn_castLpₗᵢ hvolume u
      have hvalue : (∃ w : Wkp volume ⊤ p (k + 1), (Wkp.value (k + 1) w : E → ℝ) =ᵐ[volume] u) ↔
          ∃ w : Wkp volume ⊤ p (k + 1), Wkp.value (k + 1) w = uTop := by
        refine exists_congr fun w => ⟨fun h => Lp.ext ?_, fun h => ?_⟩
        · exact Filter.EventuallyEq.trans (ae_restrict_of_ae h) (.of_forall fun x => (hcoe x).symm)
        · rw [h]
          exact .of_forall hcoe
      rw [Nat.cast_succ, TemperedDistribution.memSobolev_natCast_add_one_iff hp hp_top, hvalue,
        Wkp.exists_value_eq_iff_forall_exists_hasWeakLineDerivOn]
      refine ⟨fun h v => ?_, fun h => ⟨memSobolev_zero_iff.mpr ⟨_, rfl⟩, fun v => ?_⟩⟩
      · -- an `H^{k,p}` derivative is an `Lᵖ` function, hence by induction the value of a
        -- `W^{k,p}` function
        obtain ⟨u', hu'⟩ :=
          exists_lineDerivOp_toTemperedDistribution_ofReal_eq_of_memSobolev_zero u v
            ((h.2 v).mono_of_one_lt hp hp_top (Nat.cast_nonneg k))
        obtain ⟨d, hd⟩ := (ih u').mp (hu' ▸ h.2 v)
        refine ⟨d, ?_⟩
        have hline := (hasWeakLineDerivOn_iff_lineDerivOp_toTemperedDistribution_ofReal_eq
          u u' v).mpr hu'
        exact (hline.congr_ae (.of_forall fun x => (hcoe x).symm)).congr_ae_deriv
          (by simpa only [Opens.coe_top, Measure.restrict_univ] using hd.symm)
      · obtain ⟨d, hd⟩ := h v
        set u' : Lp ℝ p (volume : Measure E) := castLpₗᵢ (𝕜 := ℝ) hvolume.symm (Wkp.value k d)
        have hline : HasWeakLineDerivOn volume ⊤ u u' v :=
          (hd.congr_ae (.of_forall hcoe)).congr_ae_deriv
            (.of_forall fun x => (coeFn_castLpₗᵢ hvolume.symm _ x).symm)
        rw [(hasWeakLineDerivOn_iff_lineDerivOp_toTemperedDistribution_ofReal_eq u u' v).mp hline]
        exact (ih u').mpr ⟨d, .of_forall fun x => (coeFn_castLpₗᵢ hvolume.symm _ x).symm⟩

end MeasureTheory.Lp

namespace TemperedDistribution

open MeasureTheory TauCeti TopologicalSpace
open scoped ENNReal LineDeriv

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E]

/-- **Bessel-potential functions of order at least `k` are `W^{k,p}` values.** For `1 < p < ∞`
and a natural `k ≤ s`, a real function in `H^{s,p}(ℝⁿ)` agrees almost everywhere with the value of
an element of the weak-derivative Sobolev space `W^{k,p}(ℝⁿ)`. -/
theorem exists_wkp_value_ae_eq_of_mem_realSobolevFunctions {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ⊤) {k : ℕ} {s : ℝ} (hks : (k : ℝ) ≤ s) {f : E → ℝ}
    (hf : f ∈ realSobolevFunctions E s p) :
    ∃ w : Wkp (volume : Measure E) ⊤ p k, (Wkp.value k w : E → ℝ) =ᵐ[volume] f := by
  obtain ⟨u, hu, hk⟩ := mem_realSobolevFunctions.1 (realSobolevFunctions_mono hp hp_top hks hf)
  obtain ⟨w, hw⟩ := (Lp.memSobolev_natCast_iff_exists_wkp_value_eq hp hp_top k u).1 hk
  exact ⟨w, hw.trans hu⟩

/-- **`W^{k,p}` values are Bessel-potential functions of order `k`.** For `1 < p < ∞`, the value
of an element of the weak-derivative Sobolev space `W^{k,p}(ℝⁿ)` lies in `H^{k,p}(ℝⁿ)`. -/
theorem _root_.TauCeti.Wkp.value_mem_realSobolevFunctions {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ⊤) {k : ℕ} (w : Wkp (volume : Measure E) ⊤ p k) :
    (Wkp.value k w : E → ℝ) ∈ realSobolevFunctions E k p := by
  have hm := Wkp.memLp_value k w
  exact mem_realSobolevFunctions.2 ⟨hm.toLp _, hm.coeFn_toLp,
    (Lp.memSobolev_natCast_iff_exists_wkp_value_eq hp hp_top k _).2 ⟨w, hm.coeFn_toLp.symm⟩⟩

/-- **Bessel-potential functions of order at least one are `W^{1,p}` values.** For `1 < p < ∞`
and `s ≥ 1`, a real function in `H^{s,p}(ℝⁿ)` agrees almost everywhere with the value of an
element of the weak-derivative Sobolev space `W^{1,p}(ℝⁿ)`. -/
theorem exists_w1p_value_ae_eq_of_mem_realSobolevFunctions {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ⊤) {s : ℝ} (hs : 1 ≤ s) {f : E → ℝ}
    (hf : f ∈ realSobolevFunctions E s p) :
    ∃ w : W1p (volume : Measure E) ⊤ p, (W1p.value w : E → ℝ) =ᵐ[volume] f := by
  obtain ⟨w, hw⟩ := exists_wkp_value_ae_eq_of_mem_realSobolevFunctions hp hp_top (k := 1)
    (by exact_mod_cast hs) hf
  exact ⟨Wkp.firstOrder 0 w, by rw [Wkp.value_firstOrder]; exact hw⟩

/-- **Classical derivatives of Sobolev functions.** For `1 < p < ∞` and `s ≥ 0`, each classical
directional derivative of a real `C¹` function in `H^{s+1,p}` lies in `H^{s,p}`: the
distributional derivative lies in `H^{s,p} ⊆ Lᵖ`, so it is a weak derivative, and a continuous
classical derivative agrees with it almost everywhere. -/
theorem fderiv_apply_mem_realSobolevFunctions {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p)
    (hp_top : p ≠ ∞) {s : ℝ} (hs : 0 ≤ s) {f : E → ℝ} (hf : ContDiff ℝ 1 f)
    (hmem : f ∈ realSobolevFunctions E (s + 1) p) (v : E) :
    (fun x ↦ fderiv ℝ f x v) ∈ realSobolevFunctions E s p := by
  obtain ⟨u, huf, hu⟩ := mem_realSobolevFunctions.1 hmem
  have hd : MemSobolev s p
      (∂_{v} (Lp.toTemperedDistribution (Complex.ofRealCLM.compLp u))) := by
    simpa using hu.lineDerivOp_of_one_lt hp hp_top (m := v)
  obtain ⟨u', hu'⟩ :=
    Lp.exists_lineDerivOp_toTemperedDistribution_ofReal_eq_of_memSobolev_zero u v
      (hd.mono_of_one_lt hp hp_top hs)
  have hline : HasWeakLineDerivOn volume ⊤ f u' v :=
    ((hasWeakLineDerivOn_iff_lineDerivOp_toTemperedDistribution_ofReal_eq u u' v).2 hu').congr_ae
      (by simpa only [Opens.coe_top, Measure.restrict_univ] using huf)
  have hcont : Continuous fun x ↦ fderiv ℝ f x v :=
    (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hdiff : ∀ x, DifferentiableAt ℝ f x := fun x ↦ hf.differentiable one_ne_zero x
  have hint : LocallyIntegrableOn (fun x ↦ lineDeriv ℝ f x v) (⊤ : Opens E) volume := by
    simpa only [(hdiff _).lineDeriv_eq_fderiv] using hcont.locallyIntegrable.locallyIntegrableOn _
  have hae := hline.ae_eq_lineDeriv hint fun x _ ↦ (hdiff x).lineDifferentiableAt
  refine mem_realSobolevFunctions.2 ⟨u', ?_, hu' ▸ hd⟩
  simpa only [Opens.coe_top, Measure.restrict_univ, (hdiff _).lineDeriv_eq_fderiv] using hae

/-- **Classical derivatives of Sobolev functions are `Lᵖ`.** For `1 < p < ∞` and `s ≥ 1`, each
classical directional derivative of a real `C¹` function in `H^{s,p}` lies in `Lᵖ`. -/
theorem memLp_fderiv_apply_of_mem_realSobolevFunctions {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p)
    (hp_top : p ≠ ∞) {s : ℝ} (hs : 1 ≤ s) {f : E → ℝ} (hf : ContDiff ℝ 1 f)
    (hmem : f ∈ realSobolevFunctions E s p) (v : E) :
    MemLp (fun x ↦ fderiv ℝ f x v) p volume :=
  memLp_of_mem_realSobolevFunctions
    (fderiv_apply_mem_realSobolevFunctions hp hp_top (sub_nonneg.2 hs) hf
      (by rwa [sub_add_cancel]) v)

/-- **Sobolev regularity from classical derivatives.** For `1 < p < ∞`, a real `C¹` function in
`H^{s,p}` whose classical directional derivatives all lie in `H^{s,p}` lies in `H^{s+1,p}`: the
classical derivatives are weak derivatives, hence the distributional ones. This is the converse of
`fderiv_apply_mem_realSobolevFunctions`. -/
theorem mem_realSobolevFunctions_add_one_of_fderiv_apply {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p)
    (hp_top : p ≠ ∞) {s : ℝ} {f : E → ℝ} (hf : ContDiff ℝ 1 f)
    (hmem : f ∈ realSobolevFunctions E s p)
    (hd : ∀ v, (fun x ↦ fderiv ℝ f x v) ∈ realSobolevFunctions E s p) :
    f ∈ realSobolevFunctions E (s + 1) p := by
  obtain ⟨u, huf, hu⟩ := mem_realSobolevFunctions.1 hmem
  refine mem_realSobolevFunctions.2
    ⟨u, huf, (memSobolev_add_one_iff hp hp_top).2 ⟨hu, fun v ↦ ?_⟩⟩
  obtain ⟨u', hu'f, hu'⟩ := mem_realSobolevFunctions.1 (hd v)
  rw [lineDerivOp_toTemperedDistribution_ofReal_eq_of_contDiff hf huf hu'f]
  exact hu'

/-- **Sobolev regularity of `Cᵏ` functions with `Lᵖ` derivatives.** For `1 < p < ∞`, a real `Cᵏ`
function whose classical derivatives of orders `0` through `k` all lie in `Lᵖ` lies in `H^{k,p}`.
This iterates `mem_realSobolevFunctions_add_one_of_fderiv_apply`. -/
theorem mem_realSobolevFunctions_natCast_of_memLp_iteratedFDeriv {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ∞) :
    ∀ {k : ℕ} {f : E → ℝ}, ContDiff ℝ k f → (∀ i ≤ k, MemLp (iteratedFDeriv ℝ i f) p volume) →
      f ∈ realSobolevFunctions E k p
  | 0, f, _, hmem => by
    rw [Nat.cast_zero, mem_realSobolevFunctions_zero_iff]
    exact memLp_iteratedFDeriv_zero_iff.1 (hmem 0 le_rfl)
  | k + 1, f, hf, hmem => by
    have hDf : ContDiff ℝ k (fderiv ℝ f) := hf.fderiv_right (by push_cast; rfl)
    push_cast
    refine mem_realSobolevFunctions_add_one_of_fderiv_apply hp hp_top
      (hf.of_le (by exact_mod_cast Nat.le_add_left 1 k))
      (mem_realSobolevFunctions_natCast_of_memLp_iteratedFDeriv hp hp_top
        (hf.of_le (by exact_mod_cast Nat.le_succ k)) fun i hi ↦ hmem i (by omega))
      fun v ↦ mem_realSobolevFunctions_natCast_of_memLp_iteratedFDeriv hp hp_top
        (hDf.clm_apply contDiff_const) fun i hi ↦ ?_
    -- The `i`-th derivative of `x ↦ Df(x) v` is controlled by the `(i + 1)`-st derivative of `f`.
    refine ((hmem (i + 1) (by omega)).norm.const_mul ‖v‖).of_le
      ((hDf.clm_apply contDiff_const).continuous_iteratedFDeriv
        (by exact_mod_cast hi)).aestronglyMeasurable (.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), ← norm_iteratedFDeriv_fderiv]
    exact norm_iteratedFDeriv_clm_apply_const hDf.contDiffAt (by exact_mod_cast hi)

end TemperedDistribution
