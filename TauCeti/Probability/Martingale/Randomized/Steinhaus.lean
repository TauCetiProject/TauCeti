/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.SteinhausSum.Lp
public import TauCeti.Probability.Martingale.Difference.OnCover
import TauCeti.Probability.Martingale.Basic
import TauCeti.Probability.Martingale.OnCover.SimpleApproximation
import TauCeti.MeasureTheory.Function.StronglyMeasurable.Pi

/-!
# Steinhaus martingale bounds on general filtrations

Either direction of a comparison between a martingale difference sum and its independent
unit-circle randomization transfers from finite probability spaces to general filtrations,
with exactly the same constant. The initial level must be sigma-finite, but the ambient
measure may be infinite and the differences need only belong to a finite `Lᵖ`, `p ≥ 1`.
The two directions transfer separately, without assuming the opposite inequality or UMD.

The random norm is the spatial `Lᵖ` seminorm of `steinhausMoment`. The finite tests use arbitrary
atom masses. Finite-range martingales factor through such tests, and approximation by simple
martingales passes each bound to the limit. The localization and finite-law argument follow
the real-sign transfer in `TauCeti.Analysis.Normed.Module.UMD.Randomized.OnCover`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, Sections 4.2 and 5.1.
-/

public noncomputable section

open MeasureTheory Set Finset
open scoped ENNReal NNReal

namespace TauCeti

variable {E Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  {m : MeasurableSpace Ω} {μ : Measure Ω} {p : ℝ} {C : ℝ≥0} {upper : Bool}
  {F : Filtration ℕ m} {f : ℕ → Ω → E} {n : ℕ}

-- Keep the finite test explicit so this transfer can be used with any realization of
-- the one-sided constant, independently of how that constant is packaged.
variable (h : ∀ (N : ℕ) (ν : Measure (Fin N)) [IsProbabilityMeasure ν]
    (G : Filtration ℕ (inferInstance : MeasurableSpace (Fin N))) (k : ℕ)
    (d : Fin k → Fin N → E), LpDifferences ν G (.ofReal p) d →
    let R := eLpNorm (fun ω ↦ steinhausMoment p (fun i ↦ d i ω)) (.ofReal p) ν
    let D := eLpNorm (fun ω ↦ ∑ i, d i ω) (.ofReal p) ν
    (if upper then R else D) ≤ C * (if upper then D else R))

include h in
private theorem steinhaus_bound_finite_range [IsFiniteMeasure μ]
    (hf : Martingale f F μ) (hfin : ∀ j ≤ n, (range (f j)).Finite) :
    let R := eLpNorm (fun ω ↦ steinhausMoment p
      (fun i : Fin n ↦ (f (i + 1) - f i) ω)) (.ofReal p) μ
    let D := eLpNorm (f n - f 0) (.ofReal p) μ
    (if upper then R else D) ≤ C * (if upper then D else R) := by
  rcases eq_or_ne μ 0 with rfl | hμ
  · simp
  obtain ⟨N, π, ν, G, g, hν, hg, hgf, k, hk0, hk, hE, hR⟩ :=
    hf.exists_fin_probability_factor_of_finite_range hμ hfin (.ofReal p)
  have ht := h N ν G n _ (hg.lpDifferences (fun _ _ ↦ .of_discrete))
  have hsum : (fun ω ↦ ∑ i : Fin n, (g (i + 1) - g i) ω) = g n - g 0 := by
    rw [← Finset.sum_fn, Fin.sum_univ_eq_sum_range (fun i ↦ g (i + 1) - g i),
      sum_range_sub]
  have hplain : eLpNorm (g n - g 0) (.ofReal p) ν =
      k * eLpNorm (f n - f 0) (.ofReal p) μ := by
    rw [hE]
    congr 2
    ext ω
    simp only [Function.comp_apply, Pi.sub_apply]
    simp only [← congrFun (hgf n le_rfl) ω, ← congrFun (hgf 0 (Nat.zero_le n)) ω,
      Function.comp_apply]
  have hrandom : eLpNorm (fun ω ↦ steinhausMoment p
      (fun i : Fin n ↦ (g (i + 1) - g i) ω)) (.ofReal p) ν =
      k * eLpNorm (fun ω ↦ steinhausMoment p
        (fun i : Fin n ↦ (f (i + 1) - f i) ω)) (.ofReal p) μ := by
    have hcomp : (fun ω ↦ steinhausMoment p
        (fun i : Fin n ↦ (g (i + 1) - g i) ω)) ∘ π =
        fun ω ↦ steinhausMoment p (fun i : Fin n ↦ (f (i + 1) - f i) ω) := by
      funext ω
      simp only [Function.comp_apply]
      apply congrArg (steinhausMoment p)
      funext i
      simp only [Pi.sub_apply]
      simp only [← congrFun (hgf (i + 1) i.isLt) ω,
        ← congrFun (hgf i (Nat.le_of_lt i.isLt)) ω, Function.comp_apply]
    have he := hR (ENNReal.ofReal ∘ fun ω ↦ steinhausMoment p
      (fun i : Fin n ↦ (g (i + 1) - g i) ω))
    rw [Function.comp_assoc, hcomp,
      eLpNorm_ofReal _ (.of_forall fun _ ↦ steinhausMoment_nonneg _),
      eLpNorm_ofReal _ (.of_forall fun _ ↦ steinhausMoment_nonneg _)] at he
    exact he
  dsimp only at ht ⊢
  rw [hsum, hplain, hrandom] at ht
  cases upper <;> simp only [Bool.false_eq_true, ↓reduceIte] at ht ⊢ <;>
    exact (ENNReal.mul_le_mul_iff_right hk0 hk).mp (by
      simpa only [mul_left_comm (C : ℝ≥0∞) k] using ht)

-- Both quantities in the comparison depend continuously on the finitely many levels.
omit [CompleteSpace E] in
private theorem steinhaus_norms_le_add_of_approx {g : ℕ → Ω → E} {δ : ℝ≥0∞}
    (hp : 1 ≤ p) (hfm : ∀ j, AEStronglyMeasurable (f j) μ)
    (hgm : ∀ j, AEStronglyMeasurable (g j) μ)
    (hfg : ∀ j ≤ n, eLpNorm (f j - g j) (.ofReal p) μ ≤ δ) :
    eLpNorm (f n - f 0) (.ofReal p) μ ≤ eLpNorm (g n - g 0) (.ofReal p) μ + 2 * δ ∧
      eLpNorm (fun ω ↦ steinhausMoment p
        (fun i : Fin n ↦ (f (i + 1) - f i) ω)) (.ofReal p) μ ≤
      eLpNorm (fun ω ↦ steinhausMoment p
        (fun i : Fin n ↦ (g (i + 1) - g i) ω)) (.ofReal p) μ + (2 * n) * δ := by
  have hp' : 1 ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp
  have herr (i : Fin n) : eLpNorm ((f (i + 1) - f i) - (g (i + 1) - g i))
      (.ofReal p) μ ≤ 2 * δ := by
    have he : (f (i + 1) - f i) - (g (i + 1) - g i) =
        (f (i + 1) - g (i + 1)) - (f i - g i) := by abel
    rw [he, two_mul]
    exact (eLpNorm_sub_le hp').trans
      (add_le_add (hfg (i + 1) i.isLt) (hfg i (Nat.le_of_lt i.isLt)))
  constructor
  · have he : f n - f 0 = (g n - g 0) + ((f n - g n) - (f 0 - g 0)) := by abel
    rw [he, two_mul]
    exact (eLpNorm_add_le hp').trans (add_le_add le_rfl ((eLpNorm_sub_le hp').trans
      (add_le_add (hfg n le_rfl) (hfg 0 (Nat.zero_le n)))))
  · let R (u : ℕ → Ω → E) := fun ω ↦ steinhausMoment p
      (fun i : Fin n ↦ (u (i + 1) - u i) ω)
    have he : R f = R g + (R f - R g) := by abel
    calc
      _ ≤ eLpNorm (R g) (.ofReal p) μ + eLpNorm (R f - R g) (.ofReal p) μ := by
        simpa only [← he] using (eLpNorm_add_le (f := R g) (g := R f - R g) hp')
      _ ≤ eLpNorm (R g) (.ofReal p) μ + ∑ _ : Fin n, 2 * δ := by
        exact add_le_add le_rfl ((eLpNorm_sub_steinhausMoment_le_sum hp hp' _ _
          (fun i ↦ (hfm _).sub (hfm _)) (fun i ↦ (hgm _).sub (hgm _))).trans
            (Finset.sum_le_sum fun i _ ↦ herr i))
      _ = _ := by simp [R, mul_assoc, mul_left_comm]

include h in
private theorem steinhaus_approx_norms [SigmaFinite (μ.trim (F.le 0))]
    (hf : MartingaleOnCover f F μ) (hp : 1 ≤ p)
    (hL : ∀ j ≤ n, MemLp (f j) (.ofReal p) μ) {δ : ℝ≥0∞} (hδ : δ ≠ 0) :
    ∃ R D : ℝ≥0∞,
      (if upper then R else D) ≤ C * (if upper then D else R) ∧
      eLpNorm (f n - f 0) (.ofReal p) μ ≤ D + 2 * δ ∧
      D ≤ eLpNorm (f n - f 0) (.ofReal p) μ + 2 * δ ∧
      eLpNorm (fun ω ↦ steinhausMoment p
        (fun i : Fin n ↦ (f (i + 1) - f i) ω)) (.ofReal p) μ ≤ R + (2 * n) * δ ∧
      R ≤ eLpNorm (fun ω ↦ steinhausMoment p
        (fun i : Fin n ↦ (f (i + 1) - f i) ω)) (.ofReal p) μ + (2 * n) * δ := by
  have hp' : 1 ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp
  obtain ⟨A, G, g, -, hμA, hg, -, -, -, hgfin, hfg, -⟩ :=
    hf.exists_simple_martingale_eLpNorm_sub_lt hp' ENNReal.ofReal_ne_top hL hδ
  let : IsFiniteMeasure (μ.restrict A) := isFiniteMeasure_restrict.2 hμA.ne
  have hgm (j : ℕ) : AEStronglyMeasurable (g j) μ :=
    ((hg.stronglyAdapted j).mono (G.le j)).aestronglyMeasurable
  have hrestrict (j k : ℕ) : eLpNorm (g j - g k) (.ofReal p) (μ.restrict A) =
      eLpNorm (g j - g k) (.ofReal p) μ :=
    eLpNorm_restrict_eq_of_support_subset ((hgm j).sub (hgm k)) fun ω hω ↦ by
      by_contra hωA
      exact hω (by simp only [Pi.sub_apply, (hgfin j).2 ω hωA, (hgfin k).2 ω hωA, sub_self])
  have hrandom : eLpNorm (fun ω ↦ steinhausMoment p
      (fun i : Fin n ↦ (g (i + 1) - g i) ω)) (.ofReal p) (μ.restrict A) =
      eLpNorm (fun ω ↦ steinhausMoment p
        (fun i : Fin n ↦ (g (i + 1) - g i) ω)) (.ofReal p) μ := by
    apply eLpNorm_restrict_eq_of_support_subset
      ((continuous_steinhausMoment hp n).comp_aestronglyMeasurable
        (.of_eval fun i ↦ (hgm _).sub (hgm _)))
    intro ω hω
    by_contra hωA
    exact hω (by simpa only [Pi.sub_apply, (hgfin _).2 ω hωA, sub_self, Pi.zero_def]
      using (steinhausMoment_zero (E := E) p n))
  have ht := steinhaus_bound_finite_range h hg (fun j _ ↦ (hgfin j).1) (n := n)
  dsimp only at ht
  rw [hrestrict, hrandom] at ht
  have hfm (j : ℕ) : AEStronglyMeasurable (f j) μ :=
    (hf.stronglyAdapted j |>.mono (F.le j)).aestronglyMeasurable
  obtain ⟨hD, hR⟩ := steinhaus_norms_le_add_of_approx hp hfm hgm (fun j hj ↦ (hfg j hj).le)
  obtain ⟨hD', hR'⟩ := steinhaus_norms_le_add_of_approx hp hgm hfm (fun j hj ↦ by
    rw [eLpNorm_sub_comm]; exact (hfg j hj).le)
  exact ⟨_, _, ht, hD, hD', hR, hR'⟩

/-- Each finite-probability Steinhaus martingale bound holds with the same constant on
any filtration whose initial level is sigma-finite, for every `1 ≤ p < ∞`. The comparison
excludes the initial value; only the terminal value must belong to `Lᵖ`. -/
theorem MartingaleOnCover.steinhaus_bound_of_finite_tests
    [SigmaFinite (μ.trim (F.le 0))] (hf : MartingaleOnCover f F μ)
    (h : ∀ (N : ℕ) (ν : Measure (Fin N)) [IsProbabilityMeasure ν]
      (G : Filtration ℕ (inferInstance : MeasurableSpace (Fin N))) (k : ℕ)
      (d : Fin k → Fin N → E), LpDifferences ν G (.ofReal p) d →
      let R := eLpNorm (fun ω ↦ steinhausMoment p (fun i ↦ d i ω)) (.ofReal p) ν
      let D := eLpNorm (fun ω ↦ ∑ i, d i ω) (.ofReal p) ν
      (if upper then R else D) ≤ C * (if upper then D else R))
    (hp : 1 ≤ p) (hfn : MemLp (f n) (.ofReal p) μ) :
    let R := eLpNorm (fun ω ↦ steinhausMoment p
      (fun i : Fin n ↦ (f (i + 1) - f i) ω)) (.ofReal p) μ
    let D := eLpNorm (f n - f 0) (.ofReal p) μ
    (if upper then R else D) ≤ C * (if upper then D else R) := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  have hp' : 1 ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp
  have hL (j : ℕ) (hj : j ≤ n) : MemLp (f j) (.ofReal p) μ := by
    let : SigmaFinite (μ.trim (F.le j)) := sigmaFiniteTrim_mono (F.le j) (F.mono (Nat.zero_le j))
    exact hf.memLp_of_le hj hp' hfn
  have hK : ((C : ℝ≥0∞) + 1) * (2 * n + 2) ≠ ∞ := by finiteness
  obtain ⟨δ, hδ, hδε⟩ := ENNReal.exists_nnreal_pos_mul_lt hK (ENNReal.coe_ne_zero.2 hε.ne')
  obtain ⟨R, D, ht, hD, hD', hR, hR'⟩ :=
    steinhaus_approx_norms h hf hp hL (ENNReal.coe_ne_zero.2 hδ.ne')
  have hb : (C : ℝ≥0∞) * (2 * δ) + (2 * n) * δ ≤ ε ∧
      (C : ℝ≥0∞) * ((2 * n) * δ) + 2 * δ ≤ ε := by
    have hs : ((C : ℝ≥0∞) + 1) * (2 * n + 2) * δ ≤ ε := by
      rw [mul_comm _ (δ : ℝ≥0∞)]; exact hδε.le
    constructor
    · calc
        _ ≤ (C : ℝ≥0∞) * (2 * δ) + (2 * n) * δ + (C * ((2 * n) * δ) + 2 * δ) := le_self_add
        _ = ((C : ℝ≥0∞) + 1) * (2 * n + 2) * δ := by ring
        _ ≤ ε := hs
    · calc
        _ ≤ (C : ℝ≥0∞) * ((2 * n) * δ) + 2 * δ + (C * (2 * δ) + (2 * n) * δ) := le_self_add
        _ = ((C : ℝ≥0∞) + 1) * (2 * n + 2) * δ := by ring
        _ ≤ ε := hs
  let Rf := eLpNorm (fun ω ↦ steinhausMoment p
    (fun i : Fin n ↦ (f (i + 1) - f i) ω)) (.ofReal p) μ
  let Df := eLpNorm (f n - f 0) (.ofReal p) μ
  cases upper <;> simp only [Bool.false_eq_true, ↓reduceIte] at ht ⊢
  · calc
      _ ≤ D + 2 * δ := hD
      _ ≤ C * R + 2 * δ := add_le_add ht le_rfl
      _ ≤ C * (Rf + (2 * n) * δ) + 2 * δ := by gcongr
      _ = C * Rf + (C * ((2 * n) * δ) + 2 * δ) := by ring
      _ ≤ _ := add_le_add le_rfl hb.2
  · calc
      _ ≤ R + (2 * n) * δ := hR
      _ ≤ C * D + (2 * n) * δ := add_le_add ht le_rfl
      _ ≤ C * (Df + 2 * δ) + (2 * n) * δ := by gcongr
      _ = C * Df + (C * (2 * δ) + (2 * n) * δ) := by ring
      _ ≤ _ := add_le_add le_rfl hb.1

/-- Finite-probability Steinhaus tests control every finite `Lᵖ` difference sequence on a
sigma-finite filtration. Neither global integrability of the differences nor finiteness of
the ambient measure is required. Upper and lower comparisons transfer independently. -/
theorem LpDifferences.steinhaus_bound_of_finite_tests {d : Fin n → Ω → E}
    (hd : LpDifferences μ F (.ofReal p) d)
    (h : ∀ (N : ℕ) (ν : Measure (Fin N)) [IsProbabilityMeasure ν]
      (G : Filtration ℕ (inferInstance : MeasurableSpace (Fin N))) (k : ℕ)
      (d : Fin k → Fin N → E), LpDifferences ν G (.ofReal p) d →
      let R := eLpNorm (fun ω ↦ steinhausMoment p (fun i ↦ d i ω)) (.ofReal p) ν
      let D := eLpNorm (fun ω ↦ ∑ i, d i ω) (.ofReal p) ν
      (if upper then R else D) ≤ C * (if upper then D else R))
    (hp : 1 ≤ p) :
    let R := eLpNorm (fun ω ↦ steinhausMoment p (fun i ↦ d i ω)) (.ofReal p) μ
    let D := eLpNorm (fun ω ↦ ∑ i, d i ω) (.ofReal p) μ
    (if upper then R else D) ≤ C * (if upper then D else R) := by
  let : SigmaFiniteFiltration μ F := hd.sigmaFiniteFiltration
  have hp' : 1 ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp
  obtain ⟨f, hf, hf0, hL, -, hdf, hfsum⟩ := hd.exists_martingaleOnCover hp'
  have hrandom : (fun ω ↦ steinhausMoment p
      (fun i : Fin n ↦ (f (i + 1) - f i) ω)) =ᵐ[μ]
      (fun ω ↦ steinhausMoment p (fun i ↦ d i ω)) := by
    filter_upwards [ae_all_iff.mpr hdf] with ω hω
    exact congrArg (steinhausMoment p) (funext hω)
  have hplain : eLpNorm (f n - f 0) (.ofReal p) μ =
      eLpNorm (fun ω ↦ ∑ i, d i ω) (.ofReal p) μ := by
    rw [hf0, sub_zero, eLpNorm_congr_ae hfsum]
  simpa only [eLpNorm_congr_ae hrandom, hplain] using
    hf.steinhaus_bound_of_finite_tests h hp (hL n)

end TauCeti
