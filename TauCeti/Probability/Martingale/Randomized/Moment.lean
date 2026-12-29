/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.Difference.OnCover
import TauCeti.MeasureTheory.Function.LpSeminorm.TriangleInequality
import TauCeti.Probability.Martingale.Basic
import TauCeti.Probability.Martingale.OnCover.SimpleApproximation
import TauCeti.MeasureTheory.Function.StronglyMeasurable.Pi
import TauCeti.Topology.Instances.ENNReal.Approximation

/-!
# Finite-test transfer for pointwise moments

For `1 ≤ p < ∞`, compare the `Lᵖ` seminorms of a pointwise moment `Φ(d₁, …, dₙ)` and
the sum `∑ i, dᵢ` of martingale differences. If either quantity is bounded by `C` times the
other on finite probability spaces, the same bound holds on filtrations with sigma-finite
initial level. Each direction transfers separately, and the tests need only cover length
`n`. The moment must vanish at zero and vary by at most the sum of the coordinate errors.

`MartingaleOnCover.le_of_moment_finite_tests` applies to martingales on a cover with terminal
value in `Lᵖ`. `LpDifferences.le_of_moment_finite_tests` applies directly to difference
sequences. The real-sign specialization is in
`TauCeti.Analysis.Normed.Module.UMD.Randomized.OnCover` and the unit-circle specialization
is in `TauCeti.Probability.Martingale.Randomized.Steinhaus`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, Sections 4.2 and 5.1.
-/

public noncomputable section

open MeasureTheory Set Finset
open scoped ENNReal NNReal

namespace TauCeti

variable {E Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {m : MeasurableSpace Ω} {μ : Measure Ω} {p : ℝ≥0∞} {C : ℝ≥0} {upper : Bool}
  {F : Filtration ℕ m} {f : ℕ → Ω → E} {n : ℕ}

variable (Φ : (Fin n → E) → ℝ)
  (hΦzero : Φ 0 = 0)
  (hΦlip : ∀ x y, |Φ x - Φ y| ≤ ∑ i, ‖x i - y i‖)

-- Keep the finite test explicit so this transfer can be used with any realization of
-- the one-sided constant, independently of how that constant is packaged.
variable (h : ∀ (N : ℕ) (ν : Measure (Fin N)) [IsProbabilityMeasure ν]
    (G : Filtration ℕ (inferInstance : MeasurableSpace (Fin N)))
    (d : Fin n → Fin N → E), LpDifferences ν G p d →
    let R := eLpNorm (fun ω ↦ Φ (fun i ↦ d i ω)) p ν
    let D := eLpNorm (fun ω ↦ ∑ i, d i ω) p ν
    (if upper then R else D) ≤ C * (if upper then D else R))

include h in
private theorem moment_bound_finite_range [IsFiniteMeasure μ]
    (hΦc : Continuous Φ) (hf : Martingale f F μ) (hfin : ∀ j ≤ n, (range (f j)).Finite) :
    let R := eLpNorm (fun ω ↦ Φ
      (fun i : Fin n ↦ (f (i + 1) - f i) ω)) p μ
    let D := eLpNorm (f n - f 0) p μ
    (if upper then R else D) ≤ C * (if upper then D else R) := by
  rcases eq_or_ne μ 0 with rfl | hμ
  · simp
  obtain ⟨N, π, ν, G, g, hν, hg, hgf, k, hk0, hk, hE, hR⟩ :=
    hf.exists_fin_probability_factor_of_finite_range hμ hfin p
  have ht := h N ν G _ (hg.lpDifferences (fun _ _ ↦ .of_discrete))
  have hsum : (fun ω ↦ ∑ i : Fin n, (g (i + 1) - g i) ω) = g n - g 0 := by
    rw [← Finset.sum_fn, Fin.sum_univ_eq_sum_range (fun i ↦ g (i + 1) - g i),
      sum_range_sub]
  have hplain : eLpNorm (g n - g 0) p ν =
      k * eLpNorm (f n - f 0) p μ := by
    rw [hE]
    congr 2
    ext ω
    simp only [Function.comp_apply, Pi.sub_apply]
    simp only [← congrFun (hgf n le_rfl) ω, ← congrFun (hgf 0 (Nat.zero_le n)) ω,
      Function.comp_apply]
  have hrandom : eLpNorm (fun ω ↦ Φ
      (fun i : Fin n ↦ (g (i + 1) - g i) ω)) p ν =
      k * eLpNorm (fun ω ↦ Φ
        (fun i : Fin n ↦ (f (i + 1) - f i) ω)) p μ := by
    have hcomp : (fun ω ↦ ‖Φ
        (fun i : Fin n ↦ (g (i + 1) - g i) ω)‖ₑ) ∘ π =
        fun ω ↦ ‖Φ (fun i : Fin n ↦ (f (i + 1) - f i) ω)‖ₑ := by
      funext ω
      simp only [Function.comp_apply]
      apply congrArg (‖·‖ₑ)
      apply congrArg Φ
      funext i
      simp only [Pi.sub_apply]
      simp only [← congrFun (hgf (i + 1) i.isLt) ω,
        ← congrFun (hgf i (Nat.le_of_lt i.isLt)) ω, Function.comp_apply]
    rw [← eLpNorm_eNorm _ .of_discrete, hR, hcomp,
      eLpNorm_eNorm _ (hΦc.comp_aestronglyMeasurable
        (.of_eval fun i ↦ hf.martingaleOnCover.aestronglyMeasurable_sub (i + 1) i))]
  dsimp only at ht ⊢
  rw [hsum, hplain, hrandom] at ht
  cases upper <;> simp only [Bool.false_eq_true, ↓reduceIte] at ht ⊢ <;>
    exact (ENNReal.mul_le_mul_iff_right hk0 hk).mp (by
      simpa only [mul_left_comm (C : ℝ≥0∞) k] using ht)

-- Both quantities in the comparison depend continuously on the finitely many levels.
include hΦlip in
omit [NormedSpace ℝ E] [CompleteSpace E] in
private theorem moment_norms_le_add_of_approx {g : ℕ → Ω → E} {δ : ℝ≥0∞}
    (hp : 1 ≤ p) (hΦc : Continuous Φ) (hfm : ∀ j, AEStronglyMeasurable (f j) μ)
    (hgm : ∀ j, AEStronglyMeasurable (g j) μ)
    (hfg : ∀ j ≤ n, eLpNorm (f j - g j) p μ ≤ δ) :
    eLpNorm (f n - f 0) p μ ≤ eLpNorm (g n - g 0) p μ + 2 * δ ∧
      eLpNorm (fun ω ↦ Φ
        (fun i : Fin n ↦ (f (i + 1) - f i) ω)) p μ ≤
      eLpNorm (fun ω ↦ Φ
        (fun i : Fin n ↦ (g (i + 1) - g i) ω)) p μ + (2 * n) * δ := by
  have herr (i : Fin n) : eLpNorm ((f (i + 1) - f i) - (g (i + 1) - g i))
      p μ ≤ 2 * δ := by
    rw [two_mul]
    exact (eLpNorm_sub_sub_le hp _ _ _ _).trans
      (add_le_add (hfg (i + 1) i.isLt) (hfg i (Nat.le_of_lt i.isLt)))
  constructor
  · rw [two_mul]
    exact (eLpNorm_sub_le_add_endpoint_errors hp _ _ _ _).trans
      (add_le_add le_rfl (add_le_add (hfg n le_rfl) (hfg 0 (Nat.zero_le n))))
  · let R (u : ℕ → Ω → E) := fun ω ↦ Φ
      (fun i : Fin n ↦ (u (i + 1) - u i) ω)
    have he : R f = R g + (R f - R g) := (add_sub_cancel _ _).symm
    calc
      _ ≤ eLpNorm (R g) p μ + eLpNorm (R f - R g) p μ := by
        simpa only [← he] using (eLpNorm_add_le (f := R g) (g := R f - R g) hp)
      _ ≤ eLpNorm (R g) p μ + ∑ _ : Fin n, 2 * δ := by
        have hm : AEStronglyMeasurable (R f - R g) μ := (hΦc.comp_aestronglyMeasurable
          (.of_eval fun i : Fin n ↦ (hfm _).sub (hfm _))).sub
          (hΦc.comp_aestronglyMeasurable
            (.of_eval fun i : Fin n ↦ (hgm _).sub (hgm _)))
        have herror : eLpNorm (R f - R g) p μ ≤
            ∑ i : Fin n, eLpNorm ((f (i + 1) - f i) - (g (i + 1) - g i)) p μ := by
          exact eLpNorm_le_sum_of_ae_norm_le hp _ _ hm
            (fun i ↦ ((hfm (i + 1)).sub (hfm i)).sub ((hgm (i + 1)).sub (hgm i)))
            (.of_forall fun ω ↦ by simpa only [R, Real.norm_eq_abs, Pi.sub_apply] using hΦlip _ _)
        exact add_le_add le_rfl (herror.trans (Finset.sum_le_sum fun i _ ↦ herr i))
      _ = _ := by simp [R, mul_assoc, mul_left_comm]

include h hΦzero hΦlip in
private theorem moment_approx_norms [SigmaFinite (μ.trim (F.le 0))]
    (hf : MartingaleOnCover f F μ) (hp : 1 ≤ p) (hp_top : p ≠ ∞)
    (hΦc : Continuous Φ)
    (hL : ∀ j ≤ n, MemLp (f j) p μ) {δ : ℝ≥0∞} (hδ : δ ≠ 0) :
    ∃ R D : ℝ≥0∞,
      (if upper then R else D) ≤ C * (if upper then D else R) ∧
      eLpNorm (f n - f 0) p μ ≤ D + 2 * δ ∧
      D ≤ eLpNorm (f n - f 0) p μ + 2 * δ ∧
      eLpNorm (fun ω ↦ Φ
        (fun i : Fin n ↦ (f (i + 1) - f i) ω)) p μ ≤ R + (2 * n) * δ ∧
      R ≤ eLpNorm (fun ω ↦ Φ
        (fun i : Fin n ↦ (f (i + 1) - f i) ω)) p μ + (2 * n) * δ := by
  obtain ⟨A, G, g, -, hμA, hg, -, -, -, hgfin, hfg, -⟩ :=
    hf.exists_simple_martingale_eLpNorm_sub_lt hp hp_top hL hδ
  let : IsFiniteMeasure (μ.restrict A) := isFiniteMeasure_restrict.2 hμA.ne
  have hgm (j : ℕ) : AEStronglyMeasurable (g j) μ :=
    hg.stronglyAdapted.stronglyMeasurable.aestronglyMeasurable
  have hrestrict (j k : ℕ) : eLpNorm (g j - g k) p (μ.restrict A) =
      eLpNorm (g j - g k) p μ :=
    eLpNorm_restrict_eq_of_support_subset ((hgm j).sub (hgm k)) fun ω hω ↦ by
      by_contra hωA
      exact hω (by simp only [Pi.sub_apply, (hgfin j).2 ω hωA, (hgfin k).2 ω hωA, sub_self])
  have hrandom : eLpNorm (fun ω ↦ Φ
      (fun i : Fin n ↦ (g (i + 1) - g i) ω)) p (μ.restrict A) =
      eLpNorm (fun ω ↦ Φ
        (fun i : Fin n ↦ (g (i + 1) - g i) ω)) p μ := by
    apply eLpNorm_restrict_eq_of_support_subset
      (hΦc.comp_aestronglyMeasurable
        (.of_eval fun i ↦ (hgm _).sub (hgm _)))
    intro ω hω
    by_contra hωA
    exact hω (by simpa only [Pi.sub_apply, (hgfin _).2 ω hωA, sub_self, Pi.zero_def]
      using hΦzero)
  have ht := moment_bound_finite_range Φ h hΦc hg (fun j _ ↦ (hgfin j).1)
  dsimp only at ht
  rw [hrestrict, hrandom] at ht
  have hfm (j : ℕ) : AEStronglyMeasurable (f j) μ :=
    hf.stronglyAdapted.stronglyMeasurable.aestronglyMeasurable
  obtain ⟨hD, hR⟩ := moment_norms_le_add_of_approx Φ hΦlip hp hΦc hfm hgm (fun j hj ↦ (hfg j hj).le)
  obtain ⟨hD', hR'⟩ := moment_norms_le_add_of_approx Φ hΦlip hp hΦc hgm hfm (fun j hj ↦ by
    rw [eLpNorm_sub_comm]; exact (hfg j hj).le)
  exact ⟨_, _, ht, hD, hD', hR, hR'⟩

/-- Finite-probability comparisons with a pointwise moment transfer with the
same constant to martingales on a cover, when that moment vanishes at zero and its variation
is bounded by the sum of coordinate errors. Only the initial filtration level must be
sigma-finite, and only the terminal value must belong to `Lᵖ`, for `1 ≤ p < ∞`. -/
theorem MartingaleOnCover.le_of_moment_finite_tests
    [SigmaFinite (μ.trim (F.le 0))] (hf : MartingaleOnCover f F μ)
    (Φ : (Fin n → E) → ℝ)
    (hΦzero : Φ 0 = 0)
    (hΦlip : ∀ x y, |Φ x - Φ y| ≤ ∑ i, ‖x i - y i‖)
    (h : ∀ (N : ℕ) (ν : Measure (Fin N)) [IsProbabilityMeasure ν]
      (G : Filtration ℕ (inferInstance : MeasurableSpace (Fin N)))
      (d : Fin n → Fin N → E), LpDifferences ν G p d →
      let R := eLpNorm (fun ω ↦ Φ (fun i ↦ d i ω)) p ν
      let D := eLpNorm (fun ω ↦ ∑ i, d i ω) p ν
      (if upper then R else D) ≤ C * (if upper then D else R))
    (hp : 1 ≤ p) (hp_top : p ≠ ∞) (hfn : MemLp (f n) p μ) :
    let R := eLpNorm (fun ω ↦ Φ
      (fun i : Fin n ↦ (f (i + 1) - f i) ω)) p μ
    let D := eLpNorm (f n - f 0) p μ
    (if upper then R else D) ≤ C * (if upper then D else R) := by
  have hL (j : ℕ) (hj : j ≤ n) : MemLp (f j) p μ := by
    let : SigmaFinite (μ.trim (F.le j)) := sigmaFiniteTrim_mono (F.le j) (F.mono (Nat.zero_le j))
    exact hf.memLp_of_le hj hp hfn
  have hΦc : Continuous Φ := by
    have hl : LipschitzWith n Φ := by
      refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
      rw [Real.dist_eq, dist_eq_norm]
      calc
        _ ≤ ∑ i : Fin n, ‖(x - y) i‖ := hΦlip x y
        _ ≤ (n : ℝ) * ‖x - y‖ := by simpa using Pi.sum_norm_apply_le_norm (x - y)
    exact hl.continuous
  have ha (δ : ℝ≥0∞) (hδ : δ ≠ 0) :=
    moment_approx_norms Φ hΦzero hΦlip h hf hp hp_top hΦc hL hδ
  cases upper <;> simp only [Bool.false_eq_true, ↓reduceIte] at ha ⊢
  · apply ENNReal.le_mul_of_forall_approx (a := 2) (b := 2 * n)
      ENNReal.coe_ne_top (by finiteness) (by finiteness)
    intro δ hδ
    obtain ⟨R, D, ht, hD, -, -, hR'⟩ := ha δ hδ
    exact ⟨D, R, ht, hD, hR'⟩
  · apply ENNReal.le_mul_of_forall_approx (a := 2 * n) (b := 2)
      ENNReal.coe_ne_top (by finiteness) (by finiteness)
    intro δ hδ
    obtain ⟨R, D, ht, -, hD', hR, -⟩ := ha δ hδ
    exact ⟨R, D, ht, hR, hD'⟩

/-- Finite-probability comparisons with a pointwise moment vanishing at zero
and varying by at most the sum of coordinate errors control finite `Lᵖ` difference sequences
for `1 ≤ p < ∞`. Upper and lower comparisons transfer independently, with the same constant. -/
theorem LpDifferences.le_of_moment_finite_tests {d : Fin n → Ω → E}
    (hd : LpDifferences μ F p d)
    (Φ : (Fin n → E) → ℝ)
    (hΦzero : Φ 0 = 0)
    (hΦlip : ∀ x y, |Φ x - Φ y| ≤ ∑ i, ‖x i - y i‖)
    (h : ∀ (N : ℕ) (ν : Measure (Fin N)) [IsProbabilityMeasure ν]
      (G : Filtration ℕ (inferInstance : MeasurableSpace (Fin N)))
      (d : Fin n → Fin N → E), LpDifferences ν G p d →
      let R := eLpNorm (fun ω ↦ Φ (fun i ↦ d i ω)) p ν
      let D := eLpNorm (fun ω ↦ ∑ i, d i ω) p ν
      (if upper then R else D) ≤ C * (if upper then D else R))
    (hp : 1 ≤ p) (hp_top : p ≠ ∞) :
    let R := eLpNorm (fun ω ↦ Φ (fun i ↦ d i ω)) p μ
    let D := eLpNorm (fun ω ↦ ∑ i, d i ω) p μ
    (if upper then R else D) ≤ C * (if upper then D else R) := by
  let : SigmaFiniteFiltration μ F := hd.sigmaFiniteFiltration
  obtain ⟨f, hf, hf0, hL, -, hdf, hfsum⟩ := hd.exists_martingaleOnCover hp
  have hrandom : (fun ω ↦ Φ
      (fun i : Fin n ↦ (f (i + 1) - f i) ω)) =ᵐ[μ]
      (fun ω ↦ Φ (fun i ↦ d i ω)) := by
    filter_upwards [ae_all_iff.mpr hdf] with ω hω
    exact congrArg Φ (funext hω)
  have hplain : eLpNorm (f n - f 0) p μ =
      eLpNorm (fun ω ↦ ∑ i, d i ω) p μ := by
    rw [hf0, sub_zero, eLpNorm_congr_ae hfsum]
  simpa only [eLpNorm_congr_ae hrandom, hplain] using
    hf.le_of_moment_finite_tests Φ hΦzero hΦlip h hp hp_top (hL n)

end TauCeti
