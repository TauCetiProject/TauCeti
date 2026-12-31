/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.UMD.Randomized.Basic
public import TauCeti.Probability.Martingale.Difference.OnCover
import TauCeti.Probability.Martingale.Basic
import TauCeti.Probability.Martingale.OnCover.SimpleApproximation

/-!
# Randomized martingale bounds on general filtrations

Each finite-probability randomized bound transfers, with the same constant, to martingales
on a cover whose terminal value belongs to Lᵖ, for `1 ≤ p < ∞`. Only the
initial filtration level needs to be sigma-finite; the ambient measure may be infinite.
The unrandomized quantity is the terminal value minus the initial value. The estimate
also applies directly to finite Lᵖ difference sequences defined by local centering.

The upper and lower bounds transfer separately. No identification of either one-sided
weighted bound with a dyadic bound is used. Finite-range paths factor through finite
probability laws; simple approximation then controls the randomized error by the sum of
the errors of the increments. The localization and finite-law argument follow
`TauCeti.Probability.Martingale.TypeCotype.OnCover`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §4.2, pp. 282–286.
-/

public section

noncomputable section

open MeasureTheory Set Finset
open scoped ENNReal NNReal

namespace TauCeti.UMD

variable {E Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {m : MeasurableSpace Ω} {μ : Measure Ω} {p : ℝ≥0∞} {C : ℝ≥0} {upper : Bool}
  {F : Filtration ℕ m} {f : ℕ → Ω → E} {n : ℕ}

private theorem RandomBound.finite_range [IsFiniteMeasure μ]
    (h : RandomBound E upper p C) (hf : Martingale f F μ)
    (hfin : ∀ j ≤ n, (range (f j)).Finite) :
    let R := rademacherELpNorm (fun i : Fin n ↦ f (i + 1) - f i) p μ
    let D := eLpNorm (f n - f 0) p μ
    (if upper then R else D) ≤ C * (if upper then D else R) := by
  rcases eq_or_ne μ 0 with rfl | hμ
  · simp
  obtain ⟨N, π, ν, G, g, hν, hg, hgf, k, hk0, hk, hE, -⟩ :=
    hf.exists_fin_probability_factor_of_finite_range hμ hfin p
  have hgL (j : ℕ) : MemLp (g j) p ν := .of_discrete
  have htest := (randomBound_iff upper p C).mp h N ν G n _
    (hg.lpDifferences (fun j _ ↦ hgL j))
  have hsum : (fun ω ↦ ∑ i : Fin n, (g (i + 1) - g i) ω) = g n - g 0 := by
    rw [← Finset.sum_fn, Fin.sum_univ_eq_sum_range (fun i ↦ g (i + 1) - g i),
      sum_range_sub]
  have hplain : eLpNorm (g n - g 0) p ν = k * eLpNorm (f n - f 0) p μ := by
    rw [hE]
    congr 2
    ext ω
    simp only [Function.comp_apply, Pi.sub_apply]
    simp only [← congrFun (hgf n le_rfl) ω, ← congrFun (hgf 0 (Nat.zero_le n)) ω,
      Function.comp_apply]
  have hrandom : rademacherELpNorm (fun i : Fin n ↦ g (i + 1) - g i) p ν =
      k * rademacherELpNorm (fun i : Fin n ↦ f (i + 1) - f i) p μ := by
    simp only [rademacherELpNorm_def]
    have hcomp (ε : Fin n → ℤˣ) :
        (fun ω ↦ ∑ i, ε i • (g (i + 1) - g i) ω) ∘ π =
          fun ω ↦ ∑ i, ε i • (f (i + 1) - f i) ω := by
      ext ω
      apply Finset.sum_congr rfl
      intro i _
      simp only [Pi.sub_apply]
      simp only [← congrFun (hgf (i + 1) i.isLt) ω,
        ← congrFun (hgf i (Nat.le_of_lt i.isLt)) ω, Function.comp_apply]
    simp_rw [hE, hcomp]
    exact eLpNorm_const_mul_ennreal .of_discrete
  simp only [hsum, hplain, hrandom] at htest
  cases upper <;> simp only [Bool.false_eq_true, ↓reduceIte] at htest ⊢ <;>
    exact (ENNReal.mul_le_mul_iff_right hk0 hk).mp (by
      simpa only [mul_left_comm (C : ℝ≥0∞) k] using htest)

-- A common error bound on the levels controls both norms used by the randomized tests.
omit [NormedSpace ℝ E] [CompleteSpace E] in
private theorem norms_le_add_of_approx {g : ℕ → Ω → E} {δ : ℝ≥0∞} (hp : 1 ≤ p)
    (hfg : ∀ j ≤ n, eLpNorm (f j - g j) p μ ≤ δ) :
    eLpNorm (f n - f 0) p μ ≤ eLpNorm (g n - g 0) p μ + 2 * δ ∧
      rademacherELpNorm (fun i : Fin n ↦ f (i + 1) - f i) p μ ≤
        rademacherELpNorm (fun i : Fin n ↦ g (i + 1) - g i) p μ + (2 * n) * δ := by
  have herror (i : Fin n) :
      eLpNorm ((f (i + 1) - f i) - (g (i + 1) - g i)) p μ ≤ 2 * δ := by
    have he : (f (i + 1) - f i) - (g (i + 1) - g i) =
        (f (i + 1) - g (i + 1)) - (f i - g i) := by abel
    rw [he, two_mul]
    exact (eLpNorm_sub_le hp).trans
      (add_le_add (hfg (i + 1) i.isLt) (hfg i (Nat.le_of_lt i.isLt)))
  constructor
  · have he : f n - f 0 = (g n - g 0) + ((f n - g n) - (f 0 - g 0)) := by abel
    rw [he, two_mul]
    exact (eLpNorm_add_le hp).trans (add_le_add le_rfl ((eLpNorm_sub_le hp).trans
      (add_le_add (hfg n le_rfl) (hfg 0 (Nat.zero_le n)))))
  · let d : Fin n → Ω → E := fun i ↦ f (i + 1) - f i
    let e : Fin n → Ω → E := fun i ↦ g (i + 1) - g i
    have he : (fun i : Fin n ↦ f (i + 1) - f i) = e + (d - e) := by
      dsimp only [d]; abel
    calc
      _ ≤ rademacherELpNorm e p μ + rademacherELpNorm (d - e) p μ := by
        conv_lhs => rw [he]
        exact rademacherELpNorm_add_le _ _ _ _ hp
      _ ≤ rademacherELpNorm e p μ + ∑ _ : Fin n, 2 * δ :=
        add_le_add le_rfl ((rademacherELpNorm_le_sum (d - e) p μ hp).trans
          (Finset.sum_le_sum fun i _ ↦ herror i))
      _ = _ := by simp [e, mul_assoc, mul_left_comm]

private theorem RandomBound.approx_norms [SigmaFinite (μ.trim (F.le 0))]
    (h : RandomBound E upper p C) (hf : MartingaleOnCover f F μ)
    (hp : 1 ≤ p) (hp_top : p ≠ ∞) (hL : ∀ j ≤ n, MemLp (f j) p μ)
    {δ : ℝ≥0∞} (hδ : δ ≠ 0) :
    ∃ R D : ℝ≥0∞,
      (if upper then R else D) ≤ C * (if upper then D else R) ∧
      eLpNorm (f n - f 0) p μ ≤ D + 2 * δ ∧
      D ≤ eLpNorm (f n - f 0) p μ + 2 * δ ∧
      rademacherELpNorm (fun i : Fin n ↦ f (i + 1) - f i) p μ ≤ R + (2 * n) * δ ∧
      R ≤ rademacherELpNorm (fun i : Fin n ↦ f (i + 1) - f i) p μ + (2 * n) * δ := by
  obtain ⟨A, G, g, -, hμA, hg, -, -, -, hgfin, hfg, -⟩ :=
    hf.exists_simple_martingale_eLpNorm_sub_lt hp hp_top hL hδ
  let : IsFiniteMeasure (μ.restrict A) := isFiniteMeasure_restrict.2 hμA.ne
  have hgm (j : ℕ) : AEStronglyMeasurable (g j) μ :=
    ((hg.stronglyAdapted j).mono (G.le j)).aestronglyMeasurable
  have hrestrict (j k : ℕ) : eLpNorm (g j - g k) p (μ.restrict A) =
      eLpNorm (g j - g k) p μ :=
    eLpNorm_restrict_eq_of_support_subset ((hgm j).sub (hgm k)) fun ω hω ↦ by
      by_contra hωA
      exact hω (by simp only [Pi.sub_apply, (hgfin j).2 ω hωA, (hgfin k).2 ω hωA, sub_self])
  have hrandom : rademacherELpNorm (fun i : Fin n ↦ g (i + 1) - g i) p (μ.restrict A) =
      rademacherELpNorm (fun i : Fin n ↦ g (i + 1) - g i) p μ := by
    simp only [rademacherELpNorm_def]
    congr 1
    funext ε
    have hm : AEStronglyMeasurable (fun ω ↦ ∑ i : Fin n, ε i • (g (i + 1) - g i) ω) μ := by
      simpa only [Finset.sum_fn, Pi.smul_apply] using
        Finset.aestronglyMeasurable_sum Finset.univ fun (i : Fin n) _ ↦
          ((hgm (i + 1)).sub (hgm i)).const_smul (ε i)
    apply eLpNorm_restrict_eq_of_support_subset hm
    intro ω hω
    by_contra hωA
    exact hω (by simp [(hgfin _).2 ω hωA])
  have htest := h.finite_range hg (fun j _ ↦ (hgfin j).1) (n := n)
  dsimp only at htest
  rw [hrestrict, hrandom] at htest
  obtain ⟨hD, hR⟩ := norms_le_add_of_approx hp (fun j hj ↦ (hfg j hj).le)
  obtain ⟨hD', hR'⟩ := norms_le_add_of_approx (f := g) (g := f) hp (fun j hj ↦ by
    rw [eLpNorm_sub_comm]; exact (hfg j hj).le)
  exact ⟨_, _, htest, hD, hD', hR, hR'⟩

/-- A finite-probability randomized bound holds, with the same constant and independently
of the opposite bound, for martingales on a cover with terminal value in Lᵖ, `1 ≤ p < ∞`, when the
initial filtration level is sigma-finite. The unrandomized norm excludes the initial value. -/
theorem RandomBound.le_of_martingaleOnCover [SigmaFinite (μ.trim (F.le 0))]
    (h : RandomBound E upper p C) (hf : MartingaleOnCover f F μ)
    (hp : 1 ≤ p) (hp_top : p ≠ ∞) (hfn : MemLp (f n) p μ) :
    let R := rademacherELpNorm (fun i : Fin n ↦ f (i + 1) - f i) p μ
    let D := eLpNorm (f n - f 0) p μ
    (if upper then R else D) ≤ C * (if upper then D else R) := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  have hL (j : ℕ) (hj : j ≤ n) : MemLp (f j) p μ := by
    let : SigmaFinite (μ.trim (F.le j)) := sigmaFiniteTrim_mono (F.le j) (F.mono (Nat.zero_le j))
    exact hf.memLp_of_le hj hp hfn
  have hK : ((C : ℝ≥0∞) + 1) * (2 * n + 2) ≠ ∞ := by finiteness
  obtain ⟨δ, hδ, hδε⟩ := ENNReal.exists_nnreal_pos_mul_lt hK (ENNReal.coe_ne_zero.2 hε.ne')
  obtain ⟨R, D, htest, hD, hD', hR, hR'⟩ :=
    h.approx_norms hf hp hp_top hL (ENNReal.coe_ne_zero.2 hδ.ne')
  have hbudget : (C : ℝ≥0∞) * (2 * δ) + (2 * n) * δ ≤ ε ∧
      (C : ℝ≥0∞) * ((2 * n) * δ) + 2 * δ ≤ ε := by
    have hsmall : ((C : ℝ≥0∞) + 1) * (2 * n + 2) * δ ≤ ε := by
      rw [mul_comm _ (δ : ℝ≥0∞)]; exact hδε.le
    constructor
    · calc
        _ ≤ (C : ℝ≥0∞) * (2 * δ) + (2 * n) * δ + (C * ((2 * n) * δ) + 2 * δ) :=
          le_self_add
        _ = ((C : ℝ≥0∞) + 1) * (2 * n + 2) * δ := by ring
        _ ≤ ε := hsmall
    · calc
        _ ≤ (C : ℝ≥0∞) * ((2 * n) * δ) + 2 * δ + (C * (2 * δ) + (2 * n) * δ) :=
          le_self_add
        _ = ((C : ℝ≥0∞) + 1) * (2 * n + 2) * δ := by ring
        _ ≤ ε := hsmall
  cases upper <;> simp only [Bool.false_eq_true, ↓reduceIte] at htest ⊢
  · calc
      _ ≤ D + 2 * δ := hD
      _ ≤ C * R + 2 * δ := add_le_add htest le_rfl
      _ ≤ C * (rademacherELpNorm (fun i : Fin n ↦ f (i + 1) - f i) p μ + (2 * n) * δ) +
          2 * δ := by gcongr
      _ = C * rademacherELpNorm (fun i : Fin n ↦ f (i + 1) - f i) p μ +
          (C * ((2 * n) * δ) + 2 * δ) := by ring
      _ ≤ _ := add_le_add le_rfl hbudget.2
  · calc
      _ ≤ R + (2 * n) * δ := hR
      _ ≤ C * D + (2 * n) * δ := add_le_add htest le_rfl
      _ ≤ C * (eLpNorm (f n - f 0) p μ + 2 * δ) + (2 * n) * δ := by gcongr
      _ = C * eLpNorm (f n - f 0) p μ + (C * (2 * δ) + (2 * n) * δ) := by ring
      _ ≤ _ := add_le_add le_rfl hbudget.1

/-- Each randomized bound on finite probability filtrations holds with the same constant
for every finite Lᵖ difference sequence on a sigma-finite filtration, `1 ≤ p < ∞`.
The differences need not be globally integrable and the ambient measure may be infinite. -/
theorem RandomBound.le_of_lpDifferences {d : Fin n → Ω → E}
    (h : RandomBound E upper p C) (hd : LpDifferences μ F p d)
    (hp : 1 ≤ p) (hp_top : p ≠ ∞) :
    (if upper then rademacherELpNorm d p μ else eLpNorm (fun ω ↦ ∑ i, d i ω) p μ) ≤
      C * (if upper then eLpNorm (fun ω ↦ ∑ i, d i ω) p μ else rademacherELpNorm d p μ) := by
  let : SigmaFiniteFiltration μ F := hd.sigmaFiniteFiltration
  obtain ⟨f, hf, hf0, hL, -, hdf, hfsum⟩ := hd.exists_martingaleOnCover hp
  have hrandom := rademacherELpNorm_congr_ae
    (fun i : Fin n ↦ f (i + 1) - f i) p μ hdf
  have hplain : eLpNorm (f n - f 0) p μ = eLpNorm (fun ω ↦ ∑ i, d i ω) p μ := by
    rw [hf0, sub_zero, eLpNorm_congr_ae hfsum]
  simpa only [hrandom, hplain] using h.le_of_martingaleOnCover hf hp hp_top (hL n)

/-- Either one-sided randomized bound holds for every subfamily of a finite martingale
difference sequence. The embedding need not preserve the time order. -/
theorem RandomBound.le_of_lpDifferences_comp_embedding
    {ι : Type*} [Fintype ι] {d : Fin n → Ω → E}
    (h : RandomBound E upper p C) (hd : LpDifferences μ F p d)
    (hp : 1 ≤ p) (hp_top : p ≠ ∞) (e : ι ↪ Fin n) :
    (if upper then rademacherELpNorm (d ∘ e) p μ else eLpNorm (fun ω ↦ ∑ i, d (e i) ω) p μ) ≤
      C * (if upper then eLpNorm (fun ω ↦ ∑ i, d (e i) ω) p μ
        else rademacherELpNorm (d ∘ e) p μ) := by
  classical
  have he : LpDifferences μ F p (Function.extend e (d ∘ e) 0) := by
    let a : Fin n → ℝ := fun j ↦ if j ∈ Set.range e then 1 else 0
    suffices Function.extend e (d ∘ e) 0 = fun j ω ↦ a j • d j ω by
      rw [this]
      exact hd.smul a
    funext j ω
    by_cases hj : j ∈ Set.range e
    · obtain ⟨i, rfl⟩ := hj
      simp [a, e.injective.extend_apply]
    · simp only [a, ite_eq_right hj, Function.extend_apply' _ _ _ hj, Pi.zero_apply, zero_smul]
  have hsum : (fun ω ↦ ∑ j, Function.extend e (d ∘ e) 0 j ω) =
      fun ω ↦ ∑ i, d (e i) ω := by
    simpa only [Finset.sum_fn, Function.comp_apply] using
      Finset.sum_extend_zero_of_injective (d ∘ e) e.injective (fun _ ↦ Finset.mem_univ _)
  simpa only [rademacherELpNorm_extend_zero, hsum] using h.le_of_lpDifferences he hp hp_top

end TauCeti.UMD
