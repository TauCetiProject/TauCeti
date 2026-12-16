/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.UMD.Randomized.OnCover
public import TauCeti.Probability.Martingale.Symmetrization

/-!
# Randomized martingale bounds including the initial value

Each upper or lower randomized bound on finite probability filtrations also bounds the
independent randomization of all differences of a martingale, including its initial value,
with exactly the same constant. This holds on arbitrary probability spaces for finite
exponents at least one, when the terminal value belongs to Lᵖ. Conversely, testing paths
with their initial value included characterizes the original finite-probability bound.

For the upper bound, one can suppress the randomized initial term while keeping the full
terminal norm. These forms are used in martingale type and cotype estimates: the full list
of differences is the list measured by the jump norm, and real randomization can be
estimated pointwise before applying Fubini.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §§4.2–4.3, pp. 281–286, 311–313.
-/

public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace TauCeti.UMD

variable {E Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {m : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {F : Filtration ℕ m} {f : ℕ → Ω → E} {p : ℝ≥0∞} {C : ℝ≥0} {upper : Bool}

/-- Either one-sided randomized bound applies with the same constant when the initial
value is independently randomized together with all succeeding differences. -/
theorem RandomBound.with_initial_value (h : RandomBound E upper p C)
    (hf : Martingale f F μ) (hp : 1 ≤ p) (hp_top : p ≠ ∞) {n : ℕ}
    (hfn : MemLp (f n) p μ) :
    let R := rademacherELpNorm (fun (i : Fin (n + 1)) ω => jumpDiff f i ω) p μ
    let D := eLpNorm (f n) p μ
    (if upper then R else D) ≤ C * (if upper then D else R) := by
  have hg := hf.signSymmetrized
  have hgn : MemLp (signSymmetrized f (n + 1)) p (μ.prod (uniformOn Set.univ)) := by
    rw [memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans_le hp).ne',
      eLpNorm_signSymmetrized_succ hfn.aestronglyMeasurable]
    exact hfn.eLpNorm_lt_top
  have ht := h.le_of_martingaleOnCover (n := n + 1) hg.martingaleOnCover hp hp_top hgn
  dsimp only at ht
  rw [signSymmetrized_zero, sub_zero, eLpNorm_signSymmetrized_succ hfn.aestronglyMeasurable,
    rademacherELpNorm_signSymmetrized
      (fun j _ => ((hf.stronglyAdapted j).mono (F.le j)).aestronglyMeasurable)] at ht
  exact ht

/-- The upper randomized bound controls randomization of just the increments by the full
terminal norm of a path with arbitrary initial value. Suppression costs no extra factor. -/
theorem RandomBound.rademacherELpNorm_le_with_initial_value (h : RandomBound E true p C)
    (hf : Martingale f F μ) (hp : 1 ≤ p) (hp_top : p ≠ ∞) {n : ℕ}
    (hfn : MemLp (f n) p μ) :
    rademacherELpNorm (fun i : Fin n => f (i + 1) - f i) p μ ≤
      C * eLpNorm (f n) p μ := by
  have hs := rademacherELpNorm_comp_embedding_le p μ
    (fun (i : Fin (n + 1)) ω => jumpDiff f i ω) (Fin.succEmb n) hp
  simp only [Function.comp_def, Fin.coe_succEmb, Fin.val_succ, jumpDiff_succ] at hs
  exact hs.trans (h.with_initial_value hf hp hp_top hfn)

/-- On finite probability spaces, tests randomizing the initial value characterize each
one-sided randomized bound separately, with the same constant. -/
theorem randomBound_iff_with_initial_value (hp : 1 ≤ p) (hp_top : p ≠ ∞) :
    RandomBound E upper p C ↔
      ∀ (N : ℕ) (ν : Measure (Fin N)) [IsProbabilityMeasure ν]
        (G : Filtration ℕ (inferInstance : MeasurableSpace (Fin N))) (g : ℕ → Fin N → E),
        Martingale g G ν → ∀ n : ℕ,
        let R := rademacherELpNorm (fun (i : Fin (n + 1)) ω => jumpDiff g i ω) p ν
        let D := eLpNorm (g n) p ν
        (if upper then R else D) ≤ C * (if upper then D else R) := by
  refine ⟨fun h N ν _ G g hg n => h.with_initial_value hg hp hp_top .of_discrete, ?_⟩
  intro h
  apply (randomBound_iff upper p C).mpr
  intro N ν _ G n d hd
  obtain ⟨g, hg, hg0, hgL, -, hgd⟩ := hd.exists_martingaleOnCover hp
  have hgm : Martingale g G ν :=
    (martingaleOnCover_iff (fun j => (hgL j).integrable hp)).mp hg
  have ht := h N ν G g hgm n
  have hdiff : (fun (i : Fin (n + 1)) ω => jumpDiff g i ω) =
      Fin.cons 0 (fun i : Fin n => g (i + 1) - g i) := by
    funext i ω
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [hg0]
  have hsum : (fun ω => ∑ i : Fin n, (g (i + 1) - g i) ω) = g n := by
    rw [← Finset.sum_fn, Fin.sum_univ_eq_sum_range (fun i => g (i + 1) - g i),
      Finset.sum_range_sub, hg0, sub_zero]
  have hplain : eLpNorm (g n) p ν = eLpNorm (fun ω => ∑ i, d i ω) p ν := by
    rw [← hsum]
    apply eLpNorm_congr_ae
    simpa only [Finset.sum_fn] using
      (eventuallyEq_sum (s := Finset.univ) fun i _ => hgd i)
  dsimp only at ht
  rw [hdiff, rademacherELpNorm_fin_cons_zero,
    rademacherELpNorm_congr_ae _ _ _ hgd, hplain] at ht
  cases upper <;> exact ht

end TauCeti.UMD
