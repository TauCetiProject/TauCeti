/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.UMD.Randomized.OnCover
public import TauCeti.Probability.Martingale.Difference.Symmetrization
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow

/-!
# Randomized martingale bounds including the initial value

Each upper or lower randomized bound on finite probability filtrations also bounds the
independent randomization of all differences of a martingale, including its initial value,
with exactly the same constant. This holds for martingales on a cover with a σ-finite
initial level and finite exponents at least one, even for infinite terminal norm.
Conversely, testing paths with their initial value included characterizes the original
finite-probability bound.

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
  {m : MeasurableSpace Ω} {μ : Measure Ω}
  {F : Filtration ℕ m} {f : ℕ → Ω → E} {p : ℝ≥0∞} {C : ℝ≥0} {upper : Bool}

/-- If the terminal norm is infinite, the all-positive sign choice forces the randomized
jump norm to be infinite too, and any admissible one-sided constant is nonzero. -/
theorem RandomBound.ne_zero_and_rademacherELpNorm_jumpDiff_eq_top
    {n : ℕ} (hC : RandomBound E upper p C) (hp : p ≠ 0) (ht : eLpNorm (f n) p μ = ∞) :
    (C : ℝ≥0∞) ≠ 0 ∧ rademacherELpNorm (fun i : Fin (n + 1) ↦ jumpDiff f i) p μ = ∞ := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · simp [Subsingleton.elim (f n) 0] at ht
  refine ⟨(zero_lt_one.trans_le (hC.one_le hp)).ne', ?_⟩
  by_contra h
  rw [rademacherELpNorm_def] at h
  have h1 := ae_iff_of_countable.mp (ae_lt_top_of_eLpNorm_ne_top hp h)
    (1 : Fin (n + 1) → ℤˣ) (Probability.uniformOn_univ_singleton_ne_zero _)
  simp only [Pi.one_apply, one_smul, sum_jumpDiff, ht, lt_self_iff_false] at h1

variable [SigmaFinite (μ.trim (F.le 0))]

/-- On a σ-finite filtration either one-sided bound applies with the initial value
included among the randomized jumps. The other side uses the full terminal value.
This generalizes the former probability-space theorem `RandomBound.with_initial_value`
in this module, removing the terminal Lᵖ assumption. -/
theorem RandomBound.with_initial_value_of_martingaleOnCover (h : RandomBound E upper p C)
    (hf : MartingaleOnCover f F μ) (hp : 1 ≤ p) (hp_top : p ≠ ∞) (n : ℕ) :
    let R := rademacherELpNorm (fun i : Fin (n + 1) ↦ jumpDiff f i) p μ
    let D := eLpNorm (f n) p μ
    (if upper then R else D) ≤ C * (if upper then D else R) := by
  have hp0 := (zero_lt_one.trans_le hp).ne'
  by_cases ht : eLpNorm (f n) p μ = ∞
  · obtain ⟨hc, hR⟩ := h.ne_zero_and_rademacherELpNorm_jumpDiff_eq_top hp0 ht
    simp only [hR, ht, ite_self, ENNReal.mul_top hc, le_refl]
  have hfn : MemLp (f n) p μ := (memLp_iff_eLpNorm_of_ne_zero hp0).mpr (lt_top_iff_ne_top.mpr ht)
  obtain ⟨G, -, hd⟩ := hf.exists_lpDifferences_signSymmetrized hp hfn
  have he : (fun z ↦ ∑ i : Fin (n + 1),
      (signSymmetrized f (i + 1) - signSymmetrized f i) z) = signSymmetrized f (n + 1) := by
    rw [← Finset.sum_fn, Fin.sum_univ_eq_sum_range
      (fun i ↦ signSymmetrized f (i + 1) - signSymmetrized f i), Finset.sum_range_sub,
      signSymmetrized_zero, sub_zero]
  have ht := h.le_of_lpDifferences hd hp hp_top
  rw [he, eLpNorm_signSymmetrized_succ hfn.aestronglyMeasurable,
    rademacherELpNorm_signSymmetrized
      (fun j _ ↦ ((hf.stronglyAdapted j).mono (F.le j)).aestronglyMeasurable)] at ht
  exact ht

/-- The upper randomized bound controls randomization of just the increments by the full
terminal norm of a path with arbitrary initial value. Suppression costs no extra factor. -/
theorem RandomBound.rademacherELpNorm_le_with_initial_value (h : RandomBound E true p C)
    (hf : MartingaleOnCover f F μ) (hp : 1 ≤ p) (hp_top : p ≠ ∞) (n : ℕ) :
    rademacherELpNorm (fun i : Fin n => f (i + 1) - f i) p μ ≤
      C * eLpNorm (f n) p μ := by
  have hs := rademacherELpNorm_comp_embedding_le p μ
    (fun (i : Fin (n + 1)) ω => jumpDiff f i ω) (Fin.succEmb n) hp
  simp only [Function.comp_def, Fin.coe_succEmb, Fin.val_succ, jumpDiff_succ] at hs
  exact hs.trans (h.with_initial_value_of_martingaleOnCover hf hp hp_top n)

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
  refine ⟨fun h N ν _ G g hg n ↦
    h.with_initial_value_of_martingaleOnCover hg.martingaleOnCover hp hp_top n, ?_⟩
  intro h
  apply (randomBound_iff upper p C).mpr
  intro N ν _ G n d hd
  obtain ⟨g, hg, hg0, hgL, -, hgd, hgsum⟩ := hd.exists_martingaleOnCover hp
  have hgm : Martingale g G ν :=
    (martingaleOnCover_iff (fun j => (hgL j).integrable hp)).mp hg
  have ht := h N ν G g hgm n
  have hdiff : (fun (i : Fin (n + 1)) ω => jumpDiff g i ω) =
      Fin.cons 0 (fun i : Fin n => g (i + 1) - g i) := by
    funext i ω
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [hg0]
  dsimp only at ht
  rw [hdiff, rademacherELpNorm_fin_cons_zero,
    rademacherELpNorm_congr_ae _ _ _ hgd, eLpNorm_congr_ae hgsum] at ht
  cases upper <;> exact ht

end TauCeti.UMD
