/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.UMD.Martingale
public import TauCeti.Probability.Martingale.Exchangeable

/-!
# Terminal comparison for exchangeable martingale pairs

Suppose two Banach-valued martingales start at the same value and the pair of their next
increments is conditionally exchangeable through a chosen horizon. Every real-sign UMD
cube bound compares their terminal Lᵖ seminorms with the same constant. Applying the estimate with
the paths interchanged gives the reverse comparison. Complex Banach spaces are covered
through their underlying real spaces.

The hypothesis concerns the joint conditional law of the pair, rather than only equality
of the marginal conditional laws. Interleaving half the sum and half the difference of the
increments turns one path into the other by a deterministic sign transform. The initial
value is retained. The result holds on sigma-finite conditioning levels, even if the paths
are only locally integrable and the ambient measure is infinite.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §4.4, Theorems 4.4.9–4.4.14, pp. 324–328.
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal NNReal

namespace TauCeti.UMD

variable {Ω E : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E]
  {F : Filtration ℕ m} {f g : ℕ → Ω → E} {p : ℝ≥0∞} {C : ℝ≥0}

omit [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] in
private theorem scalarTransform_interleave {h : ℕ → Ω → E}
    (he : ∀ j, h (2 * j) = f j)
    (ho : ∀ j, h (2 * j + 1) = fun ω ↦ f j ω + (2 : ℝ)⁻¹ •
      ((f (j + 1) ω - f j ω) + (g (j + 1) ω - g j ω))) (n : ℕ) :
    scalarTransform (fun j (_ : Ω) ↦ if j = 0 ∨ j % 2 = 1 then (1 : ℝ) else -1)
      h (2 * n) = fun ω ↦ f 0 ω + (g n ω - g 0 ω) := by
  ext ω
  induction n with
  | zero => simpa using congrFun (he 0) ω
  | succ n ih =>
    have ht : 2 * (n + 1) = 2 * n + 1 + 1 := by omega
    rw [ht, scalarTransform_succ, scalarTransform_succ, ih]
    simp only [he, ho]
    have hodd : (2 * n + 1) % 2 = 1 := by omega
    have heven : (2 * n + 1 + 1) % 2 = 0 := by omega
    have hne : 2 * n + 1 + 1 ≠ 0 := by omega
    simp only [hodd, or_true, ite_true, heven, hne, zero_ne_one, or_self, ite_false,
      one_smul, neg_smul]
    rw [← ht, he]
    module

/-- A real-sign cube bound compares the terminal seminorms of two martingales with the
same initial value and conditionally exchangeable increment pairs. The constant is retained
exactly. Only the initial conditioning level needs to be sigma-finite; neither terminal
value is assumed to belong to Lᵖ. Exchangeability is required only before the terminal time.
Interchanging the paths gives the reverse comparison. -/
theorem CubeBound.eLpNorm_le_of_exchangeable_martingaleOnCover
    [SigmaFinite (μ.trim (F.le 0))] (hC : CubeBound ℝ E p C)
    (hf : MartingaleOnCover f F μ) (hg : MartingaleOnCover g F μ)
    (n : ℕ) (hswap : ∀ j < n, CondIdentDistrib (F j)
      (fun ω ↦ (f (j + 1) ω - f j ω, g (j + 1) ω - g j ω))
      (fun ω ↦ (g (j + 1) ω - g j ω, f (j + 1) ω - f j ω)) μ)
    (hstart : f 0 =ᵐ[μ] g 0) (hp : 1 ≤ p) (hptop : p ≠ ∞) :
    eLpNorm (g n) p μ ≤ C * eLpNorm (f n) p μ := by
  have hτ : Monotone (fun j : ℕ ↦ min j n) := fun _ _ hij ↦ min_le_min_right n hij
  let F' := F.comp hτ
  have hF0 : F' 0 = F 0 := by simp [F', Filtration.comp_apply]
  have : SigmaFinite (μ.trim (F'.le 0)) :=
    sigmaFiniteTrim_mono (F'.le 0) (le_of_eq hF0.symm)
  have hswap' : ∀ j, CondIdentDistrib (F' j)
      (fun ω ↦ (f (min (j + 1) n) ω - f (min j n) ω,
        g (min (j + 1) n) ω - g (min j n) ω))
      (fun ω ↦ (g (min (j + 1) n) ω - g (min j n) ω,
        f (min (j + 1) n) ω - f (min j n) ω)) μ := by
    intro j
    by_cases hj : j < n
    · simpa only [F', Filtration.comp_apply, min_eq_left hj.le,
        min_eq_left (Nat.succ_le_iff.2 hj)] using hswap j hj
    · simp only [min_eq_right (Nat.le_of_not_gt hj),
        min_eq_right (by omega : n ≤ j + 1), sub_self]
      exact CondIdentDistrib.refl aemeasurable_const
  obtain ⟨G, h, hh, hGe, -, he, ho⟩ :=
    (hf.comp hτ).exists_exchangeable_interleave (hg.comp hτ) hswap'
  have hG0 : G 0 = F' 0 := by simpa [F', Filtration.comp_apply] using hGe 0
  have : SigmaFinite (μ.trim (G.le 0)) :=
    sigmaFiniteTrim_mono (G.le 0) (le_of_eq hG0.symm)
  have hb := hC.eLpNorm_scalarTransform_le_of_martingaleOnCover hh hp hptop
    (n := 2 * n) (fun j ↦ if j = 0 ∨ j % 2 = 1 then (1 : ℝ) else -1)
    (fun j _ ↦ by split_ifs <;> simp)
  rw [scalarTransform_interleave (g := fun j ↦ g (min j n)) he ho, he] at hb
  have heq : (fun ω ↦ f 0 ω + (g n ω - g 0 ω)) =ᵐ[μ] g n := by
    filter_upwards [hstart] with ω hω
    simp [hω]
  simpa only [Nat.zero_min, Nat.min_self, eLpNorm_congr_ae heq] using hb

end TauCeti.UMD
