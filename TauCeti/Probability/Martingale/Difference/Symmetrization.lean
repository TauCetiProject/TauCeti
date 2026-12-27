/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.Difference.OnCover
public import TauCeti.Probability.Martingale.Symmetrization
import TauCeti.Dynamics.Ergodic.MeasurePreserving
import TauCeti.MeasureTheory.Function.Lp.Restriction

/-!
# Symmetrizing a martingale on a cover

To include the initial value among the differences, adjoin an independent Boolean sign.
Retain the original initial σ-algebra from time zero and reveal the sign at time one.
This keeps the filtration σ-finite and allows a predictable multiplier on the first
difference to depend on the original initial information.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §§4.2–4.3.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace TauCeti.MartingaleOnCover

variable {Ω E : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {F : Filtration ℕ m} {f : ℕ → Ω → E} {p : ℝ≥0∞} {n : ℕ}

private theorem setIntegral_signSymmetrized_sub [SigmaFinite μ]
    (hf : MartingaleOnCover f F μ) (j : ℕ) {s : Set (Ω × Bool)}
    (hs : MeasurableSet[F.signSymmetrized j ⊔ (F 0).comap Prod.fst] s)
    (hi : IntegrableOn (signSymmetrized f (j + 1) - signSymmetrized f j) s
      (μ.prod (uniformOn univ))) :
    ∫ z in s, (signSymmetrized f (j + 1) - signSymmetrized f j) z
      ∂μ.prod (uniformOn univ) = 0 := by
  have hs' : MeasurableSet s := (sup_le (F.signSymmetrized.le j)
    ((MeasurableSpace.comap_mono (F.le 0)).trans measurable_fst.comap_le)) s hs
  rw [← integral_indicator hs']
  have hint := (integrable_indicator_iff hs').mpr hi
  cases j with
  | zero =>
    rw [Filtration.signSymmetrized_zero, bot_sup_eq] at hs
    obtain ⟨t, _, rfl⟩ := hs
    rw [integral_prod _ hint]
    refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    simp only [Probability.integral_uniformOn_univ, Fintype.sum_bool]
    by_cases hx : x ∈ t <;>
      simp [indicator, hx]
  | succ j =>
    rw [Filtration.signSymmetrized_succ, sup_eq_left.mpr
      ((MeasurableSpace.comap_mono (F.mono (Nat.zero_le j))).trans le_sup_left)] at hs
    rw [integral_prod_symm _ hint]
    apply integral_eq_zero_of_ae
    filter_upwards [hint.prod_left_ae] with b hb
    have ht : MeasurableSet[F j] ((fun x ↦ (x, b)) ⁻¹' s) :=
      (@measurable_prodMk_right Ω Bool (F j) _ b) hs
    let r : ℝ := if b then 1 else -1
    have hr : r ≠ 0 := by cases b <;> simp [r]
    have he : (signSymmetrized f (j + 2) - signSymmetrized f (j + 1)) ∘ (fun x ↦ (x, b)) =
        r • (f (j + 1) - f j) := by
      funext x
      simp only [Function.comp_apply, Pi.sub_apply, signSymmetrized_succ, Pi.smul_apply,
        r, smul_sub]
    simp_rw [← indicator_comp_right (fun x ↦ (x, b)), he] at hb ⊢
    have h : IntegrableOn (f (j + 1) - f j) ((fun x ↦ (x, b)) ⁻¹' s) μ :=
      (integrable_smul_iff hr _).mp ((integrable_indicator_iff (F.le j _ ht)).mp hb)
    rw [integral_indicator (F.le j _ ht)]
    simp only [Pi.smul_apply, integral_smul,
      ← (hf.isRelativeCondExp_sub j.le_succ).setIntegral_eq_of_integrableOn ht h, Pi.zero_apply,
      integral_zero, smul_zero]

/-- After adjoining a fair sign, the differences including the initial value form an
Lᵖ difference sequence. The new past contains the pullback of the old past, even for
the first difference. Only the terminal value needs to be in Lᵖ. -/
theorem exists_lpDifferences_signSymmetrized [SigmaFinite (μ.trim (F.le 0))]
    (hf : MartingaleOnCover f F μ) (hp : 1 ≤ p) (hfn : MemLp (f n) p μ) :
    ∃ G : Filtration ℕ (inferInstance : MeasurableSpace (Ω × Bool)),
      (∀ j, (F (j - 1)).comap Prod.fst ≤ G j) ∧
      LpDifferences (μ.prod (uniformOn univ)) G p (fun i : Fin (n + 1) ↦
        signSymmetrized f (i + 1) - signSymmetrized f i) := by
  let G := F.signSymmetrized ⊔ Filtration.const ℕ ((F 0).comap Prod.fst)
    ((MeasurableSpace.comap_mono (F.le 0)).trans measurable_fst.comap_le)
  refine ⟨G, ?_, ?_⟩
  · rintro (_ | j)
    · exact le_sup_right
    · apply le_trans _ (le_sup_left : F.signSymmetrized (j + 1) ≤ G (j + 1))
      rw [Filtration.signSymmetrized_succ]
      exact le_sup_left
  have : SigmaFinite μ := SigmaFinite.of_trim (F.le 0)
  let ν : Measure Bool := uniformOn univ
  have hfst := measurePreserving_fst (μ := μ) (ν := ν)
  have := (hfst.sigmaFinite_trim_comap_iff_sigmaFinite_trim (F.le 0)).mpr inferInstance
  have : SigmaFiniteFiltration (μ.prod ν) G :=
    ⟨fun i ↦ sigmaFiniteTrim_mono (G.le i) (le_sup_right : (F 0).comap Prod.fst ≤ G i)⟩
  have hL (j : ℕ) (hj : j ≤ n + 1) : MemLp (signSymmetrized f j) p (μ.prod ν) := by
    cases j with
    | zero => rw [signSymmetrized_zero]; exact MemLp.zero
    | succ j =>
      have : SigmaFinite (μ.trim (F.le j)) := sigmaFiniteTrim_mono (F.le j) (F.mono (Nat.zero_le j))
      have hj' := hf.memLp_of_le (Nat.le_of_succ_le_succ hj) hp hfn
      rw [memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans_le hp).ne',
        eLpNorm_signSymmetrized_succ hj'.aestronglyMeasurable]
      exact hj'.eLpNorm_lt_top
  rw [lpDifferences_iff]
  intro i
  have ha := hf.stronglyAdapted.signSymmetrized
  have hd := (hL (i + 1) i.isLt).sub (hL i i.isLt.le)
  refine ⟨(((ha _).sub ((ha i).mono (F.signSymmetrized.mono i.val.le_succ))).mono
    (le_sup_left : F.signSymmetrized (i.val + 1) ≤ G (i.val + 1))).aestronglyMeasurable,
    hd, fun s hs hμs ↦ ?_⟩
  have hi := (hd.restrict univ).integrableOn_of_subset hp (subset_univ s) hμs.ne
  exact ⟨hi, hf.setIntegral_signSymmetrized_sub i hs hi⟩

end TauCeti.MartingaleOnCover
