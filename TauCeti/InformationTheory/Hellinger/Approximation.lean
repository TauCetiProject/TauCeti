/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.InformationTheory.Hellinger.Integral
import TauCeti.InformationTheory.Hellinger.DataProcessing
import TauCeti.Probability.Martingale.DensityProcess.Map

/-!
# The Hellinger integral as a limit along finer and finer observations

Let `g n : X → Y n` be measurable maps whose σ-algebras increase to the σ-algebra of `X`. For finite
measures `P` and `Q` and every real order `α`, the Hellinger integrals of the images converge to the
Hellinger integral:

`hellingerIntegral α (P.map (g n)) (Q.map (g n)) → hellingerIntegral α P Q`,

whether the limit is finite or not. So the Hellinger integral, and the divergences that are
functions of it, are determined by finite-dimensional observations. For an infinite product of
measures and the first `n` coordinates this computes the Hellinger integral from finite products.

The densities `p n`, `q n` of the images with respect to `(P + Q).map (g n)` converge to the
densities `p`, `q` almost everywhere, and `(x, y) ↦ x ^ α * y ^ (1 - α)` is continuous at every
point with `x + y = 1`. For `0 ≤ α ≤ 1` the integrands are at most `1` and the convergence is
dominated. For the other orders Fatou's lemma gives one inequality, and data processing the other.

## Main results

* `TauCeti.tendsto_hellingerIntegral_map_of_iSup_comap_eq`: the convergence above.

## Provenance

Adapted from Statlib (https://github.com/stat-lib/statlib), commit
`8c95743db43600d829d675bf3f8675be65e1ef10`, Apache 2.0, Copyright (c) 2026 Rémy Degenne:
file `Statlib/Divergence/FDiv/TrimApprox.lean` by Rémy Degenne, declaration
`tendsto_fDiv_map_of_iSup_comap_eq`, for the f-divergences in place of the Hellinger integral.
-/

public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace TauCeti

variable {X : Type*} [mX : MeasurableSpace X] {P Q : Measure X} [IsFiniteMeasure P]
  [IsFiniteMeasure Q] {Y : ℕ → Type*} [mY : ∀ n, MeasurableSpace (Y n)] {g : ∀ n, X → Y n}

omit [IsFiniteMeasure P] [IsFiniteMeasure Q] in
/-- The Hellinger integral of the images, as an integral over the original space. -/
private lemma hellingerIntegral_map_eq_lintegral (α : ℝ) {Z : Type*} [MeasurableSpace Z] {f : X → Z}
    (hf : Measurable f) :
    hellingerIntegral α (P.map f) (Q.map f) =
      ∫⁻ x, (P.map f).rnDeriv ((P + Q).map f) (f x) ^ α *
        (Q.map f).rnDeriv ((P + Q).map f) (f x) ^ (1 - α) ∂(P + Q) := by
  rw [hellingerIntegral_def, ← Measure.map_add _ _ hf, lintegral_map (by fun_prop) hf]

/-- The integrands of the Hellinger integrals of the images converge almost everywhere to the
integrand of the Hellinger integral. -/
private lemma ae_tendsto_rnDeriv_map_rpow_mul_rpow (α : ℝ)
    (hmono : Monotone fun n ↦ (mY n).comap (g n)) (hsup : ⨆ n, (mY n).comap (g n) = mX) :
    ∀ᵐ x ∂(P + Q), Tendsto (fun n ↦ (P.map (g n)).rnDeriv ((P + Q).map (g n)) (g n x) ^ α *
      (Q.map (g n)).rnDeriv ((P + Q).map (g n)) (g n x) ^ (1 - α)) atTop
      (𝓝 (P.rnDeriv (P + Q) x ^ α * Q.rnDeriv (P + Q) x ^ (1 - α))) := by
  filter_upwards [P.ae_tendsto_rnDeriv_map_of_iSup_comap_eq (P + Q) hmono hsup,
    Q.ae_tendsto_rnDeriv_map_of_iSup_comap_eq (P + Q) hmono hsup,
    Measure.rnDeriv_add' P Q (P + Q), Measure.rnDeriv_self (P + Q),
    P.rnDeriv_ne_top (P + Q), Q.rnDeriv_ne_top (P + Q)] with x hp hq hadd hself hptop hqtop
  have hsum : P.rnDeriv (P + Q) x + Q.rnDeriv (P + Q) x = 1 := by
    rw [← hself, hadd, Pi.add_apply]
  -- A product tends to the product of the limits unless it has the form `0 * ∞`. The two powers
  -- have this form only where both densities vanish or one of them is infinite.
  refine ENNReal.Tendsto.mul ((ENNReal.continuous_rpow_const.tendsto _).comp hp) ?_
    ((ENNReal.continuous_rpow_const.tendsto _).comp hq) ?_
  · by_contra! h
    simp only [ENNReal.rpow_eq_zero_iff, ENNReal.rpow_eq_top_iff, hptop, hqtop, false_and,
      or_false] at h
    simp [h.1.1, h.2.1] at hsum
  · by_contra! h
    simp only [ENNReal.rpow_eq_zero_iff, ENNReal.rpow_eq_top_iff, hptop, hqtop, false_and,
      or_false] at h
    simp [h.1.1, h.2.1] at hsum

/-- The case `0 ≤ α ≤ 1` of `tendsto_hellingerIntegral_map_of_iSup_comap_eq`, by dominated
convergence. -/
private lemma tendsto_hellingerIntegral_map_of_le_one {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hg : ∀ n, Measurable (g n)) (hmono : Monotone fun n ↦ (mY n).comap (g n))
    (hsup : ⨆ n, (mY n).comap (g n) = mX) :
    Tendsto (fun n ↦ hellingerIntegral α (P.map (g n)) (Q.map (g n))) atTop
      (𝓝 (hellingerIntegral α P Q)) := by
  simp_rw [fun n ↦ hellingerIntegral_map_eq_lintegral (P := P) (Q := Q) α (hg n),
    hellingerIntegral_def α P Q]
  refine tendsto_lintegral_of_dominated_convergence 1 (fun n ↦ ?_) (fun n ↦ ?_) (by simp)
    (ae_tendsto_rnDeriv_map_rpow_mul_rpow α hmono hsup)
  · exact (((Measure.measurable_rnDeriv _ _).comp (hg n)).pow_const _).mul
      (((Measure.measurable_rnDeriv _ _).comp (hg n)).pow_const _)
  have hle {R : Measure X} (hR : R ≤ P + Q) :
      ∀ᵐ x ∂(P + Q), (R.map (g n)).rnDeriv ((P + Q).map (g n)) (g n x) ≤ 1 :=
    ae_of_ae_map (hg n).aemeasurable (Measure.rnDeriv_le_one_of_le (Measure.map_mono hR (hg n)))
  filter_upwards [hle (Measure.le_add_right le_rfl), hle (Measure.le_add_left le_rfl)] with x hp hq
  exact mul_le_one (ENNReal.rpow_le_one hp hα0) (ENNReal.rpow_le_one hq (sub_nonneg.2 hα1))

/-- The case `α ≥ 1` of `tendsto_hellingerIntegral_map_of_iSup_comap_eq`, by Fatou's lemma and data
processing. -/
private lemma tendsto_hellingerIntegral_map_of_one_le {α : ℝ} (hα : 1 ≤ α)
    (hg : ∀ n, Measurable (g n)) (hmono : Monotone fun n ↦ (mY n).comap (g n))
    (hsup : ⨆ n, (mY n).comap (g n) = mX) :
    Tendsto (fun n ↦ hellingerIntegral α (P.map (g n)) (Q.map (g n))) atTop
      (𝓝 (hellingerIntegral α P Q)) := by
  refine tendsto_of_le_liminf_of_limsup_le ?_ (limsup_le_of_le (by isBoundedDefault)
    (.of_forall fun n ↦ hellingerIntegral_map_le hα (hg n).aemeasurable (hg n).aemeasurable))
  simp_rw [fun n ↦ hellingerIntegral_map_eq_lintegral (P := P) (Q := Q) α (hg n)]
  rw [hellingerIntegral_def, ← lintegral_congr_ae
    ((ae_tendsto_rnDeriv_map_rpow_mul_rpow α hmono hsup).mono fun _ hx ↦ hx.liminf_eq)]
  exact lintegral_liminf_le fun n ↦ (((Measure.measurable_rnDeriv _ _).comp (hg n)).pow_const _).mul
    (((Measure.measurable_rnDeriv _ _).comp (hg n)).pow_const _)

/-- **The Hellinger integral is a limit along finer and finer observations.** If the σ-algebras
generated by the maps `g n` increase to the whole σ-algebra, then for finite measures `P`
and `Q` and every real `α` the Hellinger integrals of order `α` of the images of `P` and `Q` by
`g n` converge to that of `P` and `Q`, finite or not. -/
theorem tendsto_hellingerIntegral_map_of_iSup_comap_eq (α : ℝ) (P Q : Measure X)
    [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (hmono : Monotone fun n ↦ (mY n).comap (g n)) (hsup : ⨆ n, (mY n).comap (g n) = mX) :
    Tendsto (fun n ↦ hellingerIntegral α (P.map (g n)) (Q.map (g n))) atTop
      (𝓝 (hellingerIntegral α P Q)) := by
  -- The maps are measurable, since the σ-algebras they generate are below their supremum.
  have hg (n : ℕ) : Measurable (g n) :=
    measurable_iff_comap_le.2 ((le_iSup (fun n ↦ (mY n).comap (g n)) n).trans_eq hsup)
  rcases le_total 1 α with hα1 | hα1
  · exact tendsto_hellingerIntegral_map_of_one_le hα1 hg hmono hsup
  rcases le_total 0 α with hα0 | hα0
  · exact tendsto_hellingerIntegral_map_of_le_one hα0 hα1 hg hmono hsup
  -- For `α ≤ 0`, exchange the measures and replace the order by `1 - α ≥ 1`.
  simpa only [hellingerIntegral_one_sub] using
    tendsto_hellingerIntegral_map_of_one_le (P := Q) (Q := P) (α := 1 - α) (by linarith) hg hmono
      hsup

end TauCeti
