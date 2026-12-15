/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CompletelyMonotone.Laplace.Representation
-- Non-public: the Chafaï approximating measures, their tightness, and the Prokhorov extraction are
-- used only inside the proof; the statement mentions none of them.
import TauCeti.Analysis.CompletelyMonotone.Bernstein.Reconstruction
import TauCeti.Analysis.CompletelyMonotone.Bernstein.Tightness
import TauCeti.MeasureTheory.Measure.Prokhorov

/-!
# Bernstein's theorem: existence of a representing measure

A completely monotone function on `[0, ∞)` is the Laplace transform of a finite positive measure
on `ℝ≥0`.

## Main results

* `TauCeti.exists_representsLaplace_of_isCompletelyMonotone`

## Scope

This is the **existence** half of Bernstein's theorem. Uniqueness of the representing measure
is `TauCeti.RepresentsLaplace.unique`, the converse direction is
`TauCeti.isContinuousCompletelyMonotoneOnIoi_laplaceTransform`, and all three combine in
`Bernstein/HausdorffBernsteinWidder.lean` as `TauCeti.hausdorff_bernstein_widder` and
`TauCeti.hausdorff_bernstein_widder_existsUnique`.

Finiteness of the representing measure is not an extra hypothesis but a consequence of complete
monotonicity on the *closed* half-line: `IsCompletelyMonotone` builds in `Set.Ici 0`, so `f` takes a
real value at `0`, and the representing measure has total mass `f 0`. On the open half-line alone
the value at `0` need not exist and the representing measure can be infinite — `1/t` is completely
monotone on `(0, ∞)` with representing measure Lebesgue.

## Implementation

`Bernstein/Measures.lean` constructs the Chafaï measures `chafaiRescaled f n` on `ℝ≥0` and bounds
their masses uniformly. `Bernstein/Tightness.lean` proves tightness. For `L = lim_{t→∞} f t`,
`Bernstein/Reconstruction.lean` proves the identity
`f x - L = ∫ bernsteinKernel n x ∂(chafaiRescaled f n)`.
The proof then proceeds in three steps:

1. extract a weak limit `μ₀` from tightness;
2. pass the reconstruction identity to that limit, replacing the Bernstein kernel by `e^{-xp}`,
   using the integral error estimate from `Bernstein/KernelApproximation.lean` to represent `f - L`;
3. add the atom `L • δ₀`, whose Laplace transform is the constant `L`, to represent `f` itself.

Step 1 uses `exists_ultrafilter_tendsto_integral_of_isTightMeasureSet` rather than its subsequence
form `exists_subseq_tendsto_integral_of_isTightMeasureSet`. Every ingredient is a filter limit, so
an ultrafilter below `atTop` suffices, and being `NeBot` it still gives uniqueness of limits.

## References

* D. Chafaï, *Aspects of the Bernstein theorem* (2013) — the approximating measures this proof
  passes to the limit.
* R. Schilling, R. Song, Z. Vondraček, *Bernstein Functions* (de Gruyter, 2nd ed. 2012), Ch. 1.
-/

public section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Topology

namespace TauCeti

variable {f : ℝ → ℝ}

/-- **The weak limit represents the nonconstant part.** Along a nontrivial filter tending to
infinity, the Bernstein kernels in the reconstruction identity can be replaced by the Laplace
kernel. Thus a weak limit of the Chafaï measures represents `f - L`, where `L` is the limit of
`f` at infinity. -/
private theorem sub_eq_integral_exp_neg_mul_of_weak_limit {L : ℝ} {μ₀ : Measure ℝ≥0}
    {l : Filter ℕ} [l.NeBot] (hcm : IsCompletelyMonotone f) (hL : Tendsto f atTop (nhds L))
    (hl : l ≤ atTop)
    (hweak : ∀ g : BoundedContinuousFunction ℝ≥0 ℝ,
      Tendsto (fun n => ∫ x, g x ∂(chafaiRescaled f n)) l (nhds (∫ x, g x ∂μ₀)))
    {t : ℝ} (ht : 0 ≤ t) :
    f t - L = ∫ p : ℝ≥0, Real.exp (-(t * (p : ℝ))) ∂μ₀ := by
  obtain ⟨_, C, _, _, _, hmass⟩ := chafaiRescaled_prokhorov_mass_bound f hcm
  have hlap : Tendsto (fun n => ∫ p, Real.exp (-(t * (p : ℝ))) ∂(chafaiRescaled f n))
      l (nhds (∫ p, Real.exp (-(t * (p : ℝ))) ∂μ₀)) := by
    simpa using hweak (laplaceKernelBoundedContinuous ht)
  have herr : Tendsto (fun n => ∫ p : ℝ≥0,
      (bernsteinKernel n t (p : ℝ) - Real.exp (-(t * (p : ℝ))))
        ∂(chafaiRescaled f n)) l (nhds 0) :=
    (integral_bernsteinKernel_sub_laplaceKernel_tendsto_zero_of_mass_bound
      (C := (C : ℝ)) (chafaiRescaled f)
      (.of_forall fun n => by simpa only [ENNReal.ofReal_coe_nnreal] using (hmass n).2)
      t ht).mono_left hl
  have hsplit (n : ℕ) : ∫ p : ℝ≥0,
      (bernsteinKernel n t (p : ℝ) - Real.exp (-(t * (p : ℝ))))
        ∂(chafaiRescaled f n)
        = (∫ p, bernsteinKernel n t (p : ℝ) ∂(chafaiRescaled f n))
          - ∫ p, Real.exp (-(t * (p : ℝ))) ∂(chafaiRescaled f n) := by
    have := (hmass n).1
    exact integral_sub (integrable_bernsteinKernel (chafaiRescaled f n) n ht)
      (integrable_exp_neg_mul (chafaiRescaled f n) ht)
  -- The Bernstein integral is constantly `f t - L` once `n ≥ 2`.
  have hconst : ∀ᶠ n in l,
      ∫ p, bernsteinKernel n t (p : ℝ) ∂(chafaiRescaled f n) = f t - L := by
    have h2 : ∀ᶠ n in l, 2 ≤ n := hl (eventually_ge_atTop 2)
    filter_upwards [h2] with n hn
    exact chafaiRescaled_integral_bernsteinKernel_eq_sub_tendsto_atTop f hcm n hn t ht L hL
  -- Pass to the limit: `(f t - L) - ∫ laplace → 0`.
  have hdiff : Tendsto (fun n => (f t - L)
      - ∫ p, Real.exp (-(t * (p : ℝ))) ∂(chafaiRescaled f n)) l (nhds 0) := by
    refine herr.congr' ?_
    filter_upwards [hconst] with n hn
    rw [hsplit n, hn]
  have hlim := hdiff.add hlap
  simp only [sub_add_cancel, zero_add] at hlim
  exact tendsto_nhds_unique tendsto_const_nhds hlim

/-- **Bernstein's theorem, existence half.** A completely monotone function on `[0, ∞)` is the
Laplace transform of a finite positive measure on `ℝ≥0`.

Uniqueness of that measure is not asserted here; it is `TauCeti.RepresentsLaplace.unique`, and
the two combine in the Hausdorff--Bernstein--Widder theorem. -/
theorem exists_representsLaplace_of_isCompletelyMonotone
    (hcm : IsCompletelyMonotone f) :
    ∃ μ : Measure ℝ≥0, RepresentsLaplace μ f := by
  obtain ⟨L, C, hL, hL_nn, -, hmass⟩ := chafaiRescaled_prokhorov_mass_bound f hcm
  have hmass' : ∀ n, (chafaiRescaled f n) univ ≤ (C : ℝ≥0∞) := fun n => (hmass n).2
  obtain ⟨μ₀, U, hU, -, hμ₀fin, -, hweak⟩ :=
    exists_ultrafilter_tendsto_integral_of_isTightMeasureSet (chafaiRescaled f) atTop C
      (forall_mem_range.2 hmass') (isTightMeasureSet_range_chafaiRescaled hcm)
      (.of_forall mem_range_self)
  -- The limit represents the non-constant part `f - L`.
  have hrep : RepresentsLaplace μ₀ (fun t => f t - L) :=
    representsLaplace_iff.mpr ⟨hμ₀fin, fun t ht => by
      rw [laplaceTransform_apply]
      exact sub_eq_integral_exp_neg_mul_of_weak_limit hcm hL hU hweak ht⟩
  -- The atom at zero represents the constant part.
  refine ⟨_, (hrep.add ((representsLaplace_dirac 0).smul L.toNNReal)).congr ?_⟩
  intro t _
  simp [Pi.add_apply, Real.coe_toNNReal L hL_nn]

end TauCeti
