/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Invariants
public import TauCeti.MeasureTheory.Integral.RotationAverage
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import TauCeti.Algebra.Order.Floor.Ring
import TauCeti.Dynamics.BirkhoffSum.Average
import TauCeti.MeasureTheory.Measure.AddCircle
import TauCeti.Probability.Ergodic.PointwiseErgodic
import TauCeti.Probability.Martingale.Convergence

/-!
# Jessen's theorem almost everywhere

We read the circle `ℝ / ℤ` in the chart `[0, 1)`, with Lebesgue measure restricted to `[0, 1)`.
For `m ≠ 0` the rotation average `TauCeti.rotationAverage m u` averages `u` over an orbit of the
rotation `t ↦ fract (t + m⁻¹)`, which has period `m` on `[0, 1)`. So the rotation average is the
conditional expectation of `u` given the σ-algebra `MeasurableSpace.invariants` of the sets
invariant under this rotation. When `m` divides `m'`, the rotation by `m⁻¹` is an iterate of the
rotation by `m'⁻¹`, so these σ-algebras decrease along a sequence of orders each dividing the
next. The rotation averages then form a reverse martingale, and they converge almost everywhere.
The `Lᵖ` form of Jessen's theorem, `TauCeti.tendsto_eLpNorm_rotationAverage_sub_integral`,
identifies the limit as the mean of `u`.

## Main results

* `TauCeti.rotationAverage_ae_eq_condExp`: for `m ≠ 0`, the rotation average of order `m` of an
  integrable function is its conditional expectation given the sets invariant under the rotation
  by `m⁻¹`.
* `TauCeti.invariants_fract_add_inv_le_of_dvd`: these invariant σ-algebras decrease as the order
  increases through its multiples.
* `TauCeti.ae_tendsto_rotationAverage_integral`: **Jessen's theorem**. Along orders that tend to
  infinity, each dividing the next, the rotation averages of a Bochner-integrable function
  converge almost everywhere to its mean.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, Example 3.3.6 (Jessen's theorem).
-/

public section

open MeasureTheory Filter Set Function
open scoped ENNReal Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- For `m ≠ 0`, the rotation average of order `m` of a function integrable on `[0, 1)` is its
conditional expectation given the σ-algebra of sets invariant under the rotation
`t ↦ fract (t + m⁻¹)`. -/
theorem rotationAverage_ae_eq_condExp [CompleteSpace E] {m : ℕ} (hm : m ≠ 0) {u : ℝ → E}
    (hu : IntegrableOn u (Ico 0 1)) :
    rotationAverage m u =ᵐ[volume.restrict (Ico (0 : ℝ) 1)]
      (volume.restrict (Ico (0 : ℝ) 1))[u |
        MeasurableSpace.invariants fun x : ℝ ↦ Int.fract (x + (m : ℝ)⁻¹)] := by
  -- The Birkhoff averages of the rotation converge to the conditional expectation, and along the
  -- multiples of the period `m` they are all equal to the rotation average.
  filter_upwards [(measurePreserving_fract_add_restrict_Ico
    (m : ℝ)⁻¹).ae_tendsto_birkhoffAverage_condExp hu, ae_restrict_mem measurableSet_Ico]
    with t hlim ht
  have hconst (n : ℕ) : rotationAverage m u t =
      birkhoffAverage ℝ (fun x : ℝ ↦ Int.fract (x + (m : ℝ)⁻¹)) u (m * (n + 1)) t := by
    rw [(isPeriodicPt_fract_add_inv m ht).birkhoffAverage_mul u
      (Nat.cast_ne_zero.2 n.succ_ne_zero), rotationAverage_eq_birkhoffAverage,
      Int.fract_eq_self.2 ht]
  have hmul : Tendsto (fun n : ℕ ↦ m * (n + 1)) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hm))
      (tendsto_add_atTop_nat 1)
  exact tendsto_nhds_unique (tendsto_const_nhds.congr hconst) (hlim.comp hmul)

/-- If `m` divides `m' ≠ 0`, every set invariant under the rotation `t ↦ fract (t + m'⁻¹)` is
invariant under the rotation `t ↦ fract (t + m⁻¹)`, which is an iterate of it. -/
theorem invariants_fract_add_inv_le_of_dvd {m m' : ℕ} (hm' : m' ≠ 0) (h : m ∣ m') :
    MeasurableSpace.invariants (fun x : ℝ ↦ Int.fract (x + (m' : ℝ)⁻¹)) ≤
      MeasurableSpace.invariants fun x : ℝ ↦ Int.fract (x + (m : ℝ)⁻¹) := by
  obtain ⟨d, rfl⟩ := h
  have hm : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (left_ne_zero_of_mul hm')
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (right_ne_zero_of_mul hm')
  refine (MeasurableSpace.le_invariants_iterate _ (k + 1)).trans_eq (congrArg _ (funext fun x ↦ ?_))
  simp only [iterate_succ_apply]
  rw [← Int.fract_fract_add, Int.iterate_fract_add_apply_fract, add_assoc, Int.fract_fract_add]
  congr 1
  push_cast
  field_simp
  ring

/-- **Jessen's theorem** almost everywhere. Along orders `denom n` that tend to infinity, each
dividing the next, the rotation averages of a function `u` integrable on `[0, 1)` converge almost
everywhere on `[0, 1)` to the mean of `u`. -/
theorem ae_tendsto_rotationAverage_integral [CompleteSpace E] {u : ℝ → E}
    (hu : IntegrableOn u (Ico 0 1)) {denom : ℕ → ℕ} (hdvd : ∀ n, denom n ∣ denom (n + 1))
    (hlim : Tendsto denom atTop atTop) :
    ∀ᵐ t ∂volume.restrict (Ico (0 : ℝ) 1),
      Tendsto (fun n ↦ rotationAverage (denom n) u t) atTop (𝓝 (∫ x in Ico (0 : ℝ) 1, u x)) := by
  set ν := volume.restrict (Ico (0 : ℝ) 1)
  -- No order vanishes, since a vanishing order would force all later ones to vanish.
  have hpos (n : ℕ) : denom n ≠ 0 := by
    intro hn
    have hzero (k : ℕ) (hk : n ≤ k) : denom k = 0 := by
      induction k, hk using Nat.le_induction with
      | base => exact hn
      | succ k _ ih => exact zero_dvd_iff.1 (ih ▸ hdvd k)
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hlim.eventually_ge_atTop 1)
    have := hN (max n N) (le_max_right _ _)
    rw [hzero _ (le_max_left _ _)] at this
    omega
  -- The invariant σ-algebras decrease, so the rotation averages converge by Lévy's downward
  -- theorem.
  have hanti : Antitone fun n ↦
      MeasurableSpace.invariants fun x : ℝ ↦ Int.fract (x + (denom n : ℝ)⁻¹) :=
    antitone_nat_of_succ_le fun n ↦ invariants_fract_add_inv_le_of_dvd (hpos (n + 1)) (hdvd n)
  have hlevy := tendsto_ae_condExp_of_tendsto (μ := ν)
    (fun g ↦ tendsto_ae_condExp_iInf hanti (MeasurableSpace.invariants_le _) g) u
  have hcond : ∀ᵐ t ∂ν, ∀ n, rotationAverage (denom n) u t =
      ν[u | MeasurableSpace.invariants fun x : ℝ ↦ Int.fract (x + (denom n : ℝ)⁻¹)] t :=
    ae_all_iff.2 fun n ↦ rotationAverage_ae_eq_condExp (hpos n) hu
  -- By the `L¹` form of Jessen's theorem a subsequence converges almost everywhere to the mean.
  have hu1 : MemLp u 1 ν := memLp_one_iff_integrable.2 hu
  obtain ⟨ns, hns, hsub⟩ := (tendstoInMeasure_of_tendsto_eLpNorm
    (g := fun _ ↦ ∫ x in Ico (0 : ℝ) 1, u x) one_ne_zero
    ((tendsto_eLpNorm_rotationAverage_sub_integral le_rfl ENNReal.one_ne_top hu1).comp
      hlim)).exists_seq_tendsto_ae
  filter_upwards [hlevy, hcond, hsub] with t hlevy hcond hsub
  simp only [hcond] at hsub ⊢
  rwa [tendsto_nhds_unique (hlevy.comp hns.tendsto_atTop) hsub] at hlevy

end TauCeti
