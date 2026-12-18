/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.Subordination.Basic
public import TauCeti.Probability.Martingale.OnCover.Transform
public import TauCeti.Probability.Martingale.Transform.OperatorField.Path
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import TauCeti.MeasureTheory.Function.StronglyMeasurable.OperatorField

/-!
# Hilbert-space bounds for predictable operator transforms

Predictable contractions between two possibly different real Hilbert spaces give
martingale transforms with Lᵖ bound `max p (Real.conjExponent p) - 1`, including the
initial value. Complex Hilbert spaces are covered by restricting the operators and
inner products to real scalars. The measure can be infinite and the martingale need
only be a martingale on a cover. No terminal Lᵖ membership is assumed.

The essential contraction bound is tested on each fixed vector, allowing a different
null set for each vector. Strong measurability of each orbit is sufficient; no
operator-norm measurability is required.

For integer-time paths in the transform domain, the same bound holds at each time,
including the coefficient on the backward limit. The terminal transform is bounded
by the supremum of the input Lᵖ seminorms, with the same coefficient.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §4.5, Theorems 4.5.14–4.5.16, pp. 344–347.
-/

public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace TauCeti.MartingaleOnCover

variable {Ω H K : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
  {F : Filtration ℕ m} [SigmaFiniteFiltration μ F] {f : ℕ → Ω → H}

/-- Predictable operator contractions between Hilbert spaces satisfy the sharp universal
Hilbert martingale bound, including the initial value. The input need only be a martingale
on a cover and need not belong to Lᵖ. Contraction is required orbitwise almost everywhere. -/
theorem eLpNorm_sum_range_clm_apply_le (hf : MartingaleOnCover f F μ)
    {z : Ω → H →L[ℝ] K} {v : ℕ → Ω → H →L[ℝ] K}
    (n : ℕ)
    (hz : ∀ x, StronglyMeasurable[F 0] fun ω ↦ z ω x)
    (hv : ∀ j < n, ∀ x, StronglyMeasurable[F j] fun ω ↦ v j ω x)
    (hzC : ∀ x, ∀ᵐ ω ∂μ, ‖z ω x‖ ≤ ‖x‖)
    (hvC : ∀ j < n, ∀ x, ∀ᵐ ω ∂μ, ‖v j ω x‖ ≤ ‖x‖)
    {p : ℝ} (hp : 1 < p) :
    eLpNorm (fun ω ↦ z ω (f 0 ω) +
      ∑ j ∈ Finset.range n, v j ω (f (j + 1) ω - f j ω)) (.ofReal p) μ ≤
        .ofReal (max p (Real.conjExponent p) - 1) * eLpNorm (f n) (.ofReal p) μ := by
  let w (j : ℕ) (ω : Ω) : H →L[ℝ] K := if j < n then v j ω else 0
  have hwm (j : ℕ) (x : H) : StronglyMeasurable[F j] fun ω ↦ w j ω x := by
    by_cases hj : j < n
    · simpa only [w, ite_eq_left hj] using hv j hj x
    · simpa [w, hj] using
        (stronglyMeasurable_const : StronglyMeasurable[F j] (fun _ : Ω ↦ (0 : K)))
  have hwC (j : ℕ) (x : H) : ∀ᵐ ω ∂μ, ‖w j ω x‖ ≤ 1 * ‖x‖ := by
    by_cases hj : j < n
    · simpa only [w, ite_eq_left hj, one_mul] using hvC j hj x
    · simp [w, hj]
  have hg := hf.sum_range_clm_apply hz hwm
    ⟨1, fun x ↦ by simpa only [one_mul] using hzC x⟩
    (fun j ↦ ⟨1, hwC j⟩)
  have heq : (fun ω ↦ z ω (f 0 ω) + ∑ j ∈ Finset.range n,
      w j ω (f (j + 1) ω - f j ω)) =
      (fun ω ↦ z ω (f 0 ω) + ∑ j ∈ Finset.range n,
        v j ω (f (j + 1) ω - f j ω)) := by
    ext ω
    congr 1
    exact Finset.sum_congr rfl fun j hj ↦ by simp only [w, ite_eq_left (Finset.mem_range.mp hj)]
  rw [← heq]
  refine hf.eLpNorm_le_of_differential_subordination hg (Nat.zero_le n) hp ?_ ?_
  · simpa only [Finset.range_zero, Finset.sum_empty, add_zero, one_mul] using
      (AEStronglyMeasurable.ae_norm_clm_apply_le_of_forall
        (((hf.stronglyAdapted 0).mono (F.le 0)).aestronglyMeasurable)
        (A := z) (c := fun _ ↦ 1) (fun x ↦ by simpa only [one_mul] using hzC x))
  · intro j _ _
    simpa only [Order.succ_eq_add_one, Finset.sum_range_succ, ← add_assoc,
      add_sub_cancel_left, Pi.sub_apply, one_mul] using
      ((hf.aestronglyMeasurable_sub (j + 1) j).ae_norm_clm_apply_le_of_forall
        (c := fun _ ↦ 1) (hwC j))

end TauCeti.MartingaleOnCover

namespace TauCeti.MartingaleOnCover

variable {Ω H K : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
  {F : Filtration ℤ m} [SigmaFiniteFiltration μ F] {f : ℤ → Ω → H}
  {z : Ω → H →L[ℝ] K} {v : ℤ → Ω → H →L[ℝ] K}

/-- On every finite integer-time window, a predictable operator contraction between
Hilbert spaces has bound `max p (Real.conjExponent p) - 1`. The initial coefficient
is measurable at the starting time and acts on the full initial value. -/
theorem eLpNorm_martingaleTransform_le_hilbert (hf : MartingaleOnCover f F μ)
    {a b : ℤ} (hab : a ≤ b)
    (hz : ∀ x, StronglyMeasurable[F a] fun ω ↦ z ω x)
    (hv : ∀ j, a < j → j ≤ b → ∀ x, StronglyMeasurable[F (j - 1)] fun ω ↦ v j ω x)
    (hzC : ∀ x, ∀ᵐ ω ∂μ, ‖z ω x‖ ≤ ‖x‖)
    (hvC : ∀ j, a < j → j ≤ b → ∀ x, ∀ᵐ ω ∂μ, ‖v j ω x‖ ≤ ‖x‖)
    {p : ℝ} (hp : 1 < p) :
    eLpNorm (martingaleTransform z v a f b) (.ofReal p) μ ≤
      .ofReal (max p (Real.conjExponent p) - 1) * eLpNorm (f b) (.ofReal p) μ := by
  have heq (n : ℕ) : martingaleTransform z v a f (a + n) =
      fun ω ↦ z ω (f a ω) + ∑ j ∈ Finset.range n,
        v (a + j + 1) ω (f (a + j + 1) ω - f (a + j) ω) := by
    induction n with
    | zero => ext ω; simp
    | succ n ih =>
      ext ω
      rw [Nat.cast_succ, ← add_assoc, martingaleTransform_add_one z v a (by omega : a ≤ a + n)]
      simp only [ih, Finset.sum_range_succ, add_assoc]
  have h := (hf.comp (Nat.mono_cast.const_add a)).eLpNorm_sum_range_clm_apply_le
    (z := z) (v := fun j ↦ v (a + j + 1)) (b - a).toNat
    (fun x ↦ by
      rw [Filtration.comp_apply]
      rw [Nat.cast_zero, add_zero]
      exact hz x)
    (fun j hj x ↦ by
      rw [Filtration.comp_apply]
      have h := hv (a + j + 1) (by omega) (by omega) x
      rw [add_sub_cancel_right] at h
      exact h) hzC
    (fun j hj x ↦ hvC (a + j + 1) (by omega) (by omega) x) hp
  have hb : a + ((b - a).toNat : ℤ) = b := by omega
  simpa only [Nat.cast_zero, Nat.cast_add, Nat.cast_one, add_zero, ← add_assoc, ← heq, hb] using h

end TauCeti.MartingaleOnCover

namespace TauCeti.IsTransformPath

variable {Ω H K : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
  {F : Filtration ℤ m} [SigmaFiniteFiltration μ F]
  {f : ℤ → Ω → H} {g : ℤ → Ω → K} {t : Ω → K}
  {z : Ω → H →L[ℝ] K} {v : ℤ → Ω → H →L[ℝ] K}

/-- The sharp Hilbert bound passes to an integer-time transformed path, including its
backward coefficient. Only the transform-domain limits are needed; no Lᵖ convergence
of either backward limit is required. -/
theorem eLpNorm_path_le_hilbert (ht : IsTransformPath μ z v f g t)
    (hf : MartingaleOnCover f F μ)
    (hz : ∀ x, StronglyMeasurable[⨅ j, F j] fun ω ↦ z ω x)
    (hv : ∀ j x, StronglyMeasurable[F (j - 1)] fun ω ↦ v j ω x)
    (hzC : ∀ x, ∀ᵐ ω ∂μ, ‖z ω x‖ ≤ ‖x‖)
    (hvC : ∀ j x, ∀ᵐ ω ∂μ, ‖v j ω x‖ ≤ ‖x‖)
    {p : ℝ} (hp : 1 < p) (n : ℤ) :
    eLpNorm (g n) (.ofReal p) μ ≤
      .ofReal (max p (Real.conjExponent p) - 1) * eLpNorm (f n) (.ofReal p) μ := by
  refine Lp.eLpNorm_le_of_ae_tendsto (u := atBot)
    (f := fun a ↦ martingaleTransform z v a f n)
    ((eventually_le_atBot n).mono fun a ha ↦ hf.eLpNorm_martingaleTransform_le_hilbert ha
      (fun x ↦ (hz x).mono (iInf_le _ a)) (fun j _ _ ↦ hv j) hzC (fun j _ _ ↦ hvC j) hp)
    (fun a ↦ ?_) (ht.aestronglyMeasurable_path n) ?_
  · exact ((hf.stronglyAdapted a).mono (F.le a)).aestronglyMeasurable.martingaleTransform
      (fun j _ ↦ ((hf.stronglyAdapted j).mono (F.le j)).aestronglyMeasurable)
      (fun x ↦ ((hz x).mono ((iInf_le _ a).trans (F.le a))).aestronglyMeasurable)
      (fun j _ x ↦ ((hv j x).mono (F.le (j - 1))).aestronglyMeasurable)
  · filter_upwards [ht.ae_tendsto] with ω ⟨c, hc, hg, _⟩
    have hzero := ((z ω).continuous.tendsto c |>.comp hc).sub_const (z ω c)
    have hlim := hzero.add (hg n)
    simpa only [Function.comp_apply, sub_self, zero_add, ← add_assoc, sub_add_cancel,
      martingaleTransform_apply] using hlim

/-- The terminal transform of a Hilbert-valued integer-time martingale has Lᵖ
seminorm at most the sharp Hilbert coefficient times the supremum of the input
Lᵖ seminorms. The backward coefficient is included. -/
theorem eLpNorm_terminal_le_hilbert (ht : IsTransformPath μ z v f g t)
    (hf : MartingaleOnCover f F μ)
    (hz : ∀ x, StronglyMeasurable[⨅ j, F j] fun ω ↦ z ω x)
    (hv : ∀ j x, StronglyMeasurable[F (j - 1)] fun ω ↦ v j ω x)
    (hzC : ∀ x, ∀ᵐ ω ∂μ, ‖z ω x‖ ≤ ‖x‖)
    (hvC : ∀ j x, ∀ᵐ ω ∂μ, ‖v j ω x‖ ≤ ‖x‖)
    {p : ℝ} (hp : 1 < p) :
    eLpNorm t (.ofReal p) μ ≤
      .ofReal (max p (Real.conjExponent p) - 1) * ⨆ j, eLpNorm (f j) (.ofReal p) μ := by
  refine Lp.eLpNorm_le_of_ae_tendsto (u := atTop)
    (.of_forall fun j ↦ (ht.eLpNorm_path_le_hilbert hf hz hv hzC hvC hp j).trans
      (mul_le_mul' le_rfl (le_iSup (fun k ↦ eLpNorm (f k) (.ofReal p) μ) j)))
    ht.aestronglyMeasurable_path ht.aestronglyMeasurable_terminal ?_
  exact ht.ae_tendsto.mono fun _ h ↦ h.choose_spec.2.2

end TauCeti.IsTransformPath
