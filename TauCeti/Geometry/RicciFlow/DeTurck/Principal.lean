/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.MetricTwoJet
import Mathlib.Tactic.Ring
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.LinearAlgebra.Matrix.Symmetric

/-!
# Coordinate principal part of the Ricci–DeTurck operator

The second derivatives of the metric in the Ricci term and the Lie derivative
along the DeTurck vector combine into the inverse-metric contraction of the
second jet. The remainder retains the background two-jet and involves only
the current metric and its first derivatives.

## References

* Peter Topping, *Lectures on the Ricci Flow*, §5.2.
* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions).
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture).
-/

public noncomputable section

open scoped BigOperators
open scoped ContDiff Topology
open Filter

namespace TauCeti.RicciDeTurck

open TauCeti.Manifold

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The contravariant DeTurck vector components relative to a fixed background jet. -/
def deTurckVector (background q : MetricTwoJet ι) (k : ι) : ℝ :=
  ∑ a, ∑ b, q.value⁻¹ a b *
    (christoffelOfJet q.value (fun m i j ↦ q.first m i j) a b k -
      christoffelOfJet background.value (fun m i j ↦ background.first m i j) a b k)

/-- The DeTurck contraction in coordinate jets. -/
theorem deTurckVector_def (background q : MetricTwoJet ι) (k : ι) :
    deTurckVector background q k =
    ∑ a, ∑ b, q.value⁻¹ a b *
      (christoffelOfJet q.value (fun m i j ↦ q.first m i j) a b k -
        christoffelOfJet background.value (fun m i j ↦ background.first m i j) a b k) := by
  simp only [deTurckVector]

/-- First spatial derivative of the contravariant DeTurck vector components. -/
def deTurckVectorFirst (background q : MetricTwoJet ι)
    (a k : ι) : ℝ :=
  ∑ u, ∑ v,
      (inverseFirst q a u v *
        (christoffelOfJet q.value (fun m i j ↦ q.first m i j) u v k -
          christoffelOfJet background.value (fun m i j ↦ background.first m i j) u v k) +
      q.value⁻¹ u v *
        (christoffelDerivOfJet q.value (fun m i j ↦ q.first m i j)
          (fun m l i j ↦ q.second m l i j) a u v k -
          christoffelDerivOfJet background.value (fun m i j ↦ background.first m i j)
            (fun m l i j ↦ background.second m l i j) a u v k))

/-- The first derivative of the DeTurck contraction in coordinate jets. -/
theorem deTurckVectorFirst_def (background q : MetricTwoJet ι)
    (a k : ι) :
    deTurckVectorFirst background q a k =
    ∑ u, ∑ v,
        (inverseFirst q a u v *
          (christoffelOfJet q.value (fun m i j ↦ q.first m i j) u v k -
            christoffelOfJet background.value (fun m i j ↦ background.first m i j) u v k) +
        q.value⁻¹ u v *
          (christoffelDerivOfJet q.value (fun m i j ↦ q.first m i j)
            (fun m l i j ↦ q.second m l i j) a u v k -
            christoffelDerivOfJet background.value (fun m i j ↦ background.first m i j)
              (fun m l i j ↦ background.second m l i j) a u v k)) := by
  simp only [deTurckVectorFirst]

/-- Coordinate Lie derivative of the metric along the DeTurck vector. -/
def lieDerivativeJet (background q : MetricTwoJet ι) (i j : ι) : ℝ :=
  ∑ k,
    (deTurckVector background q k * q.first k i j +
      q.value k j * deTurckVectorFirst background q i k +
      q.value i k * deTurckVectorFirst background q j k)

/-- The Lie derivative in coordinate jets. -/
theorem lieDerivativeJet_def (background q : MetricTwoJet ι) (i j : ι) :
    lieDerivativeJet background q i j =
    ∑ k,
      (deTurckVector background q k * q.first k i j +
        q.value k j * deTurckVectorFirst background q i k +
        q.value i k * deTurckVectorFirst background q j k) := by
  simp only [lieDerivativeJet]

/-- The complete coordinate Ricci--DeTurck source `-2 Ric + L_W g`. -/
def ricciDeTurckSource (background q : MetricTwoJet ι)
    (i j : ι) : ℝ :=
  -2 * ricciJet q i j + lieDerivativeJet background q i j

/-- The Ricci and gauge terms in the coordinate source. -/
theorem ricciDeTurckSource_def (background q : MetricTwoJet ι)
    (i j : ι) :
    ricciDeTurckSource background q i j =
    -2 * ricciJet q i j + lieDerivativeJet background q i j := by
  simp only [ricciDeTurckSource]

/-- The part of a differentiated Christoffel coefficient which is linear in
the second metric jet. -/
private def _root_.Matrix.secondJetChristoffel (A : Matrix ι ι ℝ)
    (H : ι → ι → Matrix ι ι ℝ)
    (a i j k : ι) : ℝ :=
  (1 / 2 : ℝ) * ∑ l, A k l *
    (H a i j l + H a j i l - H a l i j)

open Matrix in
/-- The contribution of the current metric's second jet to `-2 Ric + L_W g`.
For a symmetric metric, both symmetries of its second derivatives give the scalar contraction. -/
def _root_.Matrix.ricciDeTurckSecondJet (G : Matrix ι ι ℝ)
    (H : ι → ι → Matrix ι ι ℝ)
    (i j : ι) : ℝ :=
  -2 * ∑ k, (secondJetChristoffel G⁻¹ H k i j k -
      secondJetChristoffel G⁻¹ H i k j k) +
    ∑ k, (G k j * (∑ a, ∑ b, G⁻¹ a b *
        secondJetChristoffel G⁻¹ H i a b k) +
      G i k * (∑ a, ∑ b, G⁻¹ a b *
        secondJetChristoffel G⁻¹ H j a b k))

open Matrix

omit [DecidableEq ι] in
private theorem secondJetChristoffel_of_symm (A : Matrix ι ι ℝ)
    (H : ι → ι → Matrix ι ι ℝ) (hH : ∀ a b i j, H a b i j = H a b j i)
    (a i j k : ι) :
    secondJetChristoffel A H a i j k =
      (1 / 2 : ℝ) * ∑ l, A k l * (H a i l j + H a j l i - H a l i j) := by
  unfold secondJetChristoffel
  congr 1
  exact Finset.sum_congr rfl fun l _ ↦ by rw [hH a i j l, hH a j i l]

omit [DecidableEq ι] in
private theorem secondJetChristoffel_trace
    (A : Matrix (ι) (ι) ℝ) (hA : A.IsSymm)
    (H : ι → ι → Matrix ι ι ℝ) (hH : ∀ a b i j, H a b i j = H a b j i)
    (a j : ι) :
    (∑ k, secondJetChristoffel A H a k j k) =
      (1 / 2 : ℝ) * ∑ k, ∑ l, A k l * H a j k l := by
  have hswap := hA.sum_mul_swap (fun k l ↦ H a k l j)
  have htrace := hA.sum_mul_swap (fun k l ↦ H a j k l)
  calc
    _ = (1 / 2 : ℝ) * ((∑ k, ∑ l, A k l * H a k l j) +
        (∑ k, ∑ l, A k l * H a j l k) -
        (∑ k, ∑ l, A k l * H a l k j)) := by
      simp only [secondJetChristoffel_of_symm A H hH, Finset.mul_sum, mul_add, mul_sub,
        Finset.sum_add_distrib, Finset.sum_sub_distrib]
    _ = _ := by rw [hswap, htrace]; ring

private theorem lower_secondJetChristoffel
    (G : Matrix (ι) (ι) ℝ) (hdet : G.det ≠ 0)
    (H : ι → ι → Matrix ι ι ℝ) (hH : ∀ a b i j, H a b i j = H a b j i)
    (a i j r : ι) :
    (∑ k, G r k * secondJetChristoffel G⁻¹ H a i j k) =
      (1 / 2 : ℝ) * (H a i r j + H a j r i - H a r i j) := by
  have hid (l : ι) : (∑ k, G r k * G⁻¹ k l) =
      if r = l then 1 else 0 := by
    -- Read the contraction as a matrix product so the nonsingular inverse law applies.
    change (G * G⁻¹) r l = _
    rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet)]
    simp [Matrix.one_apply]
  calc
    _ = (1 / 2 : ℝ) * ∑ l, (∑ k, G r k * G⁻¹ k l) *
        (H a i l j + H a j l i - H a l i j) := by
      simp only [secondJetChristoffel_of_symm G⁻¹ H hH, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro l _
      apply Finset.sum_congr rfl
      intro k _
      ring
    _ = _ := by simp [hid]

private theorem lower_trace_secondJetChristoffel
    (G : Matrix (ι) (ι) ℝ) (hG : G.IsSymm)
    (hdet : G.det ≠ 0)
    (H : ι → ι → Matrix (ι) (ι) ℝ)
    (hH : ∀ a b i j, H a b i j = H a b j i) (a r : ι) :
    (∑ k, G r k * (∑ i, ∑ j, G⁻¹ i j *
      secondJetChristoffel G⁻¹ H a i j k)) =
      ∑ i, ∑ j, G⁻¹ i j *
        (H a i j r - (1 / 2 : ℝ) * H a r i j) := by
  have hswap := hG.inv.sum_mul_swap (fun i j ↦ H a i j r)
  calc
    _ = ∑ i, ∑ j, G⁻¹ i j *
        (∑ k, G r k * secondJetChristoffel G⁻¹ H a i j k) := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro k _
      ring
    _ = (1 / 2 : ℝ) * ((∑ i, ∑ j, G⁻¹ i j * H a i j r) +
        (∑ i, ∑ j, G⁻¹ i j * H a j i r) -
        (∑ i, ∑ j, G⁻¹ i j * H a r i j)) := by
      simp_rw [lower_secondJetChristoffel G hdet H hH, hH a _ r _]
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = _ := by
      rw [hswap]
      have hfactor : (∑ i, ∑ j, G⁻¹ i j * ((1 / 2 : ℝ) * H a r i j)) =
          (1 / 2 : ℝ) * ∑ i, ∑ j, G⁻¹ i j * H a r i j := by
        simp only [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        ring
      simp only [mul_sub, Finset.sum_sub_distrib]
      rw [hfactor]
      ring

/-- The Ricci and gauge second-jet terms combine into the inverse-metric contraction
when the metric and its second jet have both required symmetries. -/
theorem _root_.Matrix.ricciDeTurckSecondJet_eq
    (G : Matrix (ι) (ι) ℝ) (hG : G.IsSymm)
    (H : ι → ι → Matrix (ι) (ι) ℝ)
    (hHm : ∀ a b i j, H a b i j = H a b j i)
    (hHd : ∀ a b i j, H a b i j = H b a i j) (i j : ι) :
    ricciDeTurckSecondJet G H i j =
      ∑ a, ∑ b, G⁻¹ a b * H a b i j := by
  by_cases hdet : G.det = 0
  · have hinv : G⁻¹ = 0 := Matrix.nonsing_inv_apply_not_isUnit G (by simp [hdet])
    simp [ricciDeTurckSecondJet, secondJetChristoffel, hinv]
  have hmetric (k : ι) : G k j = G j k := hG.apply j k
  unfold ricciDeTurckSecondJet
  simp_rw [hmetric]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib,
    secondJetChristoffel_trace G⁻¹ hG.inv H hHm,
    lower_trace_secondJetChristoffel G hG hdet H hHm,
    lower_trace_secondJetChristoffel G hG hdet H hHm]
  simp only [secondJetChristoffel_of_symm G⁻¹ H hHm, Finset.mul_sum, mul_sub,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  rw [hHd a i, hHd a j, hHd j i]
  ring

/-- Erasing the current metric's second jet leaves the DeTurck vector unchanged. -/
@[simp] theorem deTurckVector_eraseSecondJet
    (background q : MetricTwoJet ι) (k : ι) :
    deTurckVector background (eraseSecondJet q) k =
      deTurckVector background q k := by
  simp only [deTurckVector_def, eraseSecondJet_value, eraseSecondJet_first]

/-- A differentiated Christoffel coefficient is its linear second-jet term plus
its value with the second jet set to zero. -/
private theorem christoffelDerivOfJet_split
    (q : MetricTwoJet ι) (a k i j : ι) :
    christoffelDerivOfJet q.value (fun m u v ↦ q.first m u v)
      (fun m l u v ↦ q.second m l u v) a i j k =
      secondJetChristoffel q.value⁻¹ q.second a i j k +
        christoffelDerivOfJet q.value (fun m u v ↦ q.first m u v)
          (fun m l u v ↦ (eraseSecondJet q).second m l u v) a i j k := by
  simp only [christoffelDerivOfJet_def, secondJetChristoffel, eraseSecondJet_second,
    Pi.zero_apply, Matrix.zero_apply, add_zero, sub_zero,
    mul_zero, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro l _
  ring

private theorem ricciJet_split (q : MetricTwoJet ι) (i j : ι) :
    ricciJet q i j =
      (∑ k, (secondJetChristoffel q.value⁻¹ q.second k i j k -
        secondJetChristoffel q.value⁻¹ q.second i k j k)) +
        ricciJet (eraseSecondJet q) i j := by
  simp only [ricciJet_def, riemannOfJet_def]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  rw [christoffelDerivOfJet_split q k k i j, christoffelDerivOfJet_split q i k k j]
  simp only [eraseSecondJet_value, eraseSecondJet_first, eraseSecondJet_second,
    Pi.zero_apply, Matrix.zero_apply]
  ring

private theorem deTurckVectorFirst_split
    (background q : MetricTwoJet ι) (a k : ι) :
    deTurckVectorFirst background q a k =
      (∑ i, ∑ j, q.value⁻¹ i j *
        secondJetChristoffel q.value⁻¹ q.second a i j k) +
        deTurckVectorFirst background (eraseSecondJet q) a k := by
  unfold deTurckVectorFirst
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp only [inverseFirst_eraseSecondJet]
  rw [christoffelDerivOfJet_split q a k i j]
  -- The value and first jet are unchanged on both sides of the split.
  simp only [eraseSecondJet_value, eraseSecondJet_first, eraseSecondJet_second,
    Pi.zero_apply, Matrix.zero_apply]
  ring

/-- The full source is affine in the second metric jet. -/
theorem ricciDeTurckSource_split
    (background q : MetricTwoJet ι) (i j : ι) :
    ricciDeTurckSource background q i j =
      ricciDeTurckSecondJet q.value q.second i j +
        ricciDeTurckSource background (eraseSecondJet q) i j := by
  unfold ricciDeTurckSource ricciDeTurckSecondJet lieDerivativeJet
  rw [ricciJet_split q]
  simp only [deTurckVectorFirst_split background q,
    deTurckVector_eraseSecondJet]
  -- Put the unchanged metric slots in the same form before distributing the split terms.
  change -2 * (_ + ricciJet (eraseSecondJet q) i j) +
      (∑ k, (deTurckVector background q k * q.first k i j +
        q.value k j * (_ + deTurckVectorFirst background (eraseSecondJet q) i k) +
        q.value i k * (_ + deTurckVectorFirst background (eraseSecondJet q) j k))) = _
  simp only [mul_add, Finset.sum_add_distrib]
  simp only [eraseSecondJet_value, eraseSecondJet_first]
  ring

/-- Under the metric and commuting-jet symmetries, the source has the scalar
inverse-metric second-jet principal part. -/
theorem ricciDeTurckSource_quasilinear
    (background q : MetricTwoJet ι)
    (hG : q.value.IsSymm)
    (hHm : ∀ a b i j, q.second a b i j = q.second a b j i)
    (hHd : ∀ a b i j, q.second a b i j = q.second b a i j)
    (i j : ι) :
    ricciDeTurckSource background q i j =
      (∑ a, ∑ b, q.value⁻¹ a b * q.second a b i j) +
        ricciDeTurckSource background (eraseSecondJet q) i j := by
  rw [ricciDeTurckSource_split background q, q.value.ricciDeTurckSecondJet_eq hG q.second hHm hHd]

/-- The coordinate source of a `C²` symmetric matrix field has scalar principal part. -/
theorem ricciDeTurckSource_coordinateMetricJet
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (e : ι → V) (background : MetricTwoJet ι)
    {G : V → Matrix (ι) (ι) ℝ} {y : V}
    (hG : ∀ᶠ z in 𝓝 y, (G z).IsSymm)
    (h2 : ∀ i j, ContDiffAt ℝ 2 (fun z ↦ G z i j) y) (i j : ι) :
    ricciDeTurckSource background (coordinateMetricJet e G y) i j =
      (∑ a, ∑ b, (G y)⁻¹ a b * (coordinateMetricJet e G y).second a b i j) +
        ricciDeTurckSource background (eraseSecondJet (coordinateMetricJet e G y)) i j := by
  simpa only [coordinateMetricJet_value] using
    ricciDeTurckSource_quasilinear background (coordinateMetricJet e G y)
      (by simpa only [coordinateMetricJet_value] using hG.self_of_nhds)
      (coordinateMetricJet_second_eq_swap_entries e hG)
      (fun a b i j ↦ coordinateMetricJet_second_eq_swap_directions e (h2 i j) a b) i j

end TauCeti.RicciDeTurck
