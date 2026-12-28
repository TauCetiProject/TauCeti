/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Matrix.Normed
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Jet.TwoJet
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear

/-!
# Coordinate principal part of the Ricci–DeTurck operator

On metric two-jets, `deTurckVectorOfJet` contracts the difference between the current and
background Christoffel symbols against the inverse current metric.
`deTurckVectorDerivOfJet` gives its first derivative, `lieDerivativeOfJet` gives the coordinate Lie
derivative `L_W g`, and `ricciDeTurckOfJet` gives `-2 Ric + L_W g`. When the current and background
jets agree, the DeTurck vector and its derivative vanish.

For a symmetric current metric and both symmetries of the current second jet, the Ricci and
gauge terms combine into `secondJetContraction` against the inverse metric. For arbitrary jets,
the source is affine in the current second jet, as expressed by
`ricciDeTurckOfJet_split`. The remainder retains the background two-jet and
involves only the current metric and its first derivatives.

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

variable {ι : Type*} [Fintype ι]

section Contraction

open Matrix
open scoped Matrix.Norms.Elementwise

/-- Contraction of an array of second derivatives against a coefficient matrix,
as a continuous bilinear map. The matrix norms are the entrywise supremum norms. -/
def secondJetContraction : Matrix ι ι ℝ →L[ℝ] (ι → ι → Matrix ι ι ℝ) →L[ℝ] Matrix ι ι ℝ :=
  (LinearMap.mk₂ ℝ (fun A Q ↦ ∑ a, ∑ b, A a b • Q a b)
    (by intros; simp [add_smul, Finset.sum_add_distrib])
    (by intros; simp [mul_smul, Finset.smul_sum])
    (by intros; simp [smul_add, Finset.sum_add_distrib])
    (by
      intro c A Q
      simp only [Pi.smul_apply, Finset.smul_sum]
      exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
        smul_comm _ _ _)).toContinuousBilinearMap

/-- The contraction is the sum of the matrix slots weighted by the coefficient entries. -/
theorem secondJetContraction_eq_sum (A : Matrix ι ι ℝ) (Q : ι → ι → Matrix ι ι ℝ) :
    secondJetContraction A Q = ∑ a, ∑ b, A a b • Q a b := by
  simp only [secondJetContraction, LinearMap.toContinuousBilinearMap_apply, LinearMap.mk₂_apply]

/-- Evaluating the contraction in matrix entries. Use this explicitly to expand the finite sums. -/
theorem secondJetContraction_apply (A : Matrix ι ι ℝ)
    (Q : ι → ι → Matrix ι ι ℝ) (i j : ι) :
    secondJetContraction A Q i j = ∑ a, ∑ b, A a b * Q a b i j := by
  simp [secondJetContraction_eq_sum]

/-- The finite contraction loses at most the square of the indexing cardinality. -/
theorem norm_secondJetContraction_le (A : Matrix ι ι ℝ) (Q : ι → ι → Matrix ι ι ℝ) :
    ‖secondJetContraction A Q‖ ≤ (Fintype.card ι : ℝ) ^ 2 * ‖A‖ * ‖Q‖ := by
  rw [secondJetContraction_eq_sum]
  calc
    _ ≤ ∑ a, ∑ b, ‖A a b • Q a b‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ ↦ norm_sum_le _ _)
    _ ≤ ∑ _a : ι, ∑ _b : ι, ‖A‖ * ‖Q‖ := by
      refine Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ ?_
      rw [norm_smul]
      exact mul_le_mul (norm_apply_le_norm A)
        ((norm_le_pi_norm (Q a) b).trans (norm_le_pi_norm Q a))
        (norm_nonneg _) (norm_nonneg _)
    _ = _ := by simp [pow_two, mul_assoc]

end Contraction

variable [DecidableEq ι]

/-- The contravariant DeTurck vector components relative to a fixed background jet. -/
def deTurckVectorOfJet (background q : MetricTwoJet ι) (k : ι) : ℝ :=
  ∑ a, ∑ b, q.value⁻¹ a b *
    (christoffelOfJet q.value (fun m i j ↦ q.first m i j) a b k -
      christoffelOfJet background.value (fun m i j ↦ background.first m i j) a b k)

/-- The DeTurck contraction in coordinate jets. -/
theorem deTurckVectorOfJet_def (background q : MetricTwoJet ι) (k : ι) :
    deTurckVectorOfJet background q k =
    ∑ a, ∑ b, q.value⁻¹ a b *
      (christoffelOfJet q.value (fun m i j ↦ q.first m i j) a b k -
        christoffelOfJet background.value (fun m i j ↦ background.first m i j) a b k) := by
  simp only [deTurckVectorOfJet]

/-- The gauge vector vanishes when the current metric matches the background metric. -/
@[simp] theorem deTurckVectorOfJet_self (q : MetricTwoJet ι) (k : ι) :
    deTurckVectorOfJet q q k = 0 := by
  simp [deTurckVectorOfJet_def]

/-- First spatial derivative of the contravariant DeTurck vector components. -/
def deTurckVectorDerivOfJet (background q : MetricTwoJet ι)
    (a k : ι) : ℝ :=
  ∑ u, ∑ v,
      (invDerivOfJet q a u v *
        (christoffelOfJet q.value (fun m i j ↦ q.first m i j) u v k -
          christoffelOfJet background.value (fun m i j ↦ background.first m i j) u v k) +
      q.value⁻¹ u v *
        (christoffelDerivOfJet q.value (fun m i j ↦ q.first m i j)
          (fun m l i j ↦ q.second m l i j) a u v k -
          christoffelDerivOfJet background.value (fun m i j ↦ background.first m i j)
            (fun m l i j ↦ background.second m l i j) a u v k))

/-- The first derivative of the DeTurck contraction in coordinate jets. -/
theorem deTurckVectorDerivOfJet_def (background q : MetricTwoJet ι)
    (a k : ι) :
    deTurckVectorDerivOfJet background q a k =
    ∑ u, ∑ v,
        (invDerivOfJet q a u v *
          (christoffelOfJet q.value (fun m i j ↦ q.first m i j) u v k -
            christoffelOfJet background.value (fun m i j ↦ background.first m i j) u v k) +
        q.value⁻¹ u v *
          (christoffelDerivOfJet q.value (fun m i j ↦ q.first m i j)
            (fun m l i j ↦ q.second m l i j) a u v k -
            christoffelDerivOfJet background.value (fun m i j ↦ background.first m i j)
              (fun m l i j ↦ background.second m l i j) a u v k)) := by
  simp only [deTurckVectorDerivOfJet]

/-- The gauge derivative vanishes when both metric jets agree. -/
@[simp] theorem deTurckVectorDerivOfJet_self (q : MetricTwoJet ι) (a k : ι) :
    deTurckVectorDerivOfJet q q a k = 0 := by
  simp [deTurckVectorDerivOfJet_def]

/-- Coordinate Lie derivative of the metric along the DeTurck vector. -/
def lieDerivativeOfJet (background q : MetricTwoJet ι) (i j : ι) : ℝ :=
  ∑ k,
    (deTurckVectorOfJet background q k * q.first k i j +
      q.value k j * deTurckVectorDerivOfJet background q i k +
      q.value i k * deTurckVectorDerivOfJet background q j k)

/-- The Lie derivative in coordinate jets. -/
theorem lieDerivativeOfJet_def (background q : MetricTwoJet ι) (i j : ι) :
    lieDerivativeOfJet background q i j =
    ∑ k,
      (deTurckVectorOfJet background q k * q.first k i j +
        q.value k j * deTurckVectorDerivOfJet background q i k +
        q.value i k * deTurckVectorDerivOfJet background q j k) := by
  simp only [lieDerivativeOfJet]

/-- The Lie derivative term vanishes when both metric jets agree. -/
@[simp] theorem lieDerivativeOfJet_self (q : MetricTwoJet ι) (i j : ι) :
    lieDerivativeOfJet q q i j = 0 := by
  simp [lieDerivativeOfJet_def]

/-- The complete coordinate Ricci--DeTurck source `-2 Ric + L_W g`. -/
def ricciDeTurckOfJet (background q : MetricTwoJet ι)
    (i j : ι) : ℝ :=
  -2 * ricciOfJet q i j + lieDerivativeOfJet background q i j

/-- The Ricci and gauge terms in the coordinate source. -/
theorem ricciDeTurckOfJet_def (background q : MetricTwoJet ι)
    (i j : ι) :
    ricciDeTurckOfJet background q i j =
    -2 * ricciOfJet q i j + lieDerivativeOfJet background q i j := by
  simp only [ricciDeTurckOfJet]

/-- At the background jet the source consists of the Ricci term alone. -/
@[simp] theorem ricciDeTurckOfJet_self (q : MetricTwoJet ι) (i j : ι) :
    ricciDeTurckOfJet q q i j = -2 * ricciOfJet q i j := by
  simp [ricciDeTurckOfJet_def]

/-- The contribution of the current metric's second jet to `-2 Ric + L_W g`.
For a symmetric metric, both symmetries of its second derivatives give the scalar contraction. -/
def _root_.Matrix.ricciDeTurckSecondJet (G : Matrix ι ι ℝ)
    (H : ι → ι → Matrix ι ι ℝ)
    (i j : ι) : ℝ :=
  -2 * ∑ k, (christoffelOfJet G (fun m u v ↦ H k m u v) i j k -
      christoffelOfJet G (fun m u v ↦ H i m u v) k j k) +
    ∑ k, (G k j * (∑ a, ∑ b, G⁻¹ a b *
        christoffelOfJet G (fun m u v ↦ H i m u v) a b k) +
      G i k * (∑ a, ∑ b, G⁻¹ a b *
        christoffelOfJet G (fun m u v ↦ H j m u v) a b k))

open Matrix

/-- The second-jet contribution is the sum of the Ricci term and the two gauge terms. -/
theorem _root_.Matrix.ricciDeTurckSecondJet_def (G : Matrix ι ι ℝ)
    (H : ι → ι → Matrix ι ι ℝ) (i j : ι) :
    G.ricciDeTurckSecondJet H i j =
      -2 * ∑ k, (christoffelOfJet G (fun m u v ↦ H k m u v) i j k -
          christoffelOfJet G (fun m u v ↦ H i m u v) k j k) +
        ∑ k, (G k j * (∑ a, ∑ b, G⁻¹ a b *
            christoffelOfJet G (fun m u v ↦ H i m u v) a b k) +
          G i k * (∑ a, ∑ b, G⁻¹ a b *
            christoffelOfJet G (fun m u v ↦ H j m u v) a b k)) :=
  (rfl)

private theorem christoffelOfJet_second_of_symm (G : Matrix ι ι ℝ)
    (H : ι → ι → Matrix ι ι ℝ) (hH : ∀ a b i j, H a b i j = H a b j i)
    (a i j k : ι) :
    christoffelOfJet G (fun m u v ↦ H a m u v) i j k =
      (1 / 2 : ℝ) * ∑ l, G⁻¹ k l * (H a i l j + H a j l i - H a l i j) := by
  rw [christoffelOfJet_def, one_div]
  congr 1
  exact Finset.sum_congr rfl fun l _ ↦ by rw [hH a i j l, hH a j i l]

/-- The Ricci and gauge second-jet terms combine into the inverse-metric contraction
when the metric and its second jet have both required symmetries. -/
theorem _root_.Matrix.ricciDeTurckSecondJet_eq
    (G : Matrix (ι) (ι) ℝ) (hG : G.IsSymm)
    (H : ι → ι → Matrix (ι) (ι) ℝ)
    (hHm : ∀ a b i j, H a b i j = H a b j i)
    (hHd : ∀ a b i j, H a b i j = H b a i j) (i j : ι) :
    G.ricciDeTurckSecondJet H i j =
      secondJetContraction G⁻¹ H i j := by
  rw [secondJetContraction_apply]
  have hmetric (k : ι) : G k j = G j k := hG.apply j k
  unfold ricciDeTurckSecondJet
  simp_rw [hmetric]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib,
    G.sum_christoffelOfJet hG _ (hHm _),
    G.sum_mul_sum_inv_mul_christoffelOfJet hG _,
    G.sum_mul_sum_inv_mul_christoffelOfJet hG _]
  simp only [christoffelOfJet_second_of_symm G H hHm, one_div, Finset.mul_sum, mul_sub,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  rw [hHd a i, hHd a j, hHd j i]
  ring

/-- Erasing the current metric's second jet leaves the DeTurck vector unchanged. -/
@[simp, simp↓] theorem deTurckVectorOfJet_eraseSecondJet
    (background q : MetricTwoJet ι) (k : ι) :
    deTurckVectorOfJet background (eraseSecondJet q) k =
      deTurckVectorOfJet background q k := by
  simp only [deTurckVectorOfJet_def, eraseSecondJet_value, eraseSecondJet_first]

/-- Erasing the background metric's second jet leaves the DeTurck vector unchanged. -/
@[simp, simp↓] theorem deTurckVectorOfJet_eraseSecondJet_background
    (background q : MetricTwoJet ι) (k : ι) :
    deTurckVectorOfJet (eraseSecondJet background) q k = deTurckVectorOfJet background q k := by
  simp only [deTurckVectorOfJet_def, eraseSecondJet_value, eraseSecondJet_first]

/-- The gauge vector is independent of the current metric's reconstructed second slot. -/
@[simp, simp↓] theorem deTurckVectorOfJet_ofLowerJet
    (background : MetricTwoJet ι) (p : MetricLowerJet ι) (Q : ι → ι → Matrix ι ι ℝ) (k : ι) :
    deTurckVectorOfJet background (MetricTwoJet.ofLowerJet p Q) k =
      deTurckVectorOfJet background (MetricTwoJet.ofLowerJet p 0) k := by
  simp only [deTurckVectorOfJet_def, MetricTwoJet.ofLowerJet_value, MetricTwoJet.ofLowerJet_first]

/-- The gauge vector is independent of the background metric's reconstructed second slot. -/
@[simp, simp↓] theorem deTurckVectorOfJet_ofLowerJet_background
    (p : MetricLowerJet ι) (Q : ι → ι → Matrix ι ι ℝ) (q : MetricTwoJet ι) (k : ι) :
    deTurckVectorOfJet (MetricTwoJet.ofLowerJet p Q) q k =
      deTurckVectorOfJet (MetricTwoJet.ofLowerJet p 0) q k := by
  simp only [deTurckVectorOfJet_def, MetricTwoJet.ofLowerJet_value, MetricTwoJet.ofLowerJet_first]

/-- The gauge derivative splits into the current second-jet term and the derivative with
the current second jet set to zero. -/
theorem deTurckVectorDerivOfJet_split
    (background q : MetricTwoJet ι) (a k : ι) :
    deTurckVectorDerivOfJet background q a k =
      (∑ i, ∑ j, q.value⁻¹ i j *
        christoffelOfJet q.value (fun m u v ↦ q.second a m u v) i j k) +
        deTurckVectorDerivOfJet background (eraseSecondJet q) a k := by
  unfold deTurckVectorDerivOfJet
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp only [invDerivOfJet_eraseSecondJet]
  rw [christoffelDerivOfJet_split q a k i j]
  -- The value and first jet are unchanged on both sides of the split.
  simp only [eraseSecondJet_value, eraseSecondJet_first, eraseSecondJet_second,
    Pi.zero_apply, Matrix.zero_apply]
  ring

/-- The full source is affine in the second metric jet. -/
theorem ricciDeTurckOfJet_split
    (background q : MetricTwoJet ι) (i j : ι) :
    ricciDeTurckOfJet background q i j =
      q.value.ricciDeTurckSecondJet q.second i j +
        ricciDeTurckOfJet background (eraseSecondJet q) i j := by
  unfold ricciDeTurckOfJet ricciDeTurckSecondJet lieDerivativeOfJet
  rw [ricciOfJet_split q]
  simp only [deTurckVectorDerivOfJet_split background q, deTurckVectorOfJet_eraseSecondJet,
    eraseSecondJet_value, eraseSecondJet_first, mul_add, Finset.sum_add_distrib]
  ring

/-- Under the metric and commuting-jet symmetries, the source has the scalar
inverse-metric second-jet principal part. -/
theorem ricciDeTurckOfJet_eq_principal_add
    (background q : MetricTwoJet ι)
    (hG : q.value.IsSymm)
    (hHm : ∀ a b i j, q.second a b i j = q.second a b j i)
    (hHd : ∀ a b i j, q.second a b i j = q.second b a i j)
    (i j : ι) :
    ricciDeTurckOfJet background q i j =
      secondJetContraction q.value⁻¹ q.second i j +
        ricciDeTurckOfJet background (eraseSecondJet q) i j := by
  rw [ricciDeTurckOfJet_split background q, q.value.ricciDeTurckSecondJet_eq hG q.second hHm hHd]

/-- The coordinate source of a `C²` symmetric matrix field has scalar principal part. -/
theorem ricciDeTurckOfJet_coordinateMetricJet_eq_principal_add
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (e : ι → V) (background : MetricTwoJet ι)
    {G : V → Matrix (ι) (ι) ℝ} {y : V}
    (hG : ∀ᶠ z in 𝓝 y, (G z).IsSymm)
    (h2 : ∀ i j, ContDiffAt ℝ 2 (fun z ↦ G z i j) y) (i j : ι) :
    ricciDeTurckOfJet background (coordinateMetricJet e G y) i j =
      secondJetContraction (G y)⁻¹ (coordinateMetricJet e G y).second i j +
        ricciDeTurckOfJet background (eraseSecondJet (coordinateMetricJet e G y)) i j := by
  simpa only [coordinateMetricJet_value] using
    ricciDeTurckOfJet_eq_principal_add background (coordinateMetricJet e G y)
      (by simpa only [coordinateMetricJet_value] using hG.self_of_nhds)
      (coordinateMetricJet_second_eq_swap_entries e hG)
      (fun a b i j ↦ coordinateMetricJet_second_eq_swap_directions e (h2 i j) a b) i j

end TauCeti.RicciDeTurck
