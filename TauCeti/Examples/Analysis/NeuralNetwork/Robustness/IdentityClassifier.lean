/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.NeuralNetwork.Robustness.Affine
public import TauCeti.Analysis.NeuralNetwork.Robustness.Margin

/-!
# Certified radii of the identity classifier

The identity classifier on `ℝⁿ` takes the input itself as its logits: it predicts the class `i`
at `x` when `x j < x i` for every `j ≠ i`. It is the matrix classifier `y ↦ 1 *ᵥ y + 0`, so its
certified radii are given by the exact formulas for affine classifiers: the gap of `i` over `j`
is `x i - x j`, and the row difference `eᵢ - eⱼ` has dual norm `√2` for Euclidean inputs and
`2` for sup-norm inputs. So the certified radius with class `i` at `x` is
`min_{j ≠ i} max 0 (x i - x j) / √2` in `ℓ²`, the Euclidean distance from `x` to the nearest
tie hyperplane `x i = x j`, and `min_{j ≠ i} max 0 (x i - x j) / 2` in `ℓ∞`.

On the plane at `x = (1, 0)` with class `0` these radii are `1 / √2` and `1 / 2`. The ball of
radius `1 / √2` about `(1, 0)` is exactly the largest open Euclidean ball that avoids the tie
line `x 0 = x 1`; the closed ball of that radius meets it at `(1 / 2, 1 / 2)`. The identity map
is `1`-Lipschitz and has margin `1` at `(1, 0)`, so the Lipschitz-margin certificate of
Tsuzuku, Sato and Sugiyama certifies the radius `1 / √2` as well: that certificate is sharp here.

The file also records the degenerate cases that fix the conventions of the certified radius: a
constant classifier with positive gaps is certified on every set, a tie is certified on no
nonempty set, a nonpositive gap gives the radius `0` rather than a negative number, and a
classifier with a single class has the radius `⊤`.

## Main declarations

* `TauCeti.Examples.IdentityClassifier.certifiedRadius_ofLp_eq`: the Euclidean certified radius
  of the identity classifier at every point.
* `TauCeti.Examples.IdentityClassifier.certifiedRadius_eq`: the sup-norm certified radius of the
  identity classifier at every point.
* `TauCeti.Examples.IdentityClassifier.certifiedOn_ball_ofLp_iff`: on the plane, the open
  Euclidean ball of radius `r` about `(1, 0)` is certified with class `0` exactly when
  `r ≤ 1 / √2`.
* `TauCeti.Examples.IdentityClassifier.not_certifiedOn_closedBall_ofLp`: the closed ball of
  radius `1 / √2` is not certified.

## References

* Y. Tsuzuku, I. Sato and M. Sugiyama, *Lipschitz-margin training: scalable certification of
  perturbation invariance for deep neural networks*, NeurIPS 2018, arXiv:1802.04034,
  Proposition 1.
-/

public section

open Matrix Metric Set WithLp
open scoped NNReal ENNReal

namespace TauCeti.Examples.IdentityClassifier

section General

variable {ι : Type*} [Fintype ι]

section Rows

variable [DecidableEq ι]

/-- The row difference `eᵢ - eⱼ` of the identity matrix has Euclidean norm `√2` when `j ≠ i`. -/
private theorem norm_toLp_one_sub_one {i j : ι} (hj : j ≠ i) :
    ‖toLp 2 ((1 : Matrix ι ι ℝ) i - (1 : Matrix ι ι ℝ) j)‖ = √2 := by
  have h : toLp 2 ((1 : Matrix ι ι ℝ) i - (1 : Matrix ι ι ℝ) j) =
      EuclideanSpace.single i (1 : ℝ) - EuclideanSpace.single j 1 := by
    ext p
    simp [Matrix.one_eq_pi_single, Pi.single_apply]
  rw [h, EuclideanSpace.norm_single_one_sub_single_one hj]

/-- The row difference `eᵢ - eⱼ` of the identity matrix has `ℓ¹` norm `2` when `j ≠ i`. -/
private theorem sum_abs_one_sub_one {i j : ι} (hj : j ≠ i) :
    ∑ p, |(1 : Matrix ι ι ℝ) i p - (1 : Matrix ι ι ℝ) j p| = 2 := by
  rw [Fintype.sum_eq_add i j hj.symm fun p hp ↦ by
    simp [Matrix.one_apply_ne' hp.1, Matrix.one_apply_ne' hp.2]]
  simp [Matrix.one_apply_ne' hj, Matrix.one_apply_ne' hj.symm]
  norm_num

end Rows

/-- **Certified radius of the identity classifier, Euclidean norm.** The certified radius of the
identity classifier `y ↦ y` on `EuclideanSpace ℝ ι` with class `i` at `x` is the least
`max 0 (x i - x j) / √2` over `j ≠ i`: the distance from `x` to the nearest tie hyperplane
`y i = y j` when `x` predicts `i`, and `0` otherwise. -/
theorem certifiedRadius_ofLp_eq (x : EuclideanSpace ℝ ι) (i : ι) :
    certifiedRadius (fun y : EuclideanSpace ℝ ι ↦ ofLp y) x i =
      ⨅ (j) (_ : j ≠ i), ENNReal.ofReal ((x i - x j) / √2) := by
  classical
  have h := certifiedRadius_mulVec_ofLp_add (W := (1 : Matrix ι ι ℝ)) (b := 0) (x := x) (i := i)
  simp only [one_mulVec, add_zero] at h
  rw [h]
  refine iInf_congr fun j ↦ iInf_congr fun hj ↦ ?_
  rw [← ofReal_norm, norm_toLp_one_sub_one hj, ENNReal.ofReal_div_of_pos (by positivity)]

/-- **Certified radius of the identity classifier, sup norm.** The certified radius of the
identity classifier `y ↦ y` on `ι → ℝ`, with the sup norm, with class `i` at `x` is the least
`max 0 (x i - x j) / 2` over `j ≠ i`. -/
theorem certifiedRadius_eq (x : ι → ℝ) (i : ι) :
    certifiedRadius (fun y : ι → ℝ ↦ y) x i =
      ⨅ (j) (_ : j ≠ i), ENNReal.ofReal ((x i - x j) / 2) := by
  classical
  have h := certifiedRadius_mulVec_add (W := (1 : Matrix ι ι ℝ)) (b := 0) (x := x) (i := i)
  simp only [one_mulVec, add_zero] at h
  rw [h]
  refine iInf_congr fun j ↦ iInf_congr fun hj ↦ ?_
  rw [sum_abs_one_sub_one hj, ← ENNReal.ofReal_div_of_pos two_pos]

end General

/-! ### The plane at `(1, 0)` -/

/-- An infimum over the classes `j ≠ 0` of the plane is the value at `1`. -/
private theorem iInf_ne_zero_fin_two (f : Fin 2 → ℝ≥0∞) : ⨅ (j) (_ : j ≠ 0), f j = f 1 := by
  refine le_antisymm (iInf₂_le 1 one_ne_zero) (le_iInf₂ fun j hj ↦ ?_)
  fin_cases j
  · exact absurd rfl hj
  · exact le_rfl

/-- The reference input `(1, 0)` of the Euclidean plane. -/
noncomputable def center : EuclideanSpace ℝ (Fin 2) :=
  toLp 2 ![1, 0]

/-- The first coordinate of the reference input. -/
@[simp]
theorem center_zero : center 0 = 1 :=
  (rfl)

/-- The second coordinate of the reference input. -/
@[simp]
theorem center_one : center 1 = 0 :=
  (rfl)

/-- The Euclidean certified radius of the identity classifier of the plane at `(1, 0)` with
class `0` is `1 / √2`, the distance from `(1, 0)` to the tie line `x 0 = x 1`. -/
theorem certifiedRadius_ofLp_center :
    certifiedRadius (fun y : EuclideanSpace ℝ (Fin 2) ↦ ofLp y) center 0 =
      ENNReal.ofReal (1 / √2) := by
  rw [certifiedRadius_ofLp_eq]
  simp [iInf_ne_zero_fin_two]

/-- The sup-norm certified radius of the identity classifier of the plane at `(1, 0)` with class
`0` is `1 / 2`. -/
theorem certifiedRadius_center :
    certifiedRadius (fun y : Fin 2 → ℝ ↦ y) ![1, 0] 0 = ENNReal.ofReal (1 / 2) := by
  rw [certifiedRadius_eq]
  simp [iInf_ne_zero_fin_two]

/-- **The certified Euclidean balls about `(1, 0)`.** The identity classifier of the plane is
certified with class `0` on the open Euclidean ball of radius `r` about `(1, 0)` exactly when
`r ≤ 1 / √2`. -/
theorem certifiedOn_ball_ofLp_iff {r : ℝ} :
    CertifiedOn (fun y : EuclideanSpace ℝ (Fin 2) ↦ ofLp y) (ball center r) 0 ↔ r ≤ 1 / √2 := by
  rcases le_or_gt r 0 with hr | hr
  · simp only [ball_eq_empty.2 hr, certifiedOn_empty, true_iff]
    exact hr.trans (by positivity)
  · lift r to ℝ≥0 using hr.le
    rw [certifiedOn_ball_iff_le_certifiedRadius, certifiedRadius_ofLp_center,
      ← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_le_ofReal_iff (by positivity)]

/-- **The closed ball fails.** The closed Euclidean ball of radius `1 / √2` about `(1, 0)` is not
certified with class `0`: it contains the tie `(1 / 2, 1 / 2)`. -/
theorem not_certifiedOn_closedBall_ofLp :
    ¬ CertifiedOn (fun y : EuclideanSpace ℝ (Fin 2) ↦ ofLp y) (closedBall center (1 / √2)) 0 := by
  intro h
  have hmem : (toLp 2 ![1 / 2, 1 / 2] : EuclideanSpace ℝ (Fin 2)) ∈ closedBall center (1 / √2) := by
    rw [mem_closedBall, EuclideanSpace.dist_eq, Fin.sum_univ_two, one_div √2,
      ← Real.sqrt_inv]
    refine Real.sqrt_le_sqrt (le_of_eq ?_)
    norm_num [center, Real.dist_eq]
  have := h.lt hmem (j := 1) Fin.zero_lt_one.ne'
  simp at this

/-- The Lipschitz-margin certificate is sharp at `(1, 0)`: the identity of the Euclidean plane
is `1`-Lipschitz with margin `1` at `(1, 0)`, so `certifiedOn_ball_of_lipschitzWith` certifies the
ball of radius `1 / √2`, and this radius is the whole certified radius. -/
example :
    CertifiedOn (fun y : EuclideanSpace ℝ (Fin 2) ↦ ofLp y) (ball center (1 / √2)) 0 ∧
      certifiedRadius (fun y : EuclideanSpace ℝ (Fin 2) ↦ ofLp y) center 0 =
        ENNReal.ofReal (1 / √2) :=
  ⟨certifiedOn_ball_of_lipschitzWith (f := id) LipschitzWith.id one_pos
    (fun j hj ↦ by fin_cases j <;> simp_all) (by simp), certifiedRadius_ofLp_center⟩

/-! ### Degenerate classifiers -/

section Degenerate

variable {X : Type*}

/-- The constant classifier with logits `(1, 0)` is certified with class `0` on every set. -/
example (S : Set X) : CertifiedOn (fun _ : X ↦ ![(1 : ℝ), 0]) S 0 :=
  certifiedOn_iff.2 fun _ _ j hj ↦ by fin_cases j <;> simp_all

/-- The constant classifier with logits `(1, 0)` is certified with class `1` only on `∅`. -/
example (S : Set X) : CertifiedOn (fun _ : X ↦ ![(1 : ℝ), 0]) S 1 ↔ S = ∅ := by
  refine ⟨fun h ↦ eq_empty_of_forall_notMem fun x hx ↦ ?_, fun h ↦ h ▸ certifiedOn_empty _ _⟩
  have := h.lt hx (j := 0) Fin.zero_ne_one
  norm_num at this

/-- At a tie, with logits `(0, 0)`, no class is certified on the singleton. -/
example (f : X → Fin 2 → ℝ) (x : X) (hx : f x = 0) (i : Fin 2) : ¬ CertifiedOn f {x} i := by
  rw [certifiedOn_singleton]
  intro h
  fin_cases i
  · simpa [hx] using h 1 Fin.zero_lt_one.ne'
  · simpa [hx] using h 0 Fin.zero_lt_one.ne

/-- Every classifier is certified on `∅` with every class. -/
example {ι : Type*} (f : X → ι → ℝ) (i : ι) : CertifiedOn f ∅ i :=
  certifiedOn_empty f i

/-- With a single class, every ball is certified: the certified radius is `⊤` at every point. -/
example [PseudoMetricSpace X] (f : X → Fin 1 → ℝ) (x : X) : certifiedRadius f x 0 = ⊤ :=
  certifiedRadius_eq_top_iff.2 <| certifiedOn_iff.2 fun _ _ j hj ↦ (hj (Subsingleton.elim j 0)).elim

/-- A constant classifier into Euclidean space whose gaps are all at least `m > 0` is
`0`-Lipschitz, so the Lipschitz-margin certificate certifies every ball about every point. -/
example [PseudoMetricSpace X] {ι : Type*} [Fintype ι] (c : EuclideanSpace ℝ ι) {i : ι} {m : ℝ}
    (hm : 0 < m) (hc : ∀ j, j ≠ i → m ≤ c i - c j) (x : X) (ε : ℝ) :
    CertifiedOn (fun _ : X ↦ (c : ι → ℝ)) (ball x ε) i :=
  certifiedOn_ball_of_lipschitzWith (LipschitzWith.const c) hm hc (by simpa using hm.le)

/-- A constant matrix classifier `y ↦ 0 *ᵥ y + b` with positive gaps has zero row differences,
and its certified radius is `⊤`. -/
example {ι η : Type*} [Fintype η] (b : ι → ℝ) {i : ι} (hb : ∀ j, j ≠ i → b j < b i)
    (x : η → ℝ) : certifiedRadius (fun y ↦ (0 : Matrix ι η ℝ) *ᵥ y + b) x i = ⊤ := by
  rw [certifiedRadius_mulVec_add]
  simp only [iInf_eq_top]
  intro j hj
  simp [hb j hj]

/-- The constant classifier `(0, 0)` has zero row difference and zero gap, and its certified
radius with class `0` is `0`, not `⊤`. -/
example (x : Fin 2 → ℝ) :
    certifiedRadius (fun y ↦ (0 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ y + 0) x 0 = 0 := by
  rw [certifiedRadius_mulVec_add]
  simp [iInf_ne_zero_fin_two]

end Degenerate

/-! ### Nonpositive gaps -/

/-- At a point of the tie line `x 0 = x 1` of the plane, no open Euclidean ball of positive radius
is certified with class `0`. -/
example {x : EuclideanSpace ℝ (Fin 2)} (hx : x 0 = x 1) {r : ℝ} (hr : 0 < r) :
    ¬ CertifiedOn (fun y : EuclideanSpace ℝ (Fin 2) ↦ ofLp y) (ball x r) 0 := fun h ↦
  (h.lt_of_ball hr (j := 1) Fin.zero_lt_one.ne').ne (by simpa using hx.symm)

/-- At `(0, 1)` the gap of class `0` is `-1`, and the Euclidean certified radius with class `0`
is `0`, not `-1 / √2`. -/
example : certifiedRadius (fun y : EuclideanSpace ℝ (Fin 2) ↦ ofLp y) (toLp 2 ![0, 1]) 0 = 0 := by
  rw [certifiedRadius_ofLp_eq]
  simpa [iInf_ne_zero_fin_two] using
    div_nonpos_of_nonpos_of_nonneg (by norm_num : (-1 : ℝ) ≤ 0) (Real.sqrt_nonneg 2)

end TauCeti.Examples.IdentityClassifier
