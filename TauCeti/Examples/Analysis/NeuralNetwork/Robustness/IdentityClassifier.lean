/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.NeuralNetwork.Robustness.Affine
import TauCeti.Order.CompleteLattice.Basic

/-!
# Certified radii of the identity classifier of the plane

The identity classifier on `ℝⁿ` takes the input itself as its logits: it predicts the class `i`
at `x` when `x j < x i` for every `j ≠ i`. Its certified radii with class `i` at `x`,
`TauCeti.certifiedRadius_ofLp_eq_iInf` and `TauCeti.certifiedRadius_id_eq_iInf`, are the infima
in `ℝ≥0∞` over the rivals `j ≠ i` of `max 0 (x i - x j) / √2` in `ℓ²` and of
`max 0 (x i - x j) / 2` in `ℓ∞`, and the empty infimum `⊤` when `i` has no rival. When `x`
predicts `i` and `i` has a rival, the `ℓ²` radius is the Euclidean distance from `x` to the
nearest tie hyperplane `y i = y j`; when `x` does not predict `i`, both radii are `0`.

On the plane at `x = (1, 0)` with class `0` these radii are `1 / √2` and `1 / 2`. The open ball
of radius `1 / √2` about `(1, 0)` is the largest open Euclidean ball centred at `(1, 0)` that
avoids the tie line `x 0 = x 1`; the closed ball of that radius meets it at `(1 / 2, 1 / 2)`.
The identity map is `1`-Lipschitz and has margin `1` at `(1, 0)`, so the Lipschitz-margin
certificate of Tsuzuku, Sato and Sugiyama certifies the radius `1 / √2` as well: that certificate
is sharp here.

The file also records the degenerate cases that fix the conventions of the certified radius: a
constant classifier with positive gaps is certified on every set; if the requested class ties a
rival at a point, no set containing that point is certified for that class; a nonpositive gap
gives the radius `0` rather than a negative number; and a classifier with a single class has the
radius `⊤`, which is `TauCeti.certifiedRadius_eq_top_of_subsingleton`. That every classifier is
certified on `∅` with every class is `TauCeti.certifiedOn_empty`.

## Main declarations

* `TauCeti.Examples.IdentityClassifier.center`: the reference input `(1, 0)` of the plane.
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

/-! ### The plane at `(1, 0)` -/

/-- The reference input `(1, 0)` of the Euclidean plane, the first standard basis vector. -/
noncomputable def center : EuclideanSpace ℝ (Fin 2) :=
  EuclideanSpace.single 0 1

/-- The coordinates of the reference input are `(1, 0)`. -/
@[simp]
theorem ofLp_center : ofLp center = ![1, 0] := by
  ext j
  fin_cases j <;> simp [center]

/-- The Euclidean certified radius of the identity classifier of the plane at `(1, 0)` with
class `0` is `1 / √2`, the distance from `(1, 0)` to the tie line `x 0 = x 1`. -/
theorem certifiedRadius_ofLp_center :
    certifiedRadius (fun y : EuclideanSpace ℝ (Fin 2) ↦ ofLp y) center 0 =
      ENNReal.ofReal (1 / √2) := by
  rw [certifiedRadius_ofLp_eq_iInf]
  simp

/-- The sup-norm certified radius of the identity classifier of the plane at `(1, 0)` with class
`0` is `1 / 2`. -/
theorem certifiedRadius_center :
    certifiedRadius (fun y : Fin 2 → ℝ ↦ y) (ofLp center) 0 = ENNReal.ofReal (1 / 2) := by
  rw [certifiedRadius_id_eq_iInf]
  simp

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
    simp only [ofLp_center]
    norm_num [Real.dist_eq]
  have := h.lt hmem (j := 1) Fin.zero_lt_one.ne'
  norm_num at this

/-- The Lipschitz-margin certificate is sharp at `(1, 0)`: the identity of the Euclidean plane
is `1`-Lipschitz with margin `1` at `(1, 0)`, so `certifiedOn_ball_of_lipschitzWith` certifies the
ball of radius `1 / √2`, and this radius is the whole certified radius. -/
example :
    CertifiedOn (fun y : EuclideanSpace ℝ (Fin 2) ↦ ofLp y) (ball center (1 / √2)) 0 ∧
      certifiedRadius (fun y : EuclideanSpace ℝ (Fin 2) ↦ ofLp y) center 0 =
        ENNReal.ofReal (1 / √2) :=
  ⟨certifiedOn_ball_of_lipschitzWith (f := id) LipschitzWith.id one_pos
    (fun j hj ↦ by simp [Fin.eq_one_of_ne_zero j hj]) (by simp), certifiedRadius_ofLp_center⟩

/-! ### Degenerate classifiers -/

section Degenerate

variable {X : Type*}

/-- The constant classifier with logits `(1, 0)` is certified with class `0` on every set. -/
example (S : Set X) : CertifiedOn (fun _ : X ↦ ![(1 : ℝ), 0]) S 0 :=
  certifiedOn_iff.2 fun _ _ j hj ↦ by simp [Fin.eq_one_of_ne_zero j hj]

/-- The constant classifier with logits `(1, 0)` is certified with class `1` only on `∅`. -/
example (S : Set X) : CertifiedOn (fun _ : X ↦ ![(1 : ℝ), 0]) S 1 ↔ S = ∅ := by
  refine ⟨fun h ↦ eq_empty_of_forall_notMem fun x hx ↦ ?_, fun h ↦ h ▸ certifiedOn_empty _ _⟩
  have := h.lt hx (j := 0) Fin.zero_ne_one
  norm_num at this

/-- At a tie, with logits `(0, 0)` at `x`, no class is certified on `{x}`, nor therefore on any
set containing `x`. -/
example (f : X → Fin 2 → ℝ) (x : X) (hx : f x = 0) (i : Fin 2) : ¬ CertifiedOn f {x} i := by
  rw [certifiedOn_singleton]
  intro h
  obtain ⟨j, hj⟩ := exists_ne i
  simpa [hx] using h j hj

/-- With a single class, every ball is certified: the certified radius is `⊤` at every point. -/
example [PseudoMetricSpace X] (f : X → Fin 1 → ℝ) (x : X) : certifiedRadius f x 0 = ⊤ :=
  certifiedRadius_eq_top_of_subsingleton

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
  simp

end Degenerate

/-! ### Nonpositive gaps -/

/-- If the gap of the class `i` over a rival `j` at `x` is nonpositive, in particular at a tie,
no open ball of positive radius about `x` is certified with class `i`. -/
example {X ι : Type*} [PseudoMetricSpace X] {f : X → ι → ℝ} {x : X} {i j : ι} (hj : j ≠ i)
    (hgap : f x i ≤ f x j) {r : ℝ} (hr : 0 < r) : ¬ CertifiedOn f (ball x r) i := fun h ↦
  (h.lt_of_ball hr hj).not_ge hgap

/-- At `(0, 1)` the gap of class `0` is `-1`, and the Euclidean certified radius with class `0`
is `0`, not `-1 / √2`. -/
example : certifiedRadius (fun y : EuclideanSpace ℝ (Fin 2) ↦ ofLp y) (toLp 2 ![0, 1]) 0 = 0 := by
  rw [certifiedRadius_ofLp_eq_iInf]
  simpa [ofLp_toLp] using
    div_nonpos_of_nonpos_of_nonneg (by norm_num : (-1 : ℝ) ≤ 0) (Real.sqrt_nonneg 2)

end TauCeti.Examples.IdentityClassifier
