/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Heegaard.DehnFilling.FirstHomology
public import TauCeti.LowDimTopology.Plumbing.String

import Mathlib.Data.ZMod.Units
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Complex.ClosedAnnulus
import TauCeti.Topology.Circle.MatrixAction

/-!
# The boundary of a linear plumbing

For a nonempty genus-zero chain with positive edges, no arrows and weights given by
the negatives of digits at least two, the plumbed boundary is a lens space. We
construct the quotient of the surviving faces and compare its outer torus gluing
to the preferred framing of the unknot exterior.

## Reference

P. Orlik, Seifert Manifolds, Lecture Notes in Mathematics 291, Springer, 1972,
sections 2.1–2.2, pp. 23–27, especially Lemma 1.
-/

public section

open Topology
open Matrix
open scoped Matrix

namespace TauCeti.StringPlumbing

/-- Euler transition from the first disk chart to the second when the Euler number is `-b`. -/
def eulerMatrix (b : ℕ) : Matrix (Fin 2) (Fin 2) ℤ := !![-1, 0; b, 1]

/-- The ordered transition between the two outer disk charts. The empty-list value
serves as a seed for the ordered product. -/
def endpointMatrix : List ℕ → Matrix (Fin 2) (Fin 2) ℤ
  | [] => Matrix.swap ℤ (0 : Fin 2) 1
  | b :: bs => endpointMatrix bs * (Matrix.swap ℤ (0 : Fin 2) 1 * eulerMatrix b)

private theorem swap_mul_euler (b : ℕ) :
    Matrix.swap ℤ (0 : Fin 2) 1 * eulerMatrix b = !![(b : ℤ), 1; -1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.swap, eulerMatrix, Matrix.mul_apply]

/-- A single vertex contributes its Euler transition, without a plumbing edge. -/
theorem endpointMatrix_singleton (b : ℕ) : endpointMatrix [b] = eulerMatrix b := by
  rw [endpointMatrix, swap_mul_euler]
  change Matrix.swap ℤ (0 : Fin 2) 1 * _ = _
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.swap, eulerMatrix, Matrix.mul_apply]

/-- The bottom row records the signed meridian/longitude coefficients in the outer charts. -/
theorem endpointMatrix_cons_bottom (b : ℕ) (bs : List ℕ) :
    (endpointMatrix (b :: bs) 1 0, endpointMatrix (b :: bs) 1 1) =
      (b * endpointMatrix bs 1 0 - endpointMatrix bs 1 1, endpointMatrix bs 1 0) := by
  rw [endpointMatrix, swap_mul_euler]
  simp [Matrix.mul_apply, Fin.sum_univ_two, mul_comm, sub_eq_add_neg]

/-- There is one more Euler sign reversal than factor swap in a nonempty string. -/
theorem det_endpointMatrix (bs : List ℕ) : (endpointMatrix bs).det = -1 := by
  induction bs with
  | nil => simp [endpointMatrix, Matrix.swap]
  | cons b bs ih =>
    rw [endpointMatrix, swap_mul_euler, Matrix.det_mul, ih]
    simp [Matrix.det_fin_two]

/-- For digits at least two the lower row is ordered and has nonnegative second entry.
The empty seed has lower row `(1,0)`. -/
theorem endpointMatrix_bottom_nonneg_lt {bs : List ℕ} (h : ∀ b ∈ bs, 2 ≤ b) :
    0 ≤ endpointMatrix bs 1 1 ∧ endpointMatrix bs 1 1 < endpointMatrix bs 1 0 := by
  induction bs with
  | nil => norm_num [endpointMatrix, Matrix.swap]
  | cons b bs ih =>
    have h₂ : (2 : ℤ) ≤ b := by exact_mod_cast h b (by simp)
    have ⟨hq, hpq⟩ := ih (fun c hc => h c (List.mem_cons_of_mem _ hc))
    have h₀ := congrArg Prod.fst (endpointMatrix_cons_bottom b bs)
    have h₁ := congrArg Prod.snd (endpointMatrix_cons_bottom b bs)
    dsimp only at h₀ h₁
    rw [h₀, h₁]
    constructor
    · omega
    · nlinarith [mul_nonneg (sub_nonneg.mpr h₂)
        (show 0 ≤ endpointMatrix bs 1 0 by omega)]

/-- A nonempty string with digits at least two has positive denominator. -/
theorem endpointMatrix_bottom_right_pos {bs : List ℕ} (hne : bs ≠ [])
    (h : ∀ b ∈ bs, 2 ≤ b) : 0 < endpointMatrix bs 1 1 := by
  cases bs with
  | nil => exact (hne rfl).elim
  | cons b bs =>
    have h₁ := congrArg Prod.snd (endpointMatrix_cons_bottom b bs)
    dsimp only at h₁
    rw [h₁]
    have ⟨hq, hpq⟩ := endpointMatrix_bottom_nonneg_lt
      (fun c hc => h c (List.mem_cons_of_mem b hc))
    omega

/-- The determinant supplies the Bézout identity for the native reverse-direction surgery. -/
theorem endpointMatrix_native_bezout (bs : List ℕ) :
    endpointMatrix bs 0 1 * endpointMatrix bs 1 0 +
      endpointMatrix bs 0 0 * (-endpointMatrix bs 1 1) = 1 := by
  have h := det_endpointMatrix bs
  rw [Matrix.det_fin_two] at h
  linear_combination -h

/-- The ratio of the lower row satisfies the negative continued-fraction recurrence.
For the empty algebraic seed the rational ratio is zero. -/
theorem endpointMatrix_ratio_eq_hjEval {bs : List ℕ} (h : ∀ b ∈ bs, 2 ≤ b) :
    (endpointMatrix bs 1 0 : ℚ) / (endpointMatrix bs 1 1 : ℚ) =
      HirzebruchJung.hjEval bs := by
  induction bs with
  | nil => simp [endpointMatrix, Matrix.swap, HirzebruchJung.hjEval_nil]
  | cons b bs ih =>
    have htail : ∀ c ∈ bs, 2 ≤ c := fun c hc => h c (List.mem_cons_of_mem b hc)
    have h₀ := congrArg Prod.fst (endpointMatrix_cons_bottom b bs)
    have h₁ := congrArg Prod.snd (endpointMatrix_cons_bottom b bs)
    dsimp only at h₀ h₁
    have hpos : (0 : ℤ) < endpointMatrix bs 1 0 :=
      (endpointMatrix_bottom_nonneg_lt htail).1.trans_lt
        (endpointMatrix_bottom_nonneg_lt htail).2
    rw [h₀, h₁, HirzebruchJung.hjEval_cons, ← ih htail, inv_div]
    push_cast
    field_simp

/-- The right-to-left transition in the outer disk charts. -/
def reverseEndpointMatrix (bs : List ℕ) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![-endpointMatrix bs 1 1, endpointMatrix bs 0 1;
    endpointMatrix bs 1 0, -endpointMatrix bs 0 0]

/-- Reversing the outer transition and traversing it again gives the identity. -/
theorem reverseEndpointMatrix_mul (bs : List ℕ) :
    reverseEndpointMatrix bs * endpointMatrix bs = 1 := by
  have h := det_endpointMatrix bs
  rw [Matrix.det_fin_two] at h
  ext i j
  fin_cases i <;> fin_cases j <;> rw [Matrix.mul_apply, Fin.sum_univ_two]
  · change -(endpointMatrix bs 1 1) * endpointMatrix bs 0 0 +
      endpointMatrix bs 0 1 * endpointMatrix bs 1 0 = 1
    linear_combination -h
  · change -(endpointMatrix bs 1 1) * endpointMatrix bs 0 1 +
      endpointMatrix bs 0 1 * endpointMatrix bs 1 1 = 0
    ring
  · change endpointMatrix bs 1 0 * endpointMatrix bs 0 0 +
      -(endpointMatrix bs 0 0) * endpointMatrix bs 1 0 = 0
    ring
  · change endpointMatrix bs 1 0 * endpointMatrix bs 0 1 +
      -(endpointMatrix bs 0 0) * endpointMatrix bs 1 1 = 1
    linear_combination -h

/-- Traversing the outer transition and reversing it gives the identity. -/
theorem mul_reverseEndpointMatrix (bs : List ℕ) :
    endpointMatrix bs * reverseEndpointMatrix bs = 1 := by
  have h := det_endpointMatrix bs
  rw [Matrix.det_fin_two] at h
  ext i j
  fin_cases i <;> fin_cases j <;> rw [Matrix.mul_apply, Fin.sum_univ_two]
  · change endpointMatrix bs 0 0 * -(endpointMatrix bs 1 1) +
      endpointMatrix bs 0 1 * endpointMatrix bs 1 0 = 1
    linear_combination -h
  · change endpointMatrix bs 0 0 * endpointMatrix bs 0 1 +
      endpointMatrix bs 0 1 * -(endpointMatrix bs 0 0) = 0
    ring
  · change endpointMatrix bs 1 0 * -(endpointMatrix bs 1 1) +
      endpointMatrix bs 1 1 * endpointMatrix bs 1 0 = 0
    ring
  · change endpointMatrix bs 1 0 * endpointMatrix bs 0 1 +
      endpointMatrix bs 1 1 * -(endpointMatrix bs 0 0) = 1
    linear_combination -h

/-- In the two-vertex chain the parameters are `b₁ b₂ - 1` and `b₂`. -/
theorem endpointMatrix_pair_bottom (b₁ b₂ : ℕ) :
    (endpointMatrix [b₁, b₂] 1 0, endpointMatrix [b₁, b₂] 1 1) =
      ((b₁ : ℤ) * b₂ - 1, (b₂ : ℤ)) := by
  rw [endpointMatrix_cons_bottom, endpointMatrix_singleton]
  simp [eulerMatrix]


/-- The integral change of basis as a torus homeomorphism. Its inverse traverses
the chain from the right endpoint chart to the left one. -/
private def endpointUnit (bs : List ℕ) : GL (Fin 2) ℤ where
  val := endpointMatrix bs
  inv := reverseEndpointMatrix bs
  val_inv := mul_reverseEndpointMatrix bs
  inv_val := reverseEndpointMatrix_mul bs

private def swapUnit : GL (Fin 2) ℤ :=
  Matrix.GeneralLinearGroup.swap ℤ (0 : Fin 2) 1

private theorem eulerMatrix_sq (b : ℕ) : eulerMatrix b * eulerMatrix b = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [eulerMatrix, Matrix.mul_apply, Fin.sum_univ_two]

private def eulerUnit (b : ℕ) : GL (Fin 2) ℤ where
  val := eulerMatrix b
  inv := eulerMatrix b
  val_inv := eulerMatrix_sq b
  inv_val := eulerMatrix_sq b

/-- The Euler transition in the two disk chart coordinates, in base-first order. -/
private theorem eulerUnit_torusHomeomorph_apply (b : ℕ) (x : Circle × Circle) :
    (eulerUnit b).torusHomeomorph x = (x.1⁻¹, x.1 ^ b * x.2) := by
  rw [Matrix.GeneralLinearGroup.torusHomeomorph_apply]
  simp [eulerUnit, eulerMatrix]

/-- The next step along the chain first changes Euler chart, then swaps the factors. -/
private theorem endpointUnit_cons (b : ℕ) (bs : List ℕ) :
    endpointUnit (b :: bs) = endpointUnit bs * (swapUnit * eulerUnit b) := by
  apply Units.ext
  rfl

private theorem endpointUnit_singleton (b : ℕ) : endpointUnit [b] = eulerUnit b := by
  apply Units.ext
  exact endpointMatrix_singleton b

/-- The native gluing uses the framing of the exterior. Exchanging those two
coordinates recovers the outer disk chart. -/
private theorem endpointUnit_symm_eq_torusGluing (bs : List ℕ) :
    (endpointUnit bs).torusHomeomorph.symm =
      (torusGluing (endpointMatrix bs 1 0) (-endpointMatrix bs 1 1)
        (endpointMatrix bs 0 1) (endpointMatrix bs 0 0) (endpointMatrix_native_bezout bs)).trans
        (Homeomorph.prodComm Circle Circle) := by
  apply Homeomorph.ext
  intro x
  rw [Matrix.GeneralLinearGroup.symm_torusHomeomorph,
    Matrix.GeneralLinearGroup.torusHomeomorph_apply, Homeomorph.trans_apply,
    torusGluing_apply]
  simp [endpointUnit, reverseEndpointMatrix]

private abbrev Torus := Circle × Circle
private noncomputable abbrev Disc := Metric.closedBall (0 : ℂ) 1

/-- Embed a marked torus cylinder as the corresponding closed radial shell in a
solid torus. The marking changes only the angles. -/
private noncomputable def markedCollar {a b : ℝ} (ha : 0 < a) (hb : b ≤ 1)
    (mark : Torus ≃ₜ Torus) (x : Torus × Set.Icc a b) : SolidTorus :=
  let angular := mark x.1
  let radial := (Complex.closedAnnulusHomeomorph ha).symm (angular.1, x.2)
  (⟨radial, by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (Complex.closedAnnulus.norm_coe_le radial).trans hb⟩, angular.2)

private theorem continuous_markedCollar {a b : ℝ} (ha : 0 < a) (hb : b ≤ 1)
    (mark : Torus ≃ₜ Torus) : Continuous (markedCollar ha hb mark) := by
  have hm := mark.continuous.comp (continuous_fst :
    Continuous (Prod.fst : Torus × Set.Icc a b → Torus))
  have hr := (Complex.closedAnnulusHomeomorph ha).symm.continuous.comp
    (hm.fst.prodMk continuous_snd)
  exact ((continuous_subtypeVal.comp hr).subtype_mk _).prodMk hm.snd

@[simp] private theorem norm_markedCollar {a b : ℝ} (ha : 0 < a) (hb : b ≤ 1)
    (mark : Torus ≃ₜ Torus) (x : Torus × Set.Icc a b) :
    ‖((markedCollar ha hb mark x).1 : ℂ)‖ = (x.2 : ℝ) := by
  change ‖((Complex.closedAnnulusHomeomorph ha).symm ((mark x.1).1, x.2) : ℂ)‖ = _
  rw [Complex.coe_closedAnnulusHomeomorph_symm_apply, norm_smul, Circle.norm_coe, mul_one,
    Real.norm_of_nonneg (ha.le.trans x.2.property.1)]

private theorem mem_range_markedCollar {a b : ℝ} (ha : 0 < a) (hb : b ≤ 1)
    (mark : Torus ≃ₜ Torus) (y : SolidTorus) :
    y ∈ Set.range (markedCollar ha hb mark) ↔ a ≤ ‖(y.1 : ℂ)‖ ∧ ‖(y.1 : ℂ)‖ ≤ b := by
  constructor
  · rintro ⟨x, rfl⟩
    simpa only [norm_markedCollar, Set.mem_Icc] using x.2.property
  · intro hy
    let radial : Complex.closedAnnulus a b := ⟨y.1, Complex.mem_closedAnnulus.mpr hy⟩
    let polar := Complex.closedAnnulusHomeomorph ha radial
    refine ⟨(mark.symm (polar.1, y.2), polar.2), ?_⟩
    apply Prod.ext
    · apply Subtype.ext
      change (↑((Complex.closedAnnulusHomeomorph ha).symm
        ((mark (mark.symm (polar.1, y.2))).1, polar.2)) : ℂ) = ↑y.1
      rw [mark.apply_symm_apply]
      exact congrArg Subtype.val ((Complex.closedAnnulusHomeomorph ha).symm_apply_apply radial)
    · change (mark (mark.symm (polar.1, y.2))).2 = y.2
      rw [mark.apply_symm_apply]

/-- Two marked collar coordinates describe the same point exactly when they have
equal radii and agree after applying their angular markings. -/
private theorem markedCollar_eq_iff {a b c d : ℝ}
    (ha : 0 < a) (hb : b ≤ 1) (hc : 0 < c) (hd : d ≤ 1)
    (leftMark rightMark : Torus ≃ₜ Torus)
    (x : Torus × Set.Icc a b) (y : Torus × Set.Icc c d) :
    markedCollar ha hb leftMark x = markedCollar hc hd rightMark y ↔
      (x.2 : ℝ) = (y.2 : ℝ) ∧ leftMark x.1 = rightMark y.1 := by
  have hleft : ((markedCollar ha hb leftMark x).1 : ℂ) =
      (x.2 : ℝ) • ((leftMark x.1).1 : ℂ) :=
    Complex.coe_closedAnnulusHomeomorph_symm_apply ha _
  have hright : ((markedCollar hc hd rightMark y).1 : ℂ) =
      (y.2 : ℝ) • ((rightMark y.1).1 : ℂ) :=
    Complex.coe_closedAnnulusHomeomorph_symm_apply hc _
  constructor
  · intro h
    have hr : (x.2 : ℝ) = (y.2 : ℝ) := by
      simpa only [norm_markedCollar] using congrArg (fun p : SolidTorus => ‖(p.1 : ℂ)‖) h
    have hz := congrArg (fun p : SolidTorus => (p.1 : ℂ)) h
    rw [hleft, hright, ← hr] at hz
    refine ⟨hr, Prod.ext (Subtype.ext ?_) (congrArg (fun p : SolidTorus => p.2) h)⟩
    have hpos := ha.trans_le x.2.property.1
    have hscaled := congrArg (fun z : ℂ => (x.2 : ℝ)⁻¹ • z) hz
    simpa only [smul_smul, inv_mul_cancel₀ hpos.ne', one_smul] using hscaled
  · rintro ⟨hr, hm⟩
    refine Prod.ext (Subtype.ext ?_) (congrArg (fun p : Torus => p.2) hm)
    rw [hleft, hright, hr, hm]

private theorem injective_markedCollar {a b : ℝ} (ha : 0 < a) (hb : b ≤ 1)
    (mark : Torus ≃ₜ Torus) : Function.Injective (markedCollar ha hb mark) := by
  intro x y h
  obtain ⟨hr, hm⟩ := (markedCollar_eq_iff ha hb ha hb mark mark x y).mp h
  exact Prod.ext (mark.injective hm) (Subtype.ext hr)

/-- Rescale the disk of the left endpoint into the core of the left solid torus. -/
private noncomputable def scaledCore (a : ℝ) (ha : 0 < a) (ha₁ : a ≤ 1) :
    SolidTorus → SolidTorus :=
  fun x => (⟨a • (x.1 : ℂ), by
    have hx := x.1.property
    rw [Metric.mem_closedBall, dist_zero_right] at hx ⊢
    rw [norm_smul, Real.norm_of_nonneg ha.le]
    exact (mul_le_mul_of_nonneg_left hx ha.le).trans (by simpa using ha₁)⟩, x.2)

private theorem continuous_scaledCore (a : ℝ) (ha : 0 < a) (ha₁ : a ≤ 1) :
    Continuous (scaledCore a ha ha₁) := by
  have h : Continuous (fun x : SolidTorus => a • (x.1 : ℂ)) := by
    fun_prop
  exact (h.subtype_mk _).prodMk continuous_snd

private theorem mem_range_scaledCore (a : ℝ) (ha : 0 < a) (ha₁ : a ≤ 1)
    (y : SolidTorus) : y ∈ Set.range (scaledCore a ha ha₁) ↔ ‖(y.1 : ℂ)‖ ≤ a := by
  constructor
  · rintro ⟨x, rfl⟩
    have hx := x.1.property
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    change ‖a • (x.1 : ℂ)‖ ≤ a
    rw [norm_smul, Real.norm_of_nonneg ha.le]
    simpa only [mul_one] using (mul_le_mul_of_nonneg_left hx ha.le)
  · intro hy
    let z : Disc := ⟨a⁻¹ • (y.1 : ℂ), by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr ha.le)]
      exact (mul_le_mul_of_nonneg_left hy (inv_nonneg.mpr ha.le)).trans_eq (inv_mul_cancel₀ ha.ne')⟩
    refine ⟨(z, y.2), Prod.ext (Subtype.ext ?_) rfl⟩
    change a • (a⁻¹ • (y.1 : ℂ)) = _
    rw [smul_smul, mul_inv_cancel₀ ha.ne', one_smul]

private theorem injective_scaledCore (a : ℝ) (ha : 0 < a) (ha₁ : a ≤ 1) :
    Function.Injective (scaledCore a ha ha₁) := by
  intro x y h
  have hz := congrArg (fun p : SolidTorus => (p.1 : ℂ)) h
  change a • (x.1 : ℂ) = a • (y.1 : ℂ) at hz
  have hunscale := congrArg (fun z : ℂ => a⁻¹ • z) hz
  have hf := congrArg (fun p : SolidTorus => p.2) h
  refine Prod.ext (Subtype.ext ?_) hf
  simpa only [smul_smul, inv_mul_cancel₀ ha.ne', one_smul] using hunscale

/-- The core and consecutive closed shells cover every radius up to the last
shell boundary. With zero shells the core alone covers the prescribed radii. -/
private theorem core_or_shell_radius (r : ℕ → ℝ) (n : ℕ) {t : ℝ} (ht : t ≤ r n) :
    t ≤ r 0 ∨ ∃ i < n, t ∈ Set.Icc (r i) (r (i + 1)) := by
  induction n with
  | zero => exact Or.inl ht
  | succ n ih =>
    by_cases hn : t ≤ r n
    · rcases ih hn with h | ⟨i, hi, hit⟩
      · exact Or.inl h
      · exact Or.inr ⟨i, Nat.lt_succ_of_lt hi, hit⟩
    · exact Or.inr ⟨n, Nat.lt_succ_self n, le_of_lt (lt_of_not_ge hn), ht⟩

/-- For increasing shell boundaries, two distinct shells can share a radius
only across their common edge. -/
private theorem shell_radius_eq_of_lt {r : ℕ → ℝ} (hmono : StrictMono r)
    {i j : ℕ} (hij : i < j) {t : ℝ}
    (hi : t ∈ Set.Icc (r i) (r (i + 1))) (hj : t ∈ Set.Icc (r j) (r (j + 1))) :
    j = i + 1 ∧ t = r j := by
  have hj' : j ≤ i + 1 := hmono.le_iff_le.mp (hj.1.trans hi.2)
  have he : j = i + 1 := le_antisymm hj' hij
  refine ⟨he, le_antisymm ?_ hj.1⟩
  simpa only [he] using hi.2

/-- Only the first shell can touch the core. -/
private theorem core_shell_radius_eq {r : ℕ → ℝ} (hmono : StrictMono r)
    {i : ℕ} {t : ℝ} (hc : t ≤ r 0) (hi : t ∈ Set.Icc (r i) (r (i + 1))) :
    i = 0 ∧ t = r 0 := by
  have hzero : i = 0 := Nat.eq_zero_of_le_zero (hmono.le_iff_le.mp (hi.1.trans hc))
  exact ⟨hzero, le_antisymm hc (by simpa only [hzero] using hi.1)⟩

private abbrev LeftPieces (r : ℕ → ℝ) (n : ℕ) :=
  (SolidTorus) ⊕ (Σ i : Fin n, Torus × Set.Icc (r i) (r (i + 1)))

/-- The identifications before adding the right endpoint. The marking
relates angles on the two copies of each shared boundary. -/
private inductive LeftGlue {r : ℕ → ℝ} {n : ℕ} (mark : Fin n → Torus ≃ₜ Torus) :
    LeftPieces r n → LeftPieces r n → Prop
  | core (x : SolidTorus) (y : Σ i : Fin n, Torus × Set.Icc (r i) (r (i + 1)))
      (hi : y.1.val = 0) (hr : (y.2.2 : ℝ) = r 0)
      (hz : (x.1 : ℂ) = ((mark y.1 y.2.1).1 : ℂ)) (hf : x.2 = (mark y.1 y.2.1).2) :
      LeftGlue mark (.inl x) (.inr y)
  | shell (x y : Σ i : Fin n, Torus × Set.Icc (r i) (r (i + 1)))
      (hi : y.1.val = x.1.val + 1) (hx : (x.2.2 : ℝ) = r y.1)
      (hy : (y.2.2 : ℝ) = r y.1) (hm : mark x.1 x.2.1 = mark y.1 y.2.1) :
      LeftGlue mark (.inr x) (.inr y)

private noncomputable def realizeLeft {r : ℕ → ℝ} {n : ℕ} (hmono : StrictMono r)
    (hzero : 0 < r 0) (hone : r n = 1) (mark : Fin n → Torus ≃ₜ Torus) :
    LeftPieces r n → SolidTorus
  | .inl x =>
    scaledCore (r 0) hzero (hone ▸ hmono.monotone (Nat.zero_le n)) x
  | .inr ⟨i, x⟩ =>
    markedCollar (hzero.trans_le (hmono.monotone (Nat.zero_le i.val)))
      (hone ▸ hmono.monotone (Nat.succ_le_of_lt i.isLt)) (mark i) x

private theorem continuous_realizeLeft {r : ℕ → ℝ} {n : ℕ} (hmono : StrictMono r)
    (hzero : 0 < r 0) (hone : r n = 1) (mark : Fin n → Torus ≃ₜ Torus) :
    Continuous (realizeLeft hmono hzero hone mark) := by
  apply continuous_sum_dom.mpr
  refine ⟨continuous_scaledCore (r 0) hzero
    (hone ▸ hmono.monotone (Nat.zero_le n)), ?_⟩
  exact continuous_sigma_iff.mpr (fun i => continuous_markedCollar
    (hzero.trans_le (hmono.monotone (Nat.zero_le i.val)))
    (hone ▸ hmono.monotone (Nat.succ_le_of_lt i.isLt)) (mark i))

private theorem surjective_realizeLeft {r : ℕ → ℝ} {n : ℕ} (hmono : StrictMono r)
    (hzero : 0 < r 0) (hone : r n = 1) (mark : Fin n → Torus ≃ₜ Torus) :
    Function.Surjective (realizeLeft hmono hzero hone mark) := by
  intro y
  have hy := y.1.property
  rw [Metric.mem_closedBall, dist_zero_right] at hy
  rcases core_or_shell_radius r n (hy.trans_eq hone.symm) with hc | ⟨i, hi, hs⟩
  · obtain ⟨x, hx⟩ := (mem_range_scaledCore (r 0) hzero
      (hone ▸ hmono.monotone (Nat.zero_le n)) y).mpr hc
    exact ⟨.inl x, hx⟩
  · let j : Fin n := ⟨i, hi⟩
    obtain ⟨x, hx⟩ := (mem_range_markedCollar
      (hzero.trans_le (hmono.monotone (Nat.zero_le i)))
      (hone ▸ hmono.monotone (Nat.succ_le_of_lt hi)) (mark j) y).mpr ⟨hs.1, hs.2⟩
    exact ⟨.inr ⟨j, x⟩, hx⟩

private theorem realizeLeft_eq_of_glue {r : ℕ → ℝ} {n : ℕ} (hmono : StrictMono r)
    (hzero : 0 < r 0) (hone : r n = 1) (mark : Fin n → Torus ≃ₜ Torus)
    (x y : LeftPieces r n) (h : LeftGlue mark x y) :
    realizeLeft hmono hzero hone mark x = realizeLeft hmono hzero hone mark y := by
  cases h with
  | core u v _ hr hz hf =>
    obtain ⟨i, v⟩ := v
    refine Prod.ext (Subtype.ext ?_) hf
    change r 0 • (u.1 : ℂ) =
      (↑((Complex.closedAnnulusHomeomorph
        (hzero.trans_le (hmono.monotone (Nat.zero_le i.val)))).symm
        ((mark i v.1).1, v.2)) : ℂ)
    rw [Complex.coe_closedAnnulusHomeomorph_symm_apply, hr, hz]
  | shell u v hi hu hv hm =>
    obtain ⟨i, u⟩ := u
    obtain ⟨j, v⟩ := v
    exact (markedCollar_eq_iff (hzero.trans_le (hmono.monotone (Nat.zero_le i.val)))
      (hone ▸ hmono.monotone (Nat.succ_le_of_lt i.isLt))
      (hzero.trans_le (hmono.monotone (Nat.zero_le j.val)))
      (hone ▸ hmono.monotone (Nat.succ_le_of_lt j.isLt))
      (mark i) (mark j) u v).mpr ⟨hu.trans hv.symm, hm⟩

private theorem realizeLeft_glues_core {r : ℕ → ℝ} {n : ℕ} (hmono : StrictMono r)
    (hzero : 0 < r 0) (hone : r n = 1) (mark : Fin n → Torus ≃ₜ Torus)
    (x : SolidTorus) (i : Fin n) (y : Torus × Set.Icc (r i) (r (i + 1)))
    (h : realizeLeft hmono hzero hone mark (.inl x) =
       realizeLeft hmono hzero hone mark (.inr ⟨i, y⟩)) :
    LeftGlue mark (.inl x) (.inr ⟨i, y⟩) := by
  have hle := (mem_range_scaledCore (r 0) hzero
    (hone ▸ hmono.monotone (Nat.zero_le n)) _).mp ⟨x, h⟩
  have hrad : (y.2 : ℝ) ≤ r 0 := by
    simpa only [realizeLeft, norm_markedCollar] using hle
  obtain ⟨hi, hr⟩ := core_shell_radius_eq hmono hrad y.2.property
  have hz := congrArg (fun p : SolidTorus => (p.1 : ℂ)) h
  change r 0 • (x.1 : ℂ) =
    (↑((Complex.closedAnnulusHomeomorph
      (hzero.trans_le (hmono.monotone (Nat.zero_le i.val)))).symm
      ((mark i y.1).1, y.2)) : ℂ) at hz
  rw [Complex.coe_closedAnnulusHomeomorph_symm_apply, hr] at hz
  have hunscale := congrArg (fun z : ℂ => (r 0)⁻¹ • z) hz
  have hf := congrArg (fun p : SolidTorus => p.2) h
  refine .core x ⟨i, y⟩ hi hr ?_ hf
  simpa only [smul_smul, inv_mul_cancel₀ hzero.ne', one_smul] using hunscale

private theorem realizeLeft_glues_shells {r : ℕ → ℝ} {n : ℕ} (hmono : StrictMono r)
    (hzero : 0 < r 0) (hone : r n = 1) (mark : Fin n → Torus ≃ₜ Torus)
    {i j : Fin n} (hij : i < j)
    (x : Torus × Set.Icc (r i) (r (i + 1))) (y : Torus × Set.Icc (r j) (r (j + 1)))
    (h : realizeLeft hmono hzero hone mark (.inr ⟨i, x⟩) =
       realizeLeft hmono hzero hone mark (.inr ⟨j, y⟩)) :
    LeftGlue mark (.inr ⟨i, x⟩) (.inr ⟨j, y⟩) := by
  obtain ⟨hr, hm⟩ := (markedCollar_eq_iff
      (hzero.trans_le (hmono.monotone (Nat.zero_le i.val)))
      (hone ▸ hmono.monotone (Nat.succ_le_of_lt i.isLt))
      (hzero.trans_le (hmono.monotone (Nat.zero_le j.val)))
      (hone ▸ hmono.monotone (Nat.succ_le_of_lt j.isLt)) (mark i) (mark j) x y).mp h
  obtain ⟨hi, hx⟩ := shell_radius_eq_of_lt hmono hij x.2.property
    (hr.symm ▸ y.2.property)
  exact .shell ⟨i, x⟩ ⟨j, y⟩ hi hx (hr.symm.trans hx) hm

private theorem glue_of_realizeLeft_eq {r : ℕ → ℝ} {n : ℕ} (hmono : StrictMono r)
    (hzero : 0 < r 0) (hone : r n = 1) (mark : Fin n → Torus ≃ₜ Torus)
    (x y : LeftPieces r n) (h : realizeLeft hmono hzero hone mark x =
      realizeLeft hmono hzero hone mark y) : Relation.EqvGen (LeftGlue mark) x y := by
  rcases x with x | ⟨i, x⟩ <;> rcases y with y | ⟨j, y⟩
  · have he := injective_scaledCore (r 0) hzero
      (hone ▸ hmono.monotone (Nat.zero_le n)) h
    cases he
    exact .refl _
  · exact .rel _ _ (realizeLeft_glues_core hmono hzero hone mark x j y h)
  · exact .symm _ _ (.rel _ _ (realizeLeft_glues_core hmono hzero hone mark y i x h.symm))
  · rcases lt_trichotomy i j with hij | rfl | hji
    · exact .rel _ _ (realizeLeft_glues_shells hmono hzero hone mark hij x y h)
    · have he := injective_markedCollar (hzero.trans_le (hmono.monotone (Nat.zero_le i.val)))
        (hone ▸ hmono.monotone (Nat.succ_le_of_lt i.isLt)) (mark i) h
      cases he
      exact .refl _
    · exact .symm _ _ (.rel _ _
        (realizeLeft_glues_shells hmono hzero hone mark hji y x h.symm))

/-- A continuous realization of the closed plumbing pieces gives the homeomorphism from
their gluing quotient when the identified points are exactly its fibres. -/
private noncomputable def homeomorphOfClosedPieces {X Y : Type*}
    [TopologicalSpace X] [CompactSpace X] [TopologicalSpace Y] [T2Space Y]
    (r : X → X → Prop) (f : X → Y) (hc : Continuous f) (hs : Function.Surjective f)
    (hr : ∀ x y, r x y → f x = f y)
    (hf : ∀ x y, f x = f y → Relation.EqvGen r x y) : Quot r ≃ₜ Y := by
  let g : Quot r → Y := Quot.lift f hr
  have hg : Function.Bijective g := by
    constructor
    · intro a b
      refine Quot.inductionOn a (fun x => ?_)
      refine Quot.inductionOn b (fun y => ?_)
      intro hxy
      exact Quot.eq.mpr (hf x y hxy)
    · intro y
      obtain ⟨x, rfl⟩ := hs y
      exact ⟨Quot.mk r x, rfl⟩
  let e := Equiv.ofBijective g hg
  exact Continuous.homeoOfEquivCompactToT2
    (f := e) (continuous_quot_lift hr hc)


private inductive OuterLeft {r : ℕ → ℝ} {n : ℕ} (mark : Fin n → Torus ≃ₜ Torus)
    (u : Torus) : LeftPieces r n → Prop
  | core (hn : n = 0) : OuterLeft mark u (.inl (SolidTorus.boundaryInclusion u))
  | shell (x : Σ i : Fin n, Torus × Set.Icc (r i) (r (i + 1)))
      (hi : x.1.val + 1 = n) (hr : (x.2.2 : ℝ) = 1) (hm : mark x.1 x.2.1 = u) :
      OuterLeft mark u (.inr x)

private theorem realizeLeft_outer_iff {r : ℕ → ℝ} {n : ℕ} (hmono : StrictMono r)
    (hzero : 0 < r 0) (hone : r n = 1) (mark : Fin n → Torus ≃ₜ Torus)
    (u : Torus) (x : LeftPieces r n) :
    realizeLeft hmono hzero hone mark x = SolidTorus.boundaryInclusion u ↔ OuterLeft mark u x := by
  have hn : ‖((SolidTorus.boundaryInclusion u).1 : ℂ)‖ = 1 := by simp
  have hs (h : r 0 = 1) (v : SolidTorus) :
      scaledCore (r 0) hzero (hone ▸ hmono.monotone (Nat.zero_le n)) v = v := by
    refine Prod.ext (Subtype.ext ?_) ?_
    · change r 0 • (v.1 : ℂ) = _
      rw [h, one_smul]
    · rfl
  rcases x with x | ⟨i, x⟩
  · constructor
    · intro h
      have hle := (mem_range_scaledCore (r 0) hzero
        (hone ▸ hmono.monotone (Nat.zero_le n)) _).mp ⟨x, h⟩
      rw [hn, ← hone] at hle
      have he := Nat.eq_zero_of_le_zero (hmono.le_iff_le.mp hle)
      have hx : x = SolidTorus.boundaryInclusion u := (hs (he ▸ hone) x).symm.trans h
      rw [hx]
      exact .core he
    · intro h
      cases h with
      | core he => exact hs (he ▸ hone) _
  · have hp := hzero.trans_le (hmono.monotone (Nat.zero_le i.val))
    have hb : r (i + 1) ≤ 1 := hone ▸ hmono.monotone (Nat.succ_le_of_lt i.isLt)
    have hpolar : ((markedCollar hp hb (mark i) x).1 : ℂ) =
        (x.2 : ℝ) • ((mark i x.1).1 : ℂ) :=
      Complex.coe_closedAnnulusHomeomorph_symm_apply hp _
    constructor
    · intro h
      have hr := congrArg (fun p : SolidTorus => ‖(p.1 : ℂ)‖) h
      have hr' : (x.2 : ℝ) = 1 := by
        simpa only [realizeLeft, norm_markedCollar, hn] using hr
      have hle : r n ≤ r (i + 1) := (hone.trans hr'.symm).le.trans x.2.property.2
      have hi : i.val + 1 = n :=
        le_antisymm (Nat.succ_le_of_lt i.isLt) (hmono.le_iff_le.mp hle)
      refine .shell ⟨i, x⟩ hi hr' (Prod.ext (Subtype.ext ?_) ?_)
      · have hz := congrArg (fun p : SolidTorus => (p.1 : ℂ)) h
        rw [SolidTorus.coe_boundaryInclusion_fst] at hz
        change ((markedCollar hp hb (mark i) x).1 : ℂ) = (u.1 : ℂ) at hz
        rwa [hpolar, hr', one_smul] at hz
      · simpa only [SolidTorus.boundaryInclusion_snd, realizeLeft, markedCollar] using
          congrArg (fun p : SolidTorus => p.2) h
    · intro h
      cases h with
      | shell _ _ hr hm =>
        refine Prod.ext (Subtype.ext ?_) ?_
        · rw [SolidTorus.coe_boundaryInclusion_fst]
          change ((markedCollar hp hb (mark i) x).1 : ℂ) = (u.1 : ℂ)
          rw [hpolar, hr, one_smul, hm]
        · simpa only [SolidTorus.boundaryInclusion_snd, realizeLeft, markedCollar] using
            congrArg (fun p : Torus => p.2) hm

private abbrev BoundaryPieces (r : ℕ → ℝ) (n : ℕ) :=
  LeftPieces r n ⊕ (SolidTorus)

/-- The plumbing relation on all surviving faces. At the right end the filling-coordinate
angle is carried back to the left reference angles by the accumulated transition. -/
private inductive BoundaryGlue {r : ℕ → ℝ} {n : ℕ} (mark : Fin n → Torus ≃ₜ Torus)
    (rightToLeft : Torus ≃ₜ Torus) : BoundaryPieces r n → BoundaryPieces r n → Prop
  | left (x y : LeftPieces r n) (h : LeftGlue mark x y) :
      BoundaryGlue mark rightToLeft (.inl x) (.inl y)
  | right (x : LeftPieces r n) (u : Torus) (h : OuterLeft mark (rightToLeft u) x) :
      BoundaryGlue mark rightToLeft (.inl x) (.inr (SolidTorus.boundaryInclusion u))

private theorem boundaryGlue_of_leftEqv {r : ℕ → ℝ} {n : ℕ}
    (mark : Fin n → Torus ≃ₜ Torus) (g : Torus ≃ₜ Torus) {x y : LeftPieces r n}
    (h : Relation.EqvGen (LeftGlue mark) x y) :
    Relation.EqvGen (BoundaryGlue mark g) (.inl x) (.inl y) := by
  induction h with
  | rel x y h => exact .rel _ _ (.left x y h)
  | refl x => exact .refl _
  | symm _ _ _ h => exact .symm _ _ h
  | trans _ _ _ _ _ h₁ h₂ => exact .trans _ _ _ h₁ h₂

/-- Attach the right solid torus to the actual finite face quotient. The hypothesis
on intersection identifies precisely the two boundary points in the two-torus model. -/
private noncomputable def boundaryHomeomorphOfSplitting {r : ℕ → ℝ} {n : ℕ}
    (hmono : StrictMono r) (hzero : 0 < r 0) (hone : r n = 1)
    (mark : Fin n → Torus ≃ₜ Torus) (g : Torus ≃ₜ Torus)
    {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    (left right : SolidTorus → Y)
    (hleft : Continuous left) (hright : Continuous right)
    (ileft : Function.Injective left) (iright : Function.Injective right)
    (hcover : ∀ y, y ∈ Set.range left ∪ Set.range right)
    (hintersection : ∀ x y, left x = right y ↔
      ∃ u : Torus, x = SolidTorus.boundaryInclusion (g u) ∧ y = SolidTorus.boundaryInclusion u) :
    Quot (BoundaryGlue (r := r) mark g) ≃ₜ Y := by
  let realize : BoundaryPieces r n → Y :=
    Sum.elim (left ∘ realizeLeft hmono hzero hone mark) right
  have hcontinuous : Continuous realize :=
    continuous_sum_dom.mpr ⟨hleft.comp (continuous_realizeLeft hmono hzero hone mark), hright⟩
  have hsurjective : Function.Surjective realize := by
    intro y
    rcases hcover y with ⟨x, hx⟩ | ⟨x, hx⟩
    · obtain ⟨u, hu⟩ := surjective_realizeLeft hmono hzero hone mark x
      exact ⟨.inl u, (congrArg left hu).trans hx⟩
    · exact ⟨.inr x, hx⟩
  have hidentifies (x y : BoundaryPieces r n) (h : BoundaryGlue mark g x y) :
      realize x = realize y := by
    cases h with
    | left x y h => exact congrArg left (realizeLeft_eq_of_glue hmono hzero hone mark x y h)
    | right x u h =>
      exact (hintersection _ _).mpr
        ⟨u, (realizeLeft_outer_iff hmono hzero hone mark (g u) x).mpr h, rfl⟩
  have hcross (x : LeftPieces r n) (y : SolidTorus) (h : realize (.inl x) = realize (.inr y)) :
      BoundaryGlue mark g (.inl x) (.inr y) := by
    obtain ⟨u, hx, rfl⟩ := (hintersection _ _).mp h
    exact .right x u ((realizeLeft_outer_iff hmono hzero hone mark (g u) x).mp hx)
  have hfibres (x y : BoundaryPieces r n) (h : realize x = realize y) :
      Relation.EqvGen (BoundaryGlue mark g) x y := by
    rcases x with x | x <;> rcases y with y | y
    · exact boundaryGlue_of_leftEqv mark g
        (glue_of_realizeLeft_eq hmono hzero hone mark x y (ileft h))
    · exact .rel _ _ (hcross x y h)
    · exact .symm _ _ (.rel _ _ (hcross y x h.symm))
    · have he : x = y := iright h
      cases he
      exact .refl _
  exact homeomorphOfClosedPieces (BoundaryGlue mark g) realize
    hcontinuous hsurjective hidentifies hfibres

/-- The transport from the first incoming angle coordinates to the incoming
coordinates immediately after all the listed vertices. -/
private def incomingUnit (bs : List ℕ) : GL (Fin 2) ℤ :=
  swapUnit * endpointUnit bs

private theorem swapUnit_sq : swapUnit * swapUnit = 1 := by
  apply Units.ext
  change Matrix.swap ℤ (0 : Fin 2) 1 * Matrix.swap ℤ 0 1 = 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.swap, Matrix.mul_apply, Fin.sum_univ_two]

private theorem endpointUnit_nil : endpointUnit [] = swapUnit := by
  apply Units.ext
  rfl

private theorem incomingUnit_nil : incomingUnit [] = 1 := by
  rw [incomingUnit, endpointUnit_nil, swapUnit_sq]

private theorem incomingUnit_cons (b : ℕ) (bs : List ℕ) :
    incomingUnit (b :: bs) = incomingUnit bs * (swapUnit * eulerUnit b) := by
  rw [incomingUnit, endpointUnit_cons, ← mul_assoc]
  rfl

private theorem incomingUnit_append (xs ys : List ℕ) :
    incomingUnit (xs ++ ys) = incomingUnit ys * incomingUnit xs := by
  induction xs with
  | nil => simp [incomingUnit_nil]
  | cons x xs ih => simp only [List.cons_append, incomingUnit_cons, ih, mul_assoc]

private theorem endpointUnit_append (xs ys : List ℕ) :
    endpointUnit (xs ++ ys) = endpointUnit ys * incomingUnit xs := by
  induction xs with
  | nil => simp [incomingUnit_nil]
  | cons b xs ih =>
    simp only [List.cons_append, endpointUnit_cons, ih, incomingUnit_cons, mul_assoc]

private theorem incomingUnit_singleton (b : ℕ) : incomingUnit [b] = swapUnit * eulerUnit b := by
  rw [incomingUnit, endpointUnit_singleton]

/-- The mark of each intermediate annulus uses the inverse of the positive
edge transition for each preceding vertex. -/
private noncomputable def stringMark (bs : List ℕ) (i : Fin (bs.length - 2)) : Torus ≃ₜ Torus :=
  (incomingUnit (bs.take (i.val + 1))).torusHomeomorph.symm

private theorem incomingUnit_take_succ (bs : List ℕ) (i : ℕ) (hi : i < bs.length) :
    incomingUnit (bs.take (i + 1)) =
      (swapUnit * eulerUnit bs[i]) * incomingUnit (bs.take i) := by
  rw [List.take_succ_eq_append_getElem hi, incomingUnit_append, incomingUnit_singleton]

/-- The adjacent shell markings compare by the actual Euler transition followed
by the positive plumbing factor swap. -/
private theorem stringMark_step (bs : List ℕ) {i j : Fin (bs.length - 2)}
    (hij : j.val = i.val + 1) (hj : j.val < bs.length) :
    (stringMark bs i).trans (stringMark bs j).symm =
      (swapUnit * eulerUnit bs[j.val]).torusHomeomorph := by
  unfold stringMark
  rw [Homeomorph.symm_symm, ← hij, incomingUnit_take_succ bs j.val hj,
    Matrix.GeneralLinearGroup.torusHomeomorph_mul]
  apply Homeomorph.ext
  intro x
  simp only [Homeomorph.trans_apply, Homeomorph.apply_symm_apply]


/-- The relative clutching of the disk fibres for Euler number e. In the
native solid-torus coordinates the fibre disk precedes the base circle. -/
private noncomputable def eulerClutching (e : ℤ) : SolidTorus ≃ₜ SolidTorus :=
  (SolidTorus.twist (-e)).trans
    (Homeomorph.prodCongr (Homeomorph.refl _) (Homeomorph.inv Circle))

/-- The signed framing of the landed string plumbing recovers the Euler
matrix on the base-first corner coordinates. -/
private theorem eulerClutching_on_corner (bs : List ℕ) (i : Fin bs.length) (x : Torus) :
    eulerClutching ((stringPlumbing bs).weight i) (SolidTorus.boundaryInclusion x.swap) =
      SolidTorus.boundaryInclusion (((eulerUnit bs[i]).torusHomeomorph x).swap) := by
  rw [stringPlumbing_weight, eulerUnit_torusHomeomorph_apply]
  refine Prod.ext (Subtype.ext ?_) ?_
  · simp [eulerClutching, Circle.coe_mul, mul_comm]
  · simp [eulerClutching]

private noncomputable def diskCorner (x : Torus) : Disc × Disc :=
  (⟨x.1, by simp [Metric.mem_closedBall, dist_zero_right]⟩,
    ⟨x.2, by simp [Metric.mem_closedBall, dist_zero_right]⟩)

/-- Positive plumbing interchanges the disk factors of the two incident charts.
On their common corner this is the factor-swap matrix acting on the angles. -/
private theorem positivePlumbing_on_corner (x : Torus) :
    Homeomorph.prodComm Disc Disc (diskCorner x) = diskCorner (swapUnit.torusHomeomorph x) := by
  rw [swapUnit, Matrix.GeneralLinearGroup.torusHomeomorph_swap]
  rfl

/-- Remove an initial segment from the outer-chart transition by comparing with its
incoming marking. Taking a two-vertex suffix gives the final annulus-to-end seam. -/
private theorem endpointUnit_after_prefix (xs ys : List ℕ) :
    (incomingUnit xs).torusHomeomorph.symm.trans (endpointUnit (xs ++ ys)).torusHomeomorph =
      (endpointUnit ys).torusHomeomorph := by
  rw [endpointUnit_append, Matrix.GeneralLinearGroup.torusHomeomorph_mul]
  apply Homeomorph.ext
  intro x
  simp only [Homeomorph.trans_apply, Homeomorph.apply_symm_apply]


private theorem stringMark_first (bs : List ℕ) (i : Fin (bs.length - 2))
    (hi : i.val = 0) (hb : 0 < bs.length) :
    (stringMark bs i).symm = (swapUnit * eulerUnit bs[0]).torusHomeomorph := by
  rw [stringMark, Homeomorph.symm_symm, hi, ← Nat.zero_add 1,
    incomingUnit_take_succ bs 0 hb]
  simp [incomingUnit_nil]

private theorem endpointUnit_pair (b c : ℕ) :
    endpointUnit [b, c] = eulerUnit c * (swapUnit * eulerUnit b) := by
  rw [endpointUnit_cons, endpointUnit_singleton]

/-- In the last annular chart the endpoint transition is the two-vertex
product for that annulus and the right endpoint. -/
private theorem stringMark_last (xs : List ℕ) (b c : ℕ)
    (i : Fin ((xs ++ [b, c]).length - 2)) (hi : i.val + 1 = xs.length) :
    (stringMark (xs ++ [b, c]) i).trans
        (endpointUnit (xs ++ [b, c])).torusHomeomorph =
      (eulerUnit c * (swapUnit * eulerUnit b)).torusHomeomorph := by
  have ht : (xs ++ [b, c]).take xs.length = xs := by simp
  rw [stringMark, hi, ht, endpointUnit_after_prefix, endpointUnit_pair]

private noncomputable def stringRadii (bs : List ℕ) (i : ℕ) : ℝ :=
  ((i : ℝ) + 1) / ((bs.length - 2 : ℕ) + 1)

private theorem strictMono_stringRadii (bs : List ℕ) : StrictMono (stringRadii bs) := by
  intro a b h
  have den : (0 : ℝ) < ((bs.length - 2 : ℕ) : ℝ) + 1 := by positivity
  rw [stringRadii, stringRadii, div_lt_div_iff_of_pos_right den]
  have hreal : (a : ℝ) < (b : ℝ) := by exact_mod_cast h
  linarith

private theorem stringRadii_zero_pos (bs : List ℕ) : 0 < stringRadii bs 0 := by
  unfold stringRadii
  positivity

private theorem stringRadii_last (bs : List ℕ) : stringRadii bs (bs.length - 2) = 1 := by
  unfold stringRadii
  exact div_self (by positivity)

private noncomputable def boundaryPiecesModel (bs : List ℕ) : TopCat :=
  TopCat.of (Quot (BoundaryGlue (r := stringRadii bs) (stringMark bs)
    (endpointUnit bs).torusHomeomorph.symm))

/-- The boundary of the positive, genus-zero, arrow-free plumbing string.

Use the two disk charts of each base sphere. A chart away from an incident
plumbing disk leaves the solid torus over the unremoved disk. At an interior
vertex the two incident disks leave a closed annulus in the base, whose
remaining fibre boundary is a circle. On its two ends the marking relates
the angular coordinates by Euler clutching and the positive factor swap.
The quotient sews these remaining faces along their specified boundary tori.
A one-vertex string uses the two solid faces of that vertex and its Euler
transition; a two-vertex string has just the two outer solid tori. -/
noncomputable def boundarySpace (b : ℕ) (bs : List ℕ) : TopCat :=
  boundaryPiecesModel (b :: bs)

/-- The underlying space of the boundary of the nonempty string with first digit b. -/
abbrev Boundary (b : ℕ) (bs : List ℕ) : Type := boundarySpace b bs

private noncomputable def boundaryHomeomorphLensOfTorusGluing
    (bs : List ℕ) (p : ℕ) [NeZero p] (ℓ : Fin 2 → (ZMod p)ˣ) {q s t : ℤ}
    (hst : s * (p : ℤ) + t * q = 1) (hℓ : (ℓ 1 : ZMod p) = -q * ℓ 0)
    (hg : (endpointUnit bs).torusHomeomorph.symm =
      (torusGluing p q s t hst).trans (Homeomorph.prodComm Circle Circle)) :
    boundaryPiecesModel bs ≃ₜ LensSpace p ℓ := by
  let F := unknotLensSpaceDehnFilling p ℓ hst hℓ
  let left := F.exteriorEmbedding ∘ unknotExteriorHomeomorph.symm
  let right := F.solidTorusEmbedding
  refine boundaryHomeomorphOfSplitting (strictMono_stringRadii bs) (stringRadii_zero_pos bs)
    (stringRadii_last bs) (stringMark bs) (endpointUnit bs).torusHomeomorph.symm left right
    (F.isClosedEmbedding_exteriorEmbedding.continuous.comp unknotExteriorHomeomorph.symm.continuous)
    F.isClosedEmbedding_solidTorusEmbedding.continuous
    (F.isClosedEmbedding_exteriorEmbedding.injective.comp unknotExteriorHomeomorph.symm.injective)
    F.isClosedEmbedding_solidTorusEmbedding.injective ?_ ?_
  · intro y
    have hy : y ∈ Set.range F.exteriorEmbedding ∪ Set.range F.solidTorusEmbedding := by
      rw [F.range_union_range]
      exact Set.mem_univ _
    rcases hy with ⟨z, hz⟩ | ⟨z, hz⟩
    · exact Or.inl ⟨unknotExteriorHomeomorph z, by simpa [left] using hz⟩
    · exact Or.inr ⟨z, hz⟩
  · intro x y
    change F.exteriorEmbedding (unknotExteriorHomeomorph.symm x) = F.solidTorusEmbedding y ↔ _
    rw [DehnFilling.exteriorEmbedding_eq_solidTorusEmbedding_iff]
    apply exists_congr
    intro u
    rw [and_comm,
      Homeomorph.symm_apply_eq, unknotExteriorHomeomorph_exteriorBoundaryInclusion,
      hg, Homeomorph.trans_apply]
    rw [show F.gluing = torusGluing p q s t hst from unknotLensSpaceDehnFilling_gluing hst hℓ]
    rfl

/-- The positive geometric numerator of the lens parameters. -/
def lensNumerator (bs : List ℕ) : ℕ := (endpointMatrix bs 1 0).toNat

private theorem endpointMatrix_num_pos {bs : List ℕ} (h : ∀ b ∈ bs, 2 ≤ b) :
    0 < endpointMatrix bs 1 0 :=
  (endpointMatrix_bottom_nonneg_lt h).1.trans_lt (endpointMatrix_bottom_nonneg_lt h).2

theorem lensNumerator_pos {bs : List ℕ} (h : ∀ b ∈ bs, 2 ≤ b) : 0 < lensNumerator bs := by
  unfold lensNumerator
  have hp := endpointMatrix_num_pos h
  omega

private theorem coe_lensNumerator {bs : List ℕ} (h : 0 < lensNumerator bs) :
    (lensNumerator bs : ℤ) = endpointMatrix bs 1 0 := by
  unfold lensNumerator at h ⊢
  exact Int.toNat_of_nonneg (by omega)

private theorem lensWeight_isUnit {bs : List ℕ} (h : 0 < lensNumerator bs) :
    IsUnit ((endpointMatrix bs 1 1 : ℤ) : ZMod (lensNumerator bs)) := by
  rw [ZMod.isUnit_intCast_iff_isCoprime]
  refine ⟨endpointMatrix bs 0 1, -endpointMatrix bs 0 0, ?_⟩
  rw [coe_lensNumerator h]
  linear_combination endpointMatrix_native_bezout bs

/-- The native diagonal action has weights 1 and q, where q is Orlik's positive denominator. -/
noncomputable def lensWeights {bs : List ℕ} (h : 0 < lensNumerator bs) :
    Fin 2 → (ZMod (lensNumerator bs))ˣ :=
  ![1, (lensWeight_isUnit h).unit]

/-- The boundary of a positive, genus-zero, arrow-free chain with Euler numbers
minus its digits is the native lens space with the Orlik parameters.
For digits at least two, the positivity hypothesis follows from
`lensNumerator_pos`. -/
noncomputable def boundaryHomeomorphLens {b : ℕ} {bs : List ℕ}
    (h : 0 < lensNumerator (b :: bs)) :
    letI : NeZero (lensNumerator (b :: bs)) := ⟨h.ne'⟩
    Boundary b bs ≃ₜ LensSpace (lensNumerator (b :: bs)) (lensWeights h) := by
  let L := b :: bs
  letI : NeZero (lensNumerator L) := ⟨h.ne'⟩
  have hb : endpointMatrix L 0 1 * (lensNumerator L : ℤ) +
      endpointMatrix L 0 0 * (-endpointMatrix L 1 1) = 1 := by
    rw [coe_lensNumerator h]
    exact endpointMatrix_native_bezout L
  have hw : ((lensWeights h) 1 : ZMod (lensNumerator L)) =
      -((-endpointMatrix L 1 1 : ℤ) : ZMod (lensNumerator L)) * (lensWeights h) 0 := by
    simp [L, lensWeights, IsUnit.unit_spec]
  refine boundaryHomeomorphLensOfTorusGluing L (lensNumerator L) (lensWeights h) hb hw ?_
  apply Homeomorph.ext
  intro x
  have he := congrArg (fun e : Torus ≃ₜ Torus => e x) (endpointUnit_symm_eq_torusGluing L)
  rw [Homeomorph.trans_apply, torusGluing_apply] at he ⊢
  rw [coe_lensNumerator (show 0 < lensNumerator L from h)]
  exact he

open ContinuousMap

/-- The first integral singular homology of the boundary has order equal to
the numerator of the negative continued fraction. -/
theorem card_homology_boundary {b : ℕ} {bs : List ℕ} (h : 0 < lensNumerator (b :: bs)) :
    Nat.card (((singularChains ℤ).obj (TopCat.of (Boundary b bs))).homology 1) =
      lensNumerator (b :: bs) := by
  let p := lensNumerator (b :: bs)
  let : NeZero p := ⟨h.ne'⟩
  let e := boundaryHomeomorphLens h
  obtain ⟨u⟩ := LensSpace.nonempty_linearEquiv_homology_one (lensWeights h)
  let eqv : ((singularChains ℤ).obj (TopCat.of (Boundary b bs))).homology 1 ≃
      ((singularChains ℤ).obj (TopCat.of (LensSpace p (lensWeights h)))).homology 1 :=
    ⟨singularHomologyMap ℤ 1 e.toContinuousMap, singularHomologyMap ℤ 1 e.symm.toContinuousMap,
      e.singularHomologyMap_symm_apply_apply, e.singularHomologyMap_apply_symm_apply⟩
  exact (Nat.card_congr (eqv.trans u.toEquiv)).trans (Nat.card_zmod _)

/-- Two vertices have the ordered Orlik parameters (b₁ b₂ − 1, b₂). -/
theorem lensNumerator_pair (b₁ b₂ : ℕ) :
    lensNumerator [b₁, b₂] = b₁ * b₂ - 1 := by
  have hp := congrArg Prod.fst (endpointMatrix_pair_bottom b₁ b₂)
  simp only at hp
  rw [lensNumerator, hp]
  omega

/-- The two-vertex boundary has the first singular homology order required
by the chain check. -/
theorem card_homology_boundary_pair {b₁ b₂ : ℕ} (h : 1 < b₁ * b₂) :
    Nat.card (((singularChains ℤ).obj (TopCat.of (Boundary b₁ [b₂]))).homology 1) =
      b₁ * b₂ - 1 := by
  have hp : 0 < lensNumerator [b₁, b₂] := by
    rw [lensNumerator_pair]
    omega
  rw [card_homology_boundary hp, lensNumerator_pair]

end TauCeti.StringPlumbing
