/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.ClosedAnnulus
public import TauCeti.LowDimTopology.Heegaard.DehnFilling.FirstHomology
public import TauCeti.LowDimTopology.Plumbing.String.Basic
public import TauCeti.LowDimTopology.Plumbing.String.EndpointMatrix
public import TauCeti.Topology.Circle.MatrixAction
public import TauCeti.Topology.Homeomorph.CompactQuotient

import Mathlib.Data.ZMod.Units
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Coprime
import TauCeti.Order.Interval.Set.Subdivision

/-!
# The boundary of a linear plumbing

For a nonempty genus-zero chain with positive edges, no arrows and weights given by
the negatives of digits at least two, the plumbed boundary is a lens space. We
construct the quotient of the surviving faces and compare its outer torus gluing
to the preferred framing of the unknot exterior.

## Main definitions

* `TauCeti.StringPlumbing.Boundary`: the boundary of the string, as the quotient of its
  surviving faces.
* `TauCeti.StringPlumbing.Boundary.leftSolidTorus`,
  `TauCeti.StringPlumbing.Boundary.annulus`,
  `TauCeti.StringPlumbing.Boundary.rightSolidTorus`: the inclusions of the three kinds of
  plumbing piece, with `TauCeti.StringPlumbing.Boundary.lift` the matching continuous descent
  principle.
* `TauCeti.StringPlumbing.boundaryHomeomorphLens`: the comparison with the lens space.

## Main results

* `TauCeti.StringPlumbing.boundaryHomeomorphLens`: the boundary is the lens space with the
  Orlik parameters, evaluated on each piece by
  `TauCeti.StringPlumbing.boundaryHomeomorphLens_leftSolidTorus`,
  `TauCeti.StringPlumbing.boundaryHomeomorphLens_annulus` and
  `TauCeti.StringPlumbing.boundaryHomeomorphLens_rightSolidTorus`.
* `TauCeti.StringPlumbing.nonempty_linearEquiv_homology_boundary`: the first integral singular
  homology of the boundary is cyclic of order the numerator, whence
  `TauCeti.StringPlumbing.card_homology_boundary`.

## Reference

P. Orlik, Seifert Manifolds, Lecture Notes in Mathematics 291, Springer, 1972,
sections 2.1–2.2, pp. 23–27, especially Lemma 1.
-/

public section

open Topology
open Matrix
open scoped Matrix
open scoped Pointwise

namespace TauCeti.StringPlumbing

/-- The torus coordinates used throughout: a point of the boundary torus of a solid torus is an
angle on the disk factor and an angle on the circle factor. -/
abbrev Torus := Circle × Circle

/-- The closed unit disk of the solid-torus model. -/
noncomputable abbrev Disc := Metric.closedBall (0 : ℂ) 1

/-! ### The endpoint transition as a torus homeomorphism -/

/-- The integral change of basis as a torus homeomorphism. Its inverse traverses
the chain from the right endpoint chart to the left one. -/
@[expose] def endpointUnit (bs : List ℕ) : GL (Fin 2) ℤ where
  val := endpointMatrix bs
  inv := reverseEndpointMatrix bs
  val_inv := mul_reverseEndpointMatrix bs
  inv_val := reverseEndpointMatrix_mul bs

@[simp]
theorem coe_endpointUnit (bs : List ℕ) :
    (endpointUnit bs : Matrix (Fin 2) (Fin 2) ℤ) = endpointMatrix bs := rfl

@[simp]
theorem coe_inv_endpointUnit (bs : List ℕ) :
    (((endpointUnit bs)⁻¹ : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) =
      reverseEndpointMatrix bs := rfl

/-- The positive plumbing edge exchanges the two chart factors. -/
@[expose] def swapUnit : GL (Fin 2) ℤ :=
  Matrix.GeneralLinearGroup.swap ℤ (0 : Fin 2) 1

@[simp]
theorem coe_swapUnit : (swapUnit : Matrix (Fin 2) (Fin 2) ℤ) = Matrix.swap ℤ (0 : Fin 2) 1 := rfl

theorem eulerMatrix_sq (b : ℕ) : eulerMatrix b * eulerMatrix b = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- The Euler transition at a vertex, as an element of `GL₂(ℤ)`. It is an involution. -/
@[expose] def eulerUnit (b : ℕ) : GL (Fin 2) ℤ where
  val := eulerMatrix b
  inv := eulerMatrix b
  val_inv := eulerMatrix_sq b
  inv_val := eulerMatrix_sq b

@[simp]
theorem coe_eulerUnit (b : ℕ) : (eulerUnit b : Matrix (Fin 2) (Fin 2) ℤ) = eulerMatrix b := rfl

/-- The Euler transition in the two disk chart coordinates, in base-first order. -/
@[simp]
theorem eulerUnit_torusHomeomorph_apply (b : ℕ) (x : Torus) :
    (eulerUnit b).torusHomeomorph x = (x.1⁻¹, x.1 ^ b * x.2) := by
  rw [Matrix.GeneralLinearGroup.torusHomeomorph_apply]
  simp

/-- The endpoint transition acts on the torus by the matrix. -/
theorem endpointUnit_torusHomeomorph_apply (bs : List ℕ) (x : Torus) :
    (endpointUnit bs).torusHomeomorph x =
      (x.1 ^ endpointMatrix bs 0 0 * x.2 ^ endpointMatrix bs 0 1,
        x.1 ^ endpointMatrix bs 1 0 * x.2 ^ endpointMatrix bs 1 1) :=
  Matrix.GeneralLinearGroup.torusHomeomorph_apply _ _

/-- The inverse endpoint transition acts on the torus by the reverse matrix. -/
theorem symm_endpointUnit_torusHomeomorph_apply (bs : List ℕ) (x : Torus) :
    (endpointUnit bs).torusHomeomorph.symm x =
      (x.1 ^ reverseEndpointMatrix bs 0 0 * x.2 ^ reverseEndpointMatrix bs 0 1,
        x.1 ^ reverseEndpointMatrix bs 1 0 * x.2 ^ reverseEndpointMatrix bs 1 1) := by
  rw [Matrix.GeneralLinearGroup.symm_torusHomeomorph,
    Matrix.GeneralLinearGroup.torusHomeomorph_apply, coe_inv_endpointUnit]

/-- The next step along the chain first changes Euler chart, then swaps the factors. -/
theorem endpointUnit_cons (b : ℕ) (bs : List ℕ) :
    endpointUnit (b :: bs) = endpointUnit bs * (swapUnit * eulerUnit b) := by
  apply Units.ext
  rfl

@[simp]
theorem endpointUnit_nil : endpointUnit [] = swapUnit := by
  apply Units.ext
  rfl

@[simp]
theorem endpointUnit_singleton (b : ℕ) : endpointUnit [b] = eulerUnit b := by
  apply Units.ext
  exact endpointMatrix_singleton b

/-- The native gluing uses the framing of the exterior. Exchanging those two
coordinates recovers the outer disk chart. -/
theorem endpointUnit_symm_eq_torusGluing (bs : List ℕ) :
    (endpointUnit bs).torusHomeomorph.symm =
      (torusGluing (endpointMatrix bs 1 0) (-endpointMatrix bs 1 1)
        (endpointMatrix bs 0 1) (endpointMatrix bs 0 0) (endpointMatrix_native_bezout bs)).trans
        (Homeomorph.prodComm Circle Circle) := by
  apply Homeomorph.ext
  intro x
  rw [symm_endpointUnit_torusHomeomorph_apply, Homeomorph.trans_apply, torusGluing_apply]
  simp

/-- The transport from the first incoming angle coordinates to the incoming
coordinates immediately after all the listed vertices. -/
def incomingUnit (bs : List ℕ) : GL (Fin 2) ℤ :=
  swapUnit * endpointUnit bs

@[simp]
theorem incomingUnit_nil : incomingUnit [] = 1 := by
  have hinv : swapUnit * swapUnit = swapUnit⁻¹ * swapUnit := by
    rw [show swapUnit⁻¹ = swapUnit from rfl]
  rw [incomingUnit, endpointUnit_nil, hinv, inv_mul_cancel]

theorem incomingUnit_cons (b : ℕ) (bs : List ℕ) :
    incomingUnit (b :: bs) = incomingUnit bs * (swapUnit * eulerUnit b) := by
  rw [incomingUnit, endpointUnit_cons, ← mul_assoc]
  rfl

/-- Concatenating two strings composes the endpoint transition of the second with the incoming
transport of the first. This is `TauCeti.StringPlumbing.endpointMatrix_append`, read in `GL₂(ℤ)`. -/
theorem endpointUnit_append (xs ys : List ℕ) :
    endpointUnit (xs ++ ys) = endpointUnit ys * incomingUnit xs := by
  apply Units.ext
  exact endpointMatrix_append xs ys

/-- Concatenating two strings composes their incoming transports. -/
theorem incomingUnit_append (xs ys : List ℕ) :
    incomingUnit (xs ++ ys) = incomingUnit ys * incomingUnit xs := by
  rw [incomingUnit, endpointUnit_append, ← mul_assoc]
  rfl

@[simp]
theorem incomingUnit_singleton (b : ℕ) : incomingUnit [b] = swapUnit * eulerUnit b := by
  rw [incomingUnit, endpointUnit_singleton]

/-! ### The closed pieces of the boundary -/

/-- Embed a marked torus cylinder as the corresponding closed radial shell in a
solid torus. The marking changes only the angles. -/
@[expose] noncomputable def markedCollar {a b : ℝ} (ha : 0 < a) (hb : b ≤ 1)
    (mark : Torus ≃ₜ Torus) (x : Torus × Set.Icc a b) : SolidTorus :=
  let angular := mark x.1
  let radial := (Complex.closedAnnulusHomeomorph ha).symm (angular.1, x.2)
  (⟨radial, by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (Complex.closedAnnulus.norm_coe_le radial).trans hb⟩, angular.2)

/-- The disk coordinate of a marked collar point is its radius times its marked angle. -/
@[simp] theorem coe_markedCollar_fst {a b : ℝ} (ha : 0 < a) (hb : b ≤ 1)
    (mark : Torus ≃ₜ Torus) (x : Torus × Set.Icc a b) :
    ((markedCollar ha hb mark x).1 : ℂ) = (x.2 : ℝ) • ((mark x.1).1 : ℂ) :=
  Complex.coe_closedAnnulusHomeomorph_symm_apply ha _

/-- The circle coordinate of a marked collar point is its marked circle angle. -/
@[simp] theorem markedCollar_snd {a b : ℝ} (ha : 0 < a) (hb : b ≤ 1)
    (mark : Torus ≃ₜ Torus) (x : Torus × Set.Icc a b) :
    (markedCollar ha hb mark x).2 = (mark x.1).2 := rfl

theorem continuous_markedCollar {a b : ℝ} (ha : 0 < a) (hb : b ≤ 1)
    (mark : Torus ≃ₜ Torus) : Continuous (markedCollar ha hb mark) := by
  have hm := mark.continuous.comp (continuous_fst :
    Continuous (Prod.fst : Torus × Set.Icc a b → Torus))
  have hr := (Complex.closedAnnulusHomeomorph ha).symm.continuous.comp
    (hm.fst.prodMk continuous_snd)
  exact ((continuous_subtypeVal.comp hr).subtype_mk _).prodMk hm.snd

@[simp] theorem norm_markedCollar {a b : ℝ} (ha : 0 < a) (hb : b ≤ 1)
    (mark : Torus ≃ₜ Torus) (x : Torus × Set.Icc a b) :
    ‖((markedCollar ha hb mark x).1 : ℂ)‖ = (x.2 : ℝ) := by
  rw [coe_markedCollar_fst, norm_smul, Circle.norm_coe, mul_one,
    Real.norm_of_nonneg (ha.le.trans x.2.property.1)]

theorem mem_range_markedCollar {a b : ℝ} (ha : 0 < a) (hb : b ≤ 1)
    (mark : Torus ≃ₜ Torus) (y : SolidTorus) :
    y ∈ Set.range (markedCollar ha hb mark) ↔ a ≤ ‖(y.1 : ℂ)‖ ∧ ‖(y.1 : ℂ)‖ ≤ b := by
  constructor
  · rintro ⟨x, rfl⟩
    simpa only [norm_markedCollar, Set.mem_Icc] using x.2.property
  · intro hy
    let radial : Complex.closedAnnulus a b := ⟨y.1, Complex.mem_closedAnnulus.mpr hy⟩
    let polar := Complex.closedAnnulusHomeomorph ha radial
    refine ⟨(mark.symm (polar.1, y.2), polar.2), Prod.ext (Subtype.ext ?_) ?_⟩
    · rw [coe_markedCollar_fst, mark.apply_symm_apply,
        ← Complex.coe_closedAnnulusHomeomorph_symm_apply ha (polar.1, polar.2)]
      exact congrArg Subtype.val ((Complex.closedAnnulusHomeomorph ha).symm_apply_apply radial)
    · rw [markedCollar_snd, mark.apply_symm_apply]

/-- Two marked collar coordinates describe the same point exactly when they have
equal radii and agree after applying their angular markings. -/
theorem markedCollar_eq_iff {a b c d : ℝ}
    (ha : 0 < a) (hb : b ≤ 1) (hc : 0 < c) (hd : d ≤ 1)
    (leftMark rightMark : Torus ≃ₜ Torus)
    (x : Torus × Set.Icc a b) (y : Torus × Set.Icc c d) :
    markedCollar ha hb leftMark x = markedCollar hc hd rightMark y ↔
      (x.2 : ℝ) = (y.2 : ℝ) ∧ leftMark x.1 = rightMark y.1 := by
  constructor
  · intro h
    have hr : (x.2 : ℝ) = (y.2 : ℝ) := by
      simpa only [norm_markedCollar] using congrArg (fun p : SolidTorus => ‖(p.1 : ℂ)‖) h
    have hz : ((markedCollar ha hb leftMark x).1 : ℂ) =
        ((markedCollar hc hd rightMark y).1 : ℂ) :=
      congrArg (fun p : SolidTorus => (p.1 : ℂ)) h
    rw [coe_markedCollar_fst, coe_markedCollar_fst, ← hr] at hz
    have hpos := ha.trans_le x.2.property.1
    exact ⟨hr, Prod.ext (Subtype.ext ((smul_right_inj hpos.ne').mp hz))
      (congrArg (fun p : SolidTorus => p.2) h)⟩
  · rintro ⟨hr, hm⟩
    refine Prod.ext (Subtype.ext ?_) (congrArg (fun p : Torus => p.2) hm)
    rw [coe_markedCollar_fst, coe_markedCollar_fst, hr, hm]

theorem injective_markedCollar {a b : ℝ} (ha : 0 < a) (hb : b ≤ 1)
    (mark : Torus ≃ₜ Torus) : Function.Injective (markedCollar ha hb mark) := by
  intro x y h
  obtain ⟨hr, hm⟩ := (markedCollar_eq_iff ha hb ha hb mark mark x y).mp h
  exact Prod.ext (mark.injective hm) (Subtype.ext hr)

/-- Rescale the disk of the left endpoint into the core of the left solid torus. -/
@[expose] noncomputable def scaledCore (a : ℝ) (ha : 0 < a) (ha₁ : a ≤ 1) :
    SolidTorus → SolidTorus :=
  fun x => (⟨a • (x.1 : ℂ), by
    have hx := x.1.property
    rw [Metric.mem_closedBall, dist_zero_right] at hx ⊢
    rw [norm_smul, Real.norm_of_nonneg ha.le]
    exact (mul_le_mul_of_nonneg_left hx ha.le).trans (by simpa using ha₁)⟩, x.2)

/-- The disk coordinate of a rescaled core point is the rescaled disk coordinate. -/
@[simp] theorem coe_scaledCore_fst (a : ℝ) (ha : 0 < a) (ha₁ : a ≤ 1) (x : SolidTorus) :
    ((scaledCore a ha ha₁ x).1 : ℂ) = a • (x.1 : ℂ) := rfl

/-- Rescaling the core does not move the circle coordinate. -/
@[simp] theorem scaledCore_snd (a : ℝ) (ha : 0 < a) (ha₁ : a ≤ 1) (x : SolidTorus) :
    (scaledCore a ha ha₁ x).2 = x.2 := rfl

theorem continuous_scaledCore (a : ℝ) (ha : 0 < a) (ha₁ : a ≤ 1) :
    Continuous (scaledCore a ha ha₁) := by
  have h : Continuous (fun x : SolidTorus => a • (x.1 : ℂ)) := by
    fun_prop
  exact (h.subtype_mk _).prodMk continuous_snd

theorem mem_range_scaledCore (a : ℝ) (ha : 0 < a) (ha₁ : a ≤ 1)
    (y : SolidTorus) : y ∈ Set.range (scaledCore a ha ha₁) ↔ ‖(y.1 : ℂ)‖ ≤ a := by
  constructor
  · rintro ⟨x, rfl⟩
    have hx := x.1.property
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    rw [coe_scaledCore_fst, norm_smul, Real.norm_of_nonneg ha.le]
    simpa only [mul_one] using (mul_le_mul_of_nonneg_left hx ha.le)
  · intro hy
    -- The disk of radius `a` is `a • Disc`, so `y.1` is `a • z` for a point `z` of the disk.
    have hmem : (y.1 : ℂ) ∈ a • Metric.closedBall (0 : ℂ) 1 := by
      rw [smul_unitClosedBall_of_nonneg ha.le, Metric.mem_closedBall, dist_zero_right]
      exact hy
    rw [Set.mem_smul_set] at hmem
    obtain ⟨w, hw, hwy⟩ := hmem
    refine ⟨(⟨w, hw⟩, y.2), Prod.ext (Subtype.ext ?_) rfl⟩
    rw [coe_scaledCore_fst]
    exact hwy

theorem injective_scaledCore (a : ℝ) (ha : 0 < a) (ha₁ : a ≤ 1) :
    Function.Injective (scaledCore a ha ha₁) := by
  intro x y h
  have hz : ((scaledCore a ha ha₁ x).1 : ℂ) = ((scaledCore a ha ha₁ y).1 : ℂ) :=
    congrArg (fun p : SolidTorus => (p.1 : ℂ)) h
  have hsnd : (scaledCore a ha ha₁ x).2 = (scaledCore a ha ha₁ y).2 :=
    congrArg (fun p : SolidTorus => p.2) h
  rw [coe_scaledCore_fst, coe_scaledCore_fst] at hz
  rw [scaledCore_snd, scaledCore_snd] at hsnd
  exact Prod.ext (Subtype.ext ((smul_right_inj ha.ne').mp hz)) hsnd

/-! ### The gluing of the left pieces -/

/-- The pieces of the boundary to the left of the final solid torus: the core solid torus of the
left endpoint, and the marked closed shells of the intermediate annuli. -/
abbrev LeftPieces (r : ℕ → ℝ) (n : ℕ) :=
  (SolidTorus) ⊕ (Σ i : Fin n, Torus × Set.Icc (r i) (r (i + 1)))

/-- The identifications before adding the right endpoint. The marking
relates angles on the two copies of each shared boundary. -/
inductive LeftGlue {r : ℕ → ℝ} {n : ℕ} (mark : Fin n → Torus ≃ₜ Torus) :
    LeftPieces r n → LeftPieces r n → Prop
  | core (x : SolidTorus) (y : Σ i : Fin n, Torus × Set.Icc (r i) (r (i + 1)))
      (hi : y.1.val = 0) (hr : (y.2.2 : ℝ) = r 0)
      (hz : (x.1 : ℂ) = ((mark y.1 y.2.1).1 : ℂ)) (hf : x.2 = (mark y.1 y.2.1).2) :
      LeftGlue mark (.inl x) (.inr y)
  | shell (x y : Σ i : Fin n, Torus × Set.Icc (r i) (r (i + 1)))
      (hi : y.1.val = x.1.val + 1) (hx : (x.2.2 : ℝ) = r y.1)
      (hy : (y.2.2 : ℝ) = r y.1) (hm : mark x.1 x.2.1 = mark y.1 y.2.1) :
      LeftGlue mark (.inr x) (.inr y)

/-- The realization of the left pieces inside the left solid torus. -/
@[expose] noncomputable def realizeLeft {r : ℕ → ℝ} {n : ℕ} (hmono : StrictMono r)
    (hzero : 0 < r 0) (hone : r n = 1) (mark : Fin n → Torus ≃ₜ Torus) :
    LeftPieces r n → SolidTorus
  | .inl x =>
    scaledCore (r 0) hzero (hone ▸ hmono.monotone (Nat.zero_le n)) x
  | .inr ⟨i, x⟩ =>
    markedCollar (hzero.trans_le (hmono.monotone (Nat.zero_le i.val)))
      (hone ▸ hmono.monotone (Nat.succ_le_of_lt i.isLt)) (mark i) x

@[simp] theorem realizeLeft_inl {r : ℕ → ℝ} {n : ℕ} (hmono : StrictMono r)
    (hzero : 0 < r 0) (hone : r n = 1) (mark : Fin n → Torus ≃ₜ Torus) (x : SolidTorus) :
    realizeLeft hmono hzero hone mark (.inl x) =
      scaledCore (r 0) hzero (hone ▸ hmono.monotone (Nat.zero_le n)) x := rfl

@[simp] theorem realizeLeft_inr {r : ℕ → ℝ} {n : ℕ} (hmono : StrictMono r)
    (hzero : 0 < r 0) (hone : r n = 1) (mark : Fin n → Torus ≃ₜ Torus) (i : Fin n)
    (x : Torus × Set.Icc (r i) (r (i + 1))) :
    realizeLeft hmono hzero hone mark (.inr ⟨i, x⟩) =
      markedCollar (hzero.trans_le (hmono.monotone (Nat.zero_le i.val)))
        (hone ▸ hmono.monotone (Nat.succ_le_of_lt i.isLt)) (mark i) x := rfl

theorem continuous_realizeLeft {r : ℕ → ℝ} {n : ℕ} (hmono : StrictMono r)
    (hzero : 0 < r 0) (hone : r n = 1) (mark : Fin n → Torus ≃ₜ Torus) :
    Continuous (realizeLeft hmono hzero hone mark) := by
  apply continuous_sum_dom.mpr
  refine ⟨continuous_scaledCore (r 0) hzero
    (hone ▸ hmono.monotone (Nat.zero_le n)), ?_⟩
  exact continuous_sigma_iff.mpr (fun i => continuous_markedCollar
    (hzero.trans_le (hmono.monotone (Nat.zero_le i.val)))
    (hone ▸ hmono.monotone (Nat.succ_le_of_lt i.isLt)) (mark i))

theorem surjective_realizeLeft {r : ℕ → ℝ} {n : ℕ} (hmono : StrictMono r)
    (hzero : 0 < r 0) (hone : r n = 1) (mark : Fin n → Torus ≃ₜ Torus) :
    Function.Surjective (realizeLeft hmono hzero hone mark) := by
  intro y
  have hy := y.1.property
  rw [Metric.mem_closedBall, dist_zero_right] at hy
  rcases TauCeti.le_zero_or_exists_lt_mem_Icc (τ := r) (hy.trans_eq hone.symm) with hc | ⟨i, hi, hs⟩
  · obtain ⟨x, hx⟩ := (mem_range_scaledCore (r 0) hzero
      (hone ▸ hmono.monotone (Nat.zero_le n)) y).mpr hc
    exact ⟨.inl x, hx⟩
  · let j : Fin n := ⟨i, hi⟩
    obtain ⟨x, hx⟩ := (mem_range_markedCollar
      (hzero.trans_le (hmono.monotone (Nat.zero_le i)))
      (hone ▸ hmono.monotone (Nat.succ_le_of_lt hi)) (mark j) y).mpr ⟨hs.1, hs.2⟩
    exact ⟨.inr ⟨j, x⟩, hx⟩

theorem realizeLeft_eq_of_glue {r : ℕ → ℝ} {n : ℕ} (hmono : StrictMono r)
    (hzero : 0 < r 0) (hone : r n = 1) (mark : Fin n → Torus ≃ₜ Torus)
    (x y : LeftPieces r n) (h : LeftGlue mark x y) :
    realizeLeft hmono hzero hone mark x = realizeLeft hmono hzero hone mark y := by
  cases h with
  | core u v _ hr hz hf =>
    obtain ⟨i, v⟩ := v
    refine Prod.ext (Subtype.ext ?_) hf
    rw [realizeLeft_inl, realizeLeft_inr, coe_scaledCore_fst, coe_markedCollar_fst, hr, hz]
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
    simpa only [realizeLeft_inr, norm_markedCollar] using hle
  obtain ⟨hi, hr⟩ := hmono.eq_zero_and_eq_of_le_of_mem_Icc hrad y.2.property
  have hz : ((realizeLeft hmono hzero hone mark (.inl x)).1 : ℂ) =
      ((realizeLeft hmono hzero hone mark (.inr ⟨i, y⟩)).1 : ℂ) :=
    congrArg (fun p : SolidTorus => (p.1 : ℂ)) h
  rw [realizeLeft_inl, realizeLeft_inr, coe_scaledCore_fst, coe_markedCollar_fst, hr] at hz
  exact .core x ⟨i, y⟩ hi hr ((smul_right_inj hzero.ne').mp hz)
    (congrArg (fun p : SolidTorus => p.2) h)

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
  obtain ⟨hi, hx⟩ := hmono.eq_succ_and_eq_of_mem_Icc hij x.2.property
    (hr.symm ▸ y.2.property)
  exact .shell ⟨i, x⟩ ⟨j, y⟩ hi hx (hr.symm.trans hx) hm

theorem glue_of_realizeLeft_eq {r : ℕ → ℝ} {n : ℕ} (hmono : StrictMono r)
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

/-- The left pieces that reach the outer boundary torus, at the angle `u`. -/
inductive OuterLeft {r : ℕ → ℝ} {n : ℕ} (mark : Fin n → Torus ≃ₜ Torus)
    (u : Torus) : LeftPieces r n → Prop
  | core (hn : n = 0) : OuterLeft mark u (.inl (SolidTorus.boundaryInclusion u))
  | shell (x : Σ i : Fin n, Torus × Set.Icc (r i) (r (i + 1)))
      (hi : x.1.val + 1 = n) (hr : (x.2.2 : ℝ) = 1) (hm : mark x.1 x.2.1 = u) :
      OuterLeft mark u (.inr x)

theorem realizeLeft_outer_iff {r : ℕ → ℝ} {n : ℕ} (hmono : StrictMono r)
    (hzero : 0 < r 0) (hone : r n = 1) (mark : Fin n → Torus ≃ₜ Torus)
    (u : Torus) (x : LeftPieces r n) :
    realizeLeft hmono hzero hone mark x = SolidTorus.boundaryInclusion u ↔ OuterLeft mark u x := by
  have hn : ‖((SolidTorus.boundaryInclusion u).1 : ℂ)‖ = 1 := by simp
  have hs (h : r 0 = 1) (v : SolidTorus) :
      scaledCore (r 0) hzero (hone ▸ hmono.monotone (Nat.zero_le n)) v = v := by
    refine Prod.ext (Subtype.ext ?_) rfl
    rw [coe_scaledCore_fst, h, one_smul]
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
  · constructor
    · intro h
      have hr : ‖((realizeLeft hmono hzero hone mark (.inr ⟨i, x⟩)).1 : ℂ)‖ =
          ‖((SolidTorus.boundaryInclusion u).1 : ℂ)‖ :=
        congrArg (fun p : SolidTorus => ‖(p.1 : ℂ)‖) h
      have hr' : (x.2 : ℝ) = 1 := by
        simpa only [realizeLeft_inr, norm_markedCollar, hn] using hr
      have hle : r n ≤ r (i + 1) := (hone.trans hr'.symm).le.trans x.2.property.2
      have hi : i.val + 1 = n :=
        le_antisymm (Nat.succ_le_of_lt i.isLt) (hmono.le_iff_le.mp hle)
      refine .shell ⟨i, x⟩ hi hr' (Prod.ext (Subtype.ext ?_) ?_)
      · have hz := congrArg (fun p : SolidTorus => (p.1 : ℂ)) h
        rw [SolidTorus.coe_boundaryInclusion_fst, realizeLeft_inr, coe_markedCollar_fst, hr',
          one_smul] at hz
        exact hz
      · simpa only [SolidTorus.boundaryInclusion_snd, realizeLeft_inr, markedCollar_snd] using
          congrArg (fun p : SolidTorus => p.2) h
    · intro h
      cases h with
      | shell _ _ hr hm =>
        refine Prod.ext (Subtype.ext ?_) ?_
        · rw [SolidTorus.coe_boundaryInclusion_fst, realizeLeft_inr, coe_markedCollar_fst, hr,
            one_smul, hm]
        · simpa only [SolidTorus.boundaryInclusion_snd, realizeLeft_inr, markedCollar_snd] using
            congrArg (fun p : Torus => p.2) hm

/-- All the surviving faces of the plumbing: the left pieces and the solid torus of the right
endpoint. -/
abbrev BoundaryPieces (r : ℕ → ℝ) (n : ℕ) :=
  LeftPieces r n ⊕ (SolidTorus)

/-- The plumbing relation on all surviving faces. At the right end the filling-coordinate
angle is carried back to the left reference angles by the accumulated transition. -/
inductive BoundaryGlue {r : ℕ → ℝ} {n : ℕ} (mark : Fin n → Torus ≃ₜ Torus)
    (rightToLeft : Torus ≃ₜ Torus) : BoundaryPieces r n → BoundaryPieces r n → Prop
  | left (x y : LeftPieces r n) (h : LeftGlue mark x y) :
      BoundaryGlue mark rightToLeft (.inl x) (.inl y)
  | right (x : LeftPieces r n) (u : Torus) (h : OuterLeft mark (rightToLeft u) x) :
      BoundaryGlue mark rightToLeft (.inl x) (.inr (SolidTorus.boundaryInclusion u))

theorem boundaryGlue_of_leftEqv {r : ℕ → ℝ} {n : ℕ}
    (mark : Fin n → Torus ≃ₜ Torus) (g : Torus ≃ₜ Torus) {x y : LeftPieces r n}
    (h : Relation.EqvGen (LeftGlue mark) x y) :
    Relation.EqvGen (BoundaryGlue mark g) (.inl x) (.inl y) := by
  induction h with
  | rel x y h => exact .rel _ _ (.left x y h)
  | refl x => exact .refl _
  | symm _ _ _ h => exact .symm _ _ h
  | trans _ _ _ _ _ h₁ h₂ => exact .trans _ _ _ h₁ h₂

/-- The realization of all the surviving faces inside a space split into two solid pieces. -/
@[expose] noncomputable def realizeBoundary {r : ℕ → ℝ} {n : ℕ} (hmono : StrictMono r)
    (hzero : 0 < r 0) (hone : r n = 1) (mark : Fin n → Torus ≃ₜ Torus)
    {Y : Type*} [TopologicalSpace Y] (left right : SolidTorus → Y) :
    BoundaryPieces r n → Y :=
  Sum.elim (left ∘ realizeLeft hmono hzero hone mark) right

/-- Attach the right solid torus to the actual finite face quotient. The hypothesis
on intersection identifies precisely the two boundary points in the two-torus model. -/
@[expose] noncomputable def boundaryHomeomorphOfSplitting {r : ℕ → ℝ} {n : ℕ}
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
  have hcontinuous : Continuous (realizeBoundary hmono hzero hone mark left right) :=
    continuous_sum_dom.mpr ⟨hleft.comp (continuous_realizeLeft hmono hzero hone mark), hright⟩
  have hsurjective : Function.Surjective (realizeBoundary hmono hzero hone mark left right) := by
    intro y
    rcases hcover y with ⟨x, hx⟩ | ⟨x, hx⟩
    · obtain ⟨u, hu⟩ := surjective_realizeLeft hmono hzero hone mark x
      exact ⟨.inl u, (congrArg left hu).trans hx⟩
    · exact ⟨.inr x, hx⟩
  have hidentifies (x y : BoundaryPieces r n) (h : BoundaryGlue mark g x y) :
      realizeBoundary hmono hzero hone mark left right x =
        realizeBoundary hmono hzero hone mark left right y := by
    cases h with
    | left x y h => exact congrArg left (realizeLeft_eq_of_glue hmono hzero hone mark x y h)
    | right x u h =>
      exact (hintersection _ _).mpr
        ⟨u, (realizeLeft_outer_iff hmono hzero hone mark (g u) x).mpr h, rfl⟩
  have hcross (x : LeftPieces r n) (y : SolidTorus)
      (h : realizeBoundary hmono hzero hone mark left right (.inl x) =
        realizeBoundary hmono hzero hone mark left right (.inr y)) :
      BoundaryGlue mark g (.inl x) (.inr y) := by
    obtain ⟨u, hx, rfl⟩ := (hintersection _ _).mp h
    exact .right x u ((realizeLeft_outer_iff hmono hzero hone mark (g u) x).mp hx)
  have hfibres (x y : BoundaryPieces r n)
      (h : realizeBoundary hmono hzero hone mark left right x =
        realizeBoundary hmono hzero hone mark left right y) :
      Relation.EqvGen (BoundaryGlue mark g) x y := by
    rcases x with x | x <;> rcases y with y | y
    · exact boundaryGlue_of_leftEqv mark g
        (glue_of_realizeLeft_eq hmono hzero hone mark x y (ileft h))
    · exact .rel _ _ (hcross x y h)
    · exact .symm _ _ (.rel _ _ (hcross y x h.symm))
    · have he : x = y := iright h
      cases he
      exact .refl _
  exact TauCeti.quotHomeomorphOfEqvGen (BoundaryGlue mark g)
    (realizeBoundary hmono hzero hone mark left right)
    hcontinuous hsurjective hidentifies hfibres

@[simp]
theorem boundaryHomeomorphOfSplitting_mk {r : ℕ → ℝ} {n : ℕ}
    (hmono : StrictMono r) (hzero : 0 < r 0) (hone : r n = 1)
    (mark : Fin n → Torus ≃ₜ Torus) (g : Torus ≃ₜ Torus)
    {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    {left right : SolidTorus → Y}
    (hleft : Continuous left) (hright : Continuous right)
    (ileft : Function.Injective left) (iright : Function.Injective right)
    (hcover : ∀ y, y ∈ Set.range left ∪ Set.range right)
    (hintersection : ∀ x y, left x = right y ↔
      ∃ u : Torus, x = SolidTorus.boundaryInclusion (g u) ∧ y = SolidTorus.boundaryInclusion u)
    (x : BoundaryPieces r n) :
    boundaryHomeomorphOfSplitting hmono hzero hone mark g left right hleft hright ileft iright
        hcover hintersection (Quot.mk _ x) =
      realizeBoundary hmono hzero hone mark left right x := rfl

/-! ### The markings of a string -/

/-- The mark of each intermediate annulus uses the inverse of the positive
edge transition for each preceding vertex. -/
noncomputable def stringMark (bs : List ℕ) (i : Fin (bs.length - 2)) : Torus ≃ₜ Torus :=
  (incomingUnit (bs.take (i.val + 1))).torusHomeomorph.symm

theorem incomingUnit_take_succ (bs : List ℕ) (i : ℕ) (hi : i < bs.length) :
    incomingUnit (bs.take (i + 1)) =
      (swapUnit * eulerUnit bs[i]) * incomingUnit (bs.take i) := by
  rw [List.take_succ_eq_append_getElem hi, incomingUnit_append, incomingUnit_singleton]

/-- The adjacent shell markings compare by the actual Euler transition followed
by the positive plumbing factor swap. -/
theorem stringMark_step (bs : List ℕ) {i j : Fin (bs.length - 2)}
    (hij : j.val = i.val + 1) :
    (stringMark bs i).trans (stringMark bs j).symm =
      (swapUnit * eulerUnit (bs[j.val]'(by have := j.isLt; omega))).torusHomeomorph := by
  unfold stringMark
  rw [Homeomorph.symm_symm, ← hij, incomingUnit_take_succ bs j.val (by have := j.isLt; omega),
    Matrix.GeneralLinearGroup.torusHomeomorph_mul]
  apply Homeomorph.ext
  intro x
  simp only [Homeomorph.trans_apply, Homeomorph.apply_symm_apply]

/-- The relative clutching of the disk fibres for Euler number e. In the
native solid-torus coordinates the fibre disk precedes the base circle. -/
noncomputable def eulerClutching (e : ℤ) : SolidTorus ≃ₜ SolidTorus :=
  (SolidTorus.twist (-e)).trans
    (Homeomorph.prodCongr (Homeomorph.refl _) (Homeomorph.inv Circle))

/-- The signed framing of the landed string plumbing recovers the Euler
matrix on the base-first corner coordinates. -/
theorem eulerClutching_on_corner (bs : List ℕ) (i : Fin bs.length) (x : Torus) :
    eulerClutching ((stringPlumbing bs).weight i) (SolidTorus.boundaryInclusion x.swap) =
      SolidTorus.boundaryInclusion (((eulerUnit bs[i]).torusHomeomorph x).swap) := by
  rw [stringPlumbing_weight, eulerUnit_torusHomeomorph_apply]
  refine Prod.ext (Subtype.ext ?_) ?_
  · simp [eulerClutching, Circle.coe_mul, mul_comm]
  · simp [eulerClutching]

/-- The two disk charts at a plumbing corner. -/
noncomputable def diskCorner (x : Torus) : Disc × Disc :=
  (⟨x.1, by simp [Metric.mem_closedBall, dist_zero_right]⟩,
    ⟨x.2, by simp [Metric.mem_closedBall, dist_zero_right]⟩)

/-- Positive plumbing interchanges the disk factors of the two incident charts.
On their common corner this is the factor-swap matrix acting on the angles. -/
theorem positivePlumbing_on_corner (x : Torus) :
    Homeomorph.prodComm Disc Disc (diskCorner x) = diskCorner (swapUnit.torusHomeomorph x) := by
  rw [swapUnit, Matrix.GeneralLinearGroup.torusHomeomorph_swap]
  rfl

/-- Remove an initial segment from the outer-chart transition by comparing with its
incoming marking. Taking a two-vertex suffix gives the final annulus-to-end seam. -/
theorem endpointUnit_after_prefix (xs ys : List ℕ) :
    (incomingUnit xs).torusHomeomorph.symm.trans (endpointUnit (xs ++ ys)).torusHomeomorph =
      (endpointUnit ys).torusHomeomorph := by
  rw [endpointUnit_append, Matrix.GeneralLinearGroup.torusHomeomorph_mul]
  apply Homeomorph.ext
  intro x
  simp only [Homeomorph.trans_apply, Homeomorph.apply_symm_apply]

/-- The first shell marking is the first Euler transition followed by the plumbing swap. -/
theorem stringMark_first (bs : List ℕ) (i : Fin (bs.length - 2)) (hi : i.val = 0) :
    (stringMark bs i).symm =
      (swapUnit * eulerUnit (bs[0]'(by have := i.isLt; omega))).torusHomeomorph := by
  rw [stringMark, Homeomorph.symm_symm, hi, ← Nat.zero_add 1,
    incomingUnit_take_succ bs 0 (by have := i.isLt; omega)]
  simp

theorem endpointUnit_pair (b c : ℕ) :
    endpointUnit [b, c] = eulerUnit c * (swapUnit * eulerUnit b) := by
  rw [endpointUnit_cons, endpointUnit_singleton]

/-- In the last annular chart the endpoint transition is the two-vertex
product for that annulus and the right endpoint. -/
theorem stringMark_last (xs : List ℕ) (b c : ℕ)
    (i : Fin ((xs ++ [b, c]).length - 2)) (hi : i.val + 1 = xs.length) :
    (stringMark (xs ++ [b, c]) i).trans
        (endpointUnit (xs ++ [b, c])).torusHomeomorph =
      (eulerUnit c * (swapUnit * eulerUnit b)).torusHomeomorph := by
  have ht : (xs ++ [b, c]).take xs.length = xs := by simp
  rw [stringMark, hi, ht, endpointUnit_after_prefix, endpointUnit_pair]

/-- The radii of the closed shells of the intermediate annuli, from `0` to `1`. -/
noncomputable def stringRadii (bs : List ℕ) (i : ℕ) : ℝ :=
  ((i : ℝ) + 1) / ((bs.length - 2 : ℕ) + 1)

theorem strictMono_stringRadii (bs : List ℕ) : StrictMono (stringRadii bs) := by
  intro a b h
  have den : (0 : ℝ) < ((bs.length - 2 : ℕ) : ℝ) + 1 := by positivity
  rw [stringRadii, stringRadii, div_lt_div_iff_of_pos_right den]
  have hreal : (a : ℝ) < (b : ℝ) := by exact_mod_cast h
  linarith

theorem stringRadii_zero_pos (bs : List ℕ) : 0 < stringRadii bs 0 := by
  unfold stringRadii
  positivity

theorem stringRadii_last (bs : List ℕ) : stringRadii bs (bs.length - 2) = 1 := by
  unfold stringRadii
  exact div_self (by positivity)

/-! ### The boundary space -/

/-- The gluing relation realizing the boundary of the string `bs`. -/
abbrev StringGlue (bs : List ℕ) :
    BoundaryPieces (stringRadii bs) (bs.length - 2) →
      BoundaryPieces (stringRadii bs) (bs.length - 2) → Prop :=
  BoundaryGlue (r := stringRadii bs) (stringMark bs) (endpointUnit bs).torusHomeomorph.symm

@[expose] noncomputable def boundaryPiecesModel (bs : List ℕ) : TopCat :=
  TopCat.of (Quot (StringGlue bs))

/-- The boundary of the positive, genus-zero, arrow-free plumbing string.

Use the two disk charts of each base sphere. A chart away from an incident
plumbing disk leaves the solid torus over the unremoved disk. At an interior
vertex the two incident disks leave a closed annulus in the base, whose
remaining fibre boundary is a circle. On its two ends the marking relates
the angular coordinates by Euler clutching and the positive factor swap.
The quotient sews these remaining faces along their specified boundary tori.
A one-vertex string uses the two solid faces of that vertex and its Euler
transition; a two-vertex string has just the two outer solid tori. -/
@[expose] noncomputable def boundarySpace (b : ℕ) (bs : List ℕ) : TopCat :=
  boundaryPiecesModel (b :: bs)

/-- The underlying space of the boundary of the nonempty string with first digit b. -/
abbrev Boundary (b : ℕ) (bs : List ℕ) : Type := boundarySpace b bs

namespace Boundary

variable {b : ℕ} {bs : List ℕ}

/-- The radial chart of the `i`-th intermediate annulus of the string `b :: bs`. -/
abbrev Chart (b : ℕ) (bs : List ℕ) (i : Fin ((b :: bs).length - 2)) : Type :=
  Torus × Set.Icc (stringRadii (b :: bs) i) (stringRadii (b :: bs) (i + 1))

/-- The solid torus of the left endpoint, included in the boundary. -/
@[expose] def leftSolidTorus (x : SolidTorus) : Boundary b bs :=
  Quot.mk (StringGlue (b :: bs)) (.inl (.inl x))

/-- The `i`-th intermediate annulus piece, included in the boundary. -/
@[expose] def annulus (i : Fin ((b :: bs).length - 2)) (x : Chart b bs i) : Boundary b bs :=
  Quot.mk (StringGlue (b :: bs)) (.inl (.inr ⟨i, x⟩))

/-- The solid torus of the right endpoint, included in the boundary. -/
@[expose] def rightSolidTorus (x : SolidTorus) : Boundary b bs :=
  Quot.mk (StringGlue (b :: bs)) (.inr x)

theorem continuous_leftSolidTorus :
    Continuous (leftSolidTorus : SolidTorus → Boundary b bs) :=
  continuous_quot_mk.comp (continuous_inl.comp continuous_inl)

theorem continuous_annulus (i : Fin ((b :: bs).length - 2)) :
    Continuous (annulus (b := b) (bs := bs) i) :=
  continuous_quot_mk.comp (continuous_inl.comp (continuous_inr.comp continuous_sigmaMk))

theorem continuous_rightSolidTorus :
    Continuous (rightSolidTorus : SolidTorus → Boundary b bs) :=
  continuous_quot_mk.comp continuous_inr

/-- **Coverage.** Every point of the boundary lies on one of the three kinds of piece. -/
theorem exists_eq (p : Boundary b bs) :
    (∃ x, leftSolidTorus x = p) ∨ (∃ i x, annulus (b := b) (bs := bs) i x = p) ∨
      (∃ x, rightSolidTorus x = p) := by
  refine Quot.inductionOn p fun x ↦ ?_
  rcases x with (y | ⟨i, y⟩) | y
  · exact Or.inl ⟨y, rfl⟩
  · exact Or.inr (Or.inl ⟨i, y, rfl⟩)
  · exact Or.inr (Or.inr ⟨y, rfl⟩)

/-- **Seam at the left core.** The left solid torus meets the first annulus along the inner
boundary of that annulus. -/
theorem leftSolidTorus_eq_annulus (x : SolidTorus) (i : Fin ((b :: bs).length - 2))
    (y : Chart b bs i) (hi : i.val = 0) (hr : (y.2 : ℝ) = stringRadii (b :: bs) 0)
    (hz : (x.1 : ℂ) = ((stringMark (b :: bs) i y.1).1 : ℂ))
    (hf : x.2 = (stringMark (b :: bs) i y.1).2) :
    leftSolidTorus (b := b) (bs := bs) x = annulus i y :=
  Quot.sound (.left _ _ (.core x ⟨i, y⟩ hi hr hz hf))

/-- **Seam between consecutive annuli.** Consecutive annuli meet along their common boundary
torus, after the two markings are compared. -/
theorem annulus_eq_annulus {i j : Fin ((b :: bs).length - 2)} (x : Chart b bs i)
    (y : Chart b bs j) (hij : j.val = i.val + 1)
    (hx : (x.2 : ℝ) = stringRadii (b :: bs) j) (hy : (y.2 : ℝ) = stringRadii (b :: bs) j)
    (hm : stringMark (b :: bs) i x.1 = stringMark (b :: bs) j y.1) :
    annulus (b := b) (bs := bs) i x = annulus j y :=
  Quot.sound (.left _ _ (.shell ⟨i, x⟩ ⟨j, y⟩ hij hx hy hm))

/-- **Seam at the right endpoint, one vertex.** With no intermediate annulus the two solid tori
meet along their boundary tori, compared by the endpoint transition. -/
theorem leftSolidTorus_eq_rightSolidTorus (u : Torus) (hn : (b :: bs).length - 2 = 0) :
    leftSolidTorus (b := b) (bs := bs) (SolidTorus.boundaryInclusion
        ((endpointUnit (b :: bs)).torusHomeomorph.symm u)) =
      rightSolidTorus (SolidTorus.boundaryInclusion u) :=
  Quot.sound (.right _ u (.core hn))

/-- **Seam at the right endpoint, last annulus.** The outer boundary of the last annulus is the
boundary torus of the right solid torus, compared by the endpoint transition. -/
theorem annulus_eq_rightSolidTorus (u : Torus) (i : Fin ((b :: bs).length - 2))
    (x : Chart b bs i) (hi : i.val + 1 = (b :: bs).length - 2) (hr : (x.2 : ℝ) = 1)
    (hm : stringMark (b :: bs) i x.1 =
      (endpointUnit (b :: bs)).torusHomeomorph.symm u) :
    annulus (b := b) (bs := bs) i x = rightSolidTorus (SolidTorus.boundaryInclusion u) :=
  Quot.sound (.right _ u (.shell ⟨i, x⟩ hi hr hm))

section Lift

variable {Y : Type*} [TopologicalSpace Y]
  (fl : SolidTorus → Y) (fa : (i : Fin ((b :: bs).length - 2)) → Chart b bs i → Y)
  (fr : SolidTorus → Y)
  (hl : Continuous fl) (ha : Continuous fun p : Σ i, Chart b bs i => fa p.1 p.2)
  (hr : Continuous fr)
  (hcore : ∀ (x : SolidTorus) (i : Fin ((b :: bs).length - 2)) (y : Chart b bs i),
    i.val = 0 → (y.2 : ℝ) = stringRadii (b :: bs) 0 →
    (x.1 : ℂ) = ((stringMark (b :: bs) i y.1).1 : ℂ) →
    x.2 = (stringMark (b :: bs) i y.1).2 → fl x = fa i y)
  (hshell : ∀ (i j : Fin ((b :: bs).length - 2)) (x : Chart b bs i) (y : Chart b bs j),
    j.val = i.val + 1 → (x.2 : ℝ) = stringRadii (b :: bs) j →
    (y.2 : ℝ) = stringRadii (b :: bs) j →
    stringMark (b :: bs) i x.1 = stringMark (b :: bs) j y.1 → fa i x = fa j y)
  (houterCore : ∀ u : Torus, (b :: bs).length - 2 = 0 →
    fl (SolidTorus.boundaryInclusion ((endpointUnit (b :: bs)).torusHomeomorph.symm u)) =
      fr (SolidTorus.boundaryInclusion u))
  (houterShell : ∀ (u : Torus) (i : Fin ((b :: bs).length - 2)) (x : Chart b bs i),
    i.val + 1 = (b :: bs).length - 2 → (x.2 : ℝ) = 1 →
    stringMark (b :: bs) i x.1 = (endpointUnit (b :: bs)).torusHomeomorph.symm u →
    fa i x = fr (SolidTorus.boundaryInclusion u))

/-- **Continuous descent.** A continuous map on each kind of piece which respects the four seam
relations descends to a continuous map on the boundary. -/
@[expose] noncomputable def lift : C(Boundary b bs, Y) :=
  ⟨Quot.lift (Sum.elim (Sum.elim fl fun p => fa p.1 p.2) fr) (by
      rintro _ _ (⟨x, y, h⟩ | ⟨x, u, h⟩)
      · cases h with
        | core x v hi hr' hz hf =>
          obtain ⟨i, y⟩ := v
          exact hcore x i y hi hr' hz hf
        | shell v w hi hx hy hm =>
          obtain ⟨i, x⟩ := v
          obtain ⟨j, y⟩ := w
          exact hshell i j x y hi hx hy hm
      · cases h with
        | core hn => exact houterCore u hn
        | shell v hi hr' hm =>
          obtain ⟨i, x⟩ := v
          exact houterShell u i x hi hr' hm),
    continuous_quot_lift _ (continuous_sum_dom.mpr
      ⟨continuous_sum_dom.mpr ⟨hl, continuous_sigma_iff.mpr fun i =>
        ha.comp continuous_sigmaMk⟩, hr⟩)⟩

@[simp] theorem lift_leftSolidTorus (x : SolidTorus) :
    lift fl fa fr hl ha hr hcore hshell houterCore houterShell (leftSolidTorus x) = fl x := rfl

@[simp] theorem lift_annulus (i : Fin ((b :: bs).length - 2)) (x : Chart b bs i) :
    lift fl fa fr hl ha hr hcore hshell houterCore houterShell (annulus i x) = fa i x := rfl

@[simp] theorem lift_rightSolidTorus (x : SolidTorus) :
    lift fl fa fr hl ha hr hcore hshell houterCore houterShell (rightSolidTorus x) = fr x := rfl

end Lift

end Boundary

/-! ### The comparison with a lens space -/

/-- The realization of the left pieces of the string `bs` inside the solid torus of its left
endpoint: the left endpoint piece is rescaled onto the core, and the `i`-th annulus piece onto
the `i`-th closed shell, marked by `TauCeti.StringPlumbing.stringMark`. -/
noncomputable abbrev stringRealizeLeft (bs : List ℕ) :
    LeftPieces (stringRadii bs) (bs.length - 2) → SolidTorus :=
  realizeLeft (strictMono_stringRadii bs) (stringRadii_zero_pos bs) (stringRadii_last bs)
    (stringMark bs)

/-- The boundary of a string whose endpoint transition is the framed gluing of the unknot
exterior is the corresponding lens space: the left pieces realize the exterior and the right
endpoint realizes the filling solid torus. -/
@[expose] noncomputable def boundaryHomeomorphLensOfTorusGluing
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
    dsimp only [left, right, Function.comp_apply]
    rw [DehnFilling.exteriorEmbedding_eq_solidTorusEmbedding_iff]
    apply exists_congr
    intro u
    rw [and_comm,
      Homeomorph.symm_apply_eq, unknotExteriorHomeomorph_exteriorBoundaryInclusion,
      hg, Homeomorph.trans_apply]
    rw [show F.gluing = torusGluing p q s t hst from unknotLensSpaceDehnFilling_gluing hst hℓ]
    rfl

/-- The comparison sends a left piece to its realization inside the unknot exterior. -/
@[simp]
theorem boundaryHomeomorphLensOfTorusGluing_mk_inl
    (bs : List ℕ) (p : ℕ) [NeZero p] (ℓ : Fin 2 → (ZMod p)ˣ) {q s t : ℤ}
    (hst : s * (p : ℤ) + t * q = 1) (hℓ : (ℓ 1 : ZMod p) = -q * ℓ 0)
    (hg : (endpointUnit bs).torusHomeomorph.symm =
      (torusGluing p q s t hst).trans (Homeomorph.prodComm Circle Circle))
    (x : LeftPieces (stringRadii bs) (bs.length - 2)) :
    boundaryHomeomorphLensOfTorusGluing bs p ℓ hst hℓ hg (Quot.mk _ (.inl x)) =
      (unknotLensSpaceDehnFilling p ℓ hst hℓ).exteriorEmbedding
        (unknotExteriorHomeomorph.symm (stringRealizeLeft bs x)) := rfl

/-- The comparison sends the right endpoint to the filling solid torus. -/
@[simp]
theorem boundaryHomeomorphLensOfTorusGluing_mk_inr
    (bs : List ℕ) (p : ℕ) [NeZero p] (ℓ : Fin 2 → (ZMod p)ˣ) {q s t : ℤ}
    (hst : s * (p : ℤ) + t * q = 1) (hℓ : (ℓ 1 : ZMod p) = -q * ℓ 0)
    (hg : (endpointUnit bs).torusHomeomorph.symm =
      (torusGluing p q s t hst).trans (Homeomorph.prodComm Circle Circle))
    (x : SolidTorus) :
    boundaryHomeomorphLensOfTorusGluing bs p ℓ hst hℓ hg (Quot.mk _ (.inr x)) =
      (unknotLensSpaceDehnFilling p ℓ hst hℓ).solidTorusEmbedding x := rfl

/-- The second entry of the bottom row of `TauCeti.StringPlumbing.endpointMatrix` is a unit
modulo the numerator: the determinant is `-1`, so the two entries of that row are coprime. -/
theorem lensWeight_isUnit {bs : List ℕ} (h : 0 < lensNumerator bs) :
    IsUnit ((endpointMatrix bs 1 1 : ℤ) : ZMod (lensNumerator bs)) := by
  rw [ZMod.isUnit_intCast_iff_isCoprime, coe_lensNumerator h]
  exact (endpointUnit bs).isCoprime_row 1

/-- The native diagonal action has weights `1` and the second entry of the bottom row of
`TauCeti.StringPlumbing.endpointMatrix`, a unit modulo the numerator. For a nonempty string with
digits at least two that entry is Orlik's positive denominator `q`. -/
@[expose] noncomputable def lensWeights {bs : List ℕ} (h : 0 < lensNumerator bs) :
    Fin 2 → (ZMod (lensNumerator bs))ˣ :=
  ![1, (lensWeight_isUnit h).unit]

@[simp] theorem lensWeights_zero {bs : List ℕ} (h : 0 < lensNumerator bs) :
    lensWeights h 0 = 1 := rfl

@[simp] theorem coe_lensWeights_one {bs : List ℕ} (h : 0 < lensNumerator bs) :
    ((lensWeights h 1 : (ZMod (lensNumerator bs))ˣ) : ZMod (lensNumerator bs)) =
      ((endpointMatrix bs 1 1 : ℤ) : ZMod (lensNumerator bs)) := by
  simp only [lensWeights, Matrix.cons_val_one]
  exact IsUnit.unit_spec _

/-- The Bézout identity between the numerator and Orlik's denominator, in the shape the unknot
surgery needs. -/
theorem lensNumerator_bezout {bs : List ℕ} (h : 0 < lensNumerator bs) :
    endpointMatrix bs 0 1 * (lensNumerator bs : ℤ) +
      endpointMatrix bs 0 0 * (-endpointMatrix bs 1 1) = 1 := by
  rw [coe_lensNumerator h]
  exact endpointMatrix_native_bezout bs

/-- The second lens weight is `-q` times the first, for `q` the second entry of the bottom row of
`TauCeti.StringPlumbing.endpointMatrix`. -/
theorem lensWeights_one_eq {bs : List ℕ} (h : 0 < lensNumerator bs) :
    ((lensWeights h) 1 : ZMod (lensNumerator bs)) =
      -((-endpointMatrix bs 1 1 : ℤ) : ZMod (lensNumerator bs)) * (lensWeights h) 0 := by
  simp

/-- The inverse endpoint transition, read in the lens parameters, is the framed gluing of the
unknot exterior. -/
theorem endpointUnit_symm_eq_torusGluing_lens {bs : List ℕ} (h : 0 < lensNumerator bs) :
    (endpointUnit bs).torusHomeomorph.symm =
      (torusGluing (lensNumerator bs) (-endpointMatrix bs 1 1) (endpointMatrix bs 0 1)
        (endpointMatrix bs 0 0) (lensNumerator_bezout h)).trans
        (Homeomorph.prodComm Circle Circle) := by
  apply Homeomorph.ext
  intro x
  rw [symm_endpointUnit_torusHomeomorph_apply, Homeomorph.trans_apply, torusGluing_apply,
    coe_lensNumerator h]
  simp

/-- The boundary of a positive, genus-zero, arrow-free chain with Euler numbers
minus its digits is the native lens space with parameters the bottom row of
`TauCeti.StringPlumbing.endpointMatrix`. For a nonempty list of digits at least two these are
Orlik's positive parameters and the positivity hypothesis follows from
`TauCeti.StringPlumbing.lensNumerator_pos`. It is evaluated on the plumbing pieces by
`TauCeti.StringPlumbing.boundaryHomeomorphLens_leftSolidTorus`,
`TauCeti.StringPlumbing.boundaryHomeomorphLens_annulus` and
`TauCeti.StringPlumbing.boundaryHomeomorphLens_rightSolidTorus`. -/
@[expose] noncomputable def boundaryHomeomorphLens {b : ℕ} {bs : List ℕ}
    (h : 0 < lensNumerator (b :: bs)) :
    letI : NeZero (lensNumerator (b :: bs)) := ⟨h.ne'⟩
    Boundary b bs ≃ₜ LensSpace (lensNumerator (b :: bs)) (lensWeights h) :=
  letI : NeZero (lensNumerator (b :: bs)) := ⟨h.ne'⟩
  boundaryHomeomorphLensOfTorusGluing (b :: bs) (lensNumerator (b :: bs)) (lensWeights h)
    (lensNumerator_bezout h) (lensWeights_one_eq h) (endpointUnit_symm_eq_torusGluing_lens h)

section LensEvaluation

variable {b : ℕ} {bs : List ℕ} (h : 0 < lensNumerator (b :: bs))

/-- The comparison sends the left solid torus to its rescaled core inside the unknot exterior. -/
@[simp] theorem boundaryHomeomorphLens_leftSolidTorus (x : SolidTorus) :
    letI : NeZero (lensNumerator (b :: bs)) := ⟨h.ne'⟩
    boundaryHomeomorphLens h (Boundary.leftSolidTorus x) =
      (unknotLensSpaceDehnFilling (lensNumerator (b :: bs)) (lensWeights h)
          (lensNumerator_bezout h) (lensWeights_one_eq h)).exteriorEmbedding
        (unknotExteriorHomeomorph.symm (stringRealizeLeft (b :: bs) (.inl x))) := rfl

/-- The comparison sends the `i`-th annulus to its marked shell inside the unknot exterior. -/
@[simp] theorem boundaryHomeomorphLens_annulus (i : Fin ((b :: bs).length - 2))
    (x : Boundary.Chart b bs i) :
    letI : NeZero (lensNumerator (b :: bs)) := ⟨h.ne'⟩
    boundaryHomeomorphLens h (Boundary.annulus i x) =
      (unknotLensSpaceDehnFilling (lensNumerator (b :: bs)) (lensWeights h)
          (lensNumerator_bezout h) (lensWeights_one_eq h)).exteriorEmbedding
        (unknotExteriorHomeomorph.symm (stringRealizeLeft (b :: bs) (.inr ⟨i, x⟩))) := rfl

/-- The comparison sends the right solid torus to the filling solid torus. -/
@[simp] theorem boundaryHomeomorphLens_rightSolidTorus (x : SolidTorus) :
    letI : NeZero (lensNumerator (b :: bs)) := ⟨h.ne'⟩
    boundaryHomeomorphLens h (Boundary.rightSolidTorus x) =
      (unknotLensSpaceDehnFilling (lensNumerator (b :: bs)) (lensWeights h)
          (lensNumerator_bezout h) (lensWeights_one_eq h)).solidTorusEmbedding x := rfl

end LensEvaluation


/-! ### The first homology of the boundary -/

open ContinuousMap

/-- **The first integral singular homology of the boundary is cyclic** of order
`TauCeti.StringPlumbing.lensNumerator`, the lower-left entry of the endpoint matrix. For a
nonempty list of digits at least two that entry is positive and is the numerator of the negative
continued fraction `[[b, bs]]`; in general it is only the matrix entry. This is the `H₁`
computation the chain check uses. -/
theorem nonempty_linearEquiv_homology_boundary {b : ℕ} {bs : List ℕ}
    (h : 0 < lensNumerator (b :: bs)) :
    Nonempty ((((singularChains ℤ).obj (TopCat.of (Boundary b bs))).homology 1) ≃ₗ[ℤ]
      ZMod (lensNumerator (b :: bs))) := by
  let p := lensNumerator (b :: bs)
  let : NeZero p := ⟨h.ne'⟩
  let e := boundaryHomeomorphLens h
  obtain ⟨u⟩ := LensSpace.nonempty_linearEquiv_homology_one (lensWeights h)
  have f : (((singularChains ℤ).obj (TopCat.of (Boundary b bs))).homology 1) ≃ₗ[ℤ]
      (((singularChains ℤ).obj (TopCat.of (LensSpace p (lensWeights h)))).homology 1) :=
    LinearEquiv.ofLinearMap (singularHomologyMap ℤ 1 e.toContinuousMap)
      (singularHomologyMap ℤ 1 e.symm.toContinuousMap)
      (by ext x; exact e.singularHomologyMap_apply_symm_apply x)
      (by ext x; exact e.singularHomologyMap_symm_apply_apply x)
  exact ⟨f.trans u⟩

/-- The first integral singular homology of the boundary has order
`TauCeti.StringPlumbing.lensNumerator`, the lower-left entry of the endpoint matrix. For a
nonempty list of digits at least two this is the numerator of the negative continued fraction
`[[b, bs]]`, by `TauCeti.StringPlumbing.endpointMatrix_ratio_eq_hjEval`. -/
theorem card_homology_boundary {b : ℕ} {bs : List ℕ} (h : 0 < lensNumerator (b :: bs)) :
    Nat.card (((singularChains ℤ).obj (TopCat.of (Boundary b bs))).homology 1) =
      lensNumerator (b :: bs) := by
  obtain ⟨u⟩ := nonempty_linearEquiv_homology_boundary h
  exact (Nat.card_congr u.toEquiv).trans (Nat.card_zmod _)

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
