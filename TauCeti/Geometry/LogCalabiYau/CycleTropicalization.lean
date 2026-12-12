/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

import Mathlib.Algebra.Group.Conj
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The integral affine structure on the cone complex of a cycle pair

Let `D = D_1 + ⋯ + D_n` be a cycle of rational curves with self-intersection numbers
`d_i = D_i^2 ∈ ℤ`. Its cone complex `Σ(D)` (`CycleConePoint n ℝ`) consists of the origin,
rays `ρ_i = ℝ_{>0} v_i`, and two-dimensional cones `σ_{i, i+1}` spanned by `v_i` and `v_{i+1}`,
indexed cyclically by `i ∈ ℤ/nℤ`.

For `n ≥ 3`, the open star `chartDomain i = σ_{i-1,i} ∪ σ_{i,i+1}` around each ray `v_i` carries
the integral affine chart `chart d i` sending `v_{i-1} ↦ (1, 0)`, `v_i ↦ (0, 1)`, and
`v_{i+1} ↦ (-1, -d_i)`. On overlaps `σ_{i, i+1}`, adjacent charts differ by the `SL(2, ℤ)`
transition matrix `[[-d_i, 1], [-1, 0]]`. When the cycle comes from a smooth complete toric
surface fan, these charts glue to the ambient lattice `N_ℝ` and the monodromy around the cycle is
trivial. Lowering a self-intersection `d_k` by `1` (an interior blow-up) multiplies the monodromy
by a conjugate of the shear `[[1, 0], [-1, 1]]`. A corner blow-up replaces `d_k, d_{k+1}` by
`d_k - 1, -1, d_{k+1} - 1`, preserving monodromy up to conjugacy and inducing an integral affine
isomorphism between the subdivided and original cone complexes.

## Main declarations

* `TauCeti.LogCalabiYau.CycleConePoint`: points of the cyclic cone complex over a linearly
  ordered ring, with `coneMk`, `cone`, `chartDomain`, and base-change `CycleConePoint.map`.
* `TauCeti.LogCalabiYau.transitionMatrix`, `stepMatrix`, `shearMatrix`, `cornerLowerMatrix`:
  the `SL(2, ℤ)` matrices governing chart transitions, developing, shears, and corner blow-ups.
* `TauCeti.LogCalabiYau.chart`: the integral affine chart on `chartDomain i`, with transition law
  `transitionMatrix_mulVec_chart` and injectivity `injOn_chart`.
* `TauCeti.LogCalabiYau.devMatrix`, `monodromy`, `devRay`: the developing map, monodromy, and
  developing rays, with `monodromy_interiorBlowup` and `monodromy_eq_one_of_toric`.
* `TauCeti.LogCalabiYau.cornerBlowup`, `cornerBlowupEquiv`, `CornerBlowupChain`: corner blow-ups,
  their cone-wise integral affine equivalence (`cornerBlowupEquiv_integralAffine`), and iterated
  chains (`CornerBlowupChain.exists_equiv_integralAffine`).

## References

* M. Gross, P. Hacking, and S. Keel, *Mirror symmetry for log Calabi–Yau surfaces I*,
  Publ. Math. IHÉS 122 (2015), §1.2, (1.1), Lemma 1.6, Example 1.7, and Lemma 1.8.
-/

public section

open Matrix Matrix.SpecialLinearGroup
open scoped MatrixGroups

namespace TauCeti.LogCalabiYau

section ConeComplex

/-- Points of the cone complex of a cycle of `n` rational curves over `R` (`0 < x` coordinates on
rays and two-dimensional cones). -/
inductive CycleConePoint (n : ℕ) (R : Type*) [Zero R] [LT R] where
  | origin : CycleConePoint n R
  | ray : ZMod n → {x : R // 0 < x} → CycleConePoint n R
  | interior : ZMod n → {x : R // 0 < x} → {x : R // 0 < x} → CycleConePoint n R

namespace CycleConePoint

/-- Functorial map on `CycleConePoint` induced by a strictly increasing zero-preserving map. -/
def map {n : ℕ} {R S : Type*} [Zero R] [LT R] [Zero S] [LT S] (f : R → S) (hf0 : f 0 = 0)
    (hf : ∀ {a b : R}, a < b → f a < f b) : CycleConePoint n R → CycleConePoint n S
  | .origin => .origin
  | .ray i r => .ray i ⟨f r.val, hf0 ▸ hf r.property⟩
  | .interior i a b => .interior i ⟨f a.val, hf0 ▸ hf a.property⟩ ⟨f b.val, hf0 ▸ hf b.property⟩

section Order

variable {n : ℕ} {R : Type*} [Zero R] [LinearOrder R]

/-- Construct a point of the `i`-th two-dimensional cone from nonnegative coordinates `(a, b)`. -/
def coneMk (i : ZMod n) (a b : R) (_ha : 0 ≤ a) (_hb : 0 ≤ b) : CycleConePoint n R :=
  if ha0 : 0 < a then
    if hb0 : 0 < b then .interior i ⟨a, ha0⟩ ⟨b, hb0⟩ else .ray i ⟨a, ha0⟩
  else
    if hb0 : 0 < b then .ray (i + 1) ⟨b, hb0⟩ else .origin

@[simp]
theorem coneMk_zero_zero (i : ZMod n) : coneMk i (0 : R) 0 le_rfl le_rfl = .origin := by
  simp [coneMk]

@[simp]
theorem coneMk_pos_zero (i : ZMod n) {a : R} (ha : 0 < a) :
    coneMk i a 0 ha.le le_rfl = .ray i ⟨a, ha⟩ := by simp [coneMk, ha]

@[simp]
theorem coneMk_zero_pos (i : ZMod n) {b : R} (hb : 0 < b) :
    coneMk i 0 b le_rfl hb.le = .ray (i + 1) ⟨b, hb⟩ := by simp [coneMk, hb]

@[simp]
theorem coneMk_pos_pos (i : ZMod n) {a b : R} (ha : 0 < a) (hb : 0 < b) :
    coneMk i a b ha.le hb.le = .interior i ⟨a, ha⟩ ⟨b, hb⟩ := by simp [coneMk, ha, hb]

theorem coneMk_zero_left (i : ZMod n) {b : R} (hb : 0 ≤ b) :
    coneMk i 0 b le_rfl hb = coneMk (i + 1) b 0 hb le_rfl := by
  rcases lt_or_eq_of_le hb with hb0 | rfl <;> simp [*]

/-- The `i`-th closed two-dimensional cone `σ_{i, i+1}` in `CycleConePoint n R`. -/
def cone (i : ZMod n) : Set (CycleConePoint n R) := {p | ∃ a b ha hb, p = coneMk i a b ha hb}

theorem mem_cone_iff {i : ZMod n} {p : CycleConePoint n R} :
    p ∈ cone i ↔ p = .origin ∨ (∃ r, p = .ray i r) ∨
      (∃ r, p = .ray (i + 1) r) ∨ (∃ a b, p = .interior i a b) := by
  constructor
  · rintro ⟨a, b, ha, hb, rfl⟩
    rcases lt_or_eq_of_le ha with ha0 | rfl <;> rcases lt_or_eq_of_le hb with hb0 | rfl <;>
      simp [coneMk, *]
  · rintro (rfl | ⟨r, rfl⟩ | ⟨r, rfl⟩ | ⟨a, b, rfl⟩)
    · exact ⟨0, 0, le_rfl, le_rfl, (coneMk_zero_zero i).symm⟩
    · exact ⟨r.val, 0, r.property.le, le_rfl, (coneMk_pos_zero i r.property).symm⟩
    · exact ⟨0, r.val, le_rfl, r.property.le, (coneMk_zero_pos i r.property).symm⟩
    · exact ⟨a.val, b.val, a.property.le, b.property.le,
        (coneMk_pos_pos i a.property b.property).symm⟩

/-- The open star `σ_{i-1, i} ∪ σ_{i, i+1}` forming the domain of the `i`-th chart. -/
def chartDomain (i : ZMod n) : Set (CycleConePoint n R) := cone (i - 1) ∪ cone i

end Order

end CycleConePoint

end ConeComplex

section Matrices

/-- Chart transition matrix `[[-k, 1], [-1, 0]] ∈ SL(2, ℤ)` from chart `i` to chart `i + 1`. -/
def transitionMatrix (k : ℤ) : SL(2, ℤ) := .mk !![-k, 1; -1, 0] (by simp [det_fin_two_of])

/-- Developing step matrix `[[0, -1], [1, -k]] ∈ SL(2, ℤ)` (the inverse of `transitionMatrix k`). -/
def stepMatrix (k : ℤ) : SL(2, ℤ) := .mk !![0, -1; 1, -k] (by simp [det_fin_two_of])

/-- Monodromy shear matrix `[[1, 0], [-1, 1]] ∈ SL(2, ℤ)` of an interior blow-up. -/
def shearMatrix : SL(2, ℤ) := .mk !![1, 0; -1, 1] (by simp [det_fin_two_of])

/-- Lower triangular corner-blowup transition matrix `[[1, 0], [1, 1]] ∈ SL(2, ℤ)`. -/
def cornerLowerMatrix : SL(2, ℤ) := .mk !![1, 0; 1, 1] (by simp [det_fin_two_of])

@[simp] theorem coe_transitionMatrix (k : ℤ) :
    (transitionMatrix k : Matrix (Fin 2) (Fin 2) ℤ) = !![-k, 1; -1, 0] := (rfl)

@[simp] theorem coe_stepMatrix (k : ℤ) :
    (stepMatrix k : Matrix (Fin 2) (Fin 2) ℤ) = !![0, -1; 1, -k] := (rfl)

@[simp] theorem coe_shearMatrix :
    (shearMatrix : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 0; -1, 1] := (rfl)

@[simp] theorem coe_cornerLowerMatrix :
    (cornerLowerMatrix : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 0; 1, 1] := (rfl)

@[simp]
theorem transitionMatrix_mul_stepMatrix (k : ℤ) : transitionMatrix k * stepMatrix k = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

theorem stepMatrix_eq_inv (k : ℤ) : stepMatrix k = (transitionMatrix k)⁻¹ :=
  eq_inv_of_mul_eq_one_right (transitionMatrix_mul_stepMatrix k)

theorem stepMatrix_corner_identity (a b : ℤ) :
    stepMatrix (a - 1) * stepMatrix (-1) * stepMatrix (b - 1) = stepMatrix a * stepMatrix b := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem stepMatrix_sub_one (k : ℤ) : stepMatrix (k - 1) = shearMatrix * stepMatrix k := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]; ring

theorem shearMatrix_mulVec {R : Type*} [CommRing R] (m : Fin 2 → R) :
    ((shearMatrix : SL(2, R)) : Matrix (Fin 2) (Fin 2) R) *ᵥ m = ![m 0, m 1 - m 0] := by
  ext i
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, sub_eq_add_neg, add_comm]

theorem shearMatrix_ne_one : shearMatrix ≠ 1 := by
  intro h
  have := congrArg (fun M : SL(2, ℤ) => M 1 0) h
  simp at this

end Matrices

section Charts

private theorem zmod_natCast_ne {N a b : ℕ} (ha : a < N) (hb : b < N) (hab : a ≠ b) :
    (a : ZMod N) ≠ (b : ZMod N) := fun h => hab (by
  have hv := congrArg ZMod.val h
  rwa [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at hv)

private theorem zmod_triple_ne {n : ℕ} (hn : 3 ≤ n) (i : ZMod n) :
    i - 1 ≠ i ∧ i ≠ i + 1 ∧ i - 1 ≠ i + 1 := by
  have : NeZero n := ⟨by omega⟩
  have h1 : (1 : ZMod n) ≠ 0 := by
    simpa using zmod_natCast_ne (by omega : 1 < n) (by omega : 0 < n) (by omega)
  have h2 : (2 : ZMod n) ≠ 0 := by
    simpa using zmod_natCast_ne (by omega : 2 < n) (by omega : 0 < n) (by omega)
  refine ⟨fun h => h1 ?_, fun h => h1 ?_, fun h => h2 ?_⟩
  · simpa using sub_eq_self.mp h
  · simpa using add_eq_left.mp h.symm
  · calc (2 : ZMod n) = (i + 1) - (i - 1) := by ring
      _ = 0 := sub_eq_zero.mpr h.symm

/-- The integral affine chart `ψ_i : chartDomain i → R^2` associated to self-intersections
`d : ZMod n → ℤ`. -/
noncomputable def chart {n : ℕ} {R : Type*} [CommRing R] [LT R]
    (d : ZMod n → ℤ) (i : ZMod n) : CycleConePoint n R → (Fin 2 → R)
  | .origin => 0
  | .ray j r =>
    if j = i - 1 then ![r.val, 0]
    else if j = i then ![0, r.val]
    else if j = i + 1 then ![-r.val, -(d i : R) * r.val]
    else 0
  | .interior j a b =>
    if j = i - 1 then ![a.val, b.val]
    else if j = i then ![-b.val, a.val - (d i : R) * b.val]
    else 0

section ChartProps

variable {n : ℕ} {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

omit [IsStrictOrderedRing R] in
theorem chart_coneMk_pred (hn : 3 ≤ n) (d : ZMod n → ℤ) (i : ZMod n) {a b : R}
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    chart d i (CycleConePoint.coneMk (i - 1) a b ha hb) = ![a, b] := by
  obtain ⟨h1, _, _⟩ := zmod_triple_ne hn i
  have hsub : i - 1 + 1 = i := sub_add_cancel i 1
  rcases lt_or_eq_of_le ha with ha0 | rfl <;> rcases lt_or_eq_of_le hb with hb0 | rfl
  · simp [CycleConePoint.coneMk_pos_pos _ ha0 hb0, chart]
  · simp [CycleConePoint.coneMk_pos_zero _ ha0, chart]
  · simp [CycleConePoint.coneMk_zero_pos _ hb0, chart, hsub, h1.symm]
  · ext t; fin_cases t <;> simp [chart]

omit [IsStrictOrderedRing R] in
theorem chart_coneMk_self (hn : 3 ≤ n) (d : ZMod n → ℤ) (i : ZMod n) {a b : R}
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    chart d i (CycleConePoint.coneMk i a b ha hb) = ![-b, a - (d i : R) * b] := by
  obtain ⟨h1, h2, h3⟩ := zmod_triple_ne hn i
  rcases lt_or_eq_of_le ha with ha0 | rfl <;> rcases lt_or_eq_of_le hb with hb0 | rfl
  · simp [CycleConePoint.coneMk_pos_pos _ ha0 hb0, chart, h1.symm]
  · simp [CycleConePoint.coneMk_pos_zero _ ha0, chart, h1.symm]
  · simp [CycleConePoint.coneMk_zero_pos _ hb0, chart, h3.symm, h2.symm]
  · ext t; fin_cases t <;> simp [chart]

theorem chart_ray_wall (hn : 3 ≤ n) (d : ZMod n → ℤ) (i : ZMod n) :
    chart d i (CycleConePoint.ray (i - 1) ⟨1, one_pos⟩ : CycleConePoint n R) +
        chart d i (CycleConePoint.ray (i + 1) ⟨1, one_pos⟩ : CycleConePoint n R) =
      (-(d i : R)) • chart d i (CycleConePoint.ray i ⟨1, one_pos⟩ : CycleConePoint n R) := by
  obtain ⟨h1, h2, h3⟩ := zmod_triple_ne hn i
  ext t
  fin_cases t <;> simp [chart, h1.symm, h2.symm, h3.symm]

omit [IsStrictOrderedRing R] in
/-- On overlaps `cone i`, adjacent charts differ by `transitionMatrix (d i) ∈ SL(2, ℤ)`. -/
theorem transitionMatrix_mulVec_chart (hn : 3 ≤ n) (d : ZMod n → ℤ) (i : ZMod n)
    {p : CycleConePoint n R} (hp : p ∈ CycleConePoint.cone i) :
    ((transitionMatrix (d i) : SL(2, R)) : Matrix (Fin 2) (Fin 2) R) *ᵥ chart d i p =
      chart d (i + 1) p := by
  rcases hp with ⟨a, b, ha, hb, rfl⟩
  rw [chart_coneMk_self hn d i ha hb]
  have hpred : chart d (i + 1) (CycleConePoint.coneMk i a b ha hb) = ![a, b] := by
    simpa only [add_sub_cancel_right] using chart_coneMk_pred hn d (i + 1) ha hb
  rw [hpred]
  ext t
  fin_cases t <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem injOn_chart (hn : 3 ≤ n) (d : ZMod n → ℤ) (i : ZMod n) :
    Set.InjOn (chart (R := R) d i) (CycleConePoint.chartDomain i) := by
  have hcross {a₁ b₁ a₂ b₂ : R} (ha₁ : 0 ≤ a₁) (hb₁ : 0 ≤ b₁) (ha₂ : 0 ≤ a₂) (hb₂ : 0 ≤ b₂)
      (heq : chart d i (CycleConePoint.coneMk (i - 1) a₁ b₁ ha₁ hb₁) =
        chart d i (CycleConePoint.coneMk i a₂ b₂ ha₂ hb₂)) :
      CycleConePoint.coneMk (i - 1) a₁ b₁ ha₁ hb₁ = CycleConePoint.coneMk i a₂ b₂ ha₂ hb₂ := by
    rw [chart_coneMk_pred hn d i ha₁ hb₁, chart_coneMk_self hn d i ha₂ hb₂] at heq
    have h0 : a₁ = -b₂ := by simpa using congrFun heq 0
    have ha1 : a₁ = 0 := by linarith
    have hb2 : b₂ = 0 := by linarith
    have h1' : b₁ = a₂ := by simpa [ha1, hb2] using congrFun heq 1
    subst ha1 hb2 h1'
    exact (CycleConePoint.coneMk_zero_left (i - 1) hb₁).trans (by simp [sub_add_cancel])
  intro p hp q hq heq
  rcases hp with ⟨a₁, b₁, ha₁, hb₁, rfl⟩ | ⟨a₁, b₁, ha₁, hb₁, rfl⟩ <;>
    rcases hq with ⟨a₂, b₂, ha₂, hb₂, rfl⟩ | ⟨a₂, b₂, ha₂, hb₂, rfl⟩
  · rw [chart_coneMk_pred hn d i ha₁ hb₁, chart_coneMk_pred hn d i ha₂ hb₂] at heq
    have ha : a₁ = a₂ := by simpa using congrFun heq 0
    have hb : b₁ = b₂ := by simpa using congrFun heq 1
    subst ha hb; rfl
  · exact hcross ha₁ hb₁ ha₂ hb₂ heq
  · exact (hcross ha₂ hb₂ ha₁ hb₁ heq.symm).symm
  · rw [chart_coneMk_self hn d i ha₁ hb₁, chart_coneMk_self hn d i ha₂ hb₂] at heq
    have hb : b₁ = b₂ := neg_inj.mp (by simpa using congrFun heq 0)
    subst hb
    have ha : a₁ = a₂ := by
      have h1' : a₁ - (d i : R) * b₁ = a₂ - (d i : R) * b₁ := by simpa using congrFun heq 1
      linarith
    subst ha; rfl

end ChartProps

theorem chart_map {n : ℕ} {R S : Type*} [CommRing R] [LT R] [CommRing S] [LT S]
    (f : R →+* S) (hf : ∀ {a b : R}, a < b → f a < f b) (d : ZMod n → ℤ) (i : ZMod n)
    (p : CycleConePoint n R) :
    chart d i (p.map f (map_zero f) hf) = f ∘ chart d i p := by
  cases p with
  | origin => ext t; simp [CycleConePoint.map, chart]
  | ray j r =>
    ext t; dsimp only [CycleConePoint.map, chart, Function.comp_apply]
    split_ifs <;> fin_cases t <;> simp
  | interior j a b =>
    ext t; dsimp only [CycleConePoint.map, chart, Function.comp_apply]
    split_ifs <;> fin_cases t <;> simp

end Charts

section Developing

/-- The developing matrix at step `r : ℕ`, equal to `∏_{m < r} stepMatrix (d m)`. -/
def devMatrix {n : ℕ} (d : ZMod n → ℤ) : ℕ → SL(2, ℤ)
  | 0 => 1
  | r + 1 => devMatrix d r * stepMatrix (d r)

/-- The monodromy around the cycle of length `n`. -/
def monodromy {n : ℕ} (d : ZMod n → ℤ) : SL(2, ℤ) :=
  devMatrix d n

/-- The `r`-th developing ray `(devMatrix d r) *ᵥ ![0, 1]` in `ℤ^2`. -/
def devRay {n : ℕ} (d : ZMod n → ℤ) (r : ℕ) : Fin 2 → ℤ :=
  (devMatrix d r : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ ![0, 1]

@[simp]
theorem devRay_zero {n : ℕ} (d : ZMod n → ℤ) : devRay d 0 = ![0, 1] := by
  ext t; fin_cases t <;> simp [devRay, devMatrix]

theorem devRay_one {n : ℕ} (d : ZMod n → ℤ) : devRay d 1 = ![-1, -d 0] := by
  ext t; fin_cases t <;> simp [devRay, devMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem devRay_wall_relation {n : ℕ} (d : ZMod n → ℤ) (r : ℕ) :
    devRay d r + devRay d (r + 2) = (-d (r + 1 : ℕ)) • devRay d (r + 1) := by
  have h0 : devRay d r = (devMatrix d (r + 1) : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ ![1, 0] := by
    simp only [devRay, devMatrix, SpecialLinearGroup.coe_mul, ← Matrix.mulVec_mulVec]
    congr 1; ext t; fin_cases t <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have h2 : devRay d (r + 2) =
      (devMatrix d (r + 1) : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ ![-1, -d (r + 1 : ℕ)] := by
    simp only [devRay, devMatrix, SpecialLinearGroup.coe_mul, ← Matrix.mulVec_mulVec,
      Nat.cast_add, Nat.cast_one]
    congr 1; ext t; fin_cases t <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hsum : (![1, 0] : Fin 2 → ℤ) + ![-1, -d (r + 1 : ℕ)] =
      (-d (r + 1 : ℕ)) • (![0, 1] : Fin 2 → ℤ) := by
    ext t; fin_cases t <;> simp
  rw [h0, h2, ← Matrix.mulVec_add, hsum, Matrix.mulVec_smul]
  rfl

private def devTail {n : ℕ} (d : ZMod n → ℤ) (a : ℕ) : ℕ → SL(2, ℤ)
  | 0 => 1
  | k + 1 => devTail d a k * stepMatrix (d (a + k : ℕ))

private theorem devMatrix_add {n : ℕ} (d : ZMod n → ℤ) (a b : ℕ) :
    devMatrix d (a + b) = devMatrix d a * devTail d a b := by
  induction b with
  | zero => simp [devTail]
  | succ b ih => rw [← Nat.add_assoc, devMatrix, ih, devTail, mul_assoc]

private theorem devMatrix_eq_split {n : ℕ} (d : ZMod n → ℤ) {k : ℕ} (hk : k < n) :
    devMatrix d n = devMatrix d k * stepMatrix (d k) * devTail d (k + 1) (n - (k + 1)) := by
  have hadd : k + 1 + (n - (k + 1)) = n := by omega
  have heq : devMatrix d n = devMatrix d (k + 1 + (n - (k + 1))) := congrArg (devMatrix d) hadd.symm
  rw [heq, devMatrix_add, devMatrix, mul_assoc]

private theorem devMatrix_congr {n₁ n₂ : ℕ} {d₁ : ZMod n₁ → ℤ} {d₂ : ZMod n₂ → ℤ} (r : ℕ)
    (h : ∀ m < r, d₁ m = d₂ m) : devMatrix d₁ r = devMatrix d₂ r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp [devMatrix, ih (fun m hm => h m (Nat.lt_succ_of_lt hm)), h r (Nat.lt_succ_self r)]

private theorem devTail_congr {n₁ n₂ : ℕ} {d₁ : ZMod n₁ → ℤ} {d₂ : ZMod n₂ → ℤ} (a₁ a₂ b : ℕ)
    (h : ∀ m < b, d₁ (a₁ + m : ℕ) = d₂ (a₂ + m : ℕ)) :
    devTail d₁ a₁ b = devTail d₂ a₂ b := by
  induction b with
  | zero => rfl
  | succ b ih =>
    simp only [devTail]; rw [ih (fun m hm => h m (Nat.lt_succ_of_lt hm)), h b (Nat.lt_succ_self b)]

theorem monodromy_rotate {n : ℕ} (hn : 0 < n) (d : ZMod n → ℤ) :
    monodromy (fun i => d (i + 1)) = (stepMatrix (d 0))⁻¹ * monodromy d * stepMatrix (d 0) := by
  have : NeZero n := ⟨Nat.ne_of_gt hn⟩
  have hsub : 1 + (n - 1) = n := by omega
  have h1 : monodromy d = stepMatrix (d 0) * devTail d 1 (n - 1) := by
    have heq := congrArg (devMatrix d) hsub.symm
    rw [monodromy, heq, devMatrix_add, devMatrix, devMatrix, one_mul]
    simp
  have h2 : monodromy (fun i => d (i + 1)) = devTail d 1 (n - 1) * stepMatrix (d 0) := by
    have heq : devMatrix (fun i => d (i + 1)) n =
        devMatrix (fun i => d (i + 1)) ((n - 1) + 1) :=
      congrArg (devMatrix _) (Nat.sub_add_cancel hn).symm
    have htail : devMatrix (fun i => d (i + 1)) (n - 1) = devTail d 1 (n - 1) := by
      have h0 : devMatrix (fun i => d (i + 1)) (n - 1) =
          devMatrix (fun i => d (i + 1)) (0 + (n - 1)) :=
        congrArg (devMatrix _) (zero_add _).symm
      rw [h0, devMatrix_add, devMatrix, one_mul]
      exact devTail_congr 0 1 (n - 1) fun m _ => by simp [add_comm]
    rw [monodromy, heq, devMatrix, htail, Nat.cast_sub hn]
    congr 1; simp
  rw [h1, h2]
  simp only [inv_mul_cancel_left]

/-- Lowering `d k` by `1` (an interior blow-up) multiplies `monodromy d` on the left by a
conjugate of `shearMatrix`. -/
theorem monodromy_interiorBlowup {n : ℕ} (d : ZMod n → ℤ) (k : Fin n) :
    monodromy (Function.update d (k : ZMod n) (d k - 1)) =
      (devMatrix d k.val * shearMatrix * (devMatrix d k.val)⁻¹) * monodromy d := by
  let d' := Function.update d (k : ZMod n) (d k - 1)
  have : NeZero n := ⟨Nat.ne_of_gt k.pos⟩
  have hne {m : ℕ} (hm : m < n) (hmk : m ≠ k.val) : (m : ZMod n) ≠ k := fun heq => hmk (by
    have hv := congrArg ZMod.val heq
    rwa [ZMod.val_natCast_of_lt hm, ZMod.val_natCast_of_lt k.isLt] at hv)
  have hleft : devMatrix d' k.val = devMatrix d k.val :=
    devMatrix_congr k.val fun m hm => Function.update_of_ne (hne (by omega) (by omega)) _ _
  have hright : devTail d' (k.val + 1) (n - (k.val + 1)) =
      devTail d (k.val + 1) (n - (k.val + 1)) :=
    devTail_congr _ _ _ fun m hm => Function.update_of_ne (hne (by omega) (by omega)) _ _
  have hk : d' k.val = d k.val - 1 := by simp [d']
  rw [monodromy, devMatrix_eq_split d' k.isLt, hleft, hright, hk, stepMatrix_sub_one,
    monodromy, devMatrix_eq_split d k.isLt]
  simp only [mul_assoc, inv_mul_cancel_left]

end Developing

section ToricCompatibility

/-- The developing map to `R^2` induced by a toric ray cycle `u : ZMod n → Fin 2 → ℤ`. -/
noncomputable def toricMap {n : ℕ} {R : Type*} [CommRing R] [LT R]
    (u : ZMod n → Fin 2 → ℤ) : CycleConePoint n R → (Fin 2 → R)
  | .origin => 0
  | .ray i r => r.val • fun t => (u i t : R)
  | .interior i a b => a.val • (fun t => (u i t : R)) + b.val • (fun t => (u (i + 1) t : R))

/-- The `SL(2, ℤ)` frame matrix with columns `u (i - 1)` and `u i`. -/
def toricFrameMatrix {n : ℕ} (u : ZMod n → Fin 2 → ℤ)
    (hdet : ∀ i, u i 0 * u (i + 1) 1 - u i 1 * u (i + 1) 0 = 1) (i : ZMod n) : SL(2, ℤ) :=
  .mk !![u (i - 1) 0, u i 0; u (i - 1) 1, u i 1] (by
    simpa [det_fin_two_of, sub_add_cancel, mul_comm (u i 0)] using hdet (i - 1))

/-- For a toric ray cycle satisfying the wall relations, the chart `chart d i` agrees with
`toricMap u` up to the `SL(2, ℤ)` frame change `toricFrameMatrix u hdet i`. -/
theorem toricMap_eq_frame_mulVec_chart {n : ℕ} {R : Type*} [CommRing R] [LinearOrder R]
    (hn : 3 ≤ n) (d : ZMod n → ℤ) (u : ZMod n → Fin 2 → ℤ)
    (hdet : ∀ i, u i 0 * u (i + 1) 1 - u i 1 * u (i + 1) 0 = 1)
    (hwall : ∀ i, u (i - 1) + u (i + 1) = (-d i) • u i)
    (i : ZMod n) {p : CycleConePoint n R} (hp : p ∈ CycleConePoint.chartDomain i) :
    toricMap u p =
      ((toricFrameMatrix u hdet i : SL(2, R)) : Matrix (Fin 2) (Fin 2) R) *ᵥ chart d i p := by
  have hw (t : Fin 2) : (u (i + 1) t : R) = -(u (i - 1) t : R) - (d i : R) * (u i t : R) := by
    have htR : (u (i - 1) t : R) + (u (i + 1) t : R) = -(d i : R) * (u i t : R) := by
      have ht := congrArg (fun x : ℤ => (x : R)) (congrFun (hwall i) t)
      simpa using ht
    rw [sub_eq_add_neg, ← neg_mul, ← htR]; ring
  rcases hp with ⟨a, b, ha, hb, rfl⟩ | ⟨a, b, ha, hb, rfl⟩
  · rw [chart_coneMk_pred hn d i ha hb]
    rcases lt_or_eq_of_le ha with ha0 | rfl <;> rcases lt_or_eq_of_le hb with hb0 | rfl
    · ext t; fin_cases t <;> simp [CycleConePoint.coneMk_pos_pos _ ha0 hb0, toricMap,
        toricFrameMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two, sub_add_cancel, mul_comm]
    · ext t; fin_cases t <;> simp [CycleConePoint.coneMk_pos_zero _ ha0, toricMap,
        toricFrameMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm]
    · ext t; fin_cases t <;> simp [CycleConePoint.coneMk_zero_pos _ hb0, toricMap,
        toricFrameMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm]
    · ext t; simp [toricMap, Matrix.mulVec, dotProduct]
  · rw [chart_coneMk_self hn d i ha hb]
    rcases lt_or_eq_of_le ha with ha0 | rfl <;> rcases lt_or_eq_of_le hb with hb0 | rfl
    · ext t; fin_cases t <;> simp [CycleConePoint.coneMk_pos_pos _ ha0 hb0, toricMap,
        toricFrameMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hw] <;> ring
    · ext t; fin_cases t <;> simp [CycleConePoint.coneMk_pos_zero _ ha0, toricMap,
        toricFrameMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm]
    · ext t; fin_cases t <;> simp [CycleConePoint.coneMk_zero_pos _ hb0, toricMap,
        toricFrameMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hw] <;> ring
    · ext t; simp [toricMap, Matrix.mulVec, dotProduct]

/-- A cycle satisfying the toric wall relations has trivial monodromy (`monodromy d = 1`). -/
theorem monodromy_eq_one_of_toric {n : ℕ} (hn : 0 < n) (d : ZMod n → ℤ)
    (u : ZMod n → Fin 2 → ℤ)
    (hdet : ∀ i, u i 0 * u (i + 1) 1 - u i 1 * u (i + 1) 0 = 1)
    (hwall : ∀ i, u (i - 1) + u (i + 1) = (-d i) • u i) :
    monodromy d = 1 := by
  have : NeZero n := ⟨Nat.ne_of_gt hn⟩
  have hstep (i : ZMod n) :
      toricFrameMatrix u hdet i * stepMatrix (d i) = toricFrameMatrix u hdet (i + 1) := by
    have hw (t : Fin 2) : u (i + 1) t = -u (i - 1) t - d i * u i t := by
      have ht := congrFun (hwall i) t
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at ht
      linarith
    ext r s
    fin_cases r <;> fin_cases s <;>
      simp [toricFrameMatrix, Matrix.mul_apply, Fin.sum_univ_two, add_sub_cancel_right, hw] <;>
      ring
  have hdev (r : ℕ) :
      toricFrameMatrix u hdet 0 * devMatrix d r = toricFrameMatrix u hdet r := by
    induction r with
    | zero => simp [devMatrix]
    | succ r ih => rw [devMatrix, ← mul_assoc, ih, hstep, Nat.cast_add, Nat.cast_one]
  have hn0 := hdev n
  simp only [ZMod.natCast_self] at hn0
  exact mul_left_cancel (a := toricFrameMatrix u hdet 0) (by simpa [monodromy] using hn0)

end ToricCompatibility

section CornerBlowup

private def shiftDown {n : ℕ} (k : Fin n) (j : ZMod (n + 1)) : ZMod n :=
  if j.val ≤ k.val then (j.val : ZMod n) else ((j.val - 1 : ℕ) : ZMod n)

private def shiftUp {n : ℕ} (k : Fin n) (i : ZMod n) : ZMod (n + 1) :=
  if i.val ≤ k.val then (i.val : ZMod (n + 1)) else ((i.val + 1 : ℕ) : ZMod (n + 1))

private lemma shiftDown_val {n : ℕ} (k : Fin n) (j : ZMod (n + 1)) :
    (shiftDown k j).val = if j.val ≤ k.val then j.val else j.val - 1 := by
  have : NeZero n := ⟨Nat.ne_of_gt k.pos⟩
  have hj := ZMod.val_lt j
  dsimp only [shiftDown]
  split_ifs <;> exact ZMod.val_natCast_of_lt (by omega)

private lemma shiftUp_val {n : ℕ} (k : Fin n) (i : ZMod n) :
    (shiftUp k i).val = if i.val ≤ k.val then i.val else i.val + 1 := by
  have : NeZero n := ⟨Nat.ne_of_gt k.pos⟩
  have hi := ZMod.val_lt i
  dsimp only [shiftUp]
  split_ifs <;> exact ZMod.val_natCast_of_lt (by omega)

private lemma shiftUp_shiftDown {n : ℕ} (k : Fin n) {j : ZMod (n + 1)} (hj : j.val ≠ k.val + 1) :
    shiftUp k (shiftDown k j) = j := by
  have : NeZero n := ⟨Nat.ne_of_gt k.pos⟩
  apply ZMod.val_injective; rw [shiftUp_val, shiftDown_val]; split_ifs <;> omega

private lemma shiftDown_shiftUp {n : ℕ} (k : Fin n) (i : ZMod n) :
    shiftDown k (shiftUp k i) = i := by
  have : NeZero n := ⟨Nat.ne_of_gt k.pos⟩
  apply ZMod.val_injective; rw [shiftDown_val, shiftUp_val]; split_ifs <;> omega

private lemma shiftUp_val_ne {n : ℕ} (k : Fin n) (i : ZMod n) : (shiftUp k i).val ≠ k.val + 1 := by
  rw [shiftUp_val]; split_ifs <;> omega

private lemma zmod_add_one_val {m : ℕ} {j : ZMod (m + 1)} (hj : j.val < m) :
    (j + 1).val = j.val + 1 := by
  have hj1 : j + 1 = ((j.val + 1 : ℕ) : ZMod (m + 1)) := by
    rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]
  rw [hj1, ZMod.val_natCast_of_lt (by omega)]

private lemma zmod_add_one_last {m : ℕ} {j : ZMod (m + 1)} (hj : j.val = m) : j + 1 = 0 := by
  have hjv : j = (m : ZMod (m + 1)) := by simpa [hj] using (ZMod.natCast_zmod_val j).symm
  have h0 : (m : ZMod (m + 1)) + 1 = ((m + 1 : ℕ) : ZMod (m + 1)) := by push_cast; rfl
  rw [hjv, h0, ZMod.natCast_self]

/-- The self-intersection sequence obtained by blowing up the node between components `k` and
`k + 1` in a cycle of length `n ≥ 2`. -/
def cornerBlowup {n : ℕ} (d : ZMod n → ℤ) (k : Fin n) (j : ZMod (n + 1)) : ℤ :=
  if j.val = k.val + 1 then -1
  else
    let base := d (shiftDown k j)
    if j = (k.val : ZMod (n + 1)) ∨ j = (k.val : ZMod (n + 1)) + 2 then base - 1 else base

private lemma cornerBlowup_of_ne {n : ℕ} (d : ZMod n → ℤ) (k : Fin n) {j : ZMod (n + 1)}
    (hj : j.val ≠ k.val + 1) (h1 : j ≠ (k.val : ZMod (n + 1)))
    (h2 : j ≠ (k.val : ZMod (n + 1)) + 2) :
    cornerBlowup d k j = d (shiftDown k j) := by
  dsimp only [cornerBlowup]
  by_cases ha : j.val = k.val + 1
  · exact absurd ha hj
  · simp [ha, h1, h2]

private lemma cornerBlowup_of_mem {n : ℕ} (d : ZMod n → ℤ) (k : Fin n) {j : ZMod (n + 1)}
    (hj : j.val ≠ k.val + 1)
    (h : j = (k.val : ZMod (n + 1)) ∨ j = (k.val : ZMod (n + 1)) + 2) :
    cornerBlowup d k j = d (shiftDown k j) - 1 := by
  dsimp only [cornerBlowup]
  by_cases ha : j.val = k.val + 1
  · exact absurd ha hj
  · simp [ha, h]

private theorem cornerBlowup_eq_lt {n : ℕ} (d : ZMod n → ℤ) {k : Fin n} (hk : k.val + 1 < n)
    {m : ℕ} (hm : m < k.val) : cornerBlowup d k m = d m := by
  have hm1 := zmod_natCast_ne (by omega : m < n + 1) (by omega : k.val < n + 1) (by omega)
  have heq : (k.val : ZMod (n + 1)) + 2 = ((k.val + 2 : ℕ) : ZMod (n + 1)) := by push_cast; rfl
  have hm2 : (m : ZMod (n + 1)) ≠ (k.val : ZMod (n + 1)) + 2 := by
    rw [heq]; exact zmod_natCast_ne (by omega) (by omega : k.val + 2 < n + 1) (by omega)
  have hv : (m : ZMod (n + 1)).val = m := ZMod.val_natCast_of_lt (by omega)
  rw [cornerBlowup_of_ne d k (by omega) hm1 hm2, shiftDown, hv]
  split_ifs <;> [rfl; omega]

private theorem cornerBlowup_eq_gt {n : ℕ} (d : ZMod n → ℤ) {k : Fin n} (hk : k.val + 1 < n)
    {m : ℕ} (hm₁ : k.val + 2 < m) (hm₂ : m < n + 1) :
    cornerBlowup d k m = d ((m - 1 : ℕ) : ZMod n) := by
  have hm1 := zmod_natCast_ne hm₂ (by omega : k.val < n + 1) (by omega)
  have heq : (k.val : ZMod (n + 1)) + 2 = ((k.val + 2 : ℕ) : ZMod (n + 1)) := by push_cast; rfl
  have hm2 : (m : ZMod (n + 1)) ≠ (k.val : ZMod (n + 1)) + 2 := by
    rw [heq]; exact zmod_natCast_ne hm₂ (by omega : k.val + 2 < n + 1) (by omega)
  have hv : (m : ZMod (n + 1)).val = m := ZMod.val_natCast_of_lt hm₂
  rw [cornerBlowup_of_ne d k (by omega) hm1 hm2, shiftDown, hv]
  split_ifs <;> [omega; rfl]

private theorem cornerBlowup_at_triple {n : ℕ} (hn : 2 ≤ n) (d : ZMod n → ℤ) (k : Fin n) :
    cornerBlowup d k (k.val : ZMod (n + 1)) = d (k.val : ZMod n) - 1 ∧
      cornerBlowup d k ((k.val : ZMod (n + 1)) + 1) = -1 ∧
      cornerBlowup d k ((k.val : ZMod (n + 1)) + 2) = d ((k.val : ZMod n) + 1) - 1 := by
  have : NeZero n := ⟨by omega⟩
  have h0 : (k.val : ZMod (n + 1)).val = k.val := ZMod.val_natCast_of_lt (by omega)
  have h1 : ((k.val : ZMod (n + 1)) + 1).val = k.val + 1 := by
    simpa [Nat.cast_add] using ZMod.val_natCast_of_lt (n := n + 1) (by omega : k.val + 1 < n + 1)
  refine ⟨?_, ?_, ?_⟩
  · rw [cornerBlowup_of_mem d k (by rw [h0]; omega) (Or.inl rfl), shiftDown, h0]
    split_ifs <;> [rfl; omega]
  · dsimp only [cornerBlowup]; rw [h1]; split_ifs <;> omega
  · rcases lt_or_eq_of_le (Nat.le_sub_one_of_lt k.isLt) with hk | hk
    · have h2 : ((k.val : ZMod (n + 1)) + 2).val = k.val + 2 := by
        simpa [Nat.cast_add] using
          ZMod.val_natCast_of_lt (n := n + 1) (by omega : k.val + 2 < n + 1)
      have hcast : ((k.val + 2 - 1 : ℕ) : ZMod n) = (k.val : ZMod n) + 1 := by push_cast; rfl
      rw [cornerBlowup_of_mem d k (by rw [h2]; omega) (Or.inr rfl), shiftDown, h2]
      split_ifs <;> [omega; rw [hcast]]
    · have heq : (k.val : ZMod (n + 1)) + 2 = 0 := by
        have h : ((n - 1 : ℕ) : ZMod (n + 1)) + 2 = ((n + 1 : ℕ) : ZMod (n + 1)) := by
          rw [Nat.cast_sub (by omega : 1 ≤ n)]; push_cast; ring
        rw [hk, h, ZMod.natCast_self]
      have hk0 : (k.val : ZMod n) + 1 = 0 := by rw [hk]; simp [Nat.cast_sub (by omega : 1 ≤ n)]
      rw [cornerBlowup_of_mem d k (by rw [heq, ZMod.val_zero]; omega) (Or.inr rfl), heq, hk0,
        shiftDown, ZMod.val_zero]
      split_ifs <;> [simp; omega]

theorem monodromy_cornerBlowup_of_lt {n : ℕ} (d : ZMod n → ℤ) {k : Fin n}
    (hk : k.val + 1 < n) : monodromy (cornerBlowup d k) = monodromy d := by
  have hleft : devMatrix (cornerBlowup d k) k.val = devMatrix d k.val :=
    devMatrix_congr k.val fun m hm => cornerBlowup_eq_lt d hk hm
  obtain ⟨ht0, ht1, ht2⟩ := cornerBlowup_at_triple (by omega) d k
  have htail : devTail (cornerBlowup d k) (k.val + 3) (n - (k.val + 2)) =
      devTail d (k.val + 2) (n - (k.val + 2)) := by
    refine devTail_congr _ _ _ fun m hm => ?_
    have heq := cornerBlowup_eq_gt d hk (m := k.val + 3 + m) (by omega) (by omega)
    have hsub : k.val + 3 + m - 1 = k.val + 2 + m := by omega
    simpa [Nat.cast_add, hsub] using heq
  have hm1 := congrArg (devMatrix (cornerBlowup d k))
    (by omega : n + 1 = k.val + 3 + (n - (k.val + 2)))
  have hm2 := congrArg (devMatrix d) (by omega : n = k.val + 2 + (n - (k.val + 2)))
  have hk1 : ((k.val + 1 : ℕ) : ZMod n) = (k.val : ZMod n) + 1 := by push_cast; rfl
  calc monodromy (cornerBlowup d k)
      = devMatrix (cornerBlowup d k) (k.val + 3 + (n - (k.val + 2))) := hm1
    _ = devMatrix d k.val * (stepMatrix (d k.val - 1) * stepMatrix (-1) *
          stepMatrix (d ((k.val : ZMod n) + 1) - 1)) * devTail d (k.val + 2) (n - (k.val + 2)) := by
        rw [devMatrix_add, devMatrix, devMatrix, devMatrix, hleft]
        simp only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, ht0, ht1, ht2, htail, mul_assoc]
    _ = devMatrix d k.val * (stepMatrix (d k.val) * stepMatrix (d ((k.val : ZMod n) + 1))) *
          devTail d (k.val + 2) (n - (k.val + 2)) := by rw [stepMatrix_corner_identity]
    _ = monodromy d := by
        rw [monodromy, hm2, devMatrix_add, devMatrix, devMatrix]; simp [mul_assoc, hk1]

private theorem cornerBlowup_add_one_last_lt {n : ℕ} (hn : 2 ≤ n) (d : ZMod n → ℤ) (k : Fin n)
    (hk : k.val = n - 1) (hk_eq : (k.val : ZMod (n + 1)) + 2 = 0) {j : ZMod (n + 1)}
    (hlt : j.val < n - 2) :
    cornerBlowup d k (j + 1) = cornerBlowup (fun i => d (i + 1)) ⟨n - 2, by omega⟩ j := by
  have : NeZero n := ⟨by omega⟩
  have hj1 : (j + 1).val = j.val + 1 := zmod_add_one_val (by omega)
  have hjc : j = (j.val : ZMod (n + 1)) := (ZMod.natCast_zmod_val j).symm
  have hj1c : j + 1 = ((j.val + 1 : ℕ) : ZMod (n + 1)) := by
    rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]
  have hn1 : j + 1 ≠ (k.val : ZMod (n + 1)) := by
    rw [hj1c, hk]; exact zmod_natCast_ne (by omega) (by omega) (by omega)
  have hn2 : j + 1 ≠ (k.val : ZMod (n + 1)) + 2 := by
    rw [hk_eq, ← Nat.cast_zero, hj1c]
    exact zmod_natCast_ne (by omega : j.val + 1 < n + 1) (by omega : 0 < n + 1) (by omega)
  have hn3 : j ≠ ((n - 2 : ℕ) : ZMod (n + 1)) := by
    rw [hjc]; exact zmod_natCast_ne (by omega) (by omega) (by omega)
  have hn4 : j ≠ ((n - 2 : ℕ) : ZMod (n + 1)) + 2 := by
    have heq2 : ((n - 2 : ℕ) : ZMod (n + 1)) + 2 = (n : ZMod (n + 1)) := by
      rw [Nat.cast_sub hn]; push_cast; ring
    rw [heq2, hjc]; exact zmod_natCast_ne (by omega) (by omega) (by omega)
  have hsd1 : shiftDown k (j + 1) = ((j.val + 1 : ℕ) : ZMod n) := by
    dsimp only [shiftDown]; rw [hj1]; split_ifs <;> [rfl; omega]
  have hsd2 : shiftDown ⟨n - 2, by omega⟩ j = (j.val : ZMod n) := by
    dsimp only [shiftDown]; split_ifs <;> [rfl; omega]
  rw [cornerBlowup_of_ne d k (by omega) hn1 hn2,
    cornerBlowup_of_ne _ ⟨n - 2, by omega⟩ (by dsimp; omega) hn3 hn4,
    hsd1, hsd2, Nat.cast_add, Nat.cast_one]

private theorem cornerBlowup_add_one_last {n : ℕ} (hn : 2 ≤ n) (d : ZMod n → ℤ) (k : Fin n)
    (hk : k.val = n - 1) (j : ZMod (n + 1)) :
    cornerBlowup d k (j + 1) = cornerBlowup (fun i => d (i + 1)) ⟨n - 2, by omega⟩ j := by
  have : NeZero n := ⟨by omega⟩
  have hj : j.val < n + 1 := ZMod.val_lt j
  have hk_eq : (k.val : ZMod (n + 1)) + 2 = 0 := by
    have h : ((n - 1 : ℕ) : ZMod (n + 1)) + 2 = ((n + 1 : ℕ) : ZMod (n + 1)) := by
      rw [Nat.cast_sub (by omega : 1 ≤ n)]; push_cast; ring
    rw [hk, h, ZMod.natCast_self]
  by_cases hjn : j.val = n
  · have hj0 : j + 1 = 0 := zmod_add_one_last hjn
    have hj_eq : j = ((n - 2 : ℕ) : ZMod (n + 1)) + 2 := by
      have hjv : j = (n : ZMod (n + 1)) := by simpa [hjn] using (ZMod.natCast_zmod_val j).symm
      rw [hjv, Nat.cast_sub hn]; ring
    have hn10 : ((n - 1 : ℕ) : ZMod n) + 1 = 0 := by simp [Nat.cast_sub (by omega : 1 ≤ n)]
    have hL : cornerBlowup d k (j + 1) = d 0 - 1 := by
      rw [hj0, cornerBlowup_of_mem d k (by rw [ZMod.val_zero]; omega) (Or.inr hk_eq.symm),
        shiftDown, ZMod.val_zero]; split_ifs <;> simp
    have hR : cornerBlowup (fun i => d (i + 1)) ⟨n - 2, by omega⟩ j = d 0 - 1 := by
      rw [cornerBlowup_of_mem _ ⟨n - 2, by omega⟩ (by dsimp; omega) (Or.inr hj_eq), shiftDown]
      dsimp only; split_ifs <;> [omega; simp [hjn, hn10]]
    exact hL.trans hR.symm
  · have hj1 : (j + 1).val = j.val + 1 := zmod_add_one_val (by omega)
    by_cases hjm1 : j.val = n - 1
    · dsimp only [cornerBlowup]; split_ifs <;> omega
    · by_cases hjm2 : j.val = n - 2
      · have hj_eq : j = ((n - 2 : ℕ) : ZMod (n + 1)) := by
          simpa [hjm2] using (ZMod.natCast_zmod_val j).symm
        have hj1_eq : j + 1 = (k.val : ZMod (n + 1)) := by
          rw [hj_eq, hk, Nat.cast_sub hn, Nat.cast_sub (by omega : 1 ≤ n)]; ring
        have hcast : ((n - 2 : ℕ) : ZMod n) + 1 = ((n - 1 : ℕ) : ZMod n) := by
          rw [Nat.cast_sub hn, Nat.cast_sub (by omega : 1 ≤ n)]; ring
        have hsum : n - 2 + 1 = n - 1 := by omega
        have hL : cornerBlowup d k (j + 1) = d ((n - 1 : ℕ) : ZMod n) - 1 := by
          rw [cornerBlowup_of_mem d k (by omega) (Or.inl hj1_eq), shiftDown]
          split_ifs <;> [simp [hj1, hjm2, hsum]; omega]
        have hR : cornerBlowup (fun i => d (i + 1)) ⟨n - 2, by omega⟩ j =
            d ((n - 1 : ℕ) : ZMod n) - 1 := by
          rw [cornerBlowup_of_mem _ ⟨n - 2, by omega⟩ (by dsimp; omega) (Or.inl hj_eq), shiftDown]
          dsimp only; split_ifs <;> [simp [hjm2, hcast]; omega]
        exact hL.trans hR.symm
      · exact cornerBlowup_add_one_last_lt hn d k hk hk_eq (by omega)

theorem isConj_monodromy_cornerBlowup {n : ℕ} (hn : 2 ≤ n) (d : ZMod n → ℤ) (k : Fin n) :
    IsConj (monodromy (cornerBlowup d k)) (monodromy d) := by
  rcases lt_or_eq_of_le (Nat.le_sub_one_of_lt k.isLt) with hk | hk
  · rw [monodromy_cornerBlowup_of_lt d (by omega)]
  · let dRot : ZMod n → ℤ := fun i => d (i + 1)
    let k' : Fin n := ⟨n - 2, by omega⟩
    have hconj_rot {m : ℕ} (hm : 0 < m) (f : ZMod m → ℤ) :
        IsConj (monodromy f) (monodromy (fun i => f (i + 1))) :=
      isConj_iff.mpr ⟨(stepMatrix (f 0))⁻¹, by rw [monodromy_rotate hm, inv_inv]⟩
    have hrot : (fun j => cornerBlowup d k (j + 1)) = cornerBlowup dRot k' :=
      funext (cornerBlowup_add_one_last hn d k hk)
    have hc1 := hconj_rot (by omega) (cornerBlowup d k)
    rw [hrot, monodromy_cornerBlowup_of_lt dRot (by dsimp [k']; omega)] at hc1
    exact hc1.trans (hconj_rot (by omega) d).symm

private def cornerBlowupFwd {n : ℕ} {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] (k : Fin n) : CycleConePoint (n + 1) R → CycleConePoint n R
  | .origin => .origin
  | .ray j r =>
    if j.val = k.val + 1 then .interior (k.val : ZMod n) r r else .ray (shiftDown k j) r
  | .interior j a b =>
    if j.val = k.val then
      .interior (k.val : ZMod n) ⟨a.val + b.val, add_pos a.property b.property⟩ b
    else if j.val = k.val + 1 then
      .interior (k.val : ZMod n) a ⟨a.val + b.val, add_pos a.property b.property⟩
    else .interior (shiftDown k j) a b

private def cornerBlowupInv {n : ℕ} {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] (k : Fin n) : CycleConePoint n R → CycleConePoint (n + 1) R
  | .origin => .origin
  | .ray i r => .ray (shiftUp k i) r
  | .interior i x y =>
    if i.val = k.val then
      if hxy : x.val < y.val then
        .interior ((k.val : ZMod (n + 1)) + 1) x ⟨y.val - x.val, sub_pos.mpr hxy⟩
      else if hyx : y.val < x.val then
        .interior (k.val : ZMod (n + 1)) ⟨x.val - y.val, sub_pos.mpr hyx⟩ y
      else .ray ((k.val : ZMod (n + 1)) + 1) x
    else .interior (shiftUp k i) x y

private lemma cornerBlowupInv_cornerBlowupFwd {n : ℕ} {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] (k : Fin n) (p : CycleConePoint (n + 1) R) :
    cornerBlowupInv k (cornerBlowupFwd k p) = p := by
  have : NeZero n := ⟨Nat.ne_of_gt k.pos⟩
  have hkval : (k.val : ZMod n).val = k.val := ZMod.val_natCast_of_lt k.isLt
  have hk0 : (k.val : ZMod (n + 1)).val = k.val := ZMod.val_natCast_of_lt (by omega)
  have hk1 : ((k.val : ZMod (n + 1)) + 1).val = k.val + 1 := by
    simpa [Nat.cast_add] using ZMod.val_natCast_of_lt (n := n + 1) (by omega : k.val + 1 < n + 1)
  cases p with
  | origin => rfl
  | ray j r =>
    dsimp only [cornerBlowupFwd]; split_ifs with h1
    · have hjv : (k.val : ZMod (n + 1)) + 1 = j := ZMod.val_injective (n + 1) (by rw [hk1, h1])
      simp [cornerBlowupInv, hkval, hjv]
    · simp only [cornerBlowupInv, shiftUp_shiftDown k h1]
  | interior j a b =>
    dsimp only [cornerBlowupFwd]; split_ifs with h1 h2
    · have hgt : b.val < a.val + b.val := by linarith [a.property]
      have hlt : ¬ a.val + b.val < b.val := not_lt.mpr hgt.le
      have hjv : (k.val : ZMod (n + 1)) = j := ZMod.val_injective (n + 1) (by rw [hk0, h1])
      simp [cornerBlowupInv, hkval, hlt, hgt, hjv]
    · have hlt : a.val < a.val + b.val := by linarith [b.property]
      have hjv : (k.val : ZMod (n + 1)) + 1 = j := ZMod.val_injective (n + 1) (by rw [hk1, h2])
      simp [cornerBlowupInv, hkval, hlt, hjv]
    · have hne : (shiftDown k j).val ≠ k.val := by rw [shiftDown_val]; split_ifs <;> omega
      simp [cornerBlowupInv, hne, shiftUp_shiftDown k h2]

private lemma cornerBlowupFwd_cornerBlowupInv {n : ℕ} {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] (k : Fin n) (p : CycleConePoint n R) :
    cornerBlowupFwd k (cornerBlowupInv k p) = p := by
  have : NeZero n := ⟨Nat.ne_of_gt k.pos⟩
  cases p with
  | origin => rfl
  | ray i r =>
    simp [cornerBlowupInv, cornerBlowupFwd, shiftUp_val_ne k i, shiftDown_shiftUp]
  | interior i x y =>
    have hki (h : i.val = k.val) : (k.val : ZMod n) = i := by rw [← h, ZMod.natCast_zmod_val]
    have hk0 : (k.val : ZMod (n + 1)).val = k.val := ZMod.val_natCast_of_lt (by omega)
    have hk1 : ((k.val : ZMod (n + 1)) + 1).val = k.val + 1 := by
      simpa [Nat.cast_add] using ZMod.val_natCast_of_lt (n := n + 1) (by omega : k.val + 1 < n + 1)
    dsimp only [cornerBlowupInv]; split_ifs with h1 h2 h3
    · simp [cornerBlowupFwd, hk1, hki h1]
    · simp [cornerBlowupFwd, hk0, hki h1]
    · have hxy : x = y := Subtype.ext (le_antisymm (not_lt.mp h3) (not_lt.mp h2))
      simp [cornerBlowupFwd, hk1, hki h1, hxy]
    · have hne0 : (shiftUp k i).val ≠ k.val := by rw [shiftUp_val]; split_ifs <;> omega
      simp [cornerBlowupFwd, hne0, shiftUp_val_ne k i, shiftDown_shiftUp]

/-- A corner blow-up identifies the subdivided cone complex bijectively with the original one. -/
noncomputable def cornerBlowupEquiv {n : ℕ} {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] (k : Fin n) : CycleConePoint (n + 1) R ≃ CycleConePoint n R where
  toFun := cornerBlowupFwd k
  invFun := cornerBlowupInv k
  left_inv := cornerBlowupInv_cornerBlowupFwd k
  right_inv := cornerBlowupFwd_cornerBlowupInv k

private lemma cornerBlowupFwd_coneMk_of_ne {n : ℕ} {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] (k : Fin n) {j : ZMod (n + 1)}
    (hj0 : j.val ≠ k.val) (hj1 : j.val ≠ k.val + 1) {a b : R} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    cornerBlowupFwd k (CycleConePoint.coneMk j a b ha hb) =
      CycleConePoint.coneMk (shiftDown k j) a b ha hb := by
  have : NeZero n := ⟨Nat.ne_of_gt k.pos⟩
  have hjlt := ZMod.val_lt j
  rcases lt_or_eq_of_le ha with ha0 | rfl <;> rcases lt_or_eq_of_le hb with hb0 | rfl
  · simp [CycleConePoint.coneMk_pos_pos _ ha0 hb0, cornerBlowupFwd, hj0, hj1]
  · simp [CycleConePoint.coneMk_pos_zero _ ha0, cornerBlowupFwd, hj1]
  · have hsucc_ne : (j + 1).val ≠ k.val + 1 := by
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hjlt) with hjn | hjn
      · rw [zmod_add_one_val hjn]; omega
      · rw [zmod_add_one_last hjn, ZMod.val_zero]; omega
    have hsucc_shift : shiftDown k (j + 1) = shiftDown k j + 1 := by
      dsimp only [shiftDown]
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hjlt) with hjn | hjn
      · rw [zmod_add_one_val hjn]; split_ifs <;> try omega
        · push_cast; rfl
        · rw [Nat.cast_sub (by omega : 1 ≤ j.val)]; push_cast; ring
      · rw [zmod_add_one_last hjn, ZMod.val_zero]; split_ifs <;> try omega
        rw [hjn, Nat.cast_sub (by omega : 1 ≤ n)]; push_cast; ring_nf
        exact (ZMod.natCast_self n).symm
    simp [CycleConePoint.coneMk_zero_pos _ hb0, cornerBlowupFwd, hsucc_ne, hsucc_shift]
  · simp [CycleConePoint.coneMk, cornerBlowupFwd]

private lemma cornerBlowupFwd_coneMk_eq {n : ℕ} {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] (k : Fin n) {j : ZMod (n + 1)} (hj : j.val = k.val)
    {a b : R} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    cornerBlowupFwd k (CycleConePoint.coneMk j a b ha hb) =
      CycleConePoint.coneMk (k.val : ZMod n) (a + b) b (add_nonneg ha hb) hb := by
  have hj1 : (j + 1).val = k.val + 1 := by rw [zmod_add_one_val (by omega), hj]
  rcases lt_or_eq_of_le ha with ha0 | rfl <;> rcases lt_or_eq_of_le hb with hb0 | rfl
  · simp [CycleConePoint.coneMk_pos_pos _ ha0 hb0,
      CycleConePoint.coneMk_pos_pos _ (add_pos ha0 hb0) hb0, cornerBlowupFwd, hj]
  · simp [CycleConePoint.coneMk_pos_zero _ ha0, cornerBlowupFwd, hj, shiftDown]
  · simp [CycleConePoint.coneMk_zero_pos _ hb0, CycleConePoint.coneMk_pos_pos _ hb0 hb0,
      cornerBlowupFwd, hj1]
  · simp [CycleConePoint.coneMk, cornerBlowupFwd]

private lemma cornerBlowupFwd_coneMk_succ {n : ℕ} {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] (hn : 2 ≤ n) (k : Fin n) {j : ZMod (n + 1)} (hj : j.val = k.val + 1)
    {a b : R} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    cornerBlowupFwd k (CycleConePoint.coneMk j a b ha hb) =
      CycleConePoint.coneMk (k.val : ZMod n) a (a + b) ha (add_nonneg ha hb) := by
  have : NeZero n := ⟨by omega⟩
  rcases lt_or_eq_of_le ha with ha0 | rfl <;> rcases lt_or_eq_of_le hb with hb0 | rfl
  · simp [CycleConePoint.coneMk_pos_pos _ ha0 hb0,
      CycleConePoint.coneMk_pos_pos _ ha0 (add_pos ha0 hb0), cornerBlowupFwd, hj]
  · simp [CycleConePoint.coneMk_pos_zero _ ha0, CycleConePoint.coneMk_pos_pos _ ha0 ha0,
      cornerBlowupFwd, hj]
  · simp only [CycleConePoint.coneMk_zero_pos _ hb0, cornerBlowupFwd, zero_add]
    rcases lt_or_eq_of_le (Nat.le_sub_one_of_lt k.isLt) with hk | hk
    · have hj1 : (j + 1).val = k.val + 2 := by rw [zmod_add_one_val (by omega), hj]
      dsimp only [shiftDown]; split_ifs <;> simp_all [Nat.cast_add, Nat.cast_one]
    · have hj1 : j + 1 = 0 := zmod_add_one_last (by omega)
      have hk1 : (k.val : ZMod n) + 1 = 0 := by
        rw [hk, Nat.cast_sub (by omega : 1 ≤ n)]; push_cast; ring_nf; exact ZMod.natCast_self n
      simp [hj1, hk1, ZMod.val_zero, shiftDown]
  · simp [CycleConePoint.coneMk, cornerBlowupFwd]

/-- On every maximal cone of the subdivided complex, `cornerBlowupEquiv` restricts to an
integral affine isomorphism (via `1`, `ModularGroup.T`, or `cornerLowerMatrix`) onto a cone of
the original complex. -/
theorem cornerBlowupEquiv_integralAffine {n : ℕ} {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] (hn : 3 ≤ n) (d : ZMod n → ℤ) (k : Fin n) (j : ZMod (n + 1)) :
    ∃ (i : ZMod n) (g : SL(2, ℤ)),
      ∀ {p : CycleConePoint (n + 1) R}, p ∈ CycleConePoint.cone j →
        cornerBlowupEquiv k p ∈ CycleConePoint.cone i ∧
          chart d (i + 1) (cornerBlowupEquiv k p) =
            ((g : SL(2, R)) : Matrix (Fin 2) (Fin 2) R) *ᵥ chart (cornerBlowup d k) (j + 1) p := by
  have hchart {m : ℕ} (hm : 3 ≤ m) (d₀ : ZMod m → ℤ) (q : ZMod m) {a b : R}
      (ha : 0 ≤ a) (hb : 0 ≤ b) :
      chart d₀ (q + 1) (CycleConePoint.coneMk q a b ha hb) = ![a, b] := by
    simpa only [add_sub_cancel_right] using chart_coneMk_pred hm d₀ (q + 1) ha hb
  by_cases hj0 : j.val = k.val
  · refine ⟨(k.val : ZMod n), ModularGroup.T, fun {p} hp => ?_⟩
    rcases hp with ⟨a, b, ha, hb, rfl⟩
    have hfp : cornerBlowupEquiv k (CycleConePoint.coneMk j a b ha hb) =
        CycleConePoint.coneMk (k.val : ZMod n) (a + b) b (add_nonneg ha hb) hb :=
      cornerBlowupFwd_coneMk_eq k hj0 ha hb
    refine ⟨⟨a + b, b, add_nonneg ha hb, hb, hfp⟩, ?_⟩
    rw [hfp, hchart hn d _ (add_nonneg ha hb) hb, hchart (by omega) (cornerBlowup d k) j ha hb]
    ext t; fin_cases t <;> simp [ModularGroup.T, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · by_cases hj1 : j.val = k.val + 1
    · refine ⟨(k.val : ZMod n), cornerLowerMatrix, fun {p} hp => ?_⟩
      rcases hp with ⟨a, b, ha, hb, rfl⟩
      have hfp : cornerBlowupEquiv k (CycleConePoint.coneMk j a b ha hb) =
          CycleConePoint.coneMk (k.val : ZMod n) a (a + b) ha (add_nonneg ha hb) :=
        cornerBlowupFwd_coneMk_succ (by omega) k hj1 ha hb
      refine ⟨⟨a, a + b, ha, add_nonneg ha hb, hfp⟩, ?_⟩
      rw [hfp, hchart hn d _ ha (add_nonneg ha hb), hchart (by omega) (cornerBlowup d k) j ha hb]
      ext t; fin_cases t <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · refine ⟨shiftDown k j, 1, fun {p} hp => ?_⟩
      rcases hp with ⟨a, b, ha, hb, rfl⟩
      have hfp : cornerBlowupEquiv k (CycleConePoint.coneMk j a b ha hb) =
          CycleConePoint.coneMk (shiftDown k j) a b ha hb :=
        cornerBlowupFwd_coneMk_of_ne k hj0 hj1 ha hb
      refine ⟨⟨a, b, ha, hb, hfp⟩, ?_⟩
      rw [hfp, hchart hn d _ ha hb, hchart (by omega) (cornerBlowup d k) j ha hb]; simp

/-- A finite sequence of corner blow-ups starting from `(n, d)`. -/
inductive CornerBlowupChain : ∀ {n : ℕ}, (ZMod n → ℤ) → ∀ {n' : ℕ}, (ZMod n' → ℤ) → Prop
  | refl {n : ℕ} (d : ZMod n → ℤ) : CornerBlowupChain d d
  | step {n : ℕ} {d : ZMod n → ℤ} {n' : ℕ} {d' : ZMod n' → ℤ} :
      CornerBlowupChain d d' → (k : Fin n') → CornerBlowupChain d (cornerBlowup d' k)

theorem CornerBlowupChain.le_length {n : ℕ} {d : ZMod n → ℤ} {n' : ℕ} {d' : ZMod n' → ℤ}
    (h : CornerBlowupChain d d') : n ≤ n' := by
  induction h with
  | refl => exact le_rfl
  | step _ _ ih => omega

/-- An arbitrary sequence of corner blow-ups preserves monodromy up to conjugacy and induces a
cone-wise integral affine bijection on the cycle cone complex. -/
theorem CornerBlowupChain.exists_equiv_integralAffine {n : ℕ} {R : Type*} [CommRing R]
    [LinearOrder R] [IsStrictOrderedRing R] (hn : 3 ≤ n) {d : ZMod n → ℤ}
    {n' : ℕ} {d' : ZMod n' → ℤ} (h : CornerBlowupChain d d') :
    IsConj (monodromy d') (monodromy d) ∧
      ∃ e : CycleConePoint n' R ≃ CycleConePoint n R,
        ∀ j : ZMod n', ∃ (i : ZMod n) (g : SL(2, ℤ)),
          ∀ {p : CycleConePoint n' R}, p ∈ CycleConePoint.cone j →
            e p ∈ CycleConePoint.cone i ∧
              chart d (i + 1) (e p) =
                ((g : SL(2, R)) : Matrix (Fin 2) (Fin 2) R) *ᵥ chart d' (j + 1) p := by
  induction h with
  | refl =>
    exact ⟨IsConj.refl _, Equiv.refl _, fun j => ⟨j, 1, fun hp => ⟨hp, by simp⟩⟩⟩
  | @step m d' h k ih =>
    have hm : 3 ≤ m := by have := h.le_length; omega
    obtain ⟨hconj', e', he'⟩ := ih
    refine ⟨(isConj_monodromy_cornerBlowup (by omega) d' k).trans hconj',
      (cornerBlowupEquiv k).trans e', fun j => ?_⟩
    obtain ⟨i₁, g₁, h1⟩ := cornerBlowupEquiv_integralAffine (R := R) hm d' k j
    obtain ⟨i, g₂, h2⟩ := he' i₁
    refine ⟨i, g₂ * g₁, fun {p} hp => ?_⟩
    obtain ⟨hp1, hch1⟩ := h1 hp
    obtain ⟨hp2, hch2⟩ := h2 hp1
    refine ⟨hp2, ?_⟩
    dsimp only [Equiv.trans_apply]
    rw [hch2, hch1, map_mul, Matrix.SpecialLinearGroup.coe_mul, Matrix.mulVec_mulVec]

end CornerBlowup

section Checks

/-- The triangle `ℙ²` has trivial monodromy. -/
theorem monodromy_projectivePlane :
    monodromy (fun i : ZMod 3 => (![1, 1, 1] : Fin 3 → ℤ) i) = 1 := by decide

/-- The Hirzebruch surface `F_N` has trivial monodromy for every `N`. -/
theorem monodromy_hirzebruch (N : ℤ) :
    monodromy (fun i : ZMod 4 => (![-N, 0, N, 0] : Fin 4 → ℤ) i) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [monodromy, devMatrix, Matrix.mul_apply, Fin.sum_univ_two]

/-- Blowing up `ℙ²` at one smooth boundary point gives `d = ![0, 1, 1]`, whose monodromy is the
nontrivial shear `shearMatrix`. -/
theorem monodromy_projectivePlane_interiorBlowup :
    monodromy (fun i : ZMod 3 => (![0, 1, 1] : Fin 3 → ℤ) i) = shearMatrix := by decide

/-- Corner blow-up of the `ℙ²` triangle still has trivial monodromy. -/
theorem cornerBlowup_projectivePlane :
    monodromy (cornerBlowup (fun i : ZMod 3 => (![1, 1, 1] : Fin 3 → ℤ) i) 0) = 1 := by
  rw [monodromy_cornerBlowup_of_lt _ (by decide), monodromy_projectivePlane]

end Checks

end TauCeti.LogCalabiYau
