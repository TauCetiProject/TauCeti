/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.LocallyConvex.AbsConvex
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Probability.Distributions.Steinhaus.Basic

/-!
# Steinhaus moments and Rademacher bounds for families of operators

For a finite family `x : Fin n → E` in a complex normed space, the Steinhaus `p`-th moment
`TauCeti.steinhausMoment p x` is the `Lᵖ` norm of the random sum
`ω ↦ ∑ j, AddCircle.fourier 1 (ω j) • x j` over the torus `Fin n → AddCircle (1 : ℝ)`
equipped with its product Haar probability measure.

A family `S : Set (X →L[ℂ] Y)` of continuous linear operators has Rademacher `p`-bound `C`
(`TauCeti.RadBound p S C`) when `steinhausMoment p (fun j => T j (x j)) ≤ C * steinhausMoment p x`
for every finite choice of operators `T j ∈ S` and vectors `x j : X`.

Because rotating each coordinate by a point of `Circle` translates the torus and leaves Haar
measure invariant, the general rotation-invariance and contraction principles of
`TauCeti.Probability.Distributions.Steinhaus.Basic` yield unimodular phase invariance
(`TauCeti.steinhausMoment_mul_unit_eq`) and complex phase contraction for `1 ≤ p`
(`TauCeti.steinhausMoment_smul_le`, `TauCeti.steinhausMoment_update_smul_le`). Together with
Minkowski's inequality and Lipschitz continuity (`TauCeti.lipschitzWith_steinhausMoment`), this
shows that for fixed other coordinates the sublevel set
`{z | steinhausMoment p (update y j z) ≤ C * M}` is closed and absolutely convex, yielding
preservation of `RadBound` under pointwise closed absolutely convex hulls
(`TauCeti.radBound_of_closedAbsConvexHull_image`), as well as the uniform operator-norm bound
(`TauCeti.RadBound.norm_le`), singleton, sum, and composition rules.

## Main declarations

* `TauCeti.steinhausMoment`, `TauCeti.steinhausMoment_def`: the `Lᵖ` moment of a finite sum with
  independent uniform unit-circle phases and its defining equation.
* `TauCeti.steinhausMoment_single`, `TauCeti.norm_le_steinhausMoment`,
  `TauCeti.steinhausMoment_eq_zero_iff`: single-vector evaluation, coordinate lower bound, and
  definiteness for `0 < p` / `1 ≤ p`.
* `TauCeti.lipschitzWith_steinhausMoment`, `TauCeti.continuous_steinhausMoment`: Lipschitz
  continuity on `Fin n → E` for `1 ≤ p`.
* `TauCeti.steinhausMoment_mul_unit_eq`: `@[simp]` invariance under coordinatewise `Circle`
  scalings.
* `TauCeti.steinhausMoment_smul_le`: complex phase contraction for `1 ≤ p` and `‖c j‖ ≤ 1`.
* `TauCeti.RadBound`, `TauCeti.radBound_iff`: finite Rademacher `p`-bound for a family of bounded
  complex linear maps and its defining characterization.
* `TauCeti.RadBound.norm_le`: every operator in a family with `RadBound p S C` (`0 < p`) has
  operator norm at most `C`.
* `TauCeti.radBound_singleton`: a singleton `{T}` has Rademacher `p`-bound `‖T‖₊`.
* `TauCeti.RadBound.add` and `TauCeti.RadBound.comp`: sum and composition rules for `RadBound`.
* `TauCeti.radBound_of_closedAbsConvexHull_image`: pointwise closed absolutely convex hulls
  preserve a uniform Rademacher `p`-bound for `1 ≤ p`.

## References

* T. Hytönen, J. van Neerven, M. Veraar, and L. Weis, *Analysis in Banach Spaces*, Vol. I,
  §5.2 and Vol. II, §8.1.
-/

public section

noncomputable section

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology BigOperators ComplexOrder

namespace TauCeti

/-- The `Lᵖ` moment of a finite sum with independent uniform unit-circle (Steinhaus) phases. -/
def steinhausMoment {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (p : ℝ)
    {n : ℕ} (x : Fin n → E) : ℝ :=
  (eLpNorm (fun ω : Fin n → AddCircle (1 : ℝ) =>
    ∑ j, AddCircle.fourier (1 : ℤ) (ω j) • x j) (ENNReal.ofReal p) volume).toReal

/-- The defining formula of `TauCeti.steinhausMoment`. -/
theorem steinhausMoment_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (p : ℝ)
    {n : ℕ} (x : Fin n → E) :
    steinhausMoment p x =
      (eLpNorm (fun ω : Fin n → AddCircle (1 : ℝ) =>
        ∑ j, AddCircle.fourier (1 : ℤ) (ω j) • x j) (ENNReal.ofReal p) volume).toReal := by
  rw [steinhausMoment]

/-- Finite Rademacher `p`-bound for a family of complex continuous linear maps, tested with
independent uniform unit-circle phases. -/
def RadBound (p : ℝ) {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] (S : Set (X →L[ℂ] Y)) (C : ℝ≥0) : Prop :=
  ∀ (n : ℕ) (T : Fin n → X →L[ℂ] Y) (x : Fin n → X), (∀ j, T j ∈ S) →
    steinhausMoment p (fun j => T j (x j)) ≤ C * steinhausMoment p x

/-- Characterization of `TauCeti.RadBound` by its defining finite-family inequality. -/
theorem radBound_iff {p : ℝ} {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] {S : Set (X →L[ℂ] Y)} {C : ℝ≥0} :
    RadBound p S C ↔
      ∀ (n : ℕ) (T : Fin n → X →L[ℂ] Y) (x : Fin n → X), (∀ j, T j ∈ S) →
        steinhausMoment p (fun j => T j (x j)) ≤ C * steinhausMoment p x :=
  Iff.rfl

section SteinhausMoment

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

private lemma continuous_steinhausSum {n : ℕ} (x : Fin n → E) :
    Continuous (fun ω : Fin n → AddCircle (1 : ℝ) =>
      ∑ j, AddCircle.fourier (1 : ℤ) (ω j) • x j) := by
  fun_prop

private lemma norm_steinhausSum_le {n : ℕ} (x : Fin n → E)
    (ω : Fin n → AddCircle (1 : ℝ)) :
    ‖∑ j, AddCircle.fourier (1 : ℤ) (ω j) • x j‖ ≤ ∑ j, ‖x j‖ := by
  refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun j _ => ?_)
  rw [norm_smul, AddCircle.fourier_apply, Circle.norm_coe, one_mul]

private lemma eLpNorm_steinhausSum_le {p : ℝ} {n : ℕ} (x : Fin n → E) :
    eLpNorm (fun ω : Fin n → AddCircle (1 : ℝ) =>
      ∑ j, AddCircle.fourier (1 : ℤ) (ω j) • x j) (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal (∑ j, ‖x j‖) := by
  have : IsProbabilityMeasure (volume : Measure (AddCircle (1 : ℝ))) :=
    ⟨UnitAddCircle.measure_univ⟩
  have h1 : eLpNorm (fun ω : Fin n → AddCircle (1 : ℝ) =>
        ∑ j, AddCircle.fourier (1 : ℤ) (ω j) • x j) (ENNReal.ofReal p) volume ≤
      eLpNorm (fun _ : Fin n → AddCircle (1 : ℝ) =>
        ∑ j, ‖x j‖) (ENNReal.ofReal p) volume :=
    eLpNorm_mono_eNorm (continuous_steinhausSum x).aestronglyMeasurable fun ω => by
      rw [eNorm_le_iff_norm_le]
      exact (norm_steinhausSum_le x ω).trans (le_abs_self _)
  refine h1.trans ?_
  by_cases hp0 : ENNReal.ofReal p = 0
  · simp [hp0, eLpNorm_exponent_zero aestronglyMeasurable_const]
  · rw [eLpNorm_const' _ hp0 ENNReal.ofReal_ne_top]
    simp [measure_univ, Real.eNorm_eq_ofReal (Finset.sum_nonneg fun _ _ => norm_nonneg _)]

private lemma eLpNorm_steinhausSum_ne_top {p : ℝ} {n : ℕ} (x : Fin n → E) :
    eLpNorm (fun ω : Fin n → AddCircle (1 : ℝ) =>
      ∑ j, AddCircle.fourier (1 : ℤ) (ω j) • x j) (ENNReal.ofReal p) volume ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (eLpNorm_steinhausSum_le x)

private lemma map_mul_toCircle_eq (n : ℕ) (a : Fin n → Circle) :
    (volume : Measure (Fin n → AddCircle (1 : ℝ))).map (fun ω i => a i * (ω i).toCircle) =
      (volume : Measure (Fin n → AddCircle (1 : ℝ))).map (fun ω i => (ω i).toCircle) := by
  let θ : Fin n → AddCircle (1 : ℝ) :=
    fun i => (AddCircle.homeomorphCircle one_ne_zero).symm (a i)
  have hmp :
      MeasurePreserving (· + θ) (volume : Measure (Fin n → AddCircle (1 : ℝ))) volume :=
    measurePreserving_add_right volume θ
  have hfun : (fun ω : Fin n → AddCircle (1 : ℝ) => fun i => a i * (ω i).toCircle) =
      (fun ω : Fin n → AddCircle (1 : ℝ) => fun i => (ω i).toCircle) ∘ (· + θ) := by
    funext ω i
    simp only [Function.comp_apply, Pi.add_apply, AddCircle.toCircle_add]
    rw [← AddCircle.homeomorphCircle_apply one_ne_zero (θ i),
      (AddCircle.homeomorphCircle one_ne_zero).apply_symm_apply, mul_comm]
  have hmeas : Measurable (fun ω : Fin n → AddCircle (1 : ℝ) => fun i => (ω i).toCircle) := by
    fun_prop
  rw [hfun, ← Measure.map_map hmeas hmp.measurable, hmp.map_eq]

/-- The Steinhaus moment is nonnegative. -/
theorem steinhausMoment_nonneg {p : ℝ} {n : ℕ} (x : Fin n → E) :
    0 ≤ steinhausMoment p x :=
  ENNReal.toReal_nonneg

/-- The Steinhaus moment of the zero family vanishes. -/
@[simp]
theorem steinhausMoment_zero (p : ℝ) (n : ℕ) :
    steinhausMoment p (0 : Fin n → E) = 0 := by
  simp [steinhausMoment]

/-- The Steinhaus moment of an empty family vanishes. -/
@[simp]
theorem steinhausMoment_empty (p : ℝ) (x : Fin 0 → E) :
    steinhausMoment p x = 0 := by
  rw [Subsingleton.elim x 0, steinhausMoment_zero]

/-- On a single vector `Pi.single i v`, the Steinhaus `p`-th moment equals `‖v‖` for `0 < p`. -/
@[simp]
theorem steinhausMoment_single {p : ℝ} (hp : 0 < p) {n : ℕ} (i : Fin n) (v : E) :
    steinhausMoment p (Pi.single i v) = ‖v‖ := by
  have : IsProbabilityMeasure (volume : Measure (AddCircle (1 : ℝ))) :=
    ⟨UnitAddCircle.measure_univ⟩
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hp).ne'
  have heq : eLpNorm (fun ω : Fin n → AddCircle (1 : ℝ) =>
        ∑ j, AddCircle.fourier (1 : ℤ) (ω j) • (Pi.single i v : Fin n → E) j)
        (ENNReal.ofReal p) volume =
      eLpNorm (fun _ : Fin n → AddCircle (1 : ℝ) => v) (ENNReal.ofReal p) volume := by
    refine eLpNorm_congr_norm_ae (continuous_steinhausSum _).aestronglyMeasurable
      aestronglyMeasurable_const (ae_of_all _ fun ω => ?_)
    rw [Finset.sum_eq_single i (fun j _ hj => by simp [Pi.single_eq_of_ne hj])
      (fun hi => absurd (Finset.mem_univ i) hi), Pi.single_eq_same, norm_smul,
      AddCircle.fourier_apply, Circle.norm_coe, one_mul]
  rw [steinhausMoment_def, heq, eLpNorm_const' _ hp0 ENNReal.ofReal_ne_top]
  simp [measure_univ]

/-- The Steinhaus moment is bounded above by the `ℓ¹` sum of norms. -/
theorem steinhausMoment_le_sum_norm {p : ℝ} {n : ℕ} (x : Fin n → E) :
    steinhausMoment p x ≤ ∑ j, ‖x j‖ := by
  unfold steinhausMoment
  exact ENNReal.toReal_le_of_le_ofReal (Finset.sum_nonneg fun j _ => norm_nonneg _)
    (eLpNorm_steinhausSum_le x)

/-- The Steinhaus moment is positively homogeneous in the family of vectors. -/
theorem steinhausMoment_smul (p : ℝ) {n : ℕ} (c : ℂ) (x : Fin n → E) :
    steinhausMoment p (fun j => c • x j) = ‖c‖ * steinhausMoment p x := by
  let f : (Fin n → AddCircle (1 : ℝ)) → E := fun ω =>
    ∑ j, AddCircle.fourier (1 : ℤ) (ω j) • x j
  have hfun : (fun ω : Fin n → AddCircle (1 : ℝ) =>
      ∑ j, AddCircle.fourier (1 : ℤ) (ω j) • (c • x j)) = c • f := by
    ext ω
    simp only [Pi.smul_apply, f, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => smul_comm _ _ _
  unfold steinhausMoment
  rw [hfun, eLpNorm_const_smul, ENNReal.toReal_mul, toReal_eNorm]

/-- Triangle inequality (Minkowski) for the Steinhaus moment when `1 ≤ p`. -/
theorem steinhausMoment_add_le {p : ℝ} (hp : 1 ≤ p) {n : ℕ} (x y : Fin n → E) :
    steinhausMoment p (x + y) ≤ steinhausMoment p x + steinhausMoment p y := by
  have hp1 : 1 ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp
  let f : (Fin n → AddCircle (1 : ℝ)) → E := fun ω =>
    ∑ j, AddCircle.fourier (1 : ℤ) (ω j) • x j
  let g : (Fin n → AddCircle (1 : ℝ)) → E := fun ω =>
    ∑ j, AddCircle.fourier (1 : ℤ) (ω j) • y j
  have hfun : (fun ω : Fin n → AddCircle (1 : ℝ) =>
      ∑ j, AddCircle.fourier (1 : ℤ) (ω j) • (x + y) j) = f + g := by
    ext ω
    simp only [Pi.add_apply, f, g, smul_add, Finset.sum_add_distrib]
  have hle : eLpNorm (f + g) (ENNReal.ofReal p) volume ≤
      eLpNorm f (ENNReal.ofReal p) volume + eLpNorm g (ENNReal.ofReal p) volume :=
    eLpNorm_add_le hp1
  unfold steinhausMoment
  rw [hfun]
  calc
    (eLpNorm (f + g) (ENNReal.ofReal p) volume).toReal
      ≤ (eLpNorm f (ENNReal.ofReal p) volume + eLpNorm g (ENNReal.ofReal p) volume).toReal :=
        ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨eLpNorm_steinhausSum_ne_top x,
          eLpNorm_steinhausSum_ne_top y⟩) hle
    _ = (eLpNorm f (ENNReal.ofReal p) volume).toReal +
          (eLpNorm g (ENNReal.ofReal p) volume).toReal :=
        ENNReal.toReal_add (eLpNorm_steinhausSum_ne_top x) (eLpNorm_steinhausSum_ne_top y)

/-- Negating a family leaves its Steinhaus moment unchanged. -/
@[simp]
theorem steinhausMoment_neg (p : ℝ) {n : ℕ} (x : Fin n → E) :
    steinhausMoment p (-x) = steinhausMoment p x := by
  have h : (-x : Fin n → E) = fun j => (-1 : ℂ) • x j := by ext j; simp
  rw [h, steinhausMoment_smul, norm_neg, norm_one, one_mul]

/-- Reverse triangle inequality for the Steinhaus moment when `1 ≤ p`. -/
theorem abs_steinhausMoment_sub_le {p : ℝ} (hp : 1 ≤ p) {n : ℕ} (x y : Fin n → E) :
    |steinhausMoment p x - steinhausMoment p y| ≤ steinhausMoment p (x - y) := by
  rw [abs_sub_le_iff]
  constructor
  · have h := steinhausMoment_add_le hp (x - y) y
    simpa [sub_add_cancel] using sub_le_iff_le_add.mpr h
  · have h := steinhausMoment_add_le hp (y - x) x
    have hneg : steinhausMoment p (y - x) = steinhausMoment p (x - y) := by
      rw [← neg_sub x y, steinhausMoment_neg]
    rw [hneg] at h
    simpa [sub_add_cancel] using sub_le_iff_le_add.mpr h

/-- The Steinhaus moment is `n`-Lipschitz on `Fin n → E` for `1 ≤ p`. -/
theorem lipschitzWith_steinhausMoment {p : ℝ} (hp : 1 ≤ p) (n : ℕ) :
    LipschitzWith n (steinhausMoment p : (Fin n → E) → ℝ) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [Real.dist_eq, dist_eq_norm]
  calc |steinhausMoment p x - steinhausMoment p y|
      ≤ ∑ j : Fin n, ‖(x - y) j‖ :=
        (abs_steinhausMoment_sub_le hp x y).trans (steinhausMoment_le_sum_norm (x - y))
    _ ≤ Finset.univ.card • ‖x - y‖ :=
        Finset.sum_le_card_nsmul _ _ _ fun j _ => norm_le_pi_norm (x - y) j
    _ = (n : ℝ) * ‖x - y‖ := by simp

/-- Continuity of the Steinhaus moment on `Fin n → E` for `1 ≤ p`. -/
theorem continuous_steinhausMoment {p : ℝ} (hp : 1 ≤ p) (n : ℕ) :
    Continuous (fun x : Fin n → E => steinhausMoment p x) :=
  (lipschitzWith_steinhausMoment hp n).continuous

/-- Multiplying each coordinate by a point of the unit circle leaves the Steinhaus moment
unchanged. -/
@[simp]
theorem steinhausMoment_mul_unit_eq (p : ℝ) {n : ℕ} (u : Fin n → Circle) (x : Fin n → E) :
    steinhausMoment p (fun j => (u j : ℂ) • x j) = steinhausMoment p x := by
  have hr : ∀ i : Fin n, AEMeasurable (fun ω : Fin n → AddCircle (1 : ℝ) => (ω i).toCircle)
      volume := fun i => (by fun_prop : Measurable _).aemeasurable
  have heq := eLpNorm_sum_mul_smul_eq_of_map_mul_eq hr (map_mul_toCircle_eq n) u x
    (ENNReal.ofReal p)
  simp_rw [steinhausMoment_def, AddCircle.fourier_one]
  have hlhs : (fun ω : Fin n → AddCircle (1 : ℝ) =>
      ∑ j, ((ω j).toCircle : ℂ) • ((u j : ℂ) • x j)) =
      fun ω => ∑ j, ((u j : ℂ) * ((ω j).toCircle : ℂ)) • x j := by
    ext ω
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_smul, mul_comm]
  rw [hlhs, heq]

/-- Complex phase contraction: scaling every coordinate by a complex scalar of norm at most `1`
does not increase the Steinhaus `p`-th moment for `1 ≤ p`. -/
theorem steinhausMoment_smul_le {p : ℝ} (hp : 1 ≤ p) {n : ℕ} (c : Fin n → ℂ)
    (hc : ∀ j, ‖c j‖ ≤ 1) (x : Fin n → E) :
    steinhausMoment p (fun j => c j • x j) ≤ steinhausMoment p x := by
  have hr : ∀ i : Fin n, AEMeasurable (fun ω : Fin n → AddCircle (1 : ℝ) => (ω i).toCircle)
      volume := fun i => (by fun_prop : Measurable _).aemeasurable
  have hp1 : 1 ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp
  have hle := eLpNorm_sum_mul_smul_le_of_map_mul_eq hr (map_mul_toCircle_eq n) x hc hp1
  have hlhs : (fun ω : Fin n → AddCircle (1 : ℝ) =>
      ∑ j, AddCircle.fourier (1 : ℤ) (ω j) • (c j • x j)) =
      fun ω => ∑ j, (c j * ((ω j).toCircle : ℂ)) • x j := by
    ext ω
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [AddCircle.fourier_one, smul_smul, mul_comm]
  have hrhs : (fun ω : Fin n → AddCircle (1 : ℝ) =>
      ∑ j, AddCircle.fourier (1 : ℤ) (ω j) • x j) =
      fun ω => ∑ j, ((ω j).toCircle : ℂ) • x j := by
    ext ω
    simp_rw [AddCircle.fourier_one]
  rw [steinhausMoment_def, steinhausMoment_def, hlhs]
  exact ENNReal.toReal_mono (eLpNorm_steinhausSum_ne_top x) (hrhs ▸ hle)

/-- Single-coordinate phase contraction: scaling one coordinate by a complex scalar of norm at
most `1` does not increase the Steinhaus `p`-th moment for `1 ≤ p`. -/
theorem steinhausMoment_update_smul_le {p : ℝ} (hp : 1 ≤ p) {n : ℕ} (x : Fin n → E)
    (j : Fin n) {c : ℂ} (hc : ‖c‖ ≤ 1) :
    steinhausMoment p (Function.update x j (c • x j)) ≤ steinhausMoment p x := by
  have hupd : Function.update x j (c • x j) =
      fun i => Function.update (fun _ => (1 : ℂ)) j c i • x i := by
    ext i
    by_cases hi : i = j
    · subst hi; simp
    · simp [Function.update_of_ne hi]
  rw [hupd]
  refine steinhausMoment_smul_le hp _ (fun i => ?_) x
  by_cases hi : i = j
  · subst hi; simpa using hc
  · simp [Function.update_of_ne hi]

/-- Each coordinate's norm is bounded by the Steinhaus `p`-th moment for `1 ≤ p`. -/
theorem norm_le_steinhausMoment {p : ℝ} (hp : 1 ≤ p) {n : ℕ} (x : Fin n → E) (i : Fin n) :
    ‖x i‖ ≤ steinhausMoment p x := by
  have hsingle : Pi.single i (x i) =
      fun j => (Pi.single i (1 : ℂ) : Fin n → ℂ) j • x j := by
    ext j
    by_cases hj : j = i
    · subst hj; simp
    · simp [Pi.single_eq_of_ne hj]
  calc ‖x i‖
      = steinhausMoment p (Pi.single i (x i)) :=
        (steinhausMoment_single (lt_of_lt_of_le zero_lt_one hp) i (x i)).symm
    _ ≤ steinhausMoment p x := by
        rw [hsingle]
        refine steinhausMoment_smul_le hp _ (fun j => ?_) x
        by_cases hj : j = i
        · subst hj; simp
        · simp [Pi.single_eq_of_ne hj]

/-- For `0 < p`, the Steinhaus `p`-th moment vanishes if and only if the family is zero. -/
theorem steinhausMoment_eq_zero_iff {p : ℝ} (hp : 0 < p) {n : ℕ} {x : Fin n → E} :
    steinhausMoment p x = 0 ↔ x = 0 := by
  refine ⟨fun h => ?_, fun h => by rw [h, steinhausMoment_zero]⟩
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hp).ne'
  have hnorm0 : eLpNorm (fun ω : Fin n → AddCircle (1 : ℝ) =>
      ∑ j, AddCircle.fourier (1 : ℤ) (ω j) • x j) (ENNReal.ofReal p) volume = 0 := by
    rw [steinhausMoment_def, ENNReal.toReal_eq_zero_iff] at h
    exact h.resolve_right (eLpNorm_steinhausSum_ne_top x)
  have hae : (fun ω : Fin n → AddCircle (1 : ℝ) =>
      ∑ j, AddCircle.fourier (1 : ℤ) (ω j) • x j) =ᵐ[volume] 0 :=
    (eLpNorm_eq_zero_iff hp0).1 hnorm0
  have hall : ∀ ω : Fin n → AddCircle (1 : ℝ),
      ∑ j, AddCircle.fourier (1 : ℤ) (ω j) • x j = 0 :=
    congrFun ((continuous_steinhausSum x).ae_eq_iff_eq volume continuous_const |>.1 hae)
  ext i
  have h0 := hall 0
  simp only [Pi.zero_apply] at h0
  have h1 := hall (Function.update 0 i ((2⁻¹ : ℝ) : AddCircle (1 : ℝ)))
  have hzero : AddCircle.fourier (1 : ℤ) (0 : AddCircle (1 : ℝ)) = 1 := by
    rw [AddCircle.fourier_one, AddCircle.toCircle_zero, Circle.coe_one]
  have hhalf : AddCircle.fourier (1 : ℤ) ((2⁻¹ : ℝ) : AddCircle (1 : ℝ)) = -1 := by
    rw [AddCircle.fourier_coe_apply]
    have : 2 * Real.pi * Complex.I * (1 : ℤ) * (2⁻¹ : ℝ) / (1 : ℝ) =
        Real.pi * Complex.I := by
      push_cast; ring
    rw [this, Complex.exp_pi_mul_I]
  have hdiff : ∑ j, (AddCircle.fourier (1 : ℤ) (0 : AddCircle (1 : ℝ)) -
      AddCircle.fourier (1 : ℤ) (Function.update (0 : Fin n → AddCircle (1 : ℝ)) i
        ((2⁻¹ : ℝ) : AddCircle (1 : ℝ)) j)) • x j = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib]
    rw [h0, h1, sub_self]
  rw [Finset.sum_eq_single i (fun j _ hj => by simp [Function.update_of_ne hj])
    (fun hi => absurd (Finset.mem_univ i) hi)] at hdiff
  simp only [Function.update_self, hzero, hhalf, sub_neg_eq_add] at hdiff
  have htwo : ((1 : ℂ) + 1) ≠ 0 := by norm_num
  simpa using (smul_eq_zero.1 hdiff).resolve_left htwo

end SteinhausMoment

section RadBound

variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  [NormedAddCommGroup Z] [NormedSpace ℂ Z]

/-- Monotonicity of `RadBound` in the set of operators and the constant. -/
theorem RadBound.mono {p : ℝ} {S₁ S₂ : Set (X →L[ℂ] Y)} {C₁ C₂ : ℝ≥0}
    (h : RadBound p S₂ C₁) (hS : S₁ ⊆ S₂) (hC : C₁ ≤ C₂) :
    RadBound p S₁ C₂ := by
  intro n T x hT
  exact (h n T x fun j => hS (hT j)).trans <|
    mul_le_mul_of_nonneg_right (by exact_mod_cast hC) (steinhausMoment_nonneg x)

/-- Every operator in a family with Rademacher `p`-bound `C` (`0 < p`) has operator norm at
most `C`. -/
theorem RadBound.norm_le {p : ℝ} (hp : 0 < p) {S : Set (X →L[ℂ] Y)} {C : ℝ≥0}
    (h : RadBound p S C) {T : X →L[ℂ] Y} (hT : T ∈ S) : ‖T‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound T C.coe_nonneg fun x => ?_
  have h1 := h 1 (fun _ => T) (Pi.single 0 x) (fun _ => hT)
  have hsingle : (fun j : Fin 1 => T ((Pi.single 0 x : Fin 1 → X) j)) = Pi.single 0 (T x) := by
    ext j
    fin_cases j
    simp
  rw [hsingle, steinhausMoment_single hp, steinhausMoment_single hp] at h1
  exact h1

/-- A singleton family `{T}` has Rademacher `p`-bound `‖T‖₊`. -/
theorem radBound_singleton (p : ℝ) (T : X →L[ℂ] Y) :
    RadBound p {T} ‖T‖₊ := by
  intro n F x hF
  have hfun : (fun ω : Fin n → AddCircle (1 : ℝ) =>
      ∑ j, AddCircle.fourier (1 : ℤ) (ω j) • F j (x j)) =
      fun ω => T (∑ j, AddCircle.fourier (1 : ℤ) (ω j) • x j) := by
    ext ω
    simp only [map_sum, map_smul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Set.mem_singleton_iff.mp (hF j)]
  let f : (Fin n → AddCircle (1 : ℝ)) → X := fun ω =>
    ∑ j, AddCircle.fourier (1 : ℤ) (ω j) • x j
  have hle : eLpNorm (fun ω => T (f ω)) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal ‖T‖ * eLpNorm f (ENNReal.ofReal p) volume := by
    have h1 : eLpNorm (fun ω => T (f ω)) (ENNReal.ofReal p) volume ≤
        eLpNorm (‖T‖ • f) (ENNReal.ofReal p) volume :=
      eLpNorm_mono_eNorm (T.continuous.comp (continuous_steinhausSum x)).aestronglyMeasurable
        fun ω => by
          rw [eNorm_le_iff_norm_le, Pi.smul_apply, norm_smul,
            Real.norm_of_nonneg (norm_nonneg T)]
          exact T.le_opNorm _
    rwa [eLpNorm_const_smul, Real.eNorm_eq_ofReal (norm_nonneg T)] at h1
  unfold steinhausMoment
  rw [hfun]
  have hne : ENNReal.ofReal ‖T‖ * eLpNorm f (ENNReal.ofReal p) volume ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (eLpNorm_steinhausSum_ne_top x)
  calc
    (eLpNorm (fun ω => T (f ω)) (ENNReal.ofReal p) volume).toReal
      ≤ (ENNReal.ofReal ‖T‖ * eLpNorm f (ENNReal.ofReal p) volume).toReal :=
        ENNReal.toReal_mono hne hle
    _ = (‖T‖₊ : ℝ) * (eLpNorm f (ENNReal.ofReal p) volume).toReal := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (norm_nonneg T), coe_nnNorm]

/-- Sum rule (Minkowski) for Rademacher `p`-bounds when `1 ≤ p`. -/
theorem RadBound.add {p : ℝ} (hp : 1 ≤ p) {S₁ S₂ : Set (X →L[ℂ] Y)}
    {C₁ C₂ : ℝ≥0} (h₁ : RadBound p S₁ C₁) (h₂ : RadBound p S₂ C₂) :
    RadBound p {A | ∃ B₁ ∈ S₁, ∃ B₂ ∈ S₂, A = B₁ + B₂} (C₁ + C₂) := by
  intro n T x hT
  choose B₁ hB₁ B₂ hB₂ hEq using fun j => hT j
  have hsum : (fun j => T j (x j)) = (fun j => B₁ j (x j)) + (fun j => B₂ j (x j)) := by
    ext j
    simp [hEq j]
  rw [hsum]
  calc
    steinhausMoment p ((fun j => B₁ j (x j)) + (fun j => B₂ j (x j)))
      ≤ steinhausMoment p (fun j => B₁ j (x j)) + steinhausMoment p (fun j => B₂ j (x j)) :=
        steinhausMoment_add_le hp _ _
    _ ≤ C₁ * steinhausMoment p x + C₂ * steinhausMoment p x :=
        add_le_add (h₁ n B₁ x hB₁) (h₂ n B₂ x hB₂)
    _ = ((C₁ + C₂ : ℝ≥0) : ℝ) * steinhausMoment p x := by push_cast; ring

/-- Composition (product) rule for Rademacher `p`-bounds. -/
theorem RadBound.comp {p : ℝ} {S : Set (Y →L[ℂ] Z)} {T : Set (X →L[ℂ] Y)}
    {C₁ C₂ : ℝ≥0} (hS : RadBound p S C₁) (hT : RadBound p T C₂) :
    RadBound p {A | ∃ B₁ ∈ S, ∃ B₂ ∈ T, A = B₁.comp B₂} (C₁ * C₂) := by
  intro n F x hF
  choose B₁ hB₁ B₂ hB₂ hEq using fun j => hF j
  have hcomp : (fun j => F j (x j)) = fun j => B₁ j (B₂ j (x j)) := by
    ext j
    simp [hEq j]
  rw [hcomp]
  calc
    steinhausMoment p (fun j => B₁ j (B₂ j (x j)))
      ≤ C₁ * steinhausMoment p (fun j => B₂ j (x j)) :=
        hS n B₁ (fun j => B₂ j (x j)) hB₁
    _ ≤ C₁ * (C₂ * steinhausMoment p x) :=
        mul_le_mul_of_nonneg_left (hT n B₂ x hB₂) C₁.coe_nonneg
    _ = ((C₁ * C₂ : ℝ≥0) : ℝ) * steinhausMoment p x := by push_cast; ring

private lemma absConvex_sublevel_update {p : ℝ} (hp : 1 ≤ p) {n : ℕ} (y : Fin n → Y)
    (j : Fin n) (M : ℝ) :
    AbsConvex ℂ {z : Y | steinhausMoment p (Function.update y j z) ≤ M} := by
  refine ⟨?_, ?_⟩
  · intro c hc z hz
    simp only [Set.mem_ofPred_eq, Set.mem_smul_set] at hz ⊢
    rcases hz with ⟨w, hw, rfl⟩
    have hupd : Function.update y j (c • w) =
        Function.update (Function.update y j w) j (c • Function.update y j w j) := by
      simp
    rw [hupd]
    exact (steinhausMoment_update_smul_le hp (Function.update y j w) j hc).trans hw
  · intro z₁ hz₁ z₂ hz₂ a b ha hb hab
    simp only [Set.mem_ofPred_eq] at hz₁ hz₂ ⊢
    have hna : ‖a‖ = a.re := by simpa using congrArg Complex.re (Complex.norm_of_nonneg' ha)
    have hnb : ‖b‖ = b.re := by simpa using congrArg Complex.re (Complex.norm_of_nonneg' hb)
    have hab_re : a.re + b.re = 1 := by simpa using congrArg Complex.re hab
    have hdecomp : Function.update y j (a • z₁ + b • z₂) =
        (fun i => a • Function.update y j z₁ i) +
        (fun i => b • Function.update y j z₂ i) := by
      ext i
      by_cases hi : i = j
      · subst hi; simp
      · simp only [Pi.add_apply, Function.update_of_ne hi, ← add_smul, hab, one_smul]
    rw [hdecomp]
    calc
      steinhausMoment p ((fun i => a • Function.update y j z₁ i) +
          (fun i => b • Function.update y j z₂ i))
        ≤ steinhausMoment p (fun i => a • Function.update y j z₁ i) +
            steinhausMoment p (fun i => b • Function.update y j z₂ i) :=
          steinhausMoment_add_le hp _ _
      _ = ‖a‖ * steinhausMoment p (Function.update y j z₁) +
            ‖b‖ * steinhausMoment p (Function.update y j z₂) := by
          rw [steinhausMoment_smul, steinhausMoment_smul]
      _ ≤ ‖a‖ * M + ‖b‖ * M :=
          add_le_add (mul_le_mul_of_nonneg_left hz₁ (norm_nonneg a))
          (mul_le_mul_of_nonneg_left hz₂ (norm_nonneg b))
      _ = M := by rw [hna, hnb, ← add_mul, hab_re, one_mul]

private lemma isClosed_sublevel_update {p : ℝ} (hp : 1 ≤ p) {n : ℕ} (y : Fin n → Y)
    (j : Fin n) (M : ℝ) :
    IsClosed {z : Y | steinhausMoment p (Function.update y j z) ≤ M} :=
  isClosed_le ((continuous_steinhausMoment hp n).comp (continuous_const.update j continuous_id))
    continuous_const

/-- Pointwise closed absolutely convex hulls preserve a uniform finite-family phase bound
for `1 ≤ p`. -/
theorem radBound_of_closedAbsConvexHull_image {p : ℝ} (hp : 1 ≤ p)
    {S T : Set (X →L[ℂ] Y)} {C : ℝ≥0} (hS : RadBound p S C)
    (hT : ∀ A ∈ T, ∀ x : X,
      A x ∈ closedAbsConvexHull ℂ ((fun B : X →L[ℂ] Y => B x) '' S)) :
    RadBound p T C := by
  intro n A x hA
  suffices ∀ k (_hk : k ≤ n) (y : Fin n → Y),
      (∀ i : Fin n, i.val < k →
        y i ∈ closedAbsConvexHull ℂ ((fun B : X →L[ℂ] Y => B (x i)) '' S)) →
      (∀ i : Fin n, k ≤ i.val → ∃ B ∈ S, y i = B (x i)) →
      steinhausMoment p y ≤ C * steinhausMoment p x by
    exact this n le_rfl (fun j => A j (x j)) (fun j _ => hT (A j) (hA j) (x j))
      (fun j hj => absurd j.is_lt (not_lt.mpr hj))
  intro k
  induction k with
  | zero =>
    intro _ y _ hrest
    choose B hB hy using fun j => hrest j (Nat.zero_le _)
    have heq : y = fun j => B j (x j) := funext hy
    rw [heq]
    exact hS n B x hB
  | succ k ih =>
    intro hk y hhead htail
    let j : Fin n := ⟨k, hk⟩
    have hsub : ((fun B : X →L[ℂ] Y => B (x j)) '' S) ⊆
        {z : Y | steinhausMoment p (Function.update y j z) ≤ C * steinhausMoment p x} := by
      rintro _ ⟨B, hB, rfl⟩
      refine ih (Nat.le_of_succ_le hk) (Function.update y j (B (x j))) ?_ ?_
      · intro i hi
        have hne : i ≠ j := fun h => by subst h; exact lt_irrefl _ hi
        rw [Function.update_of_ne hne]
        exact hhead i (Nat.lt_succ_of_lt hi)
      · intro i hi
        by_cases hEq : i = j
        · subst hEq
          exact ⟨B, hB, by simp⟩
        · rw [Function.update_of_ne hEq]
          exact htail i (Nat.succ_le_of_lt (lt_of_le_of_ne hi (fun h => hEq (Fin.ext h.symm))))
    have hmem := closedAbsConvexHull_min hsub
      (absConvex_sublevel_update hp y j (C * steinhausMoment p x))
      (isClosed_sublevel_update hp y j (C * steinhausMoment p x))
      (hhead j (Nat.lt_succ_self k))
    simpa [Function.update_eq_self] using hmem

end RadBound

end TauCeti
