/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Dynamics.Ergodic.Ergodic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.NumberTheory.Real.Irrational

import Mathlib.Dynamics.Ergodic.Action.OfMinimal
import Mathlib.RingTheory.Localization.Module
import Mathlib.Topology.Algebra.Group.SubmonoidClosure
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
import TauCeti.Analysis.Fourier.Kronecker
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.MeasureTheory.Measure.AddCircle
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

/-!
# Irrational shifts, Haar probabilities, and Fourier characters on the unit torus

This file bundles the normalized Haar probability measures `circleHaar` and `torusHaar` on
`UnitAddCircle` and `UnitAddTorus d`, establishes Fourier character pairing identities, defines and
characterizes `TorusIrrational`, proves uniform Weyl equidistribution for continuous observables,
and deduces Kronecker density, minimality, and ergodicity of irrational torus translations.

## Main definitions

* `TauCeti.circleHaar`: `AddCircle.haarAddCircle` bundled as `ProbabilityMeasure UnitAddCircle`.
* `TauCeti.torusHaar`: product Haar measure as `ProbabilityMeasure (UnitAddTorus d)`.
* `TauCeti.TorusIrrational`: `α : UnitAddTorus d` satisfies `∑ i, k i • α i ≠ 0` for all `k ≠ 0`.

## Main results

* **Haar probability measures:** `TauCeti.coe_circleHaar`, `TauCeti.coe_torusHaar`,
  `TauCeti.coe_circleHaar_eq_volume`, `TauCeti.coe_torusHaar_eq_volume`,
  `TauCeti.measurePreserving_add_left_torusHaar`, `TauCeti.measurePreserving_add_right_torusHaar`,
  `TauCeti.measurePreserving_eval_torusHaar`, `TauCeti.circleHaar_image_Ico`.
* **Characters and irrationality:** `AddCircle.fourier_eq_one_iff`,
  `UnitAddTorus.mFourier_eq_fourier_sum`, `UnitAddTorus.mFourier_apply_zsmul_eq_zpow`,
  `UnitAddTorus.mFourier_apply_nsmul`, `UnitAddTorus.mFourier_apply_eq_one_iff`,
  `TauCeti.torusIrrational_iff`, `TauCeti.torusIrrational_iff_mFourier`,
  `TauCeti.torusIrrational_unique_iff`, `TauCeti.TorusIrrational.zsmul`,
  `TauCeti.TorusIrrational.nsmul`, `TauCeti.torusIrrational_coe_iff_linearIndependent_int`,
  `TauCeti.torusIrrational_coe_iff_linearIndependent_rat`.
* **Weyl averages, density, and ergodicity:** `TauCeti.norm_sum_mFourier_nsmul_add_le`,
  `TauCeti.TorusIrrational.tendstoUniformly_average_continuous`,
  `TauCeti.TorusIrrational.tendstoUniformly_average_continuous_real`,
  `TauCeti.denseRange_nsmul_iff_torusIrrational`, `TauCeti.denseRange_zsmul_iff_torusIrrational`,
  `TauCeti.TorusIrrational.eq_univ_of_isClosed_of_mapsTo_add`,
  `TauCeti.ergodic_add_left_torusHaar_iff`, `TauCeti.torusIrrational_tfae`.

## References

* T. Tao, *Higher Order Fourier Analysis*, GSM 142, AMS, 2012, Section 1.1.1.
* M. Einsiedler and T. Ward, *Ergodic Theory with a view towards Number Theory*, GTM 259, 2011.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

/-! ### Circle and torus Haar probability measures -/

namespace TauCeti

/-- The normalized Haar measure on `UnitAddCircle = ℝ / ℤ`, bundled as a probability measure. -/
def circleHaar : ProbabilityMeasure UnitAddCircle := ⟨AddCircle.haarAddCircle, inferInstance⟩

/-- The normalized Haar measure on `UnitAddTorus d = (ℝ / ℤ)^d` as a probability measure. -/
def torusHaar (d : Type*) [Fintype d] : ProbabilityMeasure (UnitAddTorus d) :=
  ⟨Measure.pi fun _ : d ↦ AddCircle.haarAddCircle, inferInstance⟩

/-- The underlying measure of `circleHaar` is `AddCircle.haarAddCircle`. -/
@[simp]
theorem coe_circleHaar : (circleHaar : Measure UnitAddCircle) = AddCircle.haarAddCircle := (rfl)

/-- The underlying measure of `torusHaar d` is the product of `AddCircle.haarAddCircle`. -/
@[simp]
theorem coe_torusHaar (d : Type*) [Fintype d] :
    (torusHaar d : Measure (UnitAddTorus d)) = Measure.pi fun _ : d ↦ AddCircle.haarAddCircle :=
  (rfl)

/-- On `UnitAddCircle`, `circleHaar` agrees with `volume`. -/
theorem coe_circleHaar_eq_volume : (circleHaar : Measure UnitAddCircle) = volume :=
  coe_circleHaar.trans UnitAddCircle.volume_eq_haarAddCircle.symm

/-- On `UnitAddTorus d`, `torusHaar d` agrees with `volume`. -/
theorem coe_torusHaar_eq_volume (d : Type*) [Fintype d] :
    (torusHaar d : Measure (UnitAddTorus d)) = volume :=
  (coe_torusHaar d).trans UnitAddTorus.volume_eq_pi_haarAddCircle.symm

/-- Left translation preserves the torus Haar probability measure. -/
theorem measurePreserving_add_left_torusHaar {d : Type*} [Fintype d] (α : UnitAddTorus d) :
    MeasurePreserving (α + ·) (torusHaar d : Measure (UnitAddTorus d))
      (torusHaar d : Measure (UnitAddTorus d)) := by
  rw [coe_torusHaar_eq_volume]
  exact measurePreserving_add_left volume α

/-- Right translation preserves the torus Haar probability measure. -/
theorem measurePreserving_add_right_torusHaar {d : Type*} [Fintype d] (α : UnitAddTorus d) :
    MeasurePreserving (· + α) (torusHaar d : Measure (UnitAddTorus d))
      (torusHaar d : Measure (UnitAddTorus d)) := by
  rw [coe_torusHaar_eq_volume]
  exact measurePreserving_add_right volume α

/-- Projecting the torus onto a single coordinate preserves Haar probability. -/
theorem measurePreserving_eval_torusHaar {d : Type*} [Fintype d] (i : d) :
    MeasurePreserving (fun x : UnitAddTorus d ↦ x i)
      (torusHaar d : Measure (UnitAddTorus d)) (circleHaar : Measure UnitAddCircle) := by
  rw [coe_torusHaar, coe_circleHaar]
  exact MeasureTheory.measurePreserving_eval (fun _ : d ↦ AddCircle.haarAddCircle) i

/-- The Haar probability of the image of `[a, b)` in `UnitAddCircle` is `ENNReal.ofReal (b - a)`
whenever `b - a ≤ 1`. -/
theorem circleHaar_image_Ico {a b : ℝ} (hba : b - a ≤ 1) :
    (circleHaar : Measure UnitAddCircle) (((↑) : ℝ → UnitAddCircle) '' Ico a b) =
      ENNReal.ofReal (b - a) := by
  have hsub : Ico a b ⊆ Ico a (a + 1) := Ico_subset_Ico_right (by linarith)
  have hf : Measurable fun θ : UnitAddCircle ↦ (AddCircle.equivIco 1 a θ : ℝ) :=
    measurable_subtypeVal.comp (AddCircle.measurableEquivIco 1 a).measurable
  have hpre : (fun θ : UnitAddCircle ↦ (AddCircle.equivIco 1 a θ : ℝ)) ⁻¹' Ico a b =
      ((↑) : ℝ → UnitAddCircle) '' Ico a b := by
    ext z
    refine ⟨fun hz ↦ ⟨(AddCircle.equivIco 1 a z : ℝ), hz, AddCircle.coe_equivIco⟩, ?_⟩
    rintro ⟨y, hy, rfl⟩
    simpa only [mem_preimage, AddCircle.equivIco_coe_of_mem (hsub hy)] using hy
  rw [coe_circleHaar_eq_volume, ← hpre, ← Measure.map_apply hf measurableSet_Ico,
    AddCircle.map_coe_equivIco_volume, Measure.restrict_apply measurableSet_Ico,
    inter_eq_left.mpr hsub, Real.volume_Ico]

end TauCeti

/-! ### Fourier character pairing identities -/

namespace AddCircle

/-- For a nonzero period `T`, `fourier n x = 1` if and only if `n • x = 0`. -/
theorem fourier_eq_one_iff {T : ℝ} (hT : T ≠ 0) {n : ℤ} {x : AddCircle T} :
    fourier n x = 1 ↔ n • x = 0 := by
  rw [fourier_apply]
  refine ⟨fun h ↦ injective_toCircle hT ?_, fun h ↦ by simp [h]⟩
  rw [toCircle_zero]
  exact Circle.coe_injective (by simpa using h)

end AddCircle

namespace UnitAddTorus

variable {d : Type*} [Fintype d]

/-- **Character pairing identity.** `mFourier k α` equals `fourier 1 (∑ i, k i • α i)`. -/
theorem mFourier_eq_fourier_sum (k : d → ℤ) (α : UnitAddTorus d) :
    mFourier k α = AddCircle.fourier 1 (∑ i, k i • α i) := by
  classical
  simp only [mFourier, ContinuousMap.coe_mk, AddCircle.fourier_apply, one_zsmul]
  induction (Finset.univ : Finset d) using Finset.induction_on with
  | empty => simp [AddCircle.toCircle_zero]
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, AddCircle.toCircle_add, Circle.coe_mul]

/-- Evaluating `mFourier k` at an integer multiple `n • α` gives `mFourier k α ^ n`. -/
theorem mFourier_apply_zsmul_eq_zpow (k : d → ℤ) (n : ℤ) (α : UnitAddTorus d) :
    mFourier k (n • α) = mFourier k α ^ n := by
  rw [mFourier_eq_fourier_sum, mFourier_eq_fourier_sum, AddCircle.fourier_one,
    AddCircle.fourier_one, ← Circle.coe_zpow, ← AddCircle.toCircle_zsmul, Finset.smul_sum]
  congr 2
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Pi.smul_apply, smul_comm]

/-- Evaluating `mFourier k` at a natural multiple `n • α` gives `mFourier k α ^ n`. -/
theorem mFourier_apply_nsmul (k : d → ℤ) (n : ℕ) (α : UnitAddTorus d) :
    mFourier k (n • α) = mFourier k α ^ n := by
  simpa only [natCast_zsmul, zpow_natCast] using mFourier_apply_zsmul_eq_zpow k (n : ℤ) α

/-- A torus character `mFourier k` takes value `1` at `α` iff `∑ i, k i • α i = 0`. -/
theorem mFourier_apply_eq_one_iff (k : d → ℤ) (α : UnitAddTorus d) :
    mFourier k α = 1 ↔ ∑ i, k i • α i = 0 := by
  rw [mFourier_eq_fourier_sum, AddCircle.fourier_eq_one_iff one_ne_zero, one_zsmul]

end UnitAddTorus

/-! ### Irrational points of the unit torus -/

namespace TauCeti

/-- A point `α` of `UnitAddTorus d` is irrational if no nonzero integral frequency `k : d → ℤ`
annihilates it under the pairing `k · α = ∑ i, k i • α i` in `UnitAddCircle`. -/
def TorusIrrational {d : Type*} [Fintype d] (α : UnitAddTorus d) : Prop :=
  ∀ k : d → ℤ, k ≠ 0 → ∑ i, k i • α i ≠ 0

section TorusTheory

variable {d : Type*} [Fintype d]

/-- Characterization of `TorusIrrational` by non-vanishing of nonzero integer pairings. -/
theorem torusIrrational_iff {α : UnitAddTorus d} :
    TorusIrrational α ↔ ∀ k : d → ℤ, k ≠ 0 → ∑ i, k i • α i ≠ 0 :=
  Iff.rfl

/-- A torus point `α` is irrational iff every nontrivial Fourier character avoids `1` at `α`. -/
theorem torusIrrational_iff_mFourier {α : UnitAddTorus d} :
    TorusIrrational α ↔ ∀ k : d → ℤ, k ≠ 0 → UnitAddTorus.mFourier k α ≠ 1 :=
  torusIrrational_iff.trans <|
    forall₂_congr fun k _ ↦ (UnitAddTorus.mFourier_apply_eq_one_iff k α).not.symm

/-- On the zero-dimensional torus, every point is vacuously irrational. -/
@[simp]
theorem torusIrrational_of_isEmpty [IsEmpty d] (α : UnitAddTorus d) : TorusIrrational α :=
  fun k hk ↦ (hk (Subsingleton.elim k 0)).elim

/-- The origin `0 : UnitAddTorus d` is irrational if and only if the index type `d` is empty. -/
@[simp]
theorem torusIrrational_zero_iff : TorusIrrational (0 : UnitAddTorus d) ↔ IsEmpty d := by
  refine ⟨fun h ↦ isEmpty_iff.mpr fun i ↦ ?_, fun _ ↦ torusIrrational_of_isEmpty 0⟩
  classical
  exact h (Pi.single i (1 : ℤ))
    (fun h0 ↦ (one_ne_zero (α := ℤ)) (by simpa using congrFun h0 i)) (by simp)

/-- Every nonzero integer pairing of an irrational torus point has infinite additive order. -/
theorem TorusIrrational.addOrderOf_sum_eq_zero {α : UnitAddTorus d} (hα : TorusIrrational α)
    {k : d → ℤ} (hk : k ≠ 0) : addOrderOf (∑ i, k i • α i) = 0 := by
  rw [addOrderOf_eq_zero_iff]
  intro hfin
  obtain ⟨n, hn, hnsum⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hfin
  have hnk : (n : ℤ) • k ≠ 0 := smul_ne_zero (Int.natCast_ne_zero.mpr hn.ne') hk
  have hsum : ∑ i, (((n : ℤ) • k) i) • α i = n • ∑ i, k i • α i := by
    rw [← natCast_zsmul, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Pi.smul_apply, smul_eq_mul, mul_smul]
  exact hα ((n : ℤ) • k) hnk (hsum.trans hnsum)

/-- Every coordinate of an irrational torus point has infinite additive order. -/
theorem TorusIrrational.addOrderOf_apply_eq_zero {α : UnitAddTorus d} (hα : TorusIrrational α)
    (i : d) : addOrderOf (α i) = 0 := by
  classical
  have hsingle : (Pi.single i (1 : ℤ) : d → ℤ) ≠ 0 := fun h0 ↦
    (one_ne_zero (α := ℤ)) (by simpa using congrFun h0 i)
  simpa [Pi.single_apply] using hα.addOrderOf_sum_eq_zero hsingle

/-- On a 1D torus, irrationality is equivalent to infinite additive order of the coordinate. -/
theorem torusIrrational_unique_iff [Unique d] {α : UnitAddTorus d} :
    TorusIrrational α ↔ addOrderOf (α default) = 0 := by
  refine ⟨fun hα ↦ hα.addOrderOf_apply_eq_zero default, fun hord k hk hsum ↦ ?_⟩
  rw [Fintype.sum_unique] at hsum
  have hkd : k default ≠ 0 := fun h0 ↦ hk <| funext fun i ↦ by rw [Unique.eq_default i, h0]; rfl
  refine (addOrderOf_eq_zero_iff.mp hord) (isOfFinAddOrder_iff_nsmul_eq_zero.mpr
    ⟨(k default).natAbs, Int.natAbs_pos.mpr hkd, ?_⟩)
  rcases Int.natAbs_eq (k default) with hpos | hneg
  · rwa [← natCast_zsmul, ← hpos]
  · have hcast : ((k default).natAbs : ℤ) = -k default := by omega
    rw [← natCast_zsmul, hcast, neg_zsmul, hsum, neg_zero]

/-- Multiplying a torus point by a nonzero integer preserves and reflects irrationality. -/
theorem torusIrrational_zsmul_iff {α : UnitAddTorus d} {m : ℤ} (hm : m ≠ 0) :
    TorusIrrational (m • α) ↔ TorusIrrational α := by
  constructor
  · intro hmα k hk hsum
    have hmul : ∑ i, k i • (m • α) i = m • ∑ i, k i • α i := by
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [Pi.smul_apply, smul_comm]
    exact hmα k hk (by rw [hmul, hsum, smul_zero])
  · intro hα k hk hsum
    refine hα (m • k) (smul_ne_zero hm hk) ?_
    convert hsum using 1
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, mul_comm, mul_smul]

/-- Any nonzero integer multiple of an irrational torus point is irrational. -/
theorem TorusIrrational.zsmul {α : UnitAddTorus d} (hα : TorusIrrational α) {m : ℤ}
    (hm : m ≠ 0) : TorusIrrational (m • α) :=
  (torusIrrational_zsmul_iff hm).mpr hα

/-- Multiplying a torus point by a nonzero natural number preserves and reflects irrationality. -/
theorem torusIrrational_nsmul_iff {α : UnitAddTorus d} {m : ℕ} (hm : m ≠ 0) :
    TorusIrrational (m • α) ↔ TorusIrrational α := by
  rw [← natCast_zsmul]
  exact torusIrrational_zsmul_iff (Int.natCast_ne_zero.mpr hm)

/-- Any nonzero natural multiple of an irrational torus point is irrational. -/
theorem TorusIrrational.nsmul {α : UnitAddTorus d} (hα : TorusIrrational α) {m : ℕ}
    (hm : m ≠ 0) : TorusIrrational (m • α) :=
  (torusIrrational_nsmul_iff hm).mpr hα

/-- Negating a torus point preserves and reflects irrationality. -/
@[simp]
theorem torusIrrational_neg_iff {α : UnitAddTorus d} :
    TorusIrrational (-α) ↔ TorusIrrational α := by
  simpa only [neg_one_zsmul] using torusIrrational_zsmul_iff (α := α) (m := -1) (by decide)

/-- Reindexing coordinates by an equivalence preserves and reflects irrationality. -/
theorem torusIrrational_comp_equiv_iff {d' : Type*} [Fintype d'] (e : d' ≃ d)
    {α : UnitAddTorus d} : TorusIrrational (α ∘ e) ↔ TorusIrrational α := by
  refine ⟨fun h k hk hsum ↦ h (k ∘ e)
    (fun h0 ↦ hk <| funext fun i ↦ by simpa using congrFun h0 (e.symm i))
    (by simpa [Function.comp_apply, Equiv.sum_comp e fun i ↦ k i • α i] using hsum),
    fun h k hk hsum ↦ h (k ∘ e.symm)
      (fun h0 ↦ hk <| funext fun i ↦ by simpa using congrFun h0 (e i)) ?_⟩
  rw [← Equiv.sum_comp e fun i ↦ (k ∘ e.symm) i • α i]
  simpa [Function.comp_apply] using hsum

/-- A real vector `x : d → ℝ` projects to an irrational torus point iff `1` together with the
coordinates of `x` are `ℤ`-linearly independent in `ℝ`. -/
theorem torusIrrational_coe_iff_linearIndependent_int (x : d → ℝ) :
    TorusIrrational (fun i ↦ (x i : UnitAddCircle)) ↔
      LinearIndependent ℤ (Option.elim' (1 : ℝ) x) := by
  have hcoe (k : d → ℤ) : ∑ i, k i • (x i : UnitAddCircle) =
      ((∑ i, (k i : ℝ) * x i : ℝ) : UnitAddCircle) := by
    rw [← QuotientAddGroup.mk'_apply, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [QuotientAddGroup.mk'_apply, ← zsmul_eq_mul, AddCircle.coe_zsmul]
  rw [Fintype.linearIndependent_iff]
  constructor
  · intro hα g hg o
    rw [Fintype.sum_option] at hg
    simp only [Option.elim'_none, Option.elim'_some, zsmul_eq_mul, mul_one] at hg
    have hk0 : (fun i ↦ g (some i)) = 0 := by
      by_contra hk
      refine hα (fun i ↦ g (some i)) hk ?_
      rw [hcoe, AddCircle.coe_eq_zero_iff]
      exact ⟨-g none, by simp only [zsmul_eq_mul, Int.cast_neg, mul_one]; linarith⟩
    cases o with
    | none =>
      have hzero : ∑ i : d, (g (some i) : ℝ) * x i = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by simp [congrFun hk0 i]
      exact Int.cast_eq_zero.mp (by linarith : (g none : ℝ) = 0)
    | some i => exact congrFun hk0 i
  · intro hli k hk hsum
    rw [hcoe, AddCircle.coe_eq_zero_iff] at hsum
    obtain ⟨n, hn⟩ := hsum
    simp only [zsmul_eq_mul, mul_one] at hn
    refine hk <| funext fun i ↦ hli (Option.elim' (-n) k) ?_ (some i)
    rw [Fintype.sum_option]
    simp only [Option.elim'_none, Option.elim'_some, zsmul_eq_mul, Int.cast_neg, mul_one]
    linarith

/-- A real vector `x : d → ℝ` projects to an irrational torus point iff `1` together with the
coordinates of `x` are `ℚ`-linearly independent in `ℝ`. -/
theorem torusIrrational_coe_iff_linearIndependent_rat (x : d → ℝ) :
    TorusIrrational (fun i ↦ (x i : UnitAddCircle)) ↔
      LinearIndependent ℚ (Option.elim' (1 : ℝ) x) :=
  (torusIrrational_coe_iff_linearIndependent_int x).trans (LinearIndependent.iff_fractionRing ℤ ℚ)

/-- On a 1D torus, the projection of `x : d → ℝ` is irrational iff `x default` is irrational. -/
theorem torusIrrational_coe_unique_iff [Unique d] (x : d → ℝ) :
    TorusIrrational (fun i ↦ (x i : UnitAddCircle)) ↔ Irrational (x default) := by
  rw [torusIrrational_unique_iff, ← AddCircle.denseRange_zsmul_iff,
    AddCircle.denseRange_zsmul_coe_iff, div_one]

/-! ### Weyl character averages and uniform equidistribution on torus shifts -/

/-- Evaluating a Fourier character along a linear orbit factors as a geometric sum. -/
theorem sum_mFourier_nsmul_add (k : d → ℤ) (α β : UnitAddTorus d) (N : ℕ) :
    ∑ i ∈ Finset.range N, UnitAddTorus.mFourier k (i • α + β) =
      UnitAddTorus.mFourier k β * ∑ i ∈ Finset.range N, UnitAddTorus.mFourier k α ^ i := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [UnitAddTorus.mFourier_apply_add, UnitAddTorus.mFourier_apply_nsmul, mul_comm]

/-- **Quantitative geometric-sum bound for torus characters.** Whenever `mFourier k α ≠ 1`, every
partial character sum along `i ↦ i • α + β` is bounded by `2 / ‖mFourier k α - 1‖`. -/
theorem norm_sum_mFourier_nsmul_add_le {k : d → ℤ} {α : UnitAddTorus d}
    (h : UnitAddTorus.mFourier k α ≠ 1) (β : UnitAddTorus d) (N : ℕ) :
    ‖∑ i ∈ Finset.range N, UnitAddTorus.mFourier k (i • α + β)‖ ≤
      2 / ‖UnitAddTorus.mFourier k α - 1‖ := by
  rw [sum_mFourier_nsmul_add, geom_sum_eq h, norm_mul, UnitAddTorus.norm_mFourier_apply, one_mul,
    norm_div]
  refine div_le_div_of_nonneg_right ?_ (norm_nonneg _)
  calc ‖UnitAddTorus.mFourier k α ^ N - 1‖
      ≤ ‖UnitAddTorus.mFourier k α ^ N‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ = 2 := by rw [norm_pow, UnitAddTorus.norm_mFourier_apply, one_pow, norm_one]; norm_num

/-- Whenever `mFourier k α ≠ 1`, the Cesàro averages of `mFourier k` along `i ↦ i • α + β`
converge to `0` uniformly in `β`. -/
theorem tendstoUniformly_average_mFourier_nsmul_add_of_ne_one {k : d → ℤ} {α : UnitAddTorus d}
    (h : UnitAddTorus.mFourier k α ≠ 1) :
    TendstoUniformly (fun (n : ℕ) (β : UnitAddTorus d) ↦ ((n + 1 : ℕ) : ℂ)⁻¹ *
      ∑ i ∈ Finset.range (n + 1), UnitAddTorus.mFourier k (i • α + β)) (fun _ ↦ (0 : ℂ)) atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  have hlim : Tendsto (fun n : ℕ ↦ (2 / ‖UnitAddTorus.mFourier k α - 1‖) / ((n + 1 : ℕ) : ℝ))
      atTop (𝓝 0) := tendsto_const_nhds.div_atTop
        ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1))
  filter_upwards [hlim.eventually (gt_mem_nhds hε)] with n hn β
  rw [dist_zero_left, norm_mul, norm_inv, Complex.norm_natCast]
  exact ((mul_le_mul_of_nonneg_left (norm_sum_mFourier_nsmul_add_le h β (n + 1)) (by positivity))
    |>.trans_eq (div_eq_inv_mul _ _).symm).trans_lt hn

/-- All nontrivial Fourier character averages along `i ↦ i • α + β` tend to `0` iff `α` is
irrational. -/
theorem tendsto_average_mFourier_nsmul_add_iff_torusIrrational {α : UnitAddTorus d}
    (β : UnitAddTorus d) :
    (∀ k : d → ℤ, k ≠ 0 → Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ)⁻¹ *
      ∑ i ∈ Finset.range (n + 1), UnitAddTorus.mFourier k (i • α + β)) atTop (𝓝 0)) ↔
      TorusIrrational α := by
  rw [torusIrrational_iff_mFourier]
  refine ⟨fun h k hk h1 ↦ ?_, fun h k hk ↦
    (tendstoUniformly_average_mFourier_nsmul_add_of_ne_one (h k hk)).tendsto_at β⟩
  have hconst : (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ)⁻¹ *
      ∑ i ∈ Finset.range (n + 1), UnitAddTorus.mFourier k (i • α + β)) =
      fun _ ↦ UnitAddTorus.mFourier k β := funext fun n ↦ by
    rw [sum_mFourier_nsmul_add]
    simp only [h1, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    rw [mul_comm (UnitAddTorus.mFourier k β), ← mul_assoc,
      inv_mul_cancel₀ (Nat.cast_ne_zero (R := ℂ).mpr (Nat.succ_ne_zero n)), one_mul]
  have heq : UnitAddTorus.mFourier k β = 0 :=
    tendsto_nhds_unique tendsto_const_nhds (hconst ▸ h k hk)
  have hnorm := UnitAddTorus.norm_mFourier_apply k β
  rw [heq, norm_zero] at hnorm
  exact zero_ne_one hnorm

/-- Uniform convergence of Cesàro averages along an irrational shift for finite linear
combinations of torus characters. -/
private theorem tendstoUniformly_average_finsupp_mFourier {α : UnitAddTorus d}
    (hα : TorusIrrational α) (c : (d → ℤ) →₀ ℂ) :
    TendstoUniformly (fun (n : ℕ) (β : UnitAddTorus d) ↦ ((n + 1 : ℕ) : ℂ)⁻¹ *
      ∑ i ∈ Finset.range (n + 1),
        (c.sum fun k a ↦ a • UnitAddTorus.mFourier k) (i • α + β))
      (fun _ ↦ ∫ x, (c.sum fun k a ↦ a • UnitAddTorus.mFourier k) x
        ∂(torusHaar d : Measure (UnitAddTorus d))) atTop := by
  rw [coe_torusHaar_eq_volume]
  induction c using Finsupp.induction with
  | zero =>
    refine Metric.tendstoUniformly_iff.mpr fun ε hε ↦ Eventually.of_forall fun _ _ ↦ ?_
    simpa [Finsupp.sum_zero_index] using hε
  | single_add k a g _ _ ih =>
    let q : C(UnitAddTorus d, ℂ) := g.sum fun j b ↦ b • UnitAddTorus.mFourier j
    have hsum_eq : ((Finsupp.single k a + g).sum fun j b ↦ b • UnitAddTorus.mFourier j) =
        a • UnitAddTorus.mFourier k + q := by
      rw [Finsupp.sum_add_index' (fun j ↦ zero_smul ℂ (UnitAddTorus.mFourier j))
        (fun j b₁ b₂ ↦ add_smul b₁ b₂ (UnitAddTorus.mFourier j)),
        Finsupp.sum_single_index (zero_smul ℂ (UnitAddTorus.mFourier k))]
    have hmode : TendstoUniformly (fun (n : ℕ) (β : UnitAddTorus d) ↦ ((n + 1 : ℕ) : ℂ)⁻¹ *
        ∑ i ∈ Finset.range (n + 1), UnitAddTorus.mFourier k (i • α + β))
        (fun _ ↦ ∫ x, UnitAddTorus.mFourier k x) atTop := by
      by_cases hk0 : k = 0
      · subst hk0
        simp only [TauCeti.UnitAddTorus.integral_mFourier, ↓reduceIte]
        refine Metric.tendstoUniformly_iff.mpr fun ε hε ↦ Eventually.of_forall fun n _ ↦ ?_
        simp only [UnitAddTorus.mFourier_zero, one_apply, Finset.sum_const, Finset.card_range,
          nsmul_eq_mul, mul_one,
          inv_mul_cancel₀ (Nat.cast_ne_zero (R := ℂ).mpr (Nat.succ_ne_zero n)), dist_self, hε]
      · simp only [TauCeti.UnitAddTorus.integral_mFourier, hk0, ↓reduceIte]
        exact tendstoUniformly_average_mFourier_nsmul_add_of_ne_one
          (torusIrrational_iff_mFourier.mp hα k hk0)
    have hterm : TendstoUniformly (fun (n : ℕ) (β : UnitAddTorus d) ↦ ((n + 1 : ℕ) : ℂ)⁻¹ *
        ∑ i ∈ Finset.range (n + 1), (a • UnitAddTorus.mFourier k) (i • α + β))
        (fun _ ↦ ∫ x, (a • UnitAddTorus.mFourier k) x) atTop := by
      simpa only [Function.comp_def, ContinuousLinearMap.mul_apply', smul_apply,
        smul_eq_mul, ← Finset.mul_sum, mul_left_comm, integral_const_mul] using
        (ContinuousLinearMap.mul ℂ ℂ a).uniformContinuous.comp_tendstoUniformly hmode
    have hf1 : Integrable (a • UnitAddTorus.mFourier k) :=
      (a • UnitAddTorus.mFourier k).continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
    have hf2 : Integrable q :=
      q.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
    simpa only [hsum_eq, Pi.add_def, add_apply, Finset.sum_add_distrib, mul_add,
      integral_add hf1 hf2] using hterm.add ih

/-- **Uniform Weyl equidistribution for continuous complex observables.** Along an irrational
torus shift, the Cesàro averages of any `f : C(UnitAddTorus d, ℂ)` converge uniformly in `β` to
`∫ x, f x ∂torusHaar d`. -/
theorem TorusIrrational.tendstoUniformly_average_continuous {α : UnitAddTorus d}
    (hα : TorusIrrational α) (f : C(UnitAddTorus d, ℂ)) :
    TendstoUniformly (fun (n : ℕ) (β : UnitAddTorus d) ↦ ((n + 1 : ℕ) : ℂ)⁻¹ *
      ∑ i ∈ Finset.range (n + 1), f (i • α + β))
      (fun _ ↦ ∫ x, f x ∂(torusHaar d : Measure (UnitAddTorus d))) atTop := by
  let μ : Measure (UnitAddTorus d) := torusHaar d
  let A (g : C(UnitAddTorus d, ℂ)) (n : ℕ) (β : UnitAddTorus d) : ℂ :=
    ((n + 1 : ℕ) : ℂ)⁻¹ * ∑ i ∈ Finset.range (n + 1), g (i • α + β)
  have havg (g : C(UnitAddTorus d, ℂ)) (n : ℕ) (β : UnitAddTorus d) : ‖A g n β‖ ≤ ‖g‖ := by
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    refine (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
      (Finset.sum_le_sum fun _ _ ↦ g.norm_coe_le_norm _)) (by positivity)).trans_eq ?_
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc]
    rw [inv_mul_cancel₀ (Nat.cast_ne_zero (R := ℝ).mpr (Nat.succ_ne_zero n)), one_mul]
  have hmean (g : C(UnitAddTorus d, ℂ)) : ‖∫ x, g x ∂μ‖ ≤ ‖g‖ := by
    simpa using norm_integral_le_of_norm_le_const (μ := μ) (Eventually.of_forall g.norm_coe_le_norm)
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  have hmem : f ∈ (Submodule.span ℂ (range (UnitAddTorus.mFourier (d := d)))).topologicalClosure :=
    by rw [UnitAddTorus.span_mFourier_closure_eq_top]; trivial
  obtain ⟨p, hp, hfp⟩ := Metric.mem_closure_iff.mp hmem (ε / 3) (by positivity)
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hp
  set p : C(UnitAddTorus d, ℂ) := c.sum fun k a ↦ a • UnitAddTorus.mFourier k
  filter_upwards [Metric.tendstoUniformly_iff.mp (tendstoUniformly_average_finsupp_mFourier hα c)
    (ε / 3) (by positivity)] with n hn β
  rw [dist_eq_norm] at hfp ⊢
  have hsplit : (∫ x, f x ∂μ) - A f n β =
      (∫ x, (f - p) x ∂μ) + ((∫ x, p x ∂μ) - A p n β) - A (f - p) n β := by
    simp only [A, sub_apply]
    rw [integral_sub (f.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
      (p.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)),
      Finset.sum_sub_distrib, mul_sub]
    ring
  have h1 := (hmean (f - p)).trans_lt hfp
  have h2 : ‖(∫ x, p x ∂μ) - A p n β‖ < ε / 3 := by simpa only [dist_eq_norm] using hn β
  have h3 := (havg (f - p) n β).trans_lt hfp
  have htri : ‖(∫ x, f x ∂μ) - A f n β‖ ≤
      ‖∫ x, (f - p) x ∂μ‖ + ‖(∫ x, p x ∂μ) - A p n β‖ + ‖A (f - p) n β‖ := by
    rw [hsplit]
    exact norm_sub_le_of_le (norm_add_le _ _) le_rfl
  linarith

/-- **Uniform Weyl equidistribution for continuous real observables.** Along an irrational torus
shift, the real Cesàro averages of any `f : C(UnitAddTorus d, ℝ)` converge uniformly in `β` to
`∫ x, f x ∂torusHaar d`. -/
theorem TorusIrrational.tendstoUniformly_average_continuous_real {α : UnitAddTorus d}
    (hα : TorusIrrational α) (f : C(UnitAddTorus d, ℝ)) :
    TendstoUniformly (fun (n : ℕ) (β : UnitAddTorus d) ↦ ((n + 1 : ℕ) : ℝ)⁻¹ *
      ∑ i ∈ Finset.range (n + 1), f (i • α + β))
      (fun _ ↦ ∫ x, f x ∂(torusHaar d : Measure (UnitAddTorus d))) atTop := by
  let fc : C(UnitAddTorus d, ℂ) := ⟨fun x ↦ (f x : ℂ), Complex.continuous_ofReal.comp f.continuous⟩
  have hre_int : (∫ x, fc x ∂(torusHaar d : Measure (UnitAddTorus d))).re =
      ∫ x, f x ∂(torusHaar d : Measure (UnitAddTorus d)) := by
    simpa [fc] using (Complex.reCLM.integral_comp_comm
      (fc.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))).symm
  have hre_avg (n : ℕ) (β : UnitAddTorus d) :
      (((n + 1 : ℕ) : ℂ)⁻¹ * ∑ i ∈ Finset.range (n + 1), fc (i • α + β)).re =
        ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i ∈ Finset.range (n + 1), f (i • α + β) := by
    have hcast : ((n + 1 : ℕ) : ℂ)⁻¹ * ∑ i ∈ Finset.range (n + 1), fc (i • α + β) =
        ((((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i ∈ Finset.range (n + 1), f (i • α + β) : ℝ) : ℂ) := by
      simp [fc]
    rw [hcast, Complex.ofReal_re]
  simpa only [Function.comp_def, Complex.reCLM_apply, hre_int, hre_avg] using
    Complex.reCLM.uniformContinuous.comp_tendstoUniformly
      (hα.tendstoUniformly_average_continuous fc)

/-- A torus shift `α` is irrational iff the Cesàro averages along `i ↦ i • α + β` converge to the
Haar integral for every continuous complex observable. -/
theorem tendsto_average_continuous_nsmul_add_iff_torusIrrational {α : UnitAddTorus d}
    (β : UnitAddTorus d) :
    (∀ f : C(UnitAddTorus d, ℂ), Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ)⁻¹ *
      ∑ i ∈ Finset.range (n + 1), f (i • α + β)) atTop
      (𝓝 (∫ x, f x ∂(torusHaar d : Measure (UnitAddTorus d))))) ↔ TorusIrrational α :=
  ⟨fun h ↦ (tendsto_average_mFourier_nsmul_add_iff_torusIrrational β).mp fun k hk ↦ by
      simpa only [coe_torusHaar_eq_volume, TauCeti.UnitAddTorus.integral_mFourier, hk,
        ↓reduceIte] using h (UnitAddTorus.mFourier k),
    fun hα f ↦ (hα.tendstoUniformly_average_continuous f).tendsto_at β⟩

/-! ### Kronecker density, minimality, and ergodicity of torus shifts -/

/-- **Forward-orbit Kronecker density.** The natural multiples `n • α` (`n : ℕ`) are dense in
`UnitAddTorus d` iff `α` is irrational. -/
theorem denseRange_nsmul_iff_torusIrrational {α : UnitAddTorus d} :
    DenseRange (fun n : ℕ ↦ n • α) ↔ TorusIrrational α := by
  constructor
  · intro hd
    have hdz : DenseRange (fun n : ℤ ↦ n • α) := denseRange_zsmul_iff_nsmul.mpr hd
    rw [torusIrrational_iff_mFourier]
    intro k hk h1
    have hconst : (UnitAddTorus.mFourier k : UnitAddTorus d → ℂ) = fun _ ↦ 1 :=
      hdz.equalizer (UnitAddTorus.mFourier k).continuous continuous_const (funext fun n ↦ by
        simp [UnitAddTorus.mFourier_apply_zsmul_eq_zpow, h1])
    have hint := TauCeti.UnitAddTorus.integral_mFourier k
    rw [hconst, integral_const, probReal_univ, one_smul] at hint
    simp only [hk, ↓reduceIte] at hint
    exact one_ne_zero hint
  · intro hα
    rw [Metric.denseRange_iff]
    intro x r hr
    let f : C(UnitAddTorus d, ℝ) := ⟨fun y ↦ max 0 (r - dist y x),
      continuous_const.max (continuous_const.sub (continuous_id.dist continuous_const))⟩
    have hopen : (torusHaar d : Measure (UnitAddTorus d)).IsOpenPosMeasure := by
      rw [coe_torusHaar_eq_volume]
      infer_instance
    have hint_pos : 0 < ∫ y, f y ∂(torusHaar d : Measure (UnitAddTorus d)) :=
      integral_pos_of_integrable_nonneg_ne_zero (x := x) f.continuous
        (f.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
        (fun _ ↦ le_max_left _ _) (by simp [f, hr.ne', hr.le])
    obtain ⟨n, hn⟩ := (((hα.tendstoUniformly_average_continuous_real f).tendsto_at 0).eventually
      (lt_mem_nhds hint_pos)).exists
    have ⟨i, _, hi⟩ : ∃ i ∈ Finset.range (n + 1), 0 < f (i • α) := by
      by_contra hall
      push Not at hall
      have hle : ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i ∈ Finset.range (n + 1), f (i • α + 0) ≤ 0 := by
        simpa only [add_zero] using mul_nonpos_of_nonneg_of_nonpos (by positivity)
          (Finset.sum_nonpos hall)
      linarith
    have hlt : 0 < r - dist (i • α) x := (lt_max_iff.mp hi).resolve_left (lt_irrefl 0)
    exact ⟨i, by rw [dist_comm]; linarith⟩

/-- **Kronecker's density theorem.** The integer multiples `n • α` (`n : ℤ`) are dense in
`UnitAddTorus d` iff `α` is irrational. -/
theorem denseRange_zsmul_iff_torusIrrational {α : UnitAddTorus d} :
    DenseRange (fun n : ℤ ↦ n • α) ↔ TorusIrrational α :=
  denseRange_zsmul_iff_nsmul.trans denseRange_nsmul_iff_torusIrrational

/-- Every forward orbit `n ↦ n • α + β` is dense in `UnitAddTorus d` iff `α` is irrational. -/
theorem denseRange_nsmul_add_iff_torusIrrational {α : UnitAddTorus d} (β : UnitAddTorus d) :
    DenseRange (fun n : ℕ ↦ n • α + β) ↔ TorusIrrational α := by
  have hshift (y : UnitAddTorus d) {f : ℕ → UnitAddTorus d} (hf : DenseRange f) :
      DenseRange (fun n ↦ f n + y) :=
    (Homeomorph.addRight y).surjective.denseRange.comp hf (continuous_id.add continuous_const)
  rw [← denseRange_nsmul_iff_torusIrrational]
  refine ⟨fun h ↦ ?_, hshift β⟩
  simpa only [add_neg_cancel_right] using hshift (-β) h

/-- **Minimality of irrational torus translations.** Any nonempty closed subset of `UnitAddTorus d`
mapped into itself by an irrational shift `(α + ·)` is the entire torus. -/
theorem TorusIrrational.eq_univ_of_isClosed_of_mapsTo_add {α : UnitAddTorus d}
    (hα : TorusIrrational α) {s : Set (UnitAddTorus d)} (hs : IsClosed s) (hne : s.Nonempty)
    (hmaps : MapsTo (α + ·) s s) : s = univ := by
  obtain ⟨β, hβ⟩ := hne
  refine hs.dense_iff.mp (((denseRange_nsmul_add_iff_torusIrrational β).mpr hα).mono ?_)
  rintro _ ⟨n, rfl⟩
  simpa only [add_left_iterate] using hmaps.iterate n hβ

/-- **Ergodicity characterization of torus translations.** The left translation `x ↦ α + x` is
ergodic for `torusHaar d` iff `α` is irrational. -/
theorem ergodic_add_left_torusHaar_iff {α : UnitAddTorus d} :
    Ergodic (α + ·) (torusHaar d : Measure (UnitAddTorus d)) ↔ TorusIrrational α := by
  rw [coe_torusHaar_eq_volume, ergodic_add_left_iff_denseRange_zsmul,
    denseRange_zsmul_iff_torusIrrational]

/-- **Ergodicity of irrational torus translations.** If `α` is irrational in `UnitAddTorus d`,
then the shift `x ↦ α + x` is ergodic for `torusHaar d`. -/
theorem TorusIrrational.ergodic_add_left {α : UnitAddTorus d} (hα : TorusIrrational α) :
    Ergodic (α + ·) (torusHaar d : Measure (UnitAddTorus d)) :=
  ergodic_add_left_torusHaar_iff.mpr hα

/-- The right translation `x ↦ x + α` is ergodic for `torusHaar d` iff `α` is irrational. -/
theorem ergodic_add_right_torusHaar_iff {α : UnitAddTorus d} :
    Ergodic (· + α) (torusHaar d : Measure (UnitAddTorus d)) ↔ TorusIrrational α := by
  have heq : (· + α : UnitAddTorus d → UnitAddTorus d) = (α + ·) := funext fun x ↦ add_comm x α
  rw [heq, ergodic_add_left_torusHaar_iff]

/-- **Equivalences for irrational torus shifts.** -/
theorem torusIrrational_tfae (α : UnitAddTorus d) :
    List.TFAE [TorusIrrational α,
      ∀ k : d → ℤ, k ≠ 0 → UnitAddTorus.mFourier k α ≠ 1,
      Ergodic (α + ·) (torusHaar d : Measure (UnitAddTorus d)),
      DenseRange (fun n : ℤ ↦ n • α), DenseRange (fun n : ℕ ↦ n • α)] := by
  tfae_have 1 ↔ 2 := torusIrrational_iff_mFourier
  tfae_have 3 ↔ 1 := ergodic_add_left_torusHaar_iff
  tfae_have 4 ↔ 1 := denseRange_zsmul_iff_torusIrrational
  tfae_have 5 ↔ 1 := denseRange_nsmul_iff_torusIrrational
  tfae_finish

end TorusTheory

/-! ### Explicit checks and sharpness examples -/

section Checks

/-- On `UnitAddTorus (Fin 0)`, Haar measure is the Dirac mass with total mass `1` and every point
is irrational. -/
example (α : UnitAddTorus (Fin 0)) :
    (torusHaar (Fin 0) : Measure (UnitAddTorus (Fin 0))) = Measure.dirac α ∧
      (torusHaar (Fin 0) : Measure (UnitAddTorus (Fin 0))) univ = 1 ∧ TorusIrrational α :=
  ⟨(coe_torusHaar (Fin 0)).trans (Measure.pi_of_empty _ α), measure_univ,
    torusIrrational_of_isEmpty α⟩

/-- In one coordinate, the image of `[0, 1 / 2)` in `UnitAddCircle` has Haar probability `1 / 2`. -/
example :
    (circleHaar : Measure UnitAddCircle) (((↑) : ℝ → UnitAddCircle) '' Ico 0 (1 / 2)) =
      ENNReal.ofReal (1 / 2) := by
  simpa only [sub_zero] using circleHaar_image_Ico (a := 0) (b := 1 / 2) (by norm_num)

/-- On the unit circle, frequency `1` has Haar integral `0` and frequency `0` has integral `1`. -/
example :
    (∫ x, AddCircle.fourier 1 x ∂(circleHaar : Measure UnitAddCircle)) = 0 ∧
      (∫ x, AddCircle.fourier 0 x ∂(circleHaar : Measure UnitAddCircle)) = 1 := by
  rw [coe_circleHaar, AddCircle.integral_fourier_haarAddCircle,
    AddCircle.integral_fourier_haarAddCircle]
  simp

/-- On the two-torus, frequency `(1, -1)` has Haar integral `0` and `(0, 0)` has integral `1`. -/
example :
    (∫ x, UnitAddTorus.mFourier ![1, -1] x ∂(torusHaar (Fin 2) : Measure (UnitAddTorus (Fin 2)))) =
        0 ∧ (∫ x, UnitAddTorus.mFourier (0 : Fin 2 → ℤ) x
        ∂(torusHaar (Fin 2) : Measure (UnitAddTorus (Fin 2)))) = 1 := by
  have hne : (![1, -1] : Fin 2 → ℤ) ≠ 0 := fun h ↦ by have := congrFun h 0; norm_num at this
  exact ⟨by rw [coe_torusHaar_eq_volume, TauCeti.UnitAddTorus.integral_mFourier]; simp [hne],
    by rw [coe_torusHaar_eq_volume, TauCeti.UnitAddTorus.integral_mFourier]; simp⟩

/-- Coordinatewise irrationality is strictly weaker than `TorusIrrational`: `(√2, √2)` has both
coordinates of infinite order, yet is annihilated by `(1, -1)`. -/
example :
    (∀ i : Fin 2, addOrderOf (![(Real.sqrt 2 : UnitAddCircle), (Real.sqrt 2 : UnitAddCircle)] i) =
      0) ∧ ¬ TorusIrrational ![(Real.sqrt 2 : UnitAddCircle), (Real.sqrt 2 : UnitAddCircle)] := by
  refine ⟨fun i ↦ ?_, fun h ↦ h ![1, -1]
    (fun h0 ↦ by have := congrFun h0 0; norm_num at this) (by simp [Fin.sum_univ_two])⟩
  fin_cases i <;>
  · dsimp
    rw [← AddCircle.denseRange_zsmul_iff, AddCircle.denseRange_zsmul_coe_iff, div_one]
    exact irrational_sqrt_two

/-- `(√2, 1 / 2)` is not irrational on the two-torus, being annihilated by `(0, 2)`. -/
example : ¬ TorusIrrational ![(Real.sqrt 2 : UnitAddCircle), ((1 / 2 : ℝ) : UnitAddCircle)] := by
  intro h
  refine h ![0, 2] (fun h0 ↦ by have := congrFun h0 1; norm_num at this) ?_
  rw [Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_zsmul,
    zero_add]
  rw [← AddCircle.coe_zsmul, zsmul_eq_mul]
  norm_num

/-- `(√2, √3)` is irrational in `UnitAddTorus (Fin 2)` by `ℤ`-linear independence of `1, √2, √3`. -/
example : TorusIrrational ![(Real.sqrt 2 : UnitAddCircle), (Real.sqrt 3 : UnitAddCircle)] := by
  have hkill {x : ℝ} (hx : Irrational x) {u v : ℤ} (huv : (u : ℝ) + (v : ℝ) * x = 0) :
      u = 0 ∧ v = 0 := by
    have hv : v = 0 := by
      by_contra hv0
      exact not_irrational_zero (huv ▸ (hx.intCast_mul hv0).intCast_add u)
    exact ⟨by simpa [hv] using huv, hv⟩
  have hvec : ![(Real.sqrt 2 : UnitAddCircle), (Real.sqrt 3 : UnitAddCircle)] =
      fun i ↦ (![Real.sqrt 2, Real.sqrt 3] i : UnitAddCircle) := by
    ext i; fin_cases i <;> rfl
  rw [hvec, torusIrrational_coe_iff_linearIndependent_int, Fintype.linearIndependent_iff]
  intro g hg o
  rw [Fintype.sum_option, Fin.sum_univ_two] at hg
  simp only [Option.elim'_none, Option.elim'_some, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, zsmul_eq_mul, mul_one] at hg
  set a := g none; set b := g (some 0); set c := g (some 1)
  have hsq : ((a ^ 2 + 2 * b ^ 2 - 3 * c ^ 2 : ℤ) : ℝ) + ((2 * a * b : ℤ) : ℝ) * Real.sqrt 2 =
      0 := by
    have h2 := congrArg (· ^ 2) (by linarith : (c : ℝ) * Real.sqrt 3 = -((a : ℝ) + b * Real.sqrt 2))
    ring_nf at h2
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at h2
    push_cast; linarith
  have hab : a = 0 ∨ b = 0 := by simpa [mul_eq_zero] using (hkill irrational_sqrt_two hsq).right
  have habc : a = 0 ∧ b = 0 ∧ c = 0 := by
    rcases hab with ha | hb
    · have hirr6 : Irrational (Real.sqrt 6) :=
        irrational_sqrt_ofNat_iff.mpr fun ⟨k, hk⟩ ↦ by
          have : k ≤ 2 := by nlinarith
          interval_cases k <;> omega
      have hmul : ((2 * b : ℤ) : ℝ) + (c : ℝ) * Real.sqrt 6 = 0 := by
        have h2 := congrArg (Real.sqrt 2 * ·) hg
        have h6 : Real.sqrt 2 * Real.sqrt 3 = Real.sqrt 6 := by
          rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
        rw [Int.cast_eq_zero.mpr ha, zero_add, mul_add, mul_zero, mul_left_comm (Real.sqrt 2),
          Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2), mul_left_comm (Real.sqrt 2), h6] at h2
        push_cast; linarith
      obtain ⟨hb2, hc0⟩ := hkill hirr6 hmul
      exact ⟨ha, by omega, hc0⟩
    · rw [Int.cast_eq_zero.mpr hb, zero_mul, zero_add] at hg
      obtain ⟨ha0, hc0⟩ := hkill (by simpa using Nat.prime_three.irrational_sqrt) hg
      exact ⟨ha0, hb, hc0⟩
  cases o with
  | none => exact habc.left
  | some i => fin_cases i; exacts [habc.right.left, habc.right.right]

/-- Sharpness of `m ≠ 0` in `TorusIrrational.zsmul` and `TorusIrrational.nsmul`. -/
example :
    TorusIrrational (fun _ : Fin 1 ↦ (Real.sqrt 2 : UnitAddCircle)) ∧
      ¬ TorusIrrational ((0 : ℤ) • fun _ : Fin 1 ↦ (Real.sqrt 2 : UnitAddCircle)) ∧
      ¬ TorusIrrational ((0 : ℕ) • fun _ : Fin 1 ↦ (Real.sqrt 2 : UnitAddCircle)) := by
  have hnot0 : ¬ TorusIrrational (0 : UnitAddTorus (Fin 1)) := by simp
  exact ⟨(torusIrrational_coe_unique_iff (d := Fin 1) fun _ ↦ Real.sqrt 2).mpr irrational_sqrt_two,
    by simpa only [zero_zsmul] using hnot0, by simpa only [zero_nsmul] using hnot0⟩

/-- Sharpness of `T ≠ 0` in `AddCircle.fourier_eq_one_iff`. -/
example : AddCircle.fourier (T := (0 : ℝ)) 1 ((1 : ℝ) : AddCircle (0 : ℝ)) = 1 ∧
    (1 : ℤ) • ((1 : ℝ) : AddCircle (0 : ℝ)) ≠ 0 :=
  ⟨by rw [AddCircle.fourier_coe_apply]; simp, fun h ↦ by
    rw [one_zsmul] at h
    obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff (0 : ℝ)).mp h
    simp at hk⟩

/-- Sharpness of `b - a ≤ 1` in `circleHaar_image_Ico`: `[0, 2)` wraps around the circle twice. -/
example : (circleHaar : Measure UnitAddCircle) (((↑) : ℝ → UnitAddCircle) '' Ico 0 2) ≠
    ENNReal.ofReal (2 - 0) := by
  have huniv : ((↑) : ℝ → UnitAddCircle) '' Ico 0 2 = univ := eq_univ_of_forall fun z ↦ by
    obtain ⟨x, hx, rfl⟩ := AddCircle.eq_coe_Ico (p := (1 : ℝ)) z
    exact ⟨x, ⟨hx.left, by linarith [hx.right]⟩, rfl⟩
  rw [huniv, measure_univ]
  norm_num

end Checks

end TauCeti
