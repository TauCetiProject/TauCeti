/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Dynamics.Ergodic.Ergodic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.NumberTheory.Real.Irrational

import Mathlib.Dynamics.Ergodic.Function
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
import TauCeti.Analysis.Fourier.Monomial

/-!
# Irrational shifts, Haar probabilities, and Fourier characters on the unit torus

This file develops `circleHaar`, `torusHaar`, Fourier character orthogonality, `TorusIrrational`,
uniform Weyl character averages, Fourier ergodicity, and Kronecker density on `UnitAddTorus d`.

## Main definitions

* `TauCeti.circleHaar`: `AddCircle.haarAddCircle` bundled as `ProbabilityMeasure UnitAddCircle`.
* `TauCeti.torusHaar`: product Haar measure as `ProbabilityMeasure (UnitAddTorus d)`.
* `TauCeti.TorusIrrational`: `α : UnitAddTorus d` satisfies `∑ i, k i • α i ≠ 0` for all `k ≠ 0`.

## Main results

* **Haar probability and orthogonality:** `TauCeti.coe_circleHaar_eq_volume`,
  `TauCeti.coe_torusHaar_eq_volume`, `TauCeti.measurePreserving_add_left_torusHaar`,
  `TauCeti.measurePreserving_eval_torusHaar`, `TauCeti.coe_torusHaar_eq_dirac_of_isEmpty`,
  `TauCeti.circleHaar_image_Ico`, `AddCircle.integral_fourier`, `UnitAddTorus.integral_mFourier`,
  `UnitAddTorus.integral_star_mFourier_mul_mFourier`.
* **Characters and irrationality:** `AddCircle.fourier_one_eq_one_iff`,
  `UnitAddTorus.mFourier_eq_fourier_sum`, `UnitAddTorus.mFourier_apply_zsmul_eq_zpow`,
  `TauCeti.torusIrrational_iff_mFourier`, `TauCeti.torusIrrational_unique_iff`,
  `TauCeti.TorusIrrational.zsmul`, `TauCeti.TorusIrrational.nsmul`,
  `TauCeti.torusIrrational_coe_iff_linearIndependent_int`,
  `TauCeti.torusIrrational_coe_iff_linearIndependent_rat`.
* **Weyl averages, ergodicity, and density:** `TauCeti.norm_sum_mFourier_nsmul_add_le`,
  `TauCeti.TorusIrrational.tendstoUniformly_average_continuous`,
  `TauCeti.TorusIrrational.tendstoUniformly_average_continuous_real`,
  `TauCeti.ergodic_add_left_torusHaar_iff`, `TauCeti.denseRange_zsmul_iff_torusIrrational`,
  `TauCeti.denseRange_nsmul_iff_torusIrrational`, `TauCeti.torusIrrational_tfae`.

## References

* T. Tao, *Higher Order Fourier Analysis*, GSM 142, AMS, 2012, Section 1.1.1.
* M. Einsiedler and T. Ward, *Ergodic Theory with a view towards Number Theory*, GTM 259, 2011.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators ComplexConjugate ENNReal Topology

/-! ### Circle and torus Haar probability measures -/

namespace TauCeti

/-- The normalized Haar measure on `UnitAddCircle = ℝ / ℤ`, bundled as a probability measure. -/
def circleHaar : ProbabilityMeasure UnitAddCircle := ⟨AddCircle.haarAddCircle, inferInstance⟩

/-- The normalized Haar measure on `UnitAddTorus d = (ℝ / ℤ)^d` as a probability measure. -/
def torusHaar (d : Type*) [Fintype d] : ProbabilityMeasure (UnitAddTorus d) :=
  ⟨Measure.pi fun _ : d ↦ AddCircle.haarAddCircle, inferInstance⟩

/-- The underlying measure of `circleHaar` is `AddCircle.haarAddCircle`. -/
theorem coe_circleHaar : (circleHaar : Measure UnitAddCircle) = AddCircle.haarAddCircle := by rfl

/-- The underlying measure of `torusHaar d` is the product of `AddCircle.haarAddCircle`. -/
theorem coe_torusHaar (d : Type*) [Fintype d] :
    (torusHaar d : Measure (UnitAddTorus d)) = Measure.pi fun _ : d ↦ AddCircle.haarAddCircle := by
  rfl

/-- On `UnitAddCircle`, `circleHaar` agrees with `volume`. -/
theorem coe_circleHaar_eq_volume : (circleHaar : Measure UnitAddCircle) = volume := by
  rw [coe_circleHaar, AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul]

/-- On `UnitAddTorus d`, `torusHaar d` agrees with `volume`. -/
theorem coe_torusHaar_eq_volume (d : Type*) [Fintype d] :
    (torusHaar d : Measure (UnitAddTorus d)) = volume := by
  rw [coe_torusHaar, volume_pi]; congr 1; funext _
  rw [← coe_circleHaar, coe_circleHaar_eq_volume]

/-- Left translation preserves the torus Haar probability measure. -/
theorem measurePreserving_add_left_torusHaar {d : Type*} [Fintype d] (α : UnitAddTorus d) :
    MeasurePreserving (α + ·) (torusHaar d : Measure (UnitAddTorus d))
      (torusHaar d : Measure (UnitAddTorus d)) := by
  rw [coe_torusHaar_eq_volume]; exact measurePreserving_add_left volume α

/-- Right translation preserves the torus Haar probability measure. -/
theorem measurePreserving_add_right_torusHaar {d : Type*} [Fintype d] (α : UnitAddTorus d) :
    MeasurePreserving (· + α) (torusHaar d : Measure (UnitAddTorus d))
      (torusHaar d : Measure (UnitAddTorus d)) := by
  rw [coe_torusHaar_eq_volume]; exact measurePreserving_add_right volume α

/-- Projecting the torus onto a single coordinate preserves Haar probability. -/
theorem measurePreserving_eval_torusHaar {d : Type*} [Fintype d] (i : d) :
    MeasurePreserving (fun x : UnitAddTorus d ↦ x i)
      (torusHaar d : Measure (UnitAddTorus d)) (circleHaar : Measure UnitAddCircle) :=
  MeasureTheory.measurePreserving_eval (fun _ : d ↦ AddCircle.haarAddCircle) i

/-- On the zero-dimensional torus, `torusHaar d` is the Dirac mass at the unique point. -/
theorem coe_torusHaar_eq_dirac_of_isEmpty {d : Type*} [Fintype d] [IsEmpty d]
    (x : UnitAddTorus d) : (torusHaar d : Measure (UnitAddTorus d)) = Measure.dirac x := by
  ext s _; by_cases hxs : x ∈ s
  · simp [eq_univ_of_forall fun y ↦ Subsingleton.elim x y ▸ hxs]
  · simp [eq_empty_of_forall_notMem fun y hy ↦ hxs (Subsingleton.elim y x ▸ hy)]

/-- The image of `[a, b)` in `UnitAddCircle` is measurable whenever `b - a ≤ 1`. -/
private theorem measurableSet_image_Ico_unitAddCircle {a b : ℝ} (hba : b - a ≤ 1) :
    MeasurableSet (((↑) : ℝ → UnitAddCircle) '' Ico a b) := by
  have hsub : Ico a b ⊆ Ico a (a + 1) := Ico_subset_Ico_right (by linarith)
  rw [show ((↑) : ℝ → UnitAddCircle) '' Ico a b =
      (AddCircle.measurableEquivIco (T := (1 : ℝ)) a) ⁻¹' (Subtype.val ⁻¹' Ico a b) from
    Set.ext fun z ↦ ⟨by rintro ⟨y, hy, rfl⟩; change ((AddCircle.equivIco (1 : ℝ) a
        (y : UnitAddCircle) : Ico a (a + 1)) : ℝ) ∈ Ico a b; rwa [congrArg Subtype.val
        (AddCircle.equivIco_coe_eq (p := (1 : ℝ)) (hsub hy))],
      fun hz ↦ ⟨(AddCircle.equivIco (1 : ℝ) a z : ℝ), hz,
        (AddCircle.equivIco (1 : ℝ) a).symm_apply_apply z⟩⟩]
  exact (AddCircle.measurableEquivIco (T := (1 : ℝ)) a).measurable
    (measurable_subtypeVal measurableSet_Ico)

/-- The Haar probability of the image of `[a, b)` in `UnitAddCircle` is `ENNReal.ofReal (b - a)`
whenever `b - a ≤ 1`. -/
theorem circleHaar_image_Ico {a b : ℝ} (hba : b - a ≤ 1) :
    (circleHaar : Measure UnitAddCircle) (((↑) : ℝ → UnitAddCircle) '' Ico a b) =
      ENNReal.ofReal (b - a) := by
  have hsub : Ico a b ⊆ Ico a (a + 1) := Ico_subset_Ico_right (by linarith)
  have hpre : ((↑) : ℝ → UnitAddCircle) ⁻¹' (((↑) : ℝ → UnitAddCircle) '' Ico a b) ∩
      Ico a (a + 1) = Ico a b := by
    refine Subset.antisymm ?_ (subset_inter (subset_preimage_image _ _) hsub)
    rintro x ⟨⟨y, hy, hyx⟩, hx⟩; exact (AddCircle.coe_eq_coe_iff_of_mem_Ico (hsub hy) hx).1 hyx ▸ hy
  have hmeas := measurableSet_image_Ico_unitAddCircle hba
  rw [coe_circleHaar_eq_volume,
    ← (UnitAddCircle.measurePreserving_mk a).measure_preimage hmeas.nullMeasurableSet,
    Measure.restrict_congr_set (Ioc_ae_eq_Icc.trans Ico_ae_eq_Icc.symm),
    Measure.restrict_apply (AddCircle.measurable_mk' hmeas), hpre, Real.volume_Ico]

end TauCeti

/-! ### Fourier character orthogonality and pairing identities -/

namespace AddCircle

/-- For a nonzero period `T`, `fourier 1 x = 1` if and only if `x = 0`. -/
theorem fourier_one_eq_one_iff {T : ℝ} (hT : T ≠ 0) {x : AddCircle T} :
    fourier 1 x = 1 ↔ x = 0 := by
  rw [fourier_one]
  refine ⟨fun h ↦ injective_toCircle hT ?_, fun h ↦ by simp [h]⟩
  rw [toCircle_zero]; exact Circle.coe_injective (by simpa using h)

/-- **Circle character orthogonality.** Integrating `star (fourier m x) * fourier n x` against
`haarAddCircle` gives `1` if `m = n` and `0` otherwise. -/
theorem integral_star_fourier_mul_fourier {T : ℝ} [Fact (0 < T)] (m n : ℤ) :
    ∫ x : AddCircle T, star (fourier m x) * fourier n x ∂haarAddCircle =
      if m = n then 1 else 0 := by
  have h := orthonormal_iff_ite.mp (orthonormal_fourier (T := T)) m n
  rw [ContinuousMap.inner_toLp] at h
  simp_rw [mul_comm (star (fourier m _))]; simpa only [RCLike.star_def] using h

/-- **Circle character orthogonality at frequency zero.** Integrating `fourier k` against
`haarAddCircle` gives `1` at `k = 0` and `0` otherwise. -/
theorem integral_fourier {T : ℝ} [Fact (0 < T)] (k : ℤ) :
    ∫ x : AddCircle T, fourier k x ∂haarAddCircle = if k = 0 then 1 else 0 := by
  simpa only [fourier_zero, star_one, one_mul, eq_comm] using
    integral_star_fourier_mul_fourier (T := T) 0 k

end AddCircle

namespace UnitAddTorus

variable {d : Type*} [Fintype d]

/-- **Torus character orthogonality.** Integrating `star (mFourier m x) * mFourier n x` against
the product Haar probability measure gives `1` if `m = n` and `0` otherwise. -/
theorem integral_star_mFourier_mul_mFourier (m n : d → ℤ) :
    ∫ x : UnitAddTorus d, star (mFourier m x) * mFourier n x
        ∂(Measure.pi fun _ : d ↦ AddCircle.haarAddCircle) = if m = n then 1 else 0 := by
  have h := orthonormal_iff_ite.mp (orthonormal_mFourier (d := d)) m n
  rw [ContinuousMap.inner_toLp] at h
  have h' : (∫ x : UnitAddTorus d, mFourier n x * conj (mFourier m x)
      ∂(Measure.pi fun _ : d ↦ AddCircle.haarAddCircle)) = if m = n then 1 else 0 := h
  simp_rw [mul_comm (star (mFourier m _))]; simpa only [RCLike.star_def] using h'

/-- **Torus character orthogonality at frequency zero.** Integrating `mFourier k` against the
product Haar probability measure gives `1` at `k = 0` and `0` otherwise. -/
theorem integral_mFourier (k : d → ℤ) :
    ∫ x : UnitAddTorus d, mFourier k x ∂(Measure.pi fun _ : d ↦ AddCircle.haarAddCircle) =
      if k = 0 then 1 else 0 := by
  simpa only [mFourier_zero, one_apply, star_one, one_mul, eq_comm] using
    integral_star_mFourier_mul_mFourier (d := d) 0 k

/-- **Character pairing identity.** `mFourier k α` equals `fourier 1 (∑ i, k i • α i)`. -/
theorem mFourier_eq_fourier_sum (k : d → ℤ) (α : UnitAddTorus d) :
    mFourier k α = AddCircle.fourier 1 (∑ i, k i • α i) := by
  classical
  simp only [mFourier, ContinuousMap.coe_mk, AddCircle.fourier_apply, one_zsmul]
  induction (Finset.univ : Finset d) using Finset.induction_on with
  | empty => simp [AddCircle.toCircle_zero]
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, AddCircle.toCircle_add, Circle.coe_mul]

/-- Scaling the frequency by `m : ℤ` evaluates `fourier m` at `∑ i, k i • α i`. -/
theorem mFourier_zsmul_eq_fourier_sum (m : ℤ) (k : d → ℤ) (α : UnitAddTorus d) :
    mFourier (m • k) α = AddCircle.fourier m (∑ i, k i • α i) := by
  rw [mFourier_eq_fourier_sum, AddCircle.fourier_apply, AddCircle.fourier_apply, one_zsmul,
    Finset.smul_sum]
  congr 2; exact Finset.sum_congr rfl fun i _ ↦ by rw [Pi.smul_apply, smul_eq_mul, mul_smul]

/-- Evaluating `mFourier k` at an integer multiple `n • α` gives `mFourier k α ^ n`. -/
theorem mFourier_apply_zsmul_eq_zpow (k : d → ℤ) (n : ℤ) (α : UnitAddTorus d) :
    mFourier k (n • α) = mFourier k α ^ n := by
  rw [mFourier_eq_fourier_sum, mFourier_eq_fourier_sum, AddCircle.fourier_one,
    AddCircle.fourier_one, ← Circle.coe_zpow, ← AddCircle.toCircle_zsmul, Finset.smul_sum]
  congr 2; exact Finset.sum_congr rfl fun i _ ↦ by rw [Pi.smul_apply, smul_comm]

/-- Evaluating `mFourier k` at a natural multiple `n • α` gives `mFourier k α ^ n`. -/
theorem mFourier_apply_nsmul (k : d → ℤ) (n : ℕ) (α : UnitAddTorus d) :
    mFourier k (n • α) = mFourier k α ^ n := by
  simpa only [natCast_zsmul, zpow_natCast] using mFourier_apply_zsmul_eq_zpow k (n : ℤ) α

/-- A torus character `mFourier k` takes value `1` at `α` iff `∑ i, k i • α i = 0`. -/
theorem mFourier_apply_eq_one_iff (k : d → ℤ) (α : UnitAddTorus d) :
    mFourier k α = 1 ↔ ∑ i, k i • α i = 0 := by
  rw [mFourier_eq_fourier_sum, AddCircle.fourier_one_eq_one_iff one_ne_zero]

end UnitAddTorus

namespace TauCeti

/-- Integrating `AddCircle.fourier k` against `circleHaar` gives `1` at `k = 0` and `0` else. -/
theorem integral_fourier_circleHaar (k : ℤ) :
    ∫ x : UnitAddCircle, AddCircle.fourier k x ∂(circleHaar : Measure UnitAddCircle) =
      if k = 0 then 1 else 0 := AddCircle.integral_fourier k

/-- Integrating `mFourier k` against `torusHaar d` gives `1` at `k = 0` and `0` otherwise. -/
theorem integral_mFourier_torusHaar {d : Type*} [Fintype d] (k : d → ℤ) :
    ∫ x : UnitAddTorus d, UnitAddTorus.mFourier k x ∂(torusHaar d : Measure (UnitAddTorus d)) =
      if k = 0 then 1 else 0 := UnitAddTorus.integral_mFourier k

/-! ### Irrational points of the unit torus -/

/-- A point `α` of `UnitAddTorus d` is irrational if no nonzero integral frequency `k : d → ℤ`
annihilates it under the pairing `k · α = ∑ i, k i • α i` in `UnitAddCircle`. -/
def TorusIrrational {d : Type*} [Fintype d] (α : UnitAddTorus d) : Prop :=
  ∀ k : d → ℤ, k ≠ 0 → ∑ i, k i • α i ≠ 0

section TorusTheory

variable {d : Type*} [Fintype d]

/-- A torus point `α` is irrational iff every nontrivial Fourier character avoids `1` at `α`. -/
theorem torusIrrational_iff_mFourier {α : UnitAddTorus d} :
    TorusIrrational α ↔ ∀ k : d → ℤ, k ≠ 0 → UnitAddTorus.mFourier k α ≠ 1 :=
  forall₂_congr fun k _ ↦ (UnitAddTorus.mFourier_apply_eq_one_iff k α).not.symm

/-- On the zero-dimensional torus, every point is vacuously irrational. -/
theorem torusIrrational_of_isEmpty [IsEmpty d] (α : UnitAddTorus d) : TorusIrrational α :=
  fun k hk ↦ (hk (Subsingleton.elim k 0)).elim

/-- Every nonzero integer pairing of an irrational torus point has infinite additive order. -/
theorem TorusIrrational.addOrderOf_sum_eq_zero {α : UnitAddTorus d} (hα : TorusIrrational α)
    {k : d → ℤ} (hk : k ≠ 0) : addOrderOf (∑ i, k i • α i) = 0 := by
  rw [addOrderOf_eq_zero_iff]; intro hfin
  obtain ⟨n, hn, hnsum⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 hfin
  have hnk : ((n : ℤ) • k) ≠ 0 := fun h0 ↦ hk <| funext fun i ↦
    (mul_eq_zero.1 <| by simpa using congrFun h0 i).resolve_left (Int.natCast_ne_zero.2 hn.ne')
  refine hα ((n : ℤ) • k) hnk ?_
  rw [show ∑ i, (((n : ℤ) • k) i) • α i = n • ∑ i, k i • α i by
    rw [← natCast_zsmul, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Pi.smul_apply, smul_eq_mul, mul_smul], hnsum]

/-- Every coordinate of an irrational torus point has infinite additive order. -/
theorem TorusIrrational.addOrderOf_apply_eq_zero {α : UnitAddTorus d} (hα : TorusIrrational α)
    (i : d) : addOrderOf (α i) = 0 := by
  classical
  have hsingle : (Pi.single i (1 : ℤ) : d → ℤ) ≠ 0 := fun h0 ↦ by
    have := congrFun h0 i; simp at this
  simpa [Pi.single_apply] using hα.addOrderOf_sum_eq_zero hsingle

/-- On a 1D torus, irrationality is equivalent to infinite additive order of the coordinate. -/
theorem torusIrrational_unique_iff [Unique d] {α : UnitAddTorus d} :
    TorusIrrational α ↔ addOrderOf (α default) = 0 := by
  refine ⟨fun hα ↦ hα.addOrderOf_apply_eq_zero default, fun hord k hk hsum ↦ ?_⟩
  rw [Fintype.sum_unique] at hsum
  have hkd : k default ≠ 0 := fun h0 ↦ hk <| funext fun i ↦ by rw [Unique.eq_default i, h0]; rfl
  refine (addOrderOf_eq_zero_iff.1 hord) (isOfFinAddOrder_iff_nsmul_eq_zero.2
    ⟨(k default).natAbs, Int.natAbs_pos.2 hkd, ?_⟩)
  rcases Int.natAbs_eq (k default) with hpos | hneg
  · rwa [← natCast_zsmul, ← hpos]
  · rw [← natCast_zsmul, show ((k default).natAbs : ℤ) = -k default by omega, neg_zsmul, hsum,
      neg_zero]

/-- Multiplying a torus point by a nonzero integer preserves and reflects irrationality. -/
theorem torusIrrational_zsmul_iff {α : UnitAddTorus d} {m : ℤ} (hm : m ≠ 0) :
    TorusIrrational (m • α) ↔ TorusIrrational α := by
  constructor
  · intro hmα k hk hsum; refine hmα k hk ?_
    rw [show ∑ i, k i • (m • α) i = m • ∑ i, k i • α i by
      rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [Pi.smul_apply, smul_comm],
      hsum, smul_zero]
  · intro hα k hk hsum
    have hmk : m • k ≠ 0 := fun h0 ↦ hk <| funext fun i ↦
      (mul_eq_zero.1 <| by simpa using congrFun h0 i).resolve_left hm
    refine hα (m • k) hmk ?_; convert hsum using 1
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, mul_comm, mul_smul]

/-- Any nonzero integer multiple of an irrational torus point is irrational. -/
theorem TorusIrrational.zsmul {α : UnitAddTorus d} (hα : TorusIrrational α) {m : ℤ}
    (hm : m ≠ 0) : TorusIrrational (m • α) := (torusIrrational_zsmul_iff hm).2 hα

/-- Multiplying a torus point by a nonzero natural number preserves and reflects irrationality. -/
theorem torusIrrational_nsmul_iff {α : UnitAddTorus d} {m : ℕ} (hm : m ≠ 0) :
    TorusIrrational (m • α) ↔ TorusIrrational α := by
  rw [← natCast_zsmul]; exact torusIrrational_zsmul_iff (Int.natCast_ne_zero.2 hm)

/-- Any nonzero natural multiple of an irrational torus point is irrational. -/
theorem TorusIrrational.nsmul {α : UnitAddTorus d} (hα : TorusIrrational α) {m : ℕ}
    (hm : m ≠ 0) : TorusIrrational (m • α) := (torusIrrational_nsmul_iff hm).2 hα

/-- Negating a torus point preserves and reflects irrationality. -/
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
  rw [← Equiv.sum_comp e fun i ↦ (k ∘ e.symm) i • α i]; simpa [Function.comp_apply] using hsum

/-- Integer pairing of the projection of `x : d → ℝ` into `UnitAddCircle`. -/
private theorem sum_zsmul_coe_unitAddCircle (k : d → ℤ) (x : d → ℝ) :
    ∑ i, k i • (x i : UnitAddCircle) = ((∑ i, (k i : ℝ) * x i : ℝ) : UnitAddCircle) := by
  rw [← QuotientAddGroup.mk'_apply, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [QuotientAddGroup.mk'_apply, ← zsmul_eq_mul, AddCircle.coe_zsmul]

/-- A real vector `x : d → ℝ` projects to an irrational torus point iff `1` together with the
coordinates of `x` are `ℤ`-linearly independent in `ℝ`. -/
theorem torusIrrational_coe_iff_linearIndependent_int (x : d → ℝ) :
    TorusIrrational (fun i ↦ (x i : UnitAddCircle)) ↔
      LinearIndependent ℤ (Option.elim' (1 : ℝ) x) := by
  rw [Fintype.linearIndependent_iff]; constructor
  · intro hα g hg o
    rw [Fintype.sum_option] at hg
    simp only [Option.elim'_none, Option.elim'_some, zsmul_eq_mul, mul_one] at hg
    have hk0 : (fun i ↦ g (some i)) = 0 := by
      by_contra hk; refine hα (fun i ↦ g (some i)) hk ?_
      rw [sum_zsmul_coe_unitAddCircle, AddCircle.coe_eq_zero_iff]
      exact ⟨-g none, by simp only [zsmul_eq_mul, Int.cast_neg, mul_one]; linarith⟩
    cases o with
    | none =>
      have : ∑ i : d, (g (some i) : ℝ) * x i = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by simp [congrFun hk0 i]
      exact Int.cast_eq_zero.1 (by linarith : (g none : ℝ) = 0)
    | some i => exact congrFun hk0 i
  · intro hli k hk hsum
    rw [sum_zsmul_coe_unitAddCircle, AddCircle.coe_eq_zero_iff] at hsum
    obtain ⟨n, hn⟩ := hsum; simp only [zsmul_eq_mul, mul_one] at hn
    refine hk <| funext fun i ↦ hli (Option.elim' (-n) k) ?_ (some i)
    rw [Fintype.sum_option]
    simp only [Option.elim'_none, Option.elim'_some, zsmul_eq_mul, Int.cast_neg, mul_one]; linarith

/-- A finite real family is `ℚ`-linearly independent iff it is `ℤ`-linearly independent. -/
private theorem linearIndependent_rat_iff_int {ι : Type*} [Finite ι] (v : ι → ℝ) :
    LinearIndependent ℚ v ↔ LinearIndependent ℤ v := by
  have := Fintype.ofFinite ι
  rw [Fintype.linearIndependent_iff, Fintype.linearIndependent_iff]; constructor
  · exact fun hQ g hg i ↦ Int.cast_eq_zero.1 (hQ (fun j ↦ (g j : ℚ))
      (by simpa only [Rat.smul_def, Rat.cast_intCast, zsmul_eq_mul] using hg) i)
  · intro hZ g hg i
    let D : ℕ := ∏ j : ι, (g j).den
    let c : ι → ℤ := fun j ↦ (g j).num * ((D / (g j).den : ℕ) : ℤ)
    have hc (j : ι) : (c j : ℚ) = (D : ℚ) * g j := by
      have hmul : ((D / (g j).den : ℕ) : ℚ) * (g j).den = D := by
        exact_mod_cast Nat.div_mul_cancel (Finset.dvd_prod_of_mem _ (Finset.mem_univ j))
      dsimp only [c]; rw [Int.cast_mul, Int.cast_natCast]
      conv_rhs => rw [(Rat.num_div_den (g j)).symm]
      rw [← mul_div_assoc, mul_comm (D : ℚ), eq_div_iff (Nat.cast_ne_zero.2 (g j).den_nz),
        mul_assoc, hmul]
    have hsumZ : ∑ j : ι, c j • v j = 0 := by
      rw [show ∑ j : ι, c j • v j = (D : ℝ) * ∑ j : ι, g j • v j by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [zsmul_eq_mul, Rat.smul_def, ← mul_assoc]; congr 1
        simpa only [Rat.cast_intCast, Rat.cast_mul, Rat.cast_natCast] using
          congrArg ((↑) : ℚ → ℝ) (hc j), hg, mul_zero]
    have hci : (c i : ℚ) = 0 := Int.cast_eq_zero.2 (hZ c hsumZ i)
    rw [hc i, mul_eq_zero] at hci
    exact hci.resolve_left (Nat.cast_ne_zero.2 (Finset.prod_pos fun j _ ↦ (g j).pos).ne')

/-- A real vector `x : d → ℝ` projects to an irrational torus point iff `1` together with the
coordinates of `x` are `ℚ`-linearly independent in `ℝ`. -/
theorem torusIrrational_coe_iff_linearIndependent_rat (x : d → ℝ) :
    TorusIrrational (fun i ↦ (x i : UnitAddCircle)) ↔
      LinearIndependent ℚ (Option.elim' (1 : ℝ) x) :=
  (torusIrrational_coe_iff_linearIndependent_int x).trans (linearIndependent_rat_iff_int _).symm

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
  rw [Metric.tendstoUniformly_iff]; intro ε hε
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
      inv_mul_cancel₀ (Nat.cast_ne_zero (R := ℂ).2 (Nat.succ_ne_zero n)), one_mul]
  have heq : UnitAddTorus.mFourier k β = 0 :=
    tendsto_nhds_unique tendsto_const_nhds (hconst ▸ h k hk)
  have hnorm := UnitAddTorus.norm_mFourier_apply k β
  rw [heq, norm_zero] at hnorm; exact zero_ne_one hnorm

/-- Uniform convergence of Cesàro averages along an irrational shift for trigonometric
polynomials. -/
private theorem tendstoUniformly_average_mem_span_mFourier {α : UnitAddTorus d}
    (hα : TorusIrrational α) {p : C(UnitAddTorus d, ℂ)}
    (hp : p ∈ Submodule.span ℂ (range (UnitAddTorus.mFourier (d := d)))) :
    TendstoUniformly (fun (n : ℕ) (β : UnitAddTorus d) ↦ ((n + 1 : ℕ) : ℂ)⁻¹ *
      ∑ i ∈ Finset.range (n + 1), p (i • α + β))
      (fun _ ↦ ∫ x, p x ∂(torusHaar d : Measure (UnitAddTorus d))) atTop := by
  let μ : Measure (UnitAddTorus d) := torusHaar d
  refine Submodule.span_induction (p := fun q _ ↦ TendstoUniformly (fun (n : ℕ) (β : UnitAddTorus d)
    ↦ ((n + 1 : ℕ) : ℂ)⁻¹ * ∑ i ∈ Finset.range (n + 1), q (i • α + β))
    (fun _ ↦ ∫ x, q x ∂μ) atTop) ?_ ?_ ?_ ?_ hp
  · rintro _ ⟨k, rfl⟩
    by_cases hk : k = 0
    · subst hk; rw [show ∫ x, UnitAddTorus.mFourier (0 : d → ℤ) x ∂μ = 1 by
        simpa [μ] using integral_mFourier_torusHaar (0 : d → ℤ)]
      refine Metric.tendstoUniformly_iff.2 fun ε hε ↦ Eventually.of_forall fun n _ ↦ ?_
      simp only [UnitAddTorus.mFourier_zero, one_apply, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, mul_one, inv_mul_cancel₀ (Nat.cast_ne_zero (R := ℂ).2 (Nat.succ_ne_zero n)),
        dist_self, hε]
    · rw [show ∫ x, UnitAddTorus.mFourier k x ∂μ = 0 by
        simpa [μ, hk] using integral_mFourier_torusHaar k]
      exact tendstoUniformly_average_mFourier_nsmul_add_of_ne_one
        (torusIrrational_iff_mFourier.1 hα k hk)
  · exact Metric.tendstoUniformly_iff.2 fun ε hε ↦ Eventually.of_forall fun _ _ ↦ by
      simpa only [zero_apply, Finset.sum_const_zero, mul_zero, integral_zero, dist_self] using hε
  · intro f g _ _ hf hg
    simpa only [Pi.add_def, add_apply, Finset.sum_add_distrib, mul_add, integral_add
      (f.continuous.integrable_of_hasCompactSupport (μ := μ) (.of_compactSpace _))
      (g.continuous.integrable_of_hasCompactSupport (μ := μ) (.of_compactSpace _))] using hf.add hg
  · intro c f _ hf
    simpa only [Function.comp_def, ContinuousLinearMap.mul_apply', smul_apply, smul_eq_mul,
      ← Finset.mul_sum, mul_left_comm, integral_const_mul] using
      (ContinuousLinearMap.mul ℂ ℂ c).uniformContinuous.comp_tendstoUniformly hf

/-- Finite Cesàro averages on `C(UnitAddTorus ι, ℂ)` are 1-Lipschitz in the supremum norm. -/
private theorem norm_average_continuous_le {ι : Type*} (f : C(UnitAddTorus ι, ℂ))
    (α β : UnitAddTorus ι) (n : ℕ) :
    ‖((n + 1 : ℕ) : ℂ)⁻¹ * ∑ i ∈ Finset.range (n + 1), f (i • α + β)‖ ≤ ‖f‖ := by
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  refine (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
    (Finset.sum_le_sum fun i _ ↦ f.norm_coe_le_norm _)) (by positivity)).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc]
  rw [inv_mul_cancel₀ (Nat.cast_ne_zero (R := ℝ).2 (Nat.succ_ne_zero n)), one_mul]

/-- The torus Haar integral of `f : C(UnitAddTorus d, ℂ)` has norm at most `‖f‖`. -/
private theorem norm_integral_torusHaar_le (f : C(UnitAddTorus d, ℂ)) :
    ‖∫ x, f x ∂(torusHaar d : Measure (UnitAddTorus d))‖ ≤ ‖f‖ :=
  (norm_integral_le_integral_norm _).trans <|
    (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _) (integrable_const _)
      (Eventually.of_forall fun x ↦ f.norm_coe_le_norm x)).trans_eq (by simp [probReal_univ])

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
  rw [Metric.tendstoUniformly_iff]; intro ε hε
  obtain ⟨p, hp, hfp⟩ := Metric.mem_closure_iff.1 (show f ∈ (Submodule.span ℂ
    (range (UnitAddTorus.mFourier (d := d)))).topologicalClosure by
    rw [UnitAddTorus.span_mFourier_closure_eq_top]; trivial) (ε / 3) (by positivity)
  filter_upwards [Metric.tendstoUniformly_iff.1 (tendstoUniformly_average_mem_span_mFourier hα hp)
    (ε / 3) (by positivity)] with n hn β
  rw [dist_eq_norm] at hfp ⊢; change ‖(∫ x, f x ∂μ) - A f n β‖ < ε
  rw [show (∫ x, f x ∂μ) - A f n β = (∫ x, (f - p) x ∂μ) + ((∫ x, p x ∂μ) - A p n β) -
    A (f - p) n β by simp only [A, sub_apply]; rw [integral_sub
      (f.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
      (p.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)),
      Finset.sum_sub_distrib, mul_sub]; ring]
  have h1 := (norm_integral_torusHaar_le (f - p)).trans_lt hfp
  have h2 : ‖(∫ x, p x ∂μ) - A p n β‖ < ε / 3 := by simpa only [dist_eq_norm] using hn β
  have h3 := (norm_average_continuous_le (f - p) α β n).trans_lt hfp
  linarith [norm_sub_le ((∫ x, (f - p) x ∂μ) + ((∫ x, p x ∂μ) - A p n β)) (A (f - p) n β),
    norm_add_le (∫ x, (f - p) x ∂μ) ((∫ x, p x ∂μ) - A p n β)]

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
    rw [show ((n + 1 : ℕ) : ℂ)⁻¹ * ∑ i ∈ Finset.range (n + 1), fc (i • α + β) =
      ((((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i ∈ Finset.range (n + 1), f (i • α + β) : ℝ) : ℂ) by simp [fc],
      Complex.ofReal_re]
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
  ⟨fun h ↦ (tendsto_average_mFourier_nsmul_add_iff_torusIrrational β).1 fun k hk ↦ by
      simpa only [integral_mFourier_torusHaar, hk, ↓reduceIte] using h (UnitAddTorus.mFourier k),
    fun hα f ↦ (hα.tendstoUniformly_average_continuous f).tendsto_at β⟩

/-! ### Fourier ergodicity, Kronecker density, and minimality of torus shifts -/

/-- Right translation by `α` multiplies the `k`-th Fourier coefficient by `mFourier k α`. -/
private theorem mFourierCoeff_comp_add_right_aux (f : UnitAddTorus d → ℂ) (α : UnitAddTorus d)
    (k : d → ℤ) :
    UnitAddTorus.mFourierCoeff (fun x ↦ f (x + α)) k =
      UnitAddTorus.mFourier k α * UnitAddTorus.mFourierCoeff f k := by
  let μ : Measure (UnitAddTorus d) := Measure.pi fun _ : d ↦ AddCircle.haarAddCircle (T := (1 : ℝ))
  have hinv : μ.IsAddRightInvariant := by
    change (torusHaar d : Measure (UnitAddTorus d)).IsAddRightInvariant
    rw [coe_torusHaar_eq_volume]; infer_instance
  change ∫ x, UnitAddTorus.mFourier (-k) x • f (x + α) ∂μ =
    UnitAddTorus.mFourier k α * ∫ x, UnitAddTorus.mFourier (-k) x • f x ∂μ
  rw [← integral_const_mul, ← integral_add_right_eq_self
    (fun x ↦ UnitAddTorus.mFourier k α * (UnitAddTorus.mFourier (-k) x • f x)) α]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  simp only [smul_eq_mul, UnitAddTorus.mFourier_apply_add, ← mul_assoc]; congr 1
  rw [mul_right_comm, ← UnitAddTorus.mFourier_add, add_neg_cancel, UnitAddTorus.mFourier_zero,
    one_apply, one_mul]

/-- An `L²` function on `UnitAddTorus d` with vanishing nonzero Fourier coefficients is a.e.
constant. -/
private theorem ae_eq_const_of_forall_mFourierCoeff_eq_zero
    (f : Lp ℂ 2 (Measure.pi fun _ : d ↦ AddCircle.haarAddCircle))
    (hf : ∀ k : d → ℤ, k ≠ 0 → UnitAddTorus.mFourierCoeff f k = 0) :
    f =ᵐ[Measure.pi fun _ : d ↦ AddCircle.haarAddCircle]
      fun _ ↦ UnitAddTorus.mFourierCoeff f 0 := by
  have hfeq : f = UnitAddTorus.mFourierCoeff f 0 • UnitAddTorus.mFourierLp 2 0 :=
    (UnitAddTorus.hasSum_mFourier_series_L2 f).unique
      (hasSum_single 0 fun k hk ↦ by rw [hf k hk, zero_smul])
  filter_upwards [Lp.coeFn_smul (UnitAddTorus.mFourierCoeff f 0)
    (UnitAddTorus.mFourierLp (d := d) 2 0), UnitAddTorus.coeFn_mFourierLp (d := d) 2 0] with x h1 h2
  conv_lhs => rw [hfeq]
  rw [h1, Pi.smul_apply, h2, UnitAddTorus.mFourier_zero, one_apply, smul_eq_mul, mul_one]

/-- **Fourier ergodicity of irrational torus translations.** If `α` is irrational in
`UnitAddTorus d`, then the shift `x ↦ α + x` is ergodic for `torusHaar d`. -/
theorem TorusIrrational.ergodic_add_left {α : UnitAddTorus d} (hα : TorusIrrational α) :
    Ergodic (α + ·) (torusHaar d : Measure (UnitAddTorus d)) := by
  refine Ergodic.of_preimage_eq (measurePreserving_add_left_torusHaar α) fun s hs hinv ↦ ?_
  let g : UnitAddTorus d → ℂ := s.indicator (fun _ ↦ 1)
  have hg_mem : MemLp g 2 (Measure.pi fun _ : d ↦ AddCircle.haarAddCircle) :=
    memLp_indicator_const 2 hs.nullMeasurableSet 1 (.inr (measure_ne_top _ _))
  let f := hg_mem.toLp g
  have hginv (x : UnitAddTorus d) : g (x + α) = g x := by
    have hmem : x + α ∈ s ↔ x ∈ s := by rw [add_comm, ← mem_preimage, hinv]
    by_cases hx : x ∈ s <;> simp [g, hx, hmem]
  have hfcoeff (k : d → ℤ) (hk : k ≠ 0) : UnitAddTorus.mFourierCoeff f k = 0 := by
    have hshift : UnitAddTorus.mFourierCoeff g k =
        UnitAddTorus.mFourier k α * UnitAddTorus.mFourierCoeff g k := by
      simpa only [hginv] using mFourierCoeff_comp_add_right_aux g α k
    rw [show UnitAddTorus.mFourierCoeff f k = UnitAddTorus.mFourierCoeff g k from
      integral_congr_ae <| hg_mem.coeFn_toLp.mono fun x hx ↦ by dsimp only [f]; rw [hx]]
    exact (mul_eq_zero.1 (by linear_combination hshift :
      (1 - UnitAddTorus.mFourier k α) * UnitAddTorus.mFourierCoeff g k = 0)).resolve_left
      (sub_ne_zero.2 (torusIrrational_iff_mFourier.1 hα k hk).symm)
  have hae : g =ᵐ[(torusHaar d : Measure (UnitAddTorus d))]
      fun _ ↦ UnitAddTorus.mFourierCoeff f 0 :=
    hg_mem.coeFn_toLp.symm.trans (ae_eq_const_of_forall_mFourierCoeff_eq_zero f hfcoeff)
  rw [eventuallyEmptyOrUniv_iff', ae_eq_empty, ae_eq_univ]
  by_cases hc : UnitAddTorus.mFourierCoeff f 0 = 0
  · exact Or.inl <| measure_mono_null (t := {x | ¬ g x = UnitAddTorus.mFourierCoeff f 0})
      (fun x hx hgx ↦ one_ne_zero (by simpa only [g, indicator_of_mem hx, hc] using hgx))
      (ae_iff.1 hae)
  · exact Or.inr <| measure_mono_null (t := {x | ¬ g x = UnitAddTorus.mFourierCoeff f 0})
      (fun x hx hgx ↦ hc (by simpa only [g, indicator_of_notMem hx] using hgx.symm)) (ae_iff.1 hae)

/-- **Ergodicity characterization of torus translations.** The left translation `x ↦ α + x` is
ergodic for `torusHaar d` iff `α` is irrational. -/
theorem ergodic_add_left_torusHaar_iff {α : UnitAddTorus d} :
    Ergodic (α + ·) (torusHaar d : Measure (UnitAddTorus d)) ↔ TorusIrrational α := by
  refine ⟨fun herg ↦ torusIrrational_iff_mFourier.2 fun k hk h1 ↦ ?_,
    TorusIrrational.ergodic_add_left⟩
  obtain ⟨c, hc⟩ := herg.ae_eq_const_of_ae_eq_comp_ae
    (UnitAddTorus.mFourier k).continuous.aestronglyMeasurable (EventuallyEq.of_eq <| funext fun x ↦
      by simp only [Function.comp_apply, UnitAddTorus.mFourier_apply_add, h1, one_mul])
  have hc0 : c = 0 := by
    have hint := integral_congr_ae hc
    simp only [Function.const_apply, integral_const, probReal_univ, one_smul] at hint
    rw [integral_mFourier_torusHaar] at hint; simpa only [hk, ↓reduceIte] using hint.symm
  have hnorm_ae : ∀ᵐ _ ∂(torusHaar d : Measure (UnitAddTorus d)), (1 : ℝ) = 0 :=
    hc.mono fun x hx ↦ by
      have hnorm := UnitAddTorus.norm_mFourier_apply k x
      rw [hx, Function.const_apply, hc0, norm_zero] at hnorm; exact hnorm.symm
  have hmeas : (torusHaar d : Measure (UnitAddTorus d)) univ = 0 :=
    measure_mono_null (fun _ _ ↦ one_ne_zero) (ae_iff.1 hnorm_ae)
  rw [measure_univ] at hmeas; exact one_ne_zero hmeas

/-- The right translation `x ↦ x + α` is ergodic for `torusHaar d` iff `α` is irrational. -/
theorem ergodic_add_right_torusHaar_iff {α : UnitAddTorus d} :
    Ergodic (· + α) (torusHaar d : Measure (UnitAddTorus d)) ↔ TorusIrrational α := by
  have heq : (· + α : UnitAddTorus d → UnitAddTorus d) = (α + ·) := funext fun x ↦ add_comm x α
  rw [heq, ergodic_add_left_torusHaar_iff]

/-- If the integer multiples of `α` are dense in `UnitAddTorus d`, then `α` is irrational. -/
private theorem torusIrrational_of_denseRange_zsmul {α : UnitAddTorus d}
    (hd : DenseRange (fun n : ℤ ↦ n • α)) : TorusIrrational α := by
  rw [torusIrrational_iff_mFourier]; intro k hk h1
  have hconst : (UnitAddTorus.mFourier k : UnitAddTorus d → ℂ) = fun _ ↦ 1 :=
    hd.equalizer (UnitAddTorus.mFourier k).continuous continuous_const (funext fun n ↦ by
      simp [UnitAddTorus.mFourier_apply_zsmul_eq_zpow, h1])
  have hint := integral_mFourier_torusHaar k
  rw [hconst, integral_const, probReal_univ, one_smul] at hint
  simp only [hk, ↓reduceIte] at hint; exact one_ne_zero hint

/-- An irrational torus shift has dense forward orbit `n ↦ n • α + β` from every `β`. -/
private theorem TorusIrrational.denseRange_nsmul_add {α : UnitAddTorus d} (hα : TorusIrrational α)
    (β : UnitAddTorus d) : DenseRange (fun n : ℕ ↦ n • α + β) := by
  rw [Metric.denseRange_iff]; intro x r hr
  let f : C(UnitAddTorus d, ℝ) := ⟨fun y ↦ max 0 (r - dist y x),
    continuous_const.max (continuous_const.sub (continuous_id.dist continuous_const))⟩
  have hopen : (torusHaar d : Measure (UnitAddTorus d)).IsOpenPosMeasure := by
    rw [coe_torusHaar_eq_volume]; infer_instance
  have hint_pos : 0 < ∫ y, f y ∂(torusHaar d : Measure (UnitAddTorus d)) :=
    integral_pos_of_integrable_nonneg_ne_zero (x := x) f.continuous
      (f.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
      (fun y ↦ le_max_left _ _) (by simp [f, hr.ne', hr.le])
  obtain ⟨n, hn⟩ := (((hα.tendstoUniformly_average_continuous_real f).tendsto_at β).eventually
    (lt_mem_nhds hint_pos)).exists
  have ⟨i, _, hi⟩ : ∃ i ∈ Finset.range (n + 1), 0 < f (i • α + β) := by
    by_contra hall; push Not at hall
    linarith [mul_nonpos_of_nonneg_of_nonpos (by positivity : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ)⁻¹)
      (Finset.sum_nonpos hall)]
  have hlt : 0 < r - dist (i • α + β) x := (lt_max_iff.1 hi).resolve_left (lt_irrefl 0)
  exact ⟨i, by rw [dist_comm]; linarith⟩

/-- **Forward-orbit Kronecker density.** The natural multiples `n • α` (`n : ℕ`) are dense in
`UnitAddTorus d` iff `α` is irrational. -/
theorem denseRange_nsmul_iff_torusIrrational {α : UnitAddTorus d} :
    DenseRange (fun n : ℕ ↦ n • α) ↔ TorusIrrational α := by
  refine ⟨fun hd ↦ torusIrrational_of_denseRange_zsmul (hd.mono ?_),
    fun hα ↦ by simpa only [add_zero] using hα.denseRange_nsmul_add 0⟩
  rintro _ ⟨n, rfl⟩; exact ⟨(n : ℤ), natCast_zsmul α n⟩

/-- **Kronecker's density theorem.** The integer multiples `n • α` (`n : ℤ`) are dense in
`UnitAddTorus d` iff `α` is irrational. -/
theorem denseRange_zsmul_iff_torusIrrational {α : UnitAddTorus d} :
    DenseRange (fun n : ℤ ↦ n • α) ↔ TorusIrrational α := by
  refine ⟨torusIrrational_of_denseRange_zsmul, fun hα ↦
    (denseRange_nsmul_iff_torusIrrational.2 hα).mono ?_⟩
  rintro _ ⟨n, rfl⟩; exact ⟨(n : ℤ), natCast_zsmul α n⟩

/-- Every forward orbit `n ↦ n • α + β` is dense in `UnitAddTorus d` iff `α` is irrational. -/
theorem denseRange_nsmul_add_iff_torusIrrational {α : UnitAddTorus d} (β : UnitAddTorus d) :
    DenseRange (fun n : ℕ ↦ n • α + β) ↔ TorusIrrational α := by
  refine ⟨fun h ↦ denseRange_nsmul_iff_torusIrrational.1 ?_, fun hα ↦ hα.denseRange_nsmul_add β⟩
  have hshift := (Homeomorph.addRight (-β)).surjective.denseRange.comp h
    (continuous_id.add continuous_const)
  rwa [show (Homeomorph.addRight (-β) ∘ fun n : ℕ ↦ n • α + β) = fun n : ℕ ↦ n • α from
    funext fun n ↦ by simp [Homeomorph.addRight]] at hshift

/-- **Minimality of irrational torus translations.** Any nonempty closed subset of `UnitAddTorus d`
mapped into itself by an irrational shift `(α + ·)` is the entire torus. -/
theorem TorusIrrational.eq_univ_of_isClosed_of_mapsTo_add {α : UnitAddTorus d}
    (hα : TorusIrrational α) {s : Set (UnitAddTorus d)} (hs : IsClosed s) (hne : s.Nonempty)
    (hmaps : MapsTo (α + ·) s s) : s = univ := by
  obtain ⟨β, hβ⟩ := hne
  refine hs.dense_iff.mp (((denseRange_nsmul_add_iff_torusIrrational β).2 hα).mono ?_)
  rintro _ ⟨n, rfl⟩; simpa only [add_left_iterate] using hmaps.iterate n hβ

/-- **Equivalences for irrational torus shifts.** -/
theorem torusIrrational_tfae (α : UnitAddTorus d) :
    List.TFAE [TorusIrrational α,
      ∀ k : d → ℤ, k ≠ 0 → UnitAddTorus.mFourier k α ≠ 1,
      Ergodic (α + ·) (torusHaar d : Measure (UnitAddTorus d)),
      DenseRange (fun n : ℤ ↦ n • α), DenseRange (fun n : ℕ ↦ n • α)] := by
  tfae_have 1 ↔ 2 := torusIrrational_iff_mFourier
  tfae_have 3 ↔ 1 := ergodic_add_left_torusHaar_iff
  tfae_have 4 ↔ 1 := denseRange_zsmul_iff_torusIrrational
  tfae_have 5 ↔ 1 := denseRange_nsmul_iff_torusIrrational; tfae_finish

end TorusTheory

/-! ### Explicit checks and sharpness examples -/

section Checks

/-- On `UnitAddTorus (Fin 0)`, Haar mass is `1` and every point is irrational. -/
example (α : UnitAddTorus (Fin 0)) :
    (torusHaar (Fin 0) : Measure (UnitAddTorus (Fin 0))) univ = 1 ∧ TorusIrrational α :=
  ⟨measure_univ, torusIrrational_of_isEmpty α⟩

/-- In one coordinate, the image of `[0, 1 / 2)` in `UnitAddCircle` has Haar probability `1 / 2`. -/
example :
    (circleHaar : Measure UnitAddCircle) (((↑) : ℝ → UnitAddCircle) '' Ico 0 (1 / 2)) =
      ENNReal.ofReal (1 / 2) := by
  simpa only [sub_zero] using circleHaar_image_Ico (a := 0) (b := 1 / 2) (by norm_num)

/-- On the two-torus, frequency `(1, -1)` has Haar integral `0` and `(0, 0)` has integral `1`. -/
example :
    (∫ x, UnitAddTorus.mFourier ![1, -1] x ∂(torusHaar (Fin 2) : Measure (UnitAddTorus (Fin 2)))) =
        0 ∧ (∫ x, UnitAddTorus.mFourier (0 : Fin 2 → ℤ) x
        ∂(torusHaar (Fin 2) : Measure (UnitAddTorus (Fin 2)))) = 1 := by
  have hne : (![1, -1] : Fin 2 → ℤ) ≠ 0 := fun h ↦ by have := congrFun h 0; norm_num at this
  exact ⟨by rw [integral_mFourier_torusHaar]; simp [hne],
    by rw [integral_mFourier_torusHaar]; simp⟩

/-- Coordinatewise irrationality is strictly weaker than `TorusIrrational`: `(√2, √2)` has both
coordinates of infinite order, yet is annihilated by `(1, -1)`. -/
example :
    (∀ i : Fin 2, addOrderOf (![(Real.sqrt 2 : UnitAddCircle), (Real.sqrt 2 : UnitAddCircle)] i) =
      0) ∧ ¬ TorusIrrational ![(Real.sqrt 2 : UnitAddCircle), (Real.sqrt 2 : UnitAddCircle)] := by
  refine ⟨fun i ↦ ?_, fun h ↦ h ![1, -1]
    (fun h0 ↦ by have := congrFun h0 0; norm_num at this) (by simp [Fin.sum_univ_two])⟩
  fin_cases i <;>
  · dsimp; rw [← AddCircle.denseRange_zsmul_iff, AddCircle.denseRange_zsmul_coe_iff, div_one]
    exact irrational_sqrt_two

/-- `(√2, 1 / 2)` is not irrational on the two-torus, being annihilated by `(0, 2)`. -/
example : ¬ TorusIrrational ![(Real.sqrt 2 : UnitAddCircle), ((1 / 2 : ℝ) : UnitAddCircle)] := by
  intro h
  refine h ![0, 2] (fun h0 ↦ by have := congrFun h0 1; norm_num at this) ?_
  rw [Fin.sum_univ_two]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, zero_zsmul, zero_add]
  rw [← AddCircle.coe_zsmul, zsmul_eq_mul]; norm_num

/-- `1, √2, √3` have no nontrivial integer linear relation. -/
private theorem eq_zero_of_int_linear_sqrt_two_sqrt_three {a b c : ℤ}
    (h : (a : ℝ) + (b : ℝ) * Real.sqrt 2 + (c : ℝ) * Real.sqrt 3 = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have hsq : (3 : ℝ) * (c : ℝ) ^ 2 =
      (a : ℝ) ^ 2 + 2 * (b : ℝ) ^ 2 + 2 * (a : ℝ) * (b : ℝ) * Real.sqrt 2 := by
    have h2 := congrArg (· ^ 2) (show (c : ℝ) * Real.sqrt 3 = -((a : ℝ) + (b : ℝ) * Real.sqrt 2)
      by linarith)
    ring_nf at h2
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at h2
    linarith
  have hab : a = 0 ∨ b = 0 := by
    by_contra hne; push Not at hne
    refine irrational_sqrt_two ⟨((3 * c ^ 2 - a ^ 2 - 2 * b ^ 2 : ℤ) : ℚ) / (2 * a * b : ℚ), ?_⟩
    push_cast; rw [div_eq_iff (mul_ne_zero (mul_ne_zero two_ne_zero
      (Int.cast_ne_zero.2 hne.left)) (Int.cast_ne_zero.2 hne.right))]; linarith
  have hkill {n : ℕ} (hn : n = 3 ∨ n = 6) {u v : ℤ} (huv : (u : ℝ) + (v : ℝ) * Real.sqrt n = 0) :
      u = 0 ∧ v = 0 := by
    have hirr : Irrational (Real.sqrt n) := by
      rw [irrational_sqrt_natCast_iff]; rintro ⟨k, hk⟩
      have : k ≤ 2 := by rcases hn with rfl | rfl <;> nlinarith
      interval_cases k <;> omega
    have hv : v = 0 := by
      by_contra hv0; refine hirr ⟨((-u : ℤ) : ℚ) / (v : ℚ), ?_⟩
      push_cast; rw [div_eq_iff (Int.cast_ne_zero.2 hv0)]; linarith
    rw [show (v : ℝ) = 0 by exact_mod_cast hv, zero_mul, add_zero] at huv
    exact ⟨Int.cast_eq_zero.1 huv, hv⟩
  rcases hab with ha | hb
  · have hmul : ((2 * b : ℤ) : ℝ) + (c : ℝ) * Real.sqrt 6 = 0 := by
      have h2 := congrArg (Real.sqrt 2 * ·) h
      rw [show (a : ℝ) = 0 by exact_mod_cast ha, zero_add, mul_add, mul_zero,
        mul_left_comm (Real.sqrt 2) (b : ℝ), Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2),
        mul_left_comm (Real.sqrt 2) (c : ℝ), show Real.sqrt 2 * Real.sqrt 3 = Real.sqrt 6 by
          rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num] at h2
      push_cast; linarith
    have ⟨hb2, hc0⟩ := hkill (n := 6) (.inr rfl) (u := 2 * b) (v := c)
      (by simpa only [Nat.cast_ofNat] using hmul)
    exact ⟨ha, by omega, hc0⟩
  · rw [show (b : ℝ) = 0 by exact_mod_cast hb, zero_mul, add_zero] at h
    have ⟨ha0, hc0⟩ := hkill (n := 3) (.inl rfl) (u := a) (v := c)
      (by simpa only [Nat.cast_ofNat] using h)
    exact ⟨ha0, hb, hc0⟩

/-- `(√2, √3)` is irrational in `UnitAddTorus (Fin 2)` by `ℚ`-linear independence of `1, √2, √3`. -/
example : TorusIrrational ![(Real.sqrt 2 : UnitAddCircle), (Real.sqrt 3 : UnitAddCircle)] := by
  rw [show ![(Real.sqrt 2 : UnitAddCircle), (Real.sqrt 3 : UnitAddCircle)] =
      fun i ↦ (![Real.sqrt 2, Real.sqrt 3] i : UnitAddCircle) by ext i; fin_cases i <;> rfl,
    torusIrrational_coe_iff_linearIndependent_int, Fintype.linearIndependent_iff]
  intro g hg o; rw [Fintype.sum_option, Fin.sum_univ_two] at hg
  simp only [Option.elim'_none, Option.elim'_some, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, zsmul_eq_mul, mul_one] at hg
  have habc := eq_zero_of_int_linear_sqrt_two_sqrt_three (by linarith :
    (g none : ℝ) + (g (some 0) : ℝ) * Real.sqrt 2 + (g (some 1) : ℝ) * Real.sqrt 3 = 0)
  cases o with
  | none => exact habc.left
  | some i => fin_cases i; exacts [habc.right.left, habc.right.right]

/-- Sharpness of `m ≠ 0` in `TorusIrrational.zsmul` and `TorusIrrational.nsmul`. -/
example :
    TorusIrrational (fun _ : Fin 1 ↦ (Real.sqrt 2 : UnitAddCircle)) ∧
      ¬ TorusIrrational ((0 : ℤ) • fun _ : Fin 1 ↦ (Real.sqrt 2 : UnitAddCircle)) ∧
      ¬ TorusIrrational ((0 : ℕ) • fun _ : Fin 1 ↦ (Real.sqrt 2 : UnitAddCircle)) := by
  have hnot0 : ¬ TorusIrrational (0 : UnitAddTorus (Fin 1)) := fun h ↦
    h (fun _ ↦ 1) (fun h0 ↦ one_ne_zero (congrFun h0 0)) (by simp)
  exact ⟨(torusIrrational_coe_unique_iff (d := Fin 1) fun _ ↦ Real.sqrt 2).2 irrational_sqrt_two,
    by simpa only [zero_zsmul] using hnot0, by simpa only [zero_nsmul] using hnot0⟩

/-- Sharpness of `T ≠ 0` in `AddCircle.fourier_one_eq_one_iff`. -/
example : AddCircle.fourier (T := (0 : ℝ)) 1 ((1 : ℝ) : AddCircle (0 : ℝ)) = 1 ∧
    ((1 : ℝ) : AddCircle (0 : ℝ)) ≠ 0 :=
  ⟨by rw [AddCircle.fourier_coe_apply]; simp, fun h ↦ by
    obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff (0 : ℝ)).1 h; simp at hk⟩

/-- Sharpness of `b - a ≤ 1` in `circleHaar_image_Ico`: `[0, 2)` wraps around the circle twice. -/
example : (circleHaar : Measure UnitAddCircle) (((↑) : ℝ → UnitAddCircle) '' Ico 0 2) ≠
    ENNReal.ofReal (2 - 0) := by
  rw [show ((↑) : ℝ → UnitAddCircle) '' Ico 0 2 = univ from eq_univ_of_forall fun z ↦ by
    obtain ⟨x, hx, rfl⟩ := AddCircle.eq_coe_Ico (p := (1 : ℝ)) z
    exact ⟨x, ⟨hx.left, by linarith [hx.right]⟩, rfl⟩, measure_univ]; norm_num

end Checks

end TauCeti
