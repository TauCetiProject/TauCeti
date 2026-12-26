/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.ContinuedFractions.HirzebruchJung.Lattice
public import TauCeti.NumberTheory.NumberField.Global.Orders.NarrowPic
import TauCeti.Dynamics.PeriodicPts.Finite
import TauCeti.LinearAlgebra.Dimension.IsQuadraticExtension
import TauCeti.LinearAlgebra.Span.Basic
import TauCeti.NumberTheory.NumberField.Global.Orders.Lattice
import TauCeti.NumberTheory.NumberField.Quadratic.InfinitePlace

/-!
# Narrow ideal classes and minus continued fractions

Fix an order `O` in a real quadratic field and order its two distinct real embeddings
as `v₁, v₂`. The reduced elements of a narrow class `A` are the
`w` with `v₁ w > 1 > v₂ w > 0` for which `ℤ + ℤw` is an invertible fractional ideal
of class `A`. The ordered basis `(w, 1)` has positive determinant. The equivalence relation on
ideals is scaling by a totally positive element (`NarrowPic.mk_eq_mk_iff`).

The bijection `NumberFieldOrder.hjCycleEquiv` sends each class to the periodic orbit of any
of its reduced elements under the Hirzebruch–Jung step. These complete quotients
exhaust the reduced elements of the class (`NarrowPic.mem_reducedElements_iff_mem_periodicOrbit`).
Taking ceilings at `v₁` gives the cyclic digit word `NarrowPic.hjPeriod` of the class.
Its length is the minimal period of any reduced representative
(`NarrowPic.length_hjPeriod_eq_minimalPeriod`). It is positive and counts the reduced elements
(`NarrowPic.length_hjPeriod_eq_ncard_reducedElements`).
The reduction and uniqueness results for oriented bases come from
`TauCeti.Algebra.ContinuedFractions.HirzebruchJung.Lattice`.

## References

* W. Duke, Ö. Imamoglu and Á. Tóth, *Geometric invariants for real quadratic fields*,
  Ann. of Math. 184 (2016), §§2–3, for the cycles of real quadratic fields.
  Here the construction also applies to invertible ideals of nonmaximal orders.
-/

public noncomputable section

open NumberField Submodule Function
open scoped Pointwise

namespace TauCeti.GlobalNumberFields

open HirzebruchJung

variable {K : Type*} [Field K] [NumberField K] {O : NumberFieldOrder K}
  {v₁ v₂ : K →+* ℝ} {w z : K}

namespace NarrowPic

/-- The reduced quotients whose normalized lattice is an invertible ideal of class `A`. -/
def reducedElements (A : NarrowPic O) (v₁ v₂ : K →+* ℝ) : Set K :=
  {w | IsReduced v₁ v₂ w ∧ ∃ I : O.invertibleProperFractionalIdeals, mk O I = A ∧
    (I.val : Submodule O.toSubalgebra K).restrictScalars ℤ = span ℤ ({1, w} : Set K)}

/-- Membership uses the full underlying integer lattice of the ideal. -/
theorem mem_reducedElements_iff {A : NarrowPic O} :
    w ∈ A.reducedElements v₁ v₂ ↔ IsReduced v₁ v₂ w ∧
      ∃ I : O.invertibleProperFractionalIdeals, mk O I = A ∧
        (I.val : Submodule O.toSubalgebra K).restrictScalars ℤ = span ℤ ({1, w} : Set K) :=
  Iff.rfl

/-- A reduced element determines its narrow ideal class. -/
theorem eq_of_mem_reducedElements {A B : NarrowPic O}
    (ha : w ∈ A.reducedElements v₁ v₂) (hb : w ∈ B.reducedElements v₁ v₂) : A = B := by
  obtain ⟨-, I, rfl, hI⟩ := mem_reducedElements_iff.mp ha
  obtain ⟨-, J, rfl, hJ⟩ := mem_reducedElements_iff.mp hb
  exact congrArg (mk O) (Units.ext (FractionalIdeal.coeToSubmodule_injective
    (restrictScalars_injective ℤ _ _ (hI.trans hJ.symm))))

/-- A single reduced ideal already forces the ambient field to be quadratic. -/
theorem isQuadraticExtension_of_mem_reducedElements {A : NarrowPic O}
    (hw : w ∈ A.reducedElements v₁ v₂) : Algebra.IsQuadraticExtension ℚ K := by
  obtain ⟨hr, I, -, hI⟩ := mem_reducedElements_iff.mp hw
  refine Algebra.IsQuadraticExtension.of_basis (Module.Basis.mk
    ((linearIndependent_one_iff_notMem_range_algebraMap ℚ K (θ := w)).mpr ?_) ?_)
  · rintro ⟨q, rfl⟩
    exact hr.notMem_range_ratCast ⟨q, (eq_ratCast (algebraMap ℚ K) q).symm⟩
  · rw [Matrix.range_cons_cons_empty, ← span_span_of_tower ℤ, ← hI, coe_restrictScalars,
      FractionalIdeal.coeToSet_coeToSubmodule, NumberFieldOrder.span_rat_eq_top I.ne_zero]

/-- A reduced element of a narrow class is periodic under the minus step. -/
theorem mem_periodicPts_of_mem_reducedElements {A : NarrowPic O}
    (hw : w ∈ A.reducedElements v₁ v₂) : w ∈ periodicPts (hjStep v₁) :=
  (mem_reducedElements_iff.mp hw).1.mem_periodicPts_of_finrank_le_two
    (isQuadraticExtension_of_mem_reducedElements hw).finrank_eq_two'.le

/-- A reduced quotient belongs to the class of `I` exactly when some totally positive
scalar carries `I` to `ℤ + ℤw`. -/
theorem mem_reducedElements_mk_iff {I : O.invertibleProperFractionalIdeals} :
    w ∈ (mk O I).reducedElements v₁ v₂ ↔ IsReduced v₁ v₂ w ∧
      ∃ a : Kˣ, IsTotallyPositive (a : K) ∧
        (a : K) • (I.val : Submodule O.toSubalgebra K).restrictScalars ℤ = span ℤ {1, w} := by
  rw [mem_reducedElements_iff]
  refine and_congr_right fun _ ↦ ?_
  simp only [eq_comm (b := mk O I)]
  simp only [mk_eq_mk_iff, O.mem_narrowPrincipal_iff, exists_exists_and_eq_and]
  refine exists_congr fun a ↦ and_congr_right fun _ ↦ ?_
  rw [mul_comm I, coeToSubmodule_toPrincipalIdeal_mul a I]
  simp only [← SetLike.coe_set_eq, coe_restrictScalars, coe_pointwise_smul]

/-- Every narrow class of a real quadratic order has a reduced representative. -/
theorem reducedElements_nonempty [Algebra.IsQuadraticExtension ℚ K] (A : NarrowPic O)
    (hv : v₁ ≠ v₂) : (A.reducedElements v₁ v₂).Nonempty := by
  obtain ⟨I, rfl⟩ := mk_surjective O A
  have hK := Algebra.IsQuadraticExtension.finrank_eq_two ℚ K
  have hb := O.exists_basis_restrictScalars_eq_span I.ne_zero
  rw [hK] at hb
  obtain ⟨b, hb⟩ := hb
  obtain ⟨_, _, he, ho⟩ := b.exists_isOriented hv
  obtain ⟨x, y, hor, hr, hs⟩ := ho.exists_isReduced_span_eq_of_finrank_le_two hK.le
  obtain ⟨u, t, heq, hspan, ht₁, ht₂⟩ :=
    TauCeti.Submodule.exists_div_eq_span_eq_pos_of_mul_pos x (hr.isOriented_iff.mp hor)
  have ht : t ≠ 0 := (map_ne_zero v₁).mp ht₁.ne'
  refine ⟨u / t, mem_reducedElements_mk_iff.mpr ⟨by rwa [heq], Units.mk0 t⁻¹ (inv_ne_zero ht),
    ?_, ?_⟩⟩
  · rw [Units.val_mk0]
    exact ((isTotallyPositive_iff_of_finrank_eq_two hK hv).mpr ⟨ht₁, ht₂⟩).inv
  · rw [hb, he, ← hs, ← hspan]
    rw [Units.val_mk0, inv_smul_eq_iff₀ ht, ← span_mul_pair_eq_smul, mul_div_cancel₀ _ ht]

/-- The reduced elements of a narrow class form a single periodic minus cycle. -/
theorem mem_reducedElements_iff_mem_periodicOrbit {A : NarrowPic O}
    (hw : w ∈ A.reducedElements v₁ v₂) :
    z ∈ A.reducedElements v₁ v₂ ↔ z ∈ periodicOrbit (hjStep v₁) w := by
  have hK := (isQuadraticExtension_of_mem_reducedElements hw).finrank_eq_two'
  obtain ⟨hr, I, rfl, hI⟩ := mem_reducedElements_iff.mp hw
  have hv : v₁ ≠ v₂ := ne_of_apply_ne (fun v : K →+* ℝ ↦ v w) hr.map_ne
  have hp := mem_periodicPts_of_mem_reducedElements hw
  rw [mem_reducedElements_mk_iff, hI, mem_periodicOrbit_iff hp]
  constructor
  · rintro ⟨hz, a, ha, hs⟩
    obtain ⟨ha₁, ha₂⟩ := (isTotallyPositive_iff_of_finrank_eq_two hK hv).mp ha
    rw [← span_mul_pair_eq_smul, Set.pair_comm (1 : K)] at hs
    have he := mul_div_cancel_left₀ w a.ne_zero
    have hw' : IsReduced v₁ v₂ ((a : K) * w / a) := by rwa [he]
    obtain ⟨n, -, hn, -⟩ := hw'.exists_hjStream_eq_of_span_eq ha₁ ha₂ (by rwa [he])
      (by rwa [div_one]) (by simp) (by simp) hs.symm
    exact ⟨n, by simpa only [div_one, he, hjStream_eq_iterate] using hn.symm⟩
  · rintro ⟨n, rfl⟩
    rw [← hjStream_eq_iterate]
    have hn := hjQuotientProd_ne_zero (v₁ := v₁) hr.notMem_range_ratCast n
    refine ⟨isReduced_hjStream hr n, Units.mk0 _ hn, ?_, ?_⟩
    · rw [Units.val_mk0, isTotallyPositive_iff_of_finrank_eq_two hK hv]
      exact ⟨hr.pos_left_hjQuotientProd n, hr.pos_right_hjQuotientProd n⟩
    · rw [Units.val_mk0, hjQuotientProd_smul_span hn]

end NarrowPic

namespace NumberFieldOrder

/-- The periodic minus cycles of reduced quotients for the order `O`, with no
choice of starting point. The ideal condition fixes the order of the lattice. -/
def hjCycles (O : NumberFieldOrder K) (v₁ v₂ : K →+* ℝ) : Set (Cycle K) :=
  {s | ∃ (w : K) (I : O.invertibleProperFractionalIdeals), IsReduced v₁ v₂ w ∧
    (I.val : Submodule O.toSubalgebra K).restrictScalars ℤ = span ℤ ({1, w} : Set K) ∧
    periodicOrbit (hjStep v₁) w = s}

/-- A cycle for the order is the orbit of a reduced quotient giving an invertible ideal. -/
theorem mem_hjCycles_iff {s : Cycle K} :
    s ∈ O.hjCycles v₁ v₂ ↔
      ∃ (w : K) (I : O.invertibleProperFractionalIdeals), IsReduced v₁ v₂ w ∧
        (I.val : Submodule O.toSubalgebra K).restrictScalars ℤ = span ℤ ({1, w} : Set K) ∧
        periodicOrbit (hjStep v₁) w = s := Iff.rfl

end NumberFieldOrder

variable [Algebra.IsQuadraticExtension ℚ K] {A : NarrowPic O}

namespace NarrowPic

/-- The minus cycle of a narrow ideal class, in the order of the complete quotients. -/
def hjCycle (A : NarrowPic O) (hv : v₁ ≠ v₂) : O.hjCycles v₁ v₂ :=
  ⟨periodicOrbit (hjStep v₁) (A.reducedElements_nonempty hv).choose, by
    obtain ⟨hw, I, -, hI⟩ := mem_reducedElements_iff.mp (A.reducedElements_nonempty hv).choose_spec
    exact NumberFieldOrder.mem_hjCycles_iff.mpr ⟨_, I, hw, hI, rfl⟩⟩

/-- Any reduced representative computes the same cycle. -/
theorem hjCycle_eq (hv : v₁ ≠ v₂) (hw : w ∈ A.reducedElements v₁ v₂) :
    (A.hjCycle hv).val = periodicOrbit (hjStep v₁) w := by
  have h := (A.reducedElements_nonempty hv).choose_spec
  have hp := mem_periodicPts_of_mem_reducedElements h
  obtain ⟨n, rfl⟩ := (Function.mem_periodicOrbit_iff hp).mp
    ((mem_reducedElements_iff_mem_periodicOrbit h).mp hw)
  rw [hjCycle, periodicOrbit_apply_iterate_eq hp]

/-- The entries of the cycle are exactly the reduced elements of the class. -/
@[simp] theorem mem_hjCycle (hv : v₁ ≠ v₂) :
    w ∈ (A.hjCycle hv).val ↔ w ∈ A.reducedElements v₁ v₂ := by
  obtain ⟨z, hz⟩ := A.reducedElements_nonempty hv
  rw [hjCycle_eq hv hz, mem_reducedElements_iff_mem_periodicOrbit hz]

private theorem hjCycle_bijective (hv : v₁ ≠ v₂) :
    Bijective (fun A : NarrowPic O ↦ A.hjCycle hv) := by
  constructor
  · intro A B (h : A.hjCycle hv = B.hjCycle hv)
    obtain ⟨w, hw⟩ := A.reducedElements_nonempty hv
    apply eq_of_mem_reducedElements hw
    rwa [← mem_hjCycle hv, ← h, mem_hjCycle]
  · rintro ⟨s, hs⟩
    obtain ⟨w, I, hw, hI, rfl⟩ := NumberFieldOrder.mem_hjCycles_iff.mp hs
    exact ⟨mk O I, Subtype.ext (hjCycle_eq hv (mem_reducedElements_iff.mpr ⟨hw, I, rfl, hI⟩))⟩

end NarrowPic

namespace NumberFieldOrder

/-- Narrow classes are canonically in bijection with the reduced minus cycles of the order. -/
def hjCycleEquiv (O : NumberFieldOrder K) (hv : v₁ ≠ v₂) :
    NarrowPic O ≃ O.hjCycles v₁ v₂ :=
  Equiv.ofBijective _ (NarrowPic.hjCycle_bijective hv)

/-- The forward map assigns the cycle of complete quotients. -/
@[simp] theorem hjCycleEquiv_apply (hv : v₁ ≠ v₂) (A : NarrowPic O) :
    O.hjCycleEquiv hv A = A.hjCycle hv := by simp [hjCycleEquiv]

/-- The inverse equivalence recovers the class of a given minus cycle. -/
@[simp] theorem hjCycleEquiv_symm_hjCycle (hv : v₁ ≠ v₂) (A : NarrowPic O) :
    (O.hjCycleEquiv hv).symm (A.hjCycle hv) = A := by
  rw [← hjCycleEquiv_apply, Equiv.symm_apply_apply]

/-- The class corresponding to the given cycle has that cycle of complete quotients. -/
@[simp] theorem hjCycle_hjCycleEquiv_symm (hv : v₁ ≠ v₂) (s : O.hjCycles v₁ v₂) :
    ((O.hjCycleEquiv hv).symm s).hjCycle hv = s := by
  rw [← hjCycleEquiv_apply, Equiv.apply_symm_apply]

/-- The reduced elements of the class corresponding to the given cycle are exactly
the entries of that cycle. -/
@[simp] theorem mem_reducedElements_hjCycleEquiv_symm (hv : v₁ ≠ v₂) {s : O.hjCycles v₁ v₂} :
    w ∈ ((O.hjCycleEquiv hv).symm s).reducedElements v₁ v₂ ↔ w ∈ s.val := by
  rw [← NarrowPic.mem_hjCycle hv, hjCycle_hjCycleEquiv_symm]

end NumberFieldOrder

namespace NarrowPic

/-- The cyclic word of minus digits of a narrow class. -/
def hjPeriod (A : NarrowPic O) (hv : v₁ ≠ v₂) : Cycle ℤ :=
  (A.hjCycle hv).val.map fun x ↦ ⌈v₁ x⌉

/-- The digits are the ceilings of the first real images of the complete quotients. -/
theorem hjPeriod_def (A : NarrowPic O) (hv : v₁ ≠ v₂) :
    A.hjPeriod hv = (A.hjCycle hv).val.map fun x ↦ ⌈v₁ x⌉ := (rfl)

/-- Starting at any reduced representative gives the class word up to rotation. -/
theorem hjPeriod_eq (hv : v₁ ≠ v₂) (hw : w ∈ A.reducedElements v₁ v₂) :
    A.hjPeriod hv = HirzebruchJung.hjPeriod v₁ w := by
  rw [hjPeriod_def, hjCycle_eq hv hw, map_ceil_periodicOrbit_hjStep_eq_hjPeriod]

/-- The class word has length equal to the minimal period of any reduced representative. -/
theorem length_hjPeriod_eq_minimalPeriod (hv : v₁ ≠ v₂) (hw : w ∈ A.reducedElements v₁ v₂) :
    (A.hjPeriod hv).length = minimalPeriod (hjStep v₁) w := by
  rw [hjPeriod_eq hv hw, Cycle.length_coe, HirzebruchJung.length_hjPeriod]

/-- The class word contains at least one digit. -/
theorem length_hjPeriod_pos (A : NarrowPic O) (hv : v₁ ≠ v₂) :
    0 < (A.hjPeriod hv).length := by
  obtain ⟨w, hw⟩ := A.reducedElements_nonempty hv
  rw [length_hjPeriod_eq_minimalPeriod hv hw]
  exact minimalPeriod_pos_of_mem_periodicPts (mem_periodicPts_of_mem_reducedElements hw)

/-- The length of the cyclic word counts reduced elements, even when digits repeat. -/
theorem length_hjPeriod_eq_ncard_reducedElements (A : NarrowPic O) (hv : v₁ ≠ v₂) :
    (A.hjPeriod hv).length = (A.reducedElements v₁ v₂).ncard := by
  obtain ⟨w, hw⟩ := A.reducedElements_nonempty hv
  have hs : A.reducedElements v₁ v₂ = {z | z ∈ periodicOrbit (hjStep v₁) w} :=
    Set.ext fun _ ↦ mem_reducedElements_iff_mem_periodicOrbit hw
  rw [length_hjPeriod_eq_minimalPeriod hv hw, hs, ncard_setOf_mem_periodicOrbit]

end NarrowPic

end TauCeti.GlobalNumberFields
