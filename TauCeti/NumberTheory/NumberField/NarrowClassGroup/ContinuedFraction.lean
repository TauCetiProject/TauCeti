/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Orders.Quadratic.ContinuedFraction
public import TauCeti.NumberTheory.NumberField.Global.Orders.Maximal

/-!
# Minus cycles of the narrow class group

For a real quadratic field with its two distinct real embeddings in a fixed order,
`NumberField.NarrowClassGroup.hjCycleEquiv` identifies the narrow class group with the
minus cycles of the maximal order. It transports `NumberFieldOrder.hjCycleEquiv` along
`maximalOrderNarrowPicEquiv`. Starting at any entry and iterating the minus step
recovers the entire cycle in order (`NumberField.NarrowClassGroup.hjCycleEquiv_val_eq`).
Taking ceilings at the first embedding gives the cyclic word of digits
(`NumberField.NarrowClassGroup.hjPeriod_eq_map_hjCycleEquiv`).
The word is nonempty (`NumberField.NarrowClassGroup.length_hjPeriod_pos`), and its
length counts distinct reduced quotients (`NumberField.NarrowClassGroup.length_hjPeriod_eq_ncard`).
The membership criterion uses fractional ideals of `𝓞 K` directly, so an ideal
can be recognized from its underlying lattice without converting orders.

## References

* W. Duke, Ö. Imamoglu and Á. Tóth, *Geometric invariants for real quadratic fields*,
  Ann. of Math. 184 (2016), §§2–3.
-/

public noncomputable section

open TauCeti.GlobalNumberFields TauCeti.HirzebruchJung Submodule
open scoped nonZeroDivisors

namespace NumberField.NarrowClassGroup

variable {K : Type*} [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K]
  {v₁ v₂ : K →+* ℝ}

/-- The canonical bijection from narrow ideal classes to reduced minus cycles
of the maximal order, for an ordered pair of distinct real embeddings. -/
def hjCycleEquiv (hv : v₁ ≠ v₂) :
    NarrowClassGroup K ≃ (maximalNumberFieldOrder K).hjCycles v₁ v₂ :=
  (maximalOrderNarrowPicEquiv K).symm.toEquiv.trans
    ((maximalNumberFieldOrder K).hjCycleEquiv hv)

/-- The cycle is computed in the corresponding narrow class of the maximal order. -/
@[simp] theorem hjCycleEquiv_apply (hv : v₁ ≠ v₂) (A : NarrowClassGroup K) :
    hjCycleEquiv hv A = ((maximalOrderNarrowPicEquiv K).symm A).hjCycle hv := by
  simp [hjCycleEquiv]

/-- The inverse sends a cycle to the narrow class of its maximal-order ideal. -/
@[simp] theorem hjCycleEquiv_symm_apply (hv : v₁ ≠ v₂)
    (s : (maximalNumberFieldOrder K).hjCycles v₁ v₂) :
    (hjCycleEquiv hv).symm s =
      maximalOrderNarrowPicEquiv K (((maximalNumberFieldOrder K).hjCycleEquiv hv).symm s) := by
  simp [hjCycleEquiv]

/-- The cycle of a narrow class consists exactly of the reduced `w` for which
`ℤ + ℤw` is a fractional ideal of that class. -/
theorem mem_hjCycleEquiv_iff (hv : v₁ ≠ v₂) {A : NarrowClassGroup K} {w : K} :
    w ∈ (hjCycleEquiv hv A).val ↔ IsReduced v₁ v₂ w ∧
      ∃ I : (FractionalIdeal (𝓞 K)⁰ K)ˣ, mk I = A ∧
        (I.val : Submodule (𝓞 K) K).restrictScalars ℤ = span ℤ ({1, w} : Set K) := by
  rw [hjCycleEquiv_apply, NarrowPic.mem_hjCycle,
    NarrowPic.mem_reducedElements_iff]
  refine and_congr_right fun _ ↦ ?_
  rw [(maximalOrderUnitsEquiv K).surjective.exists]
  apply exists_congr
  intro I
  rw [← maximalOrderNarrowPicEquiv_mk]
  refine and_congr (MulEquiv.eq_symm_apply (maximalOrderNarrowPicEquiv K)) ?_
  simp only [SetLike.ext_iff, restrictScalars_mem, FractionalIdeal.mem_coeToSubmodule,
    coe_maximalOrderUnitsEquiv, mem_maximalOrderFractionalIdealEquiv]

/-- The cycle of a narrow class is the periodic orbit of any of its entries under
the minus continued fraction step. -/
theorem hjCycleEquiv_val_eq (hv : v₁ ≠ v₂) {A : NarrowClassGroup K} {w : K}
    (hw : w ∈ (hjCycleEquiv hv A).val) :
    (hjCycleEquiv hv A).val = Function.periodicOrbit (hjStep v₁) w := by
  rw [hjCycleEquiv_apply] at hw ⊢
  exact NarrowPic.hjCycle_eq hv ((NarrowPic.mem_hjCycle hv).mp hw)

/-- The cyclic word of minus digits of the corresponding maximal-order class. -/
def hjPeriod (A : NarrowClassGroup K) (hv : v₁ ≠ v₂) : Cycle ℤ :=
  ((maximalOrderNarrowPicEquiv K).symm A).hjPeriod hv

/-- The period of a field class is the period of its class in the maximal order. -/
theorem hjPeriod_def (A : NarrowClassGroup K) (hv : v₁ ≠ v₂) :
    A.hjPeriod hv = ((maximalOrderNarrowPicEquiv K).symm A).hjPeriod hv := (rfl)

/-- The digits are the ceilings along the cycle of complete quotients. -/
theorem hjPeriod_eq_map_hjCycleEquiv (A : NarrowClassGroup K) (hv : v₁ ≠ v₂) :
    A.hjPeriod hv = (hjCycleEquiv hv A).val.map fun x ↦ ⌈v₁ x⌉ := by
  rw [hjPeriod_def, hjCycleEquiv_apply, NarrowPic.hjPeriod_def]

/-- Each entry of the class cycle gives the same cyclic word of digits. -/
theorem hjPeriod_eq (hv : v₁ ≠ v₂) {A : NarrowClassGroup K} {w : K}
    (hw : w ∈ (hjCycleEquiv hv A).val) :
    A.hjPeriod hv = TauCeti.HirzebruchJung.hjPeriod v₁ w := by
  rw [hjCycleEquiv_apply, NarrowPic.mem_hjCycle] at hw
  rw [hjPeriod_def, NarrowPic.hjPeriod_eq hv hw]

/-- Every narrow class has a nonempty period. -/
theorem length_hjPeriod_pos (A : NarrowClassGroup K) (hv : v₁ ≠ v₂) :
    0 < (A.hjPeriod hv).length := by
  rw [hjPeriod_def]
  exact NarrowPic.length_hjPeriod_pos _ hv

/-- The period length is the number of distinct reduced elements of the class. -/
theorem length_hjPeriod_eq_ncard (A : NarrowClassGroup K) (hv : v₁ ≠ v₂) :
    (A.hjPeriod hv).length = {w | w ∈ (hjCycleEquiv hv A).val}.ncard := by
  simp [hjPeriod_def, NarrowPic.length_hjPeriod_eq_ncard_reducedElements]

end NumberField.NarrowClassGroup
