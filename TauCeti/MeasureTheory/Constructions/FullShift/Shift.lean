/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.Ergodic.Ergodic
public import Mathlib.Dynamics.SymbolicDynamics.Basic
public import Mathlib.MeasureTheory.Constructions.Cylinders
public import Mathlib.MeasureTheory.MeasurableSpace.Embedding
public import Mathlib.Probability.ProductMeasure
public import TauCeti.Dynamics.SymbolicDynamics.Basic
public import TauCeti.Probability.Process.PathLaw.Basic
import TauCeti.Dynamics.SymbolicDynamics.Shift
import TauCeti.MeasureTheory.Constructions.Cylinder.Events
import TauCeti.Probability.ProductMeasure

/-!
# The shift of the full shift: measurability and Bernoulli measure preservation

Mathlib's shift `SymbolicDynamics.FullShift.mulShift g x = fun h ↦ x (g * h)` on configurations
`G → A` is measurable for the product σ-algebra, it pulls the events depending on the coordinates
in `Δ` back to the events depending on the coordinates in `(g * ·) '' Δ`, and on a group it is a
measurable automorphism with inverse `mulShift g⁻¹` (`SymbolicDynamics.FullShift.mulShiftEquiv`).
The additive versions are `SymbolicDynamics.FullShift.measurable_shift` and
`SymbolicDynamics.FullShift.shiftEquiv`. On a left-cancellative monoid the shift reindexes
coordinates injectively, so it preserves every Bernoulli measure `p^{⊗G}`
(`SymbolicDynamics.FullShift.measurePreserving_mulShift`). For `G = ℤ`, the shift `shift 1`,
`x ↦ (n ↦ x (n + 1))`, is invertible with inverse the right shift `x ↦ (n ↦ x (n - 1))`
(`SymbolicDynamics.FullShift.shiftEquiv_one_symm_apply`). For any measure
on `G → A`, the shift by `g⁻¹` is ergodic whenever the shift by `g` is (`Ergodic.mulShift_inv`,
additively `Ergodic.shift_neg`). Reading a two-sided configuration from a fixed coordinate on
(`TauCeti.restrictNat`) is measurable and intertwines the two-sided shift with the one-sided shift
`TauCeti.Probability.shift`, so it carries shift-invariant laws on `ℤ → A` to shift-invariant laws
on `ℕ → A`.

## Main results

* `SymbolicDynamics.FullShift.measurable_mulShift`: the shift is measurable.
* `SymbolicDynamics.FullShift.comap_mulShift_cylinderEvents`: the pullback of
  `cylinderEvents Δ` along the shift by `g` is `cylinderEvents ((g * ·) '' Δ)`
  (additively `SymbolicDynamics.FullShift.comap_shift_cylinderEvents`).
* `SymbolicDynamics.FullShift.mulShiftEquiv`: the shift of a group as a measurable automorphism.
* `SymbolicDynamics.FullShift.comap_mulShiftEquiv_iterate_cylinderEvents`,
  `SymbolicDynamics.FullShift.comap_mulShiftEquiv_symm_iterate_cylinderEvents`: the pullbacks of
  `cylinderEvents Δ` along the iterates of `mulShiftEquiv g` and of its inverse (additively
  `SymbolicDynamics.FullShift.comap_shiftEquiv_iterate_cylinderEvents` and
  `SymbolicDynamics.FullShift.comap_shiftEquiv_symm_iterate_cylinderEvents`).
* `SymbolicDynamics.FullShift.measurePreserving_mulShift`: the shift preserves the Bernoulli
  measure `p^{⊗G}` (additively `SymbolicDynamics.FullShift.measurePreserving_shift`).
* `SymbolicDynamics.FullShift.measurePreserving_mulShiftEquiv`: on a group, the shift automorphism
  preserves `p^{⊗G}`, so it is an invertible measure-preserving system
  (additively `SymbolicDynamics.FullShift.measurePreserving_shiftEquiv`).
* `SymbolicDynamics.FullShift.shiftEquiv_one_symm_apply`: the inverse of the two-sided shift.
* `SymbolicDynamics.FullShift.eval_zero_shiftEquiv_zpow`: evaluation of integer powers at zero.
* `SymbolicDynamics.FullShift.iSup_comap_shiftEquiv_zpow_apply_zero`: the zeroth coordinates
  along the integer powers of the two-sided shift generate the product σ-algebra.
* `MeasureTheory.MeasurePreserving.mulShift_zpow`: a measure preserved by the shift by `g` is
  preserved by the shift by every integer power of `g`
  (additively `MeasureTheory.MeasurePreserving.shift_zsmul`).
* `Ergodic.mulShift_inv`: the inverse of an ergodic shift is ergodic
  (additively `Ergodic.shift_neg`).
* `TauCeti.measurePreserving_shift_map_restrictNat`: the restriction to `ℕ` of a law invariant
  under the two-sided shift is invariant under the one-sided shift.
-/

public section

open MeasureTheory

namespace SymbolicDynamics.FullShift

variable {A G : Type*} [MeasurableSpace A]

/-- The shift is measurable. -/
@[to_additive (attr := fun_prop) /-- The shift is measurable. -/]
theorem measurable_mulShift [Monoid G] (g : G) : Measurable (mulShift (A := A) g) :=
  measurable_pi_iff.2 fun h ↦ measurable_pi_apply (g * h)

/-- The shift by `g` pulls the events depending on the coordinates in `Δ` back to the events
depending on the coordinates in `(g * ·) '' Δ`. -/
@[to_additive (attr := simp) /-- The shift by `g` pulls the events depending on the coordinates in
`Δ` back to the events depending on the coordinates in `(g + ·) '' Δ`. -/]
theorem comap_mulShift_cylinderEvents [Monoid G] (g : G) (Δ : Set G) :
    (cylinderEvents (X := fun _ : G ↦ A) Δ).comap (mulShift g) = cylinderEvents ((g * ·) '' Δ) := by
  have h : mulShift (A := A) g = fun x ↦ x ∘ (g * ·) := by
    funext x h
    rw [mulShift_apply, Function.comp_apply]
  rw [h, TauCeti.MeasureTheory.comap_comp_cylinderEvents]

/-- The shift of a group by `g` as a measurable automorphism of `G → A`, with inverse the shift by
`g⁻¹`. -/
@[to_additive /-- The shift of an additive group by `g` as a measurable automorphism of `G → A`,
with inverse the shift by `-g`. -/]
def mulShiftEquiv [Group G] (g : G) : (G → A) ≃ᵐ (G → A) where
  toFun := mulShift g
  invFun := mulShift g⁻¹
  left_inv x := by
    ext h
    simp
  right_inv x := by
    ext h
    simp
  measurable_toFun := measurable_mulShift g
  measurable_invFun := measurable_mulShift g⁻¹

/-- The automorphism `mulShiftEquiv g` is the shift by `g`. -/
@[to_additive (attr := simp) /-- The automorphism `shiftEquiv g` is the shift by `g`. -/]
theorem coe_mulShiftEquiv [Group G] (g : G) : ⇑(mulShiftEquiv (A := A) g) = mulShift g :=
  (rfl)

/-- The inverse of `mulShiftEquiv g` is the shift by `g⁻¹`. -/
@[to_additive (attr := simp) /-- The inverse of `shiftEquiv g` is the shift by `-g`. -/]
theorem coe_mulShiftEquiv_symm [Group G] (g : G) :
    ⇑(mulShiftEquiv (A := A) g).symm = mulShift g⁻¹ :=
  (rfl)

/-- The automorphism `mulShiftEquiv g` pulls the events depending on the coordinates in `Δ` back to
the events depending on the coordinates in `(g * ·) '' Δ`. -/
@[to_additive /-- The automorphism `shiftEquiv g` pulls the events depending on the coordinates in
`Δ` back to the events depending on the coordinates in `(g + ·) '' Δ`. -/]
theorem comap_mulShiftEquiv_cylinderEvents [Group G] (g : G) (Δ : Set G) :
    (cylinderEvents (X := fun _ : G ↦ A) Δ).comap (mulShiftEquiv g).toEquiv =
      cylinderEvents ((g * ·) '' Δ) := by
  rw [MeasurableEquiv.coe_toEquiv, coe_mulShiftEquiv, comap_mulShift_cylinderEvents]

/-- The `n`th iterate of `mulShiftEquiv g` pulls the events depending on the coordinates in `Δ`
back to the events depending on the coordinates in `(g ^ n * ·) '' Δ`. -/
@[to_additive /-- The `n`th iterate of `shiftEquiv g` pulls the events depending on the
coordinates in `Δ` back to the events depending on the coordinates in `(n • g + ·) '' Δ`. -/]
theorem comap_mulShiftEquiv_iterate_cylinderEvents [Group G] (g : G) (n : ℕ) (Δ : Set G) :
    (cylinderEvents (X := fun _ : G ↦ A) Δ).comap (⇑(mulShiftEquiv g).toEquiv)^[n] =
      cylinderEvents ((g ^ n * ·) '' Δ) := by
  rw [MeasurableEquiv.coe_toEquiv, coe_mulShiftEquiv, mulShift_iterate,
    comap_mulShift_cylinderEvents]

/-- The `n`th iterate of the inverse of `mulShiftEquiv g` pulls the events depending on the
coordinates in `Δ` back to the events depending on the coordinates in `(g⁻¹ ^ n * ·) '' Δ`. -/
@[to_additive /-- The `n`th iterate of the inverse of `shiftEquiv g` pulls the events depending on
the coordinates in `Δ` back to the events depending on the coordinates in `(n • -g + ·) '' Δ`. -/]
theorem comap_mulShiftEquiv_symm_iterate_cylinderEvents [Group G] (g : G) (n : ℕ) (Δ : Set G) :
    (cylinderEvents (X := fun _ : G ↦ A) Δ).comap (⇑(mulShiftEquiv g).toEquiv.symm)^[n] =
      cylinderEvents ((g⁻¹ ^ n * ·) '' Δ) := by
  rw [MeasurableEquiv.coe_toEquiv_symm, coe_mulShiftEquiv_symm, mulShift_iterate,
    comap_mulShift_cylinderEvents]

/-- **Check.** The two-sided shift on `ℤ → A` is invertible, and its inverse is the right shift
`x ↦ (n ↦ x (n - 1))`. -/
theorem shiftEquiv_one_symm_apply (x : ℤ → A) (n : ℤ) :
    (shiftEquiv (A := A) (1 : ℤ)).symm x n = x (n - 1) := by
  simp [neg_add_eq_sub]

/-- Evaluating an integer power of the two-sided shift at zero gives the corresponding
coordinate. -/
-- Simplify at the application before expanding integer powers with concrete negative exponents.
@[simp↓]
theorem eval_zero_shiftEquiv_zpow (x : ℤ → A) (k : ℤ) :
    ((shiftEquiv (A := A) (1 : ℤ)).toEquiv ^ k) x 0 = x k := by
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · simp [Equiv.Perm.coe_pow, shift_iterate]
  · rw [zpow_neg, zpow_natCast, ← inv_pow, Equiv.Perm.coe_pow, Equiv.Perm.inv_def]
    simp [MeasurableEquiv.coe_toEquiv_symm, shift_iterate]

/-- The zeroth coordinates along the integer powers of the two-sided shift generate the product
σ-algebra on `ℤ → A`: the zeroth coordinate after the `k`th power is the `k`th coordinate. -/
theorem iSup_comap_shiftEquiv_zpow_apply_zero :
    ⨆ k : ℤ, MeasurableSpace.comap
      (fun x : ℤ → A ↦ ((shiftEquiv (A := A) (1 : ℤ)).toEquiv ^ k) x 0) ‹MeasurableSpace A› =
      MeasurableSpace.pi := by
  simp only [eval_zero_shiftEquiv_zpow, MeasurableSpace.pi]

/-- **The shift preserves the Bernoulli measure.** On a left-cancellative monoid `G`, the shift by
`g` reindexes along the injective map `h ↦ g * h`, so it preserves the product `p^{⊗G}`. -/
@[to_additive /-- **The shift preserves the Bernoulli measure.** On a left-cancellative additive
monoid `G`, the shift by `g` reindexes along the injective map `h ↦ g + h`, so it preserves the
product `p^{⊗G}`. -/]
theorem measurePreserving_mulShift [Monoid G] [IsLeftCancelMul G] (p : Measure A)
    [IsProbabilityMeasure p] (g : G) :
    MeasurePreserving (mulShift g) (Measure.infinitePi fun _ : G ↦ p)
      (Measure.infinitePi fun _ : G ↦ p) :=
  TauCeti.measurePreserving_infinitePi_comp_of_injective (fun _ ↦ p) (mul_right_injective g)

/-- **The shift automorphism preserves the Bernoulli measure.** On a group `G`, the measurable
automorphism `mulShiftEquiv g` preserves the product `p^{⊗G}`. -/
@[to_additive /-- **The shift automorphism preserves the Bernoulli measure.** On an additive group
`G`, the measurable automorphism `shiftEquiv g` preserves the product `p^{⊗G}`. -/]
theorem measurePreserving_mulShiftEquiv [Group G] (p : Measure A) [IsProbabilityMeasure p]
    (g : G) :
    MeasurePreserving (mulShiftEquiv (A := A) g) (Measure.infinitePi fun _ : G ↦ p)
      (Measure.infinitePi fun _ : G ↦ p) := by
  rw [coe_mulShiftEquiv]
  exact measurePreserving_mulShift p g

end SymbolicDynamics.FullShift

namespace MeasureTheory.MeasurePreserving

open SymbolicDynamics.FullShift

variable {A G : Type*} [MeasurableSpace A] [Group G] {μ : Measure (G → A)} {g : G}

/-- A measure preserved by the shift by `g` is preserved by the shift by every integer power
of `g`. -/
@[to_additive /-- A measure preserved by the shift by `g` is preserved by the shift by every
integer multiple of `g`. -/]
theorem mulShift_zpow (h : MeasurePreserving (mulShift g) μ μ) (k : ℤ) :
    MeasurePreserving (mulShift (g ^ k)) μ μ := by
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · simpa using h.iterate n
  · have h' : MeasurePreserving (mulShiftEquiv (A := A) g) μ μ := by
      rwa [coe_mulShiftEquiv]
    simpa using h'.symm.iterate n

end MeasureTheory.MeasurePreserving

namespace Ergodic

open SymbolicDynamics.FullShift

variable {A G : Type*} [MeasurableSpace A] [Group G] {μ : Measure (G → A)} {g : G}

/-- If the shift by `g` is ergodic, so is the shift by `g⁻¹`. -/
@[to_additive /-- If the shift by `g` is ergodic, so is the shift by `-g`. -/]
theorem mulShift_inv (h : Ergodic (mulShift g) μ) : Ergodic (mulShift g⁻¹) μ := by
  have h' : Ergodic (mulShiftEquiv (A := A) g) μ := by
    rwa [coe_mulShiftEquiv]
  simpa using h'.symm

end Ergodic

namespace TauCeti

open SymbolicDynamics.FullShift

variable {A : Type*} [MeasurableSpace A]

/-- Reading a two-sided path from a fixed coordinate `c` on is measurable. -/
@[fun_prop]
theorem measurable_restrictNat (c : ℤ) : Measurable (restrictNat (α := A) c) :=
  measurable_pi_iff.2 fun n ↦ by simpa only [restrictNat_apply] using measurable_pi_apply _

/-- Reading a two-sided path from a fixed coordinate `c` on intertwines the two-sided and the
one-sided shift, so the restriction of a shift-invariant law is invariant under the one-sided
shift. -/
theorem measurePreserving_shift_map_restrictNat {ν : Measure (ℤ → A)}
    (hν : MeasurePreserving (shift (1 : ℤ)) ν ν) (c : ℤ) :
    MeasurePreserving (Probability.shift A) (ν.map (restrictNat c)) (ν.map (restrictNat c)) := by
  refine .of_semiconj ((measurable_restrictNat c).measurePreserving ν) hν (fun y ↦ ?_)
    Probability.measurable_shift
  rw [semiconj_restrictNat c y]
  funext n
  simp only [shift_apply, Probability.shift_apply, add_comm]

end TauCeti
