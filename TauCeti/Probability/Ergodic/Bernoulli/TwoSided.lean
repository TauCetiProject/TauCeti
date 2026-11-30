/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.Ergodic.Ergodic
public import Mathlib.Dynamics.SymbolicDynamics.Basic
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.ProductMeasure
import TauCeti.Dynamics.SymbolicDynamics.Shift
import TauCeti.MeasureTheory.Constructions.FullShift.Shift
import TauCeti.Probability.Ergodic.Bernoulli.Action

/-!
# Ergodicity of the two-sided Bernoulli shift

For a probability measure `p` on an alphabet `A`, the two-sided Bernoulli shift is
`SymbolicDynamics.FullShift.shift 1`, `x ↦ (n ↦ x (n + 1))`, on `ℤ → A` with the Bernoulli
measure `p^{⊗ℤ}` (`Measure.infinitePi fun _ => p`). Its measure preservation is
`SymbolicDynamics.FullShift.measurePreserving_shift` and its measurable inverse is
`SymbolicDynamics.FullShift.shiftEquiv` (both in
`TauCeti.MeasureTheory.Constructions.FullShift.Shift`).

The two-sided Bernoulli shift is ergodic
(`MeasureTheory.Measure.ergodic_shift_one_infinitePi_const`): a set invariant under `shift 1` is
invariant under every `shift k`, `k ∈ ℤ`
(`SymbolicDynamics.FullShift.preimage_shift_zsmul_eq_of_preimage_shift_eq`, in
`TauCeti.Dynamics.SymbolicDynamics.Shift`). The shifts `shift k` form the Bernoulli
action of `Multiplicative ℤ` on `ℤ → A`, with `ℤ` acting on itself by translation
(`SymbolicDynamics.FullShift.arrowAction_multiplicative_smul_eq_shift`), which is ergodic as the
Bernoulli action of a countable infinite group
(`TauCeti.Probability.ergodicSMul_arrowAction_multiplicative_infinitePi_const`).

On any group the shift by `g⁻¹` is ergodic whenever the shift by `g` is (`Ergodic.mulShift_inv`,
`Ergodic.shift_neg`), so the two-sided Bernoulli shift is also ergodic for its inverse
`x ↦ (n ↦ x (n - 1))` (`MeasureTheory.Measure.ergodic_shift_neg_one_infinitePi_const`). Each
coordinate of `Bern(s)^{⊗ℤ}` on `ℤ → Bool` equals `true` with probability `s`
(`MeasureTheory.Measure.infinitePi_bernoulli_real_apply_eq_true`).

## Main results

* `MeasureTheory.Measure.ergodic_shift_one_infinitePi_const`: the two-sided Bernoulli shift is
  ergodic.
* `MeasureTheory.Measure.ergodic_shift_neg_one_infinitePi_const`: so is its inverse.
* `MeasureTheory.Measure.infinitePi_bernoulli_real_apply_eq_true`: `Bern(s)^{⊗ℤ}` has density `s`.
-/

public section

open MeasureTheory Set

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

namespace MeasureTheory.Measure

open SymbolicDynamics.FullShift TauCeti.Probability

variable {A : Type*} [MeasurableSpace A]

/-- **The two-sided Bernoulli shift is ergodic.** For a probability measure `p` on `A`, the
shift `x ↦ (n ↦ x (n + 1))` on `ℤ → A` is ergodic for the Bernoulli measure `p^{⊗ℤ}`. -/
theorem ergodic_shift_one_infinitePi_const (p : Measure A) [IsProbabilityMeasure p] :
    Ergodic (shift (A := A) (1 : ℤ)) (Measure.infinitePi fun _ : ℤ ↦ p) := by
  let := arrowAction (G := Multiplicative ℤ) (A := ℤ) (B := A)
  have h := ergodicSMul_arrowAction_multiplicative_infinitePi_const (Λ := ℤ) (ν := p)
  refine Ergodic.of_preimage_eq (measurePreserving_shift p 1) fun s hs hinv ↦
    h.aeconst_of_forall_preimage_smul_ae_eq hs fun g ↦ ?_
  have hg : (fun x : ℤ → A ↦ g • x) = shift (-Multiplicative.toAdd g) :=
    funext (arrowAction_multiplicative_smul_eq_shift g)
  have hk := preimage_shift_zsmul_eq_of_preimage_shift_eq hinv (-Multiplicative.toAdd g)
  rw [smul_eq_mul, mul_one] at hk
  rw [hg, hk]

/-- **The two-sided Bernoulli shift is ergodic for its inverse** `x ↦ (n ↦ x (n - 1))`. -/
theorem ergodic_shift_neg_one_infinitePi_const (p : Measure A) [IsProbabilityMeasure p] :
    Ergodic (shift (A := A) (-1 : ℤ)) (Measure.infinitePi fun _ : ℤ ↦ p) :=
  (ergodic_shift_one_infinitePi_const p).shift_neg

open ProbabilityTheory unitInterval in
/-- `Bern(s)^{⊗ℤ}` has density `s`: each coordinate equals `true` with probability `s`. -/
theorem infinitePi_bernoulli_real_apply_eq_true (s : I) (x : ℤ) :
    (Measure.infinitePi fun _ : ℤ => Ber(true, false, s)).real {ε | ε x = true} = s := by
  rw [← preimage_ofPred_eq (p := (· = true)) (f := fun ε : ℤ → Bool => ε x),
    (measurePreserving_eval_infinitePi _ x).measureReal_preimage
      (MeasurableSet.of_discrete).nullMeasurableSet]
  simp

end MeasureTheory.Measure
