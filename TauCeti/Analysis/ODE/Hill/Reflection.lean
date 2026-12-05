/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.EvenFunction
public import Mathlib.Algebra.Ring.Periodic
public import TauCeti.Analysis.ODE.Hill
import TauCeti.Algebra.Ring.Periodic
import Mathlib.Analysis.Calculus.Deriv.Shift
import TauCeti.Analysis.Calculus.Deriv.Parity

/-!
# Reflection symmetry of solutions of Hill's equation

Let `Q : ℝ → ℝ` be continuous and symmetric about a point `c`, that is
`Q (c - x) = Q (c + x)`. Then `x ↦ w (c - x)` solves Hill's equation `w'' + (λ + Q) w = 0`
whenever `w` does, and by uniqueness of the Cauchy problem at `c` a solution is

* even about `c` (`w (c - x) = w (c + x)`) if and only if `w' (c) = 0`
  (`TauCeti.IsHillSolution.forall_sub_eq_add_iff`), and
* odd about `c` (`w (c - x) = -w (c + x)`) if and only if `w (c) = 0`
  (`TauCeti.IsHillSolution.forall_sub_eq_neg_add_iff`).

An even solution is `w(0) w_I` and an odd one is `w'(0) w_II`
(`TauCeti.IsHillSolution.eq_smul_hillWI_of_even`, `TauCeti.IsHillSolution.eq_smul_hillWII_of_odd`).
For a solution that is even or odd about `0` and a potential symmetric about `c`, symmetry about
`c` is the same as period or antiperiod `2c`; this gives the four periodicity criteria
`TauCeti.IsHillSolution.periodic_iff_of_even`, `TauCeti.IsHillSolution.antiperiodic_iff_of_even`,
`TauCeti.IsHillSolution.periodic_iff_of_odd` and `TauCeti.IsHillSolution.antiperiodic_iff_of_odd`.

When `Q` is even and `2c`-periodic, these combine into a description of the four separated
boundary problems on `[0, c]` (with conditions `w'(0) = 0` or `w(0) = 0` at the left end and
`w'(c) = 0` or `w(c) = 0` at the right end) as problems for solutions on `ℝ` of prescribed parity
and of period or antiperiod `2c` (`TauCeti.deriv_hillWI_eq_zero_iff`,
`TauCeti.hillWI_eq_zero_iff`, `TauCeti.deriv_hillWII_eq_zero_iff`,
`TauCeti.hillWII_eq_zero_iff`). For Lamé's equation, with `c` the quarter period `K`, these are
the four classes of Lamé functions of DLMF Table 29.3.2.

## References

* NIST *Digital Library of Mathematical Functions*, §29.3(i), Table 29.3.2,
  <https://dlmf.nist.gov/29.3>.
* E. T. Whittaker and G. N. Watson, *A Course of Modern Analysis*, §19.12 and §23.5.
-/

public section

namespace TauCeti

variable {Q : ℝ → ℝ} {lam : ℂ} {w : ℝ → ℂ} {c : ℝ}

section Reflection

/-- For a potential symmetric about `c`, a solution of Hill's equation is even about `c`,
`w (c - x) = w (c + x)` for all `x`, if and only if `w' (c) = 0`. -/
theorem IsHillSolution.forall_sub_eq_add_iff (hQ : Continuous Q)
    (hsymm : ∀ x, Q (c - x) = Q (c + x)) (hw : IsHillSolution Q lam w) :
    (∀ x, w (c - x) = w (c + x)) ↔ deriv w c = 0 := by
  constructor
  · intro h
    have hd := congrArg (fun f : ℝ → ℂ ↦ deriv f 0) (funext h)
    simp only [deriv_comp_const_sub, deriv_comp_const_add, sub_zero, add_zero] at hd
    exact self_eq_neg.1 hd.symm
  · intro h
    have hu : IsHillSolution (fun x ↦ Q (c + x)) lam (fun x ↦ w (c + x)) := by
      simpa only [add_comm _ c] using hw.comp_add c
    have hv : IsHillSolution (fun x ↦ Q (c + x)) lam (fun x ↦ w (c - x)) := by
      simpa only [hsymm] using hw.comp_const_sub c
    have hQc : Continuous fun x ↦ Q (c + x) := hQ.comp (continuous_const.add continuous_id)
    refine congrFun (hv.eq_of_eq_of_deriv_eq hQc hu (x₀ := 0)
      (by simp) ?_)
    simp [deriv_comp_const_sub, deriv_comp_const_add, h]

/-- For a potential symmetric about `c`, a solution of Hill's equation is odd about `c`,
`w (c - x) = -w (c + x)` for all `x`, if and only if `w (c) = 0`. -/
theorem IsHillSolution.forall_sub_eq_neg_add_iff (hQ : Continuous Q)
    (hsymm : ∀ x, Q (c - x) = Q (c + x)) (hw : IsHillSolution Q lam w) :
    (∀ x, w (c - x) = -w (c + x)) ↔ w c = 0 := by
  constructor
  · intro h
    exact self_eq_neg.1 (by simpa using h 0)
  · intro h
    have hu : IsHillSolution (fun x ↦ Q (c + x)) lam (-fun x ↦ w (c + x)) := by
      simpa only [add_comm _ c] using (hw.comp_add c).neg
    have hv : IsHillSolution (fun x ↦ Q (c + x)) lam (fun x ↦ w (c - x)) := by
      simpa only [hsymm] using hw.comp_const_sub c
    have hQc : Continuous fun x ↦ Q (c + x) := hQ.comp (continuous_const.add continuous_id)
    refine congrFun (hv.eq_of_eq_of_deriv_eq hQc hu (x₀ := 0)
      (by simp [h]) ?_)
    simp [deriv_comp_const_sub, deriv_comp_const_add]

/-- An even solution of Hill's equation is the multiple `w (0) • w_I` of the first basic
solution. -/
theorem IsHillSolution.eq_smul_hillWI_of_even (hQ : Continuous Q) (hw : IsHillSolution Q lam w)
    (heven : Function.Even w) : w = w 0 • hillWI Q lam := by
  funext x
  simpa [heven.deriv_zero] using hw.eq_add hQ x

/-- An odd solution of Hill's equation is the multiple `w' (0) • w_II` of the second basic
solution. -/
theorem IsHillSolution.eq_smul_hillWII_of_odd (hQ : Continuous Q) (hw : IsHillSolution Q lam w)
    (hodd : Function.Odd w) : w = deriv w 0 • hillWII Q lam := by
  funext x
  simpa [hodd.map_zero] using hw.eq_add hQ x

end Reflection

section Periodicity

/-- For a potential symmetric about `c`, an even solution of Hill's equation has period `2c` if
and only if `w' (c) = 0`. -/
theorem IsHillSolution.periodic_iff_of_even (hQ : Continuous Q)
    (hsymm : ∀ x, Q (c - x) = Q (c + x)) (hw : IsHillSolution Q lam w)
    (heven : Function.Even w) : Function.Periodic w (2 * c) ↔ deriv w c = 0 := by
  rw [← hw.forall_sub_eq_add_iff hQ hsymm]
  refine ⟨fun h x ↦ ?_, fun h x ↦ ?_⟩
  · rw [← heven, neg_sub, ← h (x - c)]
    congr 1
    ring
  · rw [show x + 2 * c = c + (x + c) by ring, ← h, show c - (x + c) = -x by ring, heven]

/-- For a potential symmetric about `c`, an even solution of Hill's equation has antiperiod `2c`
if and only if `w (c) = 0`. -/
theorem IsHillSolution.antiperiodic_iff_of_even (hQ : Continuous Q)
    (hsymm : ∀ x, Q (c - x) = Q (c + x)) (hw : IsHillSolution Q lam w)
    (heven : Function.Even w) : Function.Antiperiodic w (2 * c) ↔ w c = 0 := by
  rw [← hw.forall_sub_eq_neg_add_iff hQ hsymm]
  refine ⟨fun h x ↦ ?_, fun h x ↦ ?_⟩
  · rw [← heven, neg_sub, ← neg_eq_iff_eq_neg, ← h (x - c)]
    congr 1
    ring
  · rw [show x + 2 * c = c + (x + c) by ring, neg_eq_iff_eq_neg.1 (h _).symm,
      show c - (x + c) = -x by ring, heven]

/-- For a potential symmetric about `c`, an odd solution of Hill's equation has period `2c` if
and only if `w (c) = 0`. -/
theorem IsHillSolution.periodic_iff_of_odd (hQ : Continuous Q)
    (hsymm : ∀ x, Q (c - x) = Q (c + x)) (hw : IsHillSolution Q lam w)
    (hodd : Function.Odd w) : Function.Periodic w (2 * c) ↔ w c = 0 := by
  rw [← hw.forall_sub_eq_neg_add_iff hQ hsymm]
  refine ⟨fun h x ↦ ?_, fun h x ↦ ?_⟩
  · rw [← neg_neg (w (c - x)), ← hodd, neg_sub, ← h (x - c)]
    congr 2
    ring
  · rw [show x + 2 * c = c + (x + c) by ring, neg_eq_iff_eq_neg.1 (h _).symm,
      show c - (x + c) = -x by ring, hodd, neg_neg]

/-- For a potential symmetric about `c`, an odd solution of Hill's equation has antiperiod `2c`
if and only if `w' (c) = 0`. -/
theorem IsHillSolution.antiperiodic_iff_of_odd (hQ : Continuous Q)
    (hsymm : ∀ x, Q (c - x) = Q (c + x)) (hw : IsHillSolution Q lam w)
    (hodd : Function.Odd w) : Function.Antiperiodic w (2 * c) ↔ deriv w c = 0 := by
  rw [← hw.forall_sub_eq_add_iff hQ hsymm]
  refine ⟨fun h x ↦ ?_, fun h x ↦ ?_⟩
  · rw [← neg_neg (w (c - x)), ← hodd, neg_sub, ← h (x - c)]
    congr 1
    ring
  · rw [show x + 2 * c = c + (x + c) by ring, ← h, show c - (x + c) = -x by ring, hodd]

end Periodicity

section BoundaryProblems

variable (lam)

/-- **Even-even boundary problem.** For an even, `2c`-periodic potential, `w_I' (c) = 0` if and
only if Hill's equation has a nonzero even solution of period `2c`. -/
theorem deriv_hillWI_eq_zero_iff (hQ : Continuous Q) (heven : Function.Even Q)
    (hper : Function.Periodic Q (2 * c)) :
    deriv (hillWI Q lam) c = 0 ↔
      ∃ w, IsHillSolution Q lam w ∧ w ≠ 0 ∧ Function.Even w ∧ Function.Periodic w (2 * c) := by
  have hsymm := hper.sub_eq_add_of_even heven
  have hI := isHillSolution_hillWI Q lam
  have hIeven : Function.Even (hillWI Q lam) := hillWI_neg hQ heven.eq lam
  refine ⟨fun h ↦ ⟨_, hI, fun h0 ↦ ?_, hIeven, (hI.periodic_iff_of_even hQ hsymm hIeven).2 h⟩, ?_⟩
  · simpa [hillWI_zero hQ] using congrFun h0 0
  rintro ⟨w, hw, hw0, hweven, hwper⟩
  have hd := (hw.periodic_iff_of_even hQ hsymm hweven).1 hwper
  have heq := hw.eq_smul_hillWI_of_even hQ hweven
  rw [heq, deriv_const_smul _ (hI.differentiable c)] at hd
  exact (smul_eq_zero.1 hd).resolve_left fun h ↦ hw0 (by rw [heq, h, zero_smul])

/-- **Even-odd boundary problem.** For an even, `2c`-periodic potential, `w_I (c) = 0` if and only
if Hill's equation has a nonzero even solution of antiperiod `2c`. -/
theorem hillWI_eq_zero_iff (hQ : Continuous Q) (heven : Function.Even Q)
    (hper : Function.Periodic Q (2 * c)) :
    hillWI Q lam c = 0 ↔
      ∃ w, IsHillSolution Q lam w ∧ w ≠ 0 ∧ Function.Even w ∧ Function.Antiperiodic w (2 * c) := by
  have hsymm := hper.sub_eq_add_of_even heven
  have hI := isHillSolution_hillWI Q lam
  have hIeven : Function.Even (hillWI Q lam) := hillWI_neg hQ heven.eq lam
  refine ⟨fun h ↦ ⟨_, hI, fun h0 ↦ ?_, hIeven, (hI.antiperiodic_iff_of_even hQ hsymm hIeven).2 h⟩,
    ?_⟩
  · simpa [hillWI_zero hQ] using congrFun h0 0
  rintro ⟨w, hw, hw0, hweven, hwper⟩
  have hd := (hw.antiperiodic_iff_of_even hQ hsymm hweven).1 hwper
  have heq := hw.eq_smul_hillWI_of_even hQ hweven
  rw [heq, Pi.smul_apply] at hd
  exact (smul_eq_zero.1 hd).resolve_left fun h ↦ hw0 (by rw [heq, h, zero_smul])

/-- **Odd-even boundary problem.** For an even, `2c`-periodic potential, `w_II' (c) = 0` if and
only if Hill's equation has a nonzero odd solution of antiperiod `2c`. -/
theorem deriv_hillWII_eq_zero_iff (hQ : Continuous Q) (heven : Function.Even Q)
    (hper : Function.Periodic Q (2 * c)) :
    deriv (hillWII Q lam) c = 0 ↔
      ∃ w, IsHillSolution Q lam w ∧ w ≠ 0 ∧ Function.Odd w ∧ Function.Antiperiodic w (2 * c) := by
  have hsymm := hper.sub_eq_add_of_even heven
  have hII := isHillSolution_hillWII Q lam
  have hIIodd : Function.Odd (hillWII Q lam) := hillWII_neg hQ heven.eq lam
  refine ⟨fun h ↦ ⟨_, hII, fun h0 ↦ ?_, hIIodd, (hII.antiperiodic_iff_of_odd hQ hsymm hIIodd).2 h⟩,
    ?_⟩
  · simpa [h0] using deriv_hillWII_zero hQ lam
  rintro ⟨w, hw, hw0, hwodd, hwper⟩
  have hd := (hw.antiperiodic_iff_of_odd hQ hsymm hwodd).1 hwper
  have heq := hw.eq_smul_hillWII_of_odd hQ hwodd
  rw [heq, deriv_const_smul _ (hII.differentiable c)] at hd
  exact (smul_eq_zero.1 hd).resolve_left fun h ↦ hw0 (by rw [heq, h, zero_smul])

/-- **Odd-odd boundary problem.** For an even, `2c`-periodic potential, `w_II (c) = 0` if and only
if Hill's equation has a nonzero odd solution of period `2c`. -/
theorem hillWII_eq_zero_iff (hQ : Continuous Q) (heven : Function.Even Q)
    (hper : Function.Periodic Q (2 * c)) :
    hillWII Q lam c = 0 ↔
      ∃ w, IsHillSolution Q lam w ∧ w ≠ 0 ∧ Function.Odd w ∧ Function.Periodic w (2 * c) := by
  have hsymm := hper.sub_eq_add_of_even heven
  have hII := isHillSolution_hillWII Q lam
  have hIIodd : Function.Odd (hillWII Q lam) := hillWII_neg hQ heven.eq lam
  refine ⟨fun h ↦ ⟨_, hII, fun h0 ↦ ?_, hIIodd, (hII.periodic_iff_of_odd hQ hsymm hIIodd).2 h⟩, ?_⟩
  · simpa [h0] using deriv_hillWII_zero hQ lam
  rintro ⟨w, hw, hw0, hwodd, hwper⟩
  have hd := (hw.periodic_iff_of_odd hQ hsymm hwodd).1 hwper
  have heq := hw.eq_smul_hillWII_of_odd hQ hwodd
  rw [heq, Pi.smul_apply] at hd
  exact (smul_eq_zero.1 hd).resolve_left fun h ↦ hw0 (by rw [heq, h, zero_smul])

end BoundaryProblems

end TauCeti
