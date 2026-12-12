/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.Data.Finsupp.SMul
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Basic.Real.Basic
public import TauCeti.GroupTheory.NoncommPiCoprod
import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring
import TauCeti.Algebra.BigOperators.Pi

/-!
# Difference quotients and summation by parts on the integer lattice

The grid pairing sums over the support of the first argument. The second argument is
an arbitrary lattice function. A translation of a finitely supported state is an
additive equivalence, and reindexing this pairing gives the signed adjoint rules. Shifts
compose additively and commute with the forward and backward difference quotients, and these
quotients commute with each other in any two directions; the backward quotient is the forward
one after the opposite shift, and the centered quotient is their average. For a multi-index
`α : Fin n → ℕ`, `fwdQuotPow h α` is the iterated forward quotient `D₊^α = ∏ᵢ D₊ᵢ^{αᵢ}` in the
coordinate directions, a linear endomorphism of states with `D₊^{α + β} = D₊^α D₊^β`
(`fwdQuotPow_add`) that commutes with shifts and with forward, backward and centered quotients
(`shift_fwdQuotPow`, `fwdQuot_fwdQuotPow`, `bwdQuot_fwdQuotPow`, `ctrQuot_fwdQuotPow`). The
same iterated quotient `fwdQuotFunPow h α` acts on arbitrary lattice functions with values in a
real vector space, such as lattice matrix fields, and agrees with `fwdQuotPow h α` on states
(`coe_fwdQuotPow`). Both `fwdQuotPow` and `fwdQuotFunPow` are the monomial
`TauCeti.multiIndexPow` in the commuting coordinate quotients (`fwdQuotPow_def`,
`fwdQuotFunPow_def`).

If a state vanishes outside the box `|jᵢ| ≤ J`, its shift by `d` and its forward and backward
difference quotients in direction `d` vanish outside the box `|jᵢ| ≤ J + |dᵢ|`. The shift by `d`
is supported on the translate of the support by `-d` (`support_shift`), so the forward and
backward quotients are supported on the support and its translate by `-d`, respectively `d`
(`support_fwdQuot_subset`, `support_bwdQuot_subset`). The centered quotient is supported on
the union of the two translates (`support_ctrQuot_subset`), so the same enlarged box bounds
its support (`abs_le_of_mem_support_ctrQuot`). Iterating, `D₊^α v` vanishes outside the box
`|jᵢ| ≤ J + |α|` (`abs_le_of_mem_support_fwdQuotPow`). The box `|jᵢ| ≤ J` is the finite set
`latticeBox n J` of `(2J + 1)ⁿ` lattice indices (`mem_latticeBox`, `card_latticeBox`). A lattice
matrix field `a` acts pointwise on states (`fieldMulVec a v`), and the matrix Leibniz rule
`D₊(a v) = (τ a) (D₊ v) + (D₊ a) v` holds (`fwdQuot_fieldMulVec`), where
`D₊ a = h⁻¹ • fwdDiff d a` and `τ a` is the translate of `a`.

This develops the lattice pairing and summation by parts from Kim Morrison's
[earlier formalization](https://git.taucetiproject.org/TauCetiProject/TauCeti/pulls/8009).
See P. D. Lax, *Hyperbolic Partial Differential Equations*, 2006, §8 for the grid
difference scheme.
-/

public section

open Matrix

namespace TauCeti.SymmetricHyperbolic.LatticeGrid

variable {n N : ℕ}

/-- A finitely supported state on the integer lattice with `N` real components. -/
abbrev State (n N : ℕ) := (Fin n → ℤ) →₀ (Fin N → ℝ)

/-- Translation of a lattice function by `d` in its argument. -/
def translate {E : Type*} (d : Fin n → ℤ) (w : (Fin n → ℤ) → E) :
    (Fin n → ℤ) → E := fun j ↦ w (j + d)

/-- Evaluating a translated lattice function translates its argument. -/
@[simp] theorem translate_apply {E : Type*} (d j : Fin n → ℤ) (w : (Fin n → ℤ) → E) :
    translate d w j = w (j + d) := (rfl)

/-- The shift whose value at `j` is the original state at `j + d`. -/
noncomputable def shift (d : Fin n → ℤ) : State n N ≃+ State n N :=
  Finsupp.domCongr (Equiv.subRight d)

/-- Evaluating a shifted state translates its argument. -/
@[simp] theorem shift_apply (d j : Fin n → ℤ) (v : State n N) :
    shift d v j = v (j + d) := by
  simp [shift, Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply]

/-- The underlying function of the shifted state is the ordinary translation. -/
theorem coe_shift (d : Fin n → ℤ) (v : State n N) :
    (shift d v : (Fin n → ℤ) → Fin N → ℝ) = translate d v :=
  funext fun j ↦ shift_apply d j v

/-- The shift by zero is the identity. -/
@[simp] theorem shift_zero (v : State n N) : shift 0 v = v := by
  ext j
  simp

/-- Composing shifts adds the translations. -/
@[simp] theorem shift_shift (d d' : Fin n → ℤ) (v : State n N) :
    shift d (shift d' v) = shift (d + d') v := by
  ext j
  simp [add_assoc]

/-- Shifts commute. -/
theorem shift_comm (d d' : Fin n → ℤ) (v : State n N) :
    shift d (shift d' v) = shift d' (shift d v) := by
  rw [shift_shift, shift_shift, add_comm]

/-- Applying a shift and its inverse recovers the original state. -/
theorem shift_neg_shift (d : Fin n → ℤ) (v : State n N) :
    shift (-d) (shift d v) = v := by
  simp

/-- Applying an inverse shift and then the shift recovers the original state. -/
theorem shift_shift_neg (d : Fin n → ℤ) (v : State n N) :
    shift d (shift (-d) v) = v := by
  simp

/-- The inverse of a shift is the shift in the opposite direction. -/
@[simp] theorem shift_symm (d : Fin n → ℤ) : (shift d).symm = shift (N := N) (-d) :=
  AddEquiv.ext fun v ↦ (AddEquiv.symm_apply_eq _).2 (shift_shift_neg d v).symm

/-- The plain-function forward quotient is the mesh-scaled Mathlib forward difference. -/
noncomputable def fwdQuotFun {M : Type*} [AddCommGroup M] [Module ℝ M] (h : ℝ) (d : Fin n → ℤ)
    (w : (Fin n → ℤ) → M) : (Fin n → ℤ) → M :=
  h⁻¹ • fwdDiff d w

/-- The backward quotient on plain lattice functions compares a point with its predecessor. -/
noncomputable def bwdQuotFun (h : ℝ) (d : Fin n → ℤ)
    (w : (Fin n → ℤ) → Fin N → ℝ) : (Fin n → ℤ) → Fin N → ℝ :=
  h⁻¹ • (w - translate (-d) w)

/-- The centered quotient on plain lattice functions uses the two opposite translations. -/
noncomputable def ctrQuotFun (h : ℝ) (d : Fin n → ℤ)
    (w : (Fin n → ℤ) → Fin N → ℝ) : (Fin n → ℤ) → Fin N → ℝ :=
  (2 * h)⁻¹ • (translate d w - translate (-d) w)

/-- Evaluation of the plain-function forward quotient. -/
@[simp] theorem fwdQuotFun_apply {M : Type*} [AddCommGroup M] [Module ℝ M] (h : ℝ)
    (d j : Fin n → ℤ) (w : (Fin n → ℤ) → M) :
    fwdQuotFun h d w j = h⁻¹ • (w (j + d) - w j) := by
  simp [fwdQuotFun, fwdDiff]

/-- Evaluation of the plain-function backward quotient. -/
@[simp] theorem bwdQuotFun_apply (h : ℝ) (d j : Fin n → ℤ) (w : (Fin n → ℤ) → Fin N → ℝ) :
    bwdQuotFun h d w j = h⁻¹ • (w j - w (j - d)) := by
  simp [bwdQuotFun, sub_eq_add_neg]

/-- Evaluation of the plain-function centered quotient. -/
@[simp] theorem ctrQuotFun_apply (h : ℝ) (d j : Fin n → ℤ) (w : (Fin n → ℤ) → Fin N → ℝ) :
    ctrQuotFun h d w j = (2 * h)⁻¹ • (w (j + d) - w (j - d)) := by
  simp [ctrQuotFun, sub_eq_add_neg]

/-- The forward quotient is the scaled difference between the translated and original function. -/
theorem fwdQuotFun_eq_translate {M : Type*} [AddCommGroup M] [Module ℝ M] (h : ℝ)
    (d : Fin n → ℤ) (w : (Fin n → ℤ) → M) :
    fwdQuotFun h d w = h⁻¹ • (translate d w - w) := by
  funext j
  simp

/-- Forward difference quotient preserving finite support. -/
noncomputable def fwdQuot (h : ℝ) (d : Fin n → ℤ) (v : State n N) : State n N :=
  h⁻¹ • (shift d v - v)

/-- Backward difference quotient preserving finite support. -/
noncomputable def bwdQuot (h : ℝ) (d : Fin n → ℤ) (v : State n N) : State n N :=
  h⁻¹ • (v - shift (-d) v)

/-- Centered difference quotient preserving finite support. -/
noncomputable def ctrQuot (h : ℝ) (d : Fin n → ℤ) (v : State n N) : State n N :=
  (2 * h)⁻¹ • (shift d v - shift (-d) v)

/-- Evaluation of the forward difference quotient. -/
@[simp] theorem fwdQuot_apply (h : ℝ) (d j : Fin n → ℤ) (v : State n N) :
    fwdQuot h d v j = h⁻¹ • (v (j + d) - v j) := by
  simp [fwdQuot]

/-- The mesh times the forward difference quotient is the forward difference. -/
theorem smul_fwdQuot_apply {h : ℝ} (hh : h ≠ 0) (d j : Fin n → ℤ) (v : State n N) :
    h • fwdQuot h d v j = v (j + d) - v j := by
  simp [smul_smul, hh]

/-- Evaluation of the backward difference quotient. -/
@[simp] theorem bwdQuot_apply (h : ℝ) (d j : Fin n → ℤ) (v : State n N) :
    bwdQuot h d v j = h⁻¹ • (v j - v (j - d)) := by
  simp [bwdQuot, sub_eq_add_neg]

/-- Evaluation of the centered difference quotient. -/
@[simp] theorem ctrQuot_apply (h : ℝ) (d j : Fin n → ℤ) (v : State n N) :
    ctrQuot h d v j = (2 * h)⁻¹ • (v (j + d) - v (j - d)) := by
  simp [ctrQuot, sub_eq_add_neg]

/-- The forward quotient on finitely supported states agrees with the plain-function quotient. -/
theorem coe_fwdQuot (h : ℝ) (d : Fin n → ℤ) (v : State n N) :
    (fwdQuot h d v : (Fin n → ℤ) → Fin N → ℝ) = fwdQuotFun h d v := by
  ext j : 1
  simp

/-- The backward quotient on finitely supported states agrees with the plain-function quotient. -/
theorem coe_bwdQuot (h : ℝ) (d : Fin n → ℤ) (v : State n N) :
    (bwdQuot h d v : (Fin n → ℤ) → Fin N → ℝ) = bwdQuotFun h d v := by
  ext j : 1
  simp

/-- The centered quotient on finitely supported states agrees with the plain-function quotient. -/
theorem coe_ctrQuot (h : ℝ) (d : Fin n → ℤ) (v : State n N) :
    (ctrQuot h d v : (Fin n → ℤ) → Fin N → ℝ) = ctrQuotFun h d v := by
  ext j : 1
  simp

/-- The forward difference quotient as a scaled difference of states. -/
theorem fwdQuot_eq_smul_sub (h : ℝ) (d : Fin n → ℤ) (v : State n N) :
    fwdQuot h d v = h⁻¹ • (shift d v - v) := by
  ext j : 1
  simp

/-- The backward difference quotient as a scaled difference of states. -/
theorem bwdQuot_eq_smul_sub (h : ℝ) (d : Fin n → ℤ) (v : State n N) :
    bwdQuot h d v = h⁻¹ • (v - shift (-d) v) := by
  ext j : 1
  simp [sub_eq_add_neg]

/-- The centered difference quotient as a scaled difference of states. -/
theorem ctrQuot_eq_smul_sub (h : ℝ) (d : Fin n → ℤ) (v : State n N) :
    ctrQuot h d v = (2 * h)⁻¹ • (shift d v - shift (-d) v) := by
  ext j : 1
  simp [sub_eq_add_neg]

/-- Shifts commute with forward difference quotients. -/
theorem shift_fwdQuot (h : ℝ) (d d' : Fin n → ℤ) (v : State n N) :
    shift d (fwdQuot h d' v) = fwdQuot h d' (shift d v) := by
  ext j
  simp [add_right_comm j d d']

/-- Forward difference quotients in two directions commute. -/
theorem fwdQuot_comm (h : ℝ) (d d' : Fin n → ℤ) (v : State n N) :
    fwdQuot h d (fwdQuot h d' v) = fwdQuot h d' (fwdQuot h d v) := by
  ext j : 1
  simp only [fwdQuot_apply, add_right_comm j d d']
  module

/-- The backward difference quotient is the forward one after the opposite shift:
`D₋ = D₊ τ⁻¹`. -/
theorem bwdQuot_eq_fwdQuot_shift_neg (h : ℝ) (d : Fin n → ℤ) (v : State n N) :
    bwdQuot h d v = fwdQuot h d (shift (-d) v) := by
  ext j
  simp [sub_eq_add_neg, add_assoc]

/-- The centered difference quotient is the average of the forward and backward ones. -/
theorem ctrQuot_eq_smul_add (h : ℝ) (d : Fin n → ℤ) (v : State n N) :
    ctrQuot h d v = (1 / 2 : ℝ) • (fwdQuot h d v + bwdQuot h d v) := by
  ext j : 1
  simp only [ctrQuot_apply, Finsupp.smul_apply, Finsupp.add_apply, fwdQuot_apply, bwdQuot_apply,
    mul_inv]
  module

/-- Shifts commute with backward difference quotients. -/
theorem shift_bwdQuot (h : ℝ) (d d' : Fin n → ℤ) (v : State n N) :
    shift d (bwdQuot h d' v) = bwdQuot h d' (shift d v) := by
  rw [bwdQuot_eq_fwdQuot_shift_neg, bwdQuot_eq_fwdQuot_shift_neg, shift_fwdQuot, shift_comm]

/-- Backward difference quotients in two directions commute. -/
theorem bwdQuot_comm (h : ℝ) (d d' : Fin n → ℤ) (v : State n N) :
    bwdQuot h d (bwdQuot h d' v) = bwdQuot h d' (bwdQuot h d v) := by
  ext j : 1
  simp only [bwdQuot_apply, sub_right_comm j d d']
  module

/-- Forward and backward difference quotients commute: `D₊ D₋ = D₋ D₊`. -/
theorem fwdQuot_bwdQuot_comm (h : ℝ) (d d' : Fin n → ℤ) (v : State n N) :
    fwdQuot h d (bwdQuot h d' v) = bwdQuot h d' (fwdQuot h d v) := by
  ext j : 1
  simp only [fwdQuot_apply, bwdQuot_apply, add_sub_right_comm j d d']
  module

/-! ### Iterated forward difference quotients -/

/-- The shift by `d` as a linear endomorphism of states. -/
noncomputable def shiftₗ (d : Fin n → ℤ) : Module.End ℝ (State n N) :=
  (Finsupp.domLCongr (Equiv.subRight d)).toLinearMap

/-- Applying `shiftₗ` is shifting. -/
@[simp] theorem shiftₗ_apply (d : Fin n → ℤ) (v : State n N) : shiftₗ d v = shift d v := by
  rw [shiftₗ, LinearEquiv.coe_toLinearMap, Finsupp.domLCongr_apply, shift, Finsupp.domCongr_apply]

/-- The forward difference quotient in direction `d` as a linear endomorphism of states. -/
noncomputable def fwdQuotₗ (h : ℝ) (d : Fin n → ℤ) : Module.End ℝ (State n N) where
  toFun := fwdQuot h d
  map_add' v w := by
    ext j : 1
    simp only [fwdQuot_apply, Finsupp.add_apply]
    module
  map_smul' c v := by
    ext j : 1
    simp only [fwdQuot_apply, Finsupp.smul_apply, RingHom.id_apply]
    module

/-- Applying `fwdQuotₗ` is taking the forward difference quotient. -/
@[simp] theorem fwdQuotₗ_apply (h : ℝ) (d : Fin n → ℤ) (v : State n N) :
    fwdQuotₗ h d v = fwdQuot h d v := by
  rw [fwdQuotₗ, LinearMap.coe_mk, AddHom.coe_mk]

/-- Forward difference quotients in two directions commute as endomorphisms. -/
theorem commute_fwdQuotₗ (h : ℝ) (d d' : Fin n → ℤ) :
    Commute (fwdQuotₗ (N := N) h d) (fwdQuotₗ h d') :=
  LinearMap.ext fun v ↦ by simp [mul_apply_eq_comp, fwdQuot_comm]

/-- Shifts commute with forward difference quotients as endomorphisms. -/
theorem commute_shiftₗ_fwdQuotₗ (h : ℝ) (d d' : Fin n → ℤ) :
    Commute (shiftₗ (N := N) d) (fwdQuotₗ h d') :=
  LinearMap.ext fun v ↦ by simp [mul_apply_eq_comp, shift_fwdQuot]

/-- The iterated forward difference quotient `D₊^α = ∏ᵢ D₊ᵢ^{αᵢ}` for a multi-index `α`, where
`D₊ᵢ = fwdQuot h (Pi.single i 1)` is the forward quotient in the `i`th coordinate direction, as a
linear endomorphism of states. -/
noncomputable def fwdQuotPow (h : ℝ) (α : Fin n → ℕ) : Module.End ℝ (State n N) :=
  multiIndexPow (fun i ↦ fwdQuotₗ h (Pi.single i 1)) (fun _ _ ↦ commute_fwdQuotₗ h _ _) α

/-- The iterated quotient is the monomial in the coordinate forward quotients `D₊ᵢ`. -/
theorem fwdQuotPow_def (h : ℝ) (α : Fin n → ℕ) :
    fwdQuotPow (N := N) h α =
      multiIndexPow (fun i ↦ fwdQuotₗ h (Pi.single i 1)) (fun _ _ ↦ commute_fwdQuotₗ h _ _) α :=
  (rfl)

/-- The iterated quotient of order zero is the identity. -/
@[simp] theorem fwdQuotPow_zero (h : ℝ) : fwdQuotPow (N := N) (n := n) h 0 = 1 := by
  rw [fwdQuotPow_def, multiIndexPow_zero]

/-- The iterated quotient of order zero fixes every state. -/
theorem fwdQuotPow_zero_apply (h : ℝ) (v : State n N) : fwdQuotPow h 0 v = v := by
  rw [fwdQuotPow_zero, one_apply_eq_self]

/-- Iterated quotients compose by adding multi-indices: `D₊^{α + β} = D₊^α D₊^β`. -/
theorem fwdQuotPow_add (h : ℝ) (α β : Fin n → ℕ) :
    fwdQuotPow (N := N) h (α + β) = fwdQuotPow h α * fwdQuotPow h β := by
  rw [fwdQuotPow_def, fwdQuotPow_def, fwdQuotPow_def, multiIndexPow_add]

/-- Pointwise form of `fwdQuotPow_add`: `D₊^{α + β} v = D₊^α (D₊^β v)`. -/
theorem fwdQuotPow_add_apply (h : ℝ) (α β : Fin n → ℕ) (v : State n N) :
    fwdQuotPow h (α + β) v = fwdQuotPow h α (fwdQuotPow h β v) := by
  rw [fwdQuotPow_add, mul_apply_eq_comp]

/-- Iterated forward quotients of any two orders commute. -/
theorem commute_fwdQuotPow (h : ℝ) (α β : Fin n → ℕ) :
    Commute (fwdQuotPow (N := N) h α) (fwdQuotPow h β) := by
  rw [Commute, SemiconjBy, ← fwdQuotPow_add, ← fwdQuotPow_add, add_comm]

/-- The iterated quotient for the unit multi-index at `i` is the forward quotient `D₊ᵢ`. -/
@[simp] theorem fwdQuotPow_single (h : ℝ) (i : Fin n) :
    fwdQuotPow (N := N) h (Pi.single i 1) = fwdQuotₗ h (Pi.single i 1) := by
  rw [fwdQuotPow_def, multiIndexPow_single, pow_one]

/-- Pointwise form of `fwdQuotPow_single`: `D₊^{eᵢ} v = D₊ᵢ v`. -/
theorem fwdQuotPow_single_apply (h : ℝ) (i : Fin n) (v : State n N) :
    fwdQuotPow h (Pi.single i 1) v = fwdQuot h (Pi.single i 1) v := by
  rw [fwdQuotPow_single, fwdQuotₗ_apply]

/-- Adding the unit multi-index at `i` applies one more forward quotient in direction `i`. -/
theorem fwdQuotPow_add_single (h : ℝ) (α : Fin n → ℕ) (i : Fin n) (v : State n N) :
    fwdQuotPow h (α + Pi.single i 1) v = fwdQuot h (Pi.single i 1) (fwdQuotPow h α v) := by
  rw [add_comm, fwdQuotPow_add_apply, fwdQuotPow_single_apply]

/-- Shifts commute with iterated forward difference quotients as endomorphisms. -/
theorem commute_shiftₗ_fwdQuotPow (d : Fin n → ℤ) (h : ℝ) (α : Fin n → ℕ) :
    Commute (shiftₗ (N := N) d) (fwdQuotPow h α) := by
  rw [fwdQuotPow_def]
  exact multiIndexPow_commute _ _ (fun _ ↦ commute_shiftₗ_fwdQuotₗ h d _) α

/-- Shifts commute with iterated forward difference quotients. -/
theorem shift_fwdQuotPow (h : ℝ) (d : Fin n → ℤ) (α : Fin n → ℕ) (v : State n N) :
    shift d (fwdQuotPow h α v) = fwdQuotPow h α (shift d v) := by
  simpa [mul_apply_eq_comp] using LinearMap.congr_fun (commute_shiftₗ_fwdQuotPow d h α) v

/-- A forward difference quotient commutes with iterated forward quotients as endomorphisms. -/
theorem commute_fwdQuotₗ_fwdQuotPow (h : ℝ) (d : Fin n → ℤ) (α : Fin n → ℕ) :
    Commute (fwdQuotₗ (N := N) h d) (fwdQuotPow h α) := by
  rw [fwdQuotPow_def]
  exact multiIndexPow_commute _ _ (fun _ ↦ commute_fwdQuotₗ h d _) α

/-- Forward difference quotients commute with iterated forward quotients. -/
theorem fwdQuot_fwdQuotPow (h : ℝ) (d : Fin n → ℤ) (α : Fin n → ℕ) (v : State n N) :
    fwdQuot h d (fwdQuotPow h α v) = fwdQuotPow h α (fwdQuot h d v) := by
  simpa [mul_apply_eq_comp] using LinearMap.congr_fun (commute_fwdQuotₗ_fwdQuotPow h d α) v

/-- Backward difference quotients commute with iterated forward quotients. -/
theorem bwdQuot_fwdQuotPow (h : ℝ) (d : Fin n → ℤ) (α : Fin n → ℕ) (v : State n N) :
    bwdQuot h d (fwdQuotPow h α v) = fwdQuotPow h α (bwdQuot h d v) := by
  rw [bwdQuot_eq_fwdQuot_shift_neg, bwdQuot_eq_fwdQuot_shift_neg, shift_fwdQuotPow,
    fwdQuot_fwdQuotPow]

/-- Centred difference quotients commute with iterated forward quotients. -/
theorem ctrQuot_fwdQuotPow (h : ℝ) (d : Fin n → ℤ) (α : Fin n → ℕ) (v : State n N) :
    ctrQuot h d (fwdQuotPow h α v) = fwdQuotPow h α (ctrQuot h d v) := by
  rw [ctrQuot_eq_smul_sub, ctrQuot_eq_smul_sub, map_smul, map_sub, shift_fwdQuotPow,
    shift_fwdQuotPow]

section FunPow

variable {M : Type*} [AddCommGroup M] [Module ℝ M]

/-- The forward difference quotient `fwdQuotFun h d` of lattice functions with values in a real
vector space, as a linear endomorphism. -/
noncomputable def fwdQuotFunₗ (h : ℝ) (d : Fin n → ℤ) : Module.End ℝ ((Fin n → ℤ) → M) where
  toFun := fwdQuotFun h d
  map_add' v w := by
    ext j
    simp only [fwdQuotFun_apply, Pi.add_apply]
    module
  map_smul' c w := by
    ext j
    simp only [fwdQuotFun_apply, Pi.smul_apply, RingHom.id_apply]
    module

/-- Applying `fwdQuotFunₗ` is taking the forward difference quotient. -/
@[simp] theorem fwdQuotFunₗ_apply (h : ℝ) (d : Fin n → ℤ) (w : (Fin n → ℤ) → M) :
    fwdQuotFunₗ h d w = fwdQuotFun h d w :=
  (rfl)

/-- Forward difference quotients of lattice functions in two directions commute. -/
theorem commute_fwdQuotFunₗ (h : ℝ) (d d' : Fin n → ℤ) :
    Commute (fwdQuotFunₗ (M := M) h d) (fwdQuotFunₗ h d') := by
  refine LinearMap.ext fun w ↦ funext fun j ↦ ?_
  simp only [mul_apply_eq_comp, fwdQuotFunₗ_apply, fwdQuotFun_apply, add_right_comm j d d']
  module

/-- The iterated forward difference quotient `D₊^α = ∏ᵢ D₊ᵢ^{αᵢ}` of lattice functions with values
in a real vector space, for a multi-index `α`, where `D₊ᵢ = fwdQuotFunₗ h (Pi.single i 1)`. -/
noncomputable def fwdQuotFunPow (h : ℝ) (α : Fin n → ℕ) : Module.End ℝ ((Fin n → ℤ) → M) :=
  multiIndexPow (fun i ↦ fwdQuotFunₗ h (Pi.single i 1)) (fun _ _ ↦ commute_fwdQuotFunₗ h _ _) α

/-- The iterated quotient of lattice functions is the monomial in the coordinate forward quotients
`D₊ᵢ`. -/
theorem fwdQuotFunPow_def (h : ℝ) (α : Fin n → ℕ) :
    fwdQuotFunPow (M := M) h α =
      multiIndexPow (fun i ↦ fwdQuotFunₗ h (Pi.single i 1))
        (fun _ _ ↦ commute_fwdQuotFunₗ h _ _) α :=
  (rfl)

/-- The iterated quotient of order zero is the identity. -/
@[simp] theorem fwdQuotFunPow_zero (h : ℝ) : fwdQuotFunPow (M := M) (n := n) h 0 = 1 := by
  rw [fwdQuotFunPow_def, multiIndexPow_zero]

/-- Iterated quotients of lattice functions compose by adding multi-indices. -/
theorem fwdQuotFunPow_add (h : ℝ) (α β : Fin n → ℕ) :
    fwdQuotFunPow (M := M) h (α + β) = fwdQuotFunPow h α * fwdQuotFunPow h β := by
  rw [fwdQuotFunPow_def, fwdQuotFunPow_def, fwdQuotFunPow_def, multiIndexPow_add]

/-- The iterated quotient for the unit multi-index at `i` is the forward quotient `D₊ᵢ`. -/
@[simp] theorem fwdQuotFunPow_single (h : ℝ) (i : Fin n) :
    fwdQuotFunPow (M := M) h (Pi.single i 1) = fwdQuotFunₗ h (Pi.single i 1) := by
  rw [fwdQuotFunPow_def, multiIndexPow_single, pow_one]

/-- Adding the unit multi-index at `i` applies one more forward quotient in direction `i`. -/
theorem fwdQuotFunPow_add_single (h : ℝ) (α : Fin n → ℕ) (i : Fin n) (w : (Fin n → ℤ) → M) :
    fwdQuotFunPow h (α + Pi.single i 1) w = fwdQuotFun h (Pi.single i 1) (fwdQuotFunPow h α w) := by
  rw [add_comm, fwdQuotFunPow_add, mul_apply_eq_comp, fwdQuotFunPow_single, fwdQuotFunₗ_apply]

/-- The iterated quotient of a constant lattice function vanishes in every positive order. -/
@[simp] theorem fwdQuotFunPow_const_of_ne_zero (h : ℝ) {α : Fin n → ℕ} (hα : α ≠ 0) (c : M) :
    fwdQuotFunPow h α (fun _ : Fin n → ℤ ↦ c) = 0 := by
  classical
  induction α using multiIndex_induction_add_single with
  | zero => exact absurd rfl hα
  | add_single α i ih =>
    rw [fwdQuotFunPow_add_single]
    by_cases h0 : α = 0
    · subst h0
      funext j
      simp
    · rw [ih h0]
      funext j
      simp

/-- Iterated forward difference quotients commute with a linear map applied pointwise. -/
theorem fwdQuotFunPow_linearMap_comp {M' : Type*} [AddCommGroup M'] [Module ℝ M']
    (L : M →ₗ[ℝ] M') (h : ℝ) (α : Fin n → ℕ) (w : (Fin n → ℤ) → M) :
    fwdQuotFunPow h α (L ∘ w) = L ∘ fwdQuotFunPow h α w := by
  classical
  induction α using multiIndex_induction_add_single with
  | zero => simp
  | add_single α i ih =>
    rw [fwdQuotFunPow_add_single, fwdQuotFunPow_add_single, ih]
    funext j
    simp

end FunPow

/-- An entry of an iterated forward difference quotient of a matrix-valued lattice function is the
difference quotient of that entry. -/
@[simp] theorem fwdQuotFunPow_apply_apply {m o : Type*} (h : ℝ) (α : Fin n → ℕ)
    (a : (Fin n → ℤ) → Matrix m o ℝ) (j : Fin n → ℤ) (p : m) (q : o) :
    fwdQuotFunPow h α a j p q = fwdQuotFunPow h α (fun j ↦ a j p q) j :=
  (congrFun (fwdQuotFunPow_linearMap_comp (Matrix.entryLinearMap ℝ ℝ p q) h α a) j).symm

/-- The iterated quotient of a finitely supported state agrees with that of its underlying lattice
function. -/
theorem coe_fwdQuotPow (h : ℝ) (α : Fin n → ℕ) (v : State n N) :
    (fwdQuotPow h α v : (Fin n → ℤ) → Fin N → ℝ) = fwdQuotFunPow h α v := by
  induction α using multiIndex_induction_add_single with
  | zero => simp
  | add_single α i ih =>
    rw [fwdQuotPow_add_single, fwdQuotFunPow_add_single, ← ih]
    ext j : 1
    simp

/-! ### Supports -/

/-- The support of the shift of `v` by `d` is the translate of the support of `v` by `-d`. -/
theorem support_shift (d : Fin n → ℤ) (v : State n N) :
    (shift d v).support = v.support.image (· - d) := by
  ext j
  simp only [Finsupp.mem_support_iff, shift_apply, Finset.mem_image]
  refine ⟨fun hj ↦ ⟨j + d, hj, add_sub_cancel_right j d⟩, ?_⟩
  rintro ⟨k, hk, rfl⟩
  rwa [sub_add_cancel]

/-- If `v` vanishes outside the box `|jᵢ| ≤ J`, its shift by `d` vanishes outside the box
`|jᵢ| ≤ J + |dᵢ|`. -/
theorem abs_le_of_mem_support_shift {J : ℤ} {v : State n N}
    (hv : ∀ j ∈ v.support, ∀ i, |j i| ≤ J) (d : Fin n → ℤ) :
    ∀ j ∈ (shift d v).support, ∀ i, |j i| ≤ J + |d i| := by
  intro j hj i
  rw [Finsupp.mem_support_iff, shift_apply] at hj
  have := hv (j + d) (Finsupp.mem_support_iff.2 hj) i
  have h2 := abs_sub (j i + d i) (d i)
  simp only [Pi.add_apply, add_sub_cancel_right] at this h2
  linarith

/-- If `v` vanishes outside the box `|jᵢ| ≤ J`, its forward difference quotient in direction `d`
vanishes outside the box `|jᵢ| ≤ J + |dᵢ|`. -/
theorem abs_le_of_mem_support_fwdQuot {J : ℤ} {v : State n N}
    (hv : ∀ j ∈ v.support, ∀ i, |j i| ≤ J) (h : ℝ) (d : Fin n → ℤ) :
    ∀ j ∈ (fwdQuot h d v).support, ∀ i, |j i| ≤ J + |d i| := by
  classical
  intro j hj i
  rw [fwdQuot_eq_smul_sub] at hj
  rcases Finset.mem_union.1 (Finsupp.support_sub (Finsupp.support_smul hj)) with hj | hj
  · exact abs_le_of_mem_support_shift hv d j hj i
  · exact (hv j hj i).trans (le_add_of_nonneg_right (abs_nonneg _))

/-- If `v` vanishes outside the box `|jᵢ| ≤ J`, then `D₊^α v` vanishes outside the box
`|jᵢ| ≤ J + |α|`. -/
theorem abs_le_of_mem_support_fwdQuotPow {J : ℤ} {v : State n N}
    (hv : ∀ j ∈ v.support, ∀ i, |j i| ≤ J) (h : ℝ) (α : Fin n → ℕ) :
    ∀ j ∈ (fwdQuotPow h α v).support, ∀ i, |j i| ≤ J + ∑ l, (α l : ℤ) := by
  classical
  induction α using multiIndex_induction_add_single with
  | zero => simpa using hv
  | add_single α i ih =>
    intro j hj l
    rw [fwdQuotPow_add_single] at hj
    have h1 := abs_le_of_mem_support_fwdQuot ih h (Pi.single i 1) j hj l
    have h2 : |(Pi.single i 1 : Fin n → ℤ) l| ≤ 1 := by
      by_cases hl : l = i
      · subst hl; simp
      · simp [hl]
    simp only [Pi.add_apply, Nat.cast_add, Finset.sum_add_distrib]
    have h3 : ∑ x, ((Pi.single i 1 : Fin n → ℕ) x : ℤ) = 1 := by
      rw [Finset.sum_eq_single i (fun b _ hb ↦ by simp [hb]) (by simp)]
      simp
    omega

/-- The forward difference quotient of `v` in direction `d` is supported on the support of `v`
together with its translate by `-d`. -/
theorem support_fwdQuot_subset (h : ℝ) (d : Fin n → ℤ) (v : State n N) :
    (fwdQuot h d v).support ⊆ v.support.image (· - d) ∪ v.support := by
  rw [fwdQuot_eq_smul_sub, ← support_shift]
  exact Finsupp.support_smul.trans Finsupp.support_sub

/-- If `v` vanishes outside the box `|jᵢ| ≤ J`, its backward difference quotient in direction
`d` vanishes outside the box `|jᵢ| ≤ J + |dᵢ|`. -/
theorem abs_le_of_mem_support_bwdQuot {J : ℤ} {v : State n N}
    (hv : ∀ j ∈ v.support, ∀ i, |j i| ≤ J) (h : ℝ) (d : Fin n → ℤ) :
    ∀ j ∈ (bwdQuot h d v).support, ∀ i, |j i| ≤ J + |d i| := by
  classical
  intro j hj i
  rw [bwdQuot_eq_smul_sub] at hj
  rcases Finset.mem_union.1 (Finsupp.support_sub (Finsupp.support_smul hj)) with hj | hj
  · exact (hv j hj i).trans (le_add_of_nonneg_right (abs_nonneg _))
  · simpa using abs_le_of_mem_support_shift hv (-d) j hj i

/-- The backward difference quotient of `v` in direction `d` is supported on the support of `v`
together with its translate by `d`. -/
theorem support_bwdQuot_subset (h : ℝ) (d : Fin n → ℤ) (v : State n N) :
    (bwdQuot h d v).support ⊆ v.support ∪ v.support.image (· + d) := by
  rw [bwdQuot_eq_smul_sub]
  refine (Finsupp.support_smul.trans Finsupp.support_sub).trans ?_
  rw [support_shift]
  simp_rw [sub_neg_eq_add]
  exact subset_rfl

/-- The centered difference quotient of `v` in direction `d` is supported on the union of the
translates of `v.support` by `-d` and `d`. -/
theorem support_ctrQuot_subset (h : ℝ) (d : Fin n → ℤ) (v : State n N) :
    (ctrQuot h d v).support ⊆ v.support.image (· - d) ∪ v.support.image (· + d) := by
  have hsupport : (ctrQuot h d v).support ⊆ (shift d v).support ∪ (shift (-d) v).support := by
    rw [ctrQuot_eq_smul_sub]
    exact Finsupp.support_smul.trans Finsupp.support_sub
  simpa only [support_shift, sub_neg_eq_add] using hsupport

/-- If `v` vanishes outside the box `|jᵢ| ≤ J`, its centered difference quotient in direction
`d` vanishes outside the box `|jᵢ| ≤ J + |dᵢ|`. -/
theorem abs_le_of_mem_support_ctrQuot {J : ℤ} {v : State n N}
    (hv : ∀ j ∈ v.support, ∀ i, |j i| ≤ J) (h : ℝ) (d : Fin n → ℤ) :
    ∀ j ∈ (ctrQuot h d v).support, ∀ i, |j i| ≤ J + |d i| := by
  intro j hj i
  have hj_shift : j ∈ (shift d v).support ∪ (shift (-d) v).support := by
    simpa only [support_shift, sub_neg_eq_add] using support_ctrQuot_subset h d v hj
  rcases Finset.mem_union.1 hj_shift with hj | hj
  · exact abs_le_of_mem_support_shift hv d j hj i
  · simpa only [Pi.neg_apply, abs_neg] using abs_le_of_mem_support_shift hv (-d) j hj i

/-- The lattice box `|jᵢ| ≤ J` in `ℤⁿ`. -/
def latticeBox (n : ℕ) (J : ℤ) : Finset (Fin n → ℤ) :=
  Fintype.piFinset fun _ ↦ Finset.Icc (-J) J

/-- A lattice index lies in the box `|jᵢ| ≤ J` exactly when each of its coordinates does. -/
@[simp] theorem mem_latticeBox {J : ℤ} {j : Fin n → ℤ} : j ∈ latticeBox n J ↔ ∀ i, |j i| ≤ J := by
  simp [latticeBox, abs_le]

/-- The lattice box `|jᵢ| ≤ J` has `(2J + 1)ⁿ` points (none when `J < 0`). -/
theorem card_latticeBox (n : ℕ) (J : ℤ) : (latticeBox n J).card = (2 * J + 1).toNat ^ n := by
  simp only [latticeBox, Fintype.card_piFinset, Int.card_Icc, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  congr 2
  ring

/-! ### The matrix Leibniz rule -/

/-- The pointwise action `(a v)(j) = a j *ᵥ v j` of a lattice matrix field on states, as a linear
map. -/
noncomputable def fieldMulVec (a : (Fin n → ℤ) → Matrix (Fin N) (Fin N) ℝ) :
    State n N →ₗ[ℝ] State n N where
  toFun v := Finsupp.onFinset v.support (fun j ↦ a j *ᵥ v j) fun j hj ↦ by
    rw [Finsupp.mem_support_iff]
    rintro h0
    exact hj (by rw [h0, mulVec_zero])
  map_add' v w := by
    ext j : 1
    simp [mulVec_add]
  map_smul' c v := by
    ext j : 1
    simp [mulVec_smul]

/-- Evaluation of the pointwise action of a matrix field. -/
@[simp] theorem fieldMulVec_apply (a : (Fin n → ℤ) → Matrix (Fin N) (Fin N) ℝ) (v : State n N)
    (j : Fin n → ℤ) : fieldMulVec a v j = a j *ᵥ v j :=
  (rfl)

/-- The pointwise action of a matrix field does not enlarge the support of a state. -/
theorem support_fieldMulVec_subset (a : (Fin n → ℤ) → Matrix (Fin N) (Fin N) ℝ)
    (v : State n N) : (fieldMulVec a v).support ⊆ v.support := fun j hj ↦
  Finsupp.mem_support_iff.2 fun h0 ↦
    Finsupp.mem_support_iff.1 hj (by rw [fieldMulVec_apply, h0, mulVec_zero])

/-- Shifting the action of a matrix field translates the field and shifts the state. -/
@[simp] theorem shift_fieldMulVec (d : Fin n → ℤ) (a : (Fin n → ℤ) → Matrix (Fin N) (Fin N) ℝ)
    (v : State n N) : shift d (fieldMulVec a v) = fieldMulVec (translate d a) (shift d v) := by
  ext j : 1
  simp

/-- **Matrix Leibniz rule**: `D₊(a v) = (τ a) (D₊ v) + (D₊ a) v`, with the first factor the
translate of `a` and `D₊ a = h⁻¹ • fwdDiff d a`. -/
theorem fwdQuot_fieldMulVec (h : ℝ) (d : Fin n → ℤ)
    (a : (Fin n → ℤ) → Matrix (Fin N) (Fin N) ℝ) (v : State n N) :
    fwdQuot h d (fieldMulVec a v) =
      fieldMulVec (translate d a) (fwdQuot h d v) + fieldMulVec (h⁻¹ • fwdDiff d a) v := by
  ext j : 1
  simp only [fwdQuot_apply, fieldMulVec_apply, translate_apply, Finsupp.add_apply, Pi.smul_apply,
    fwdDiff, mulVec_smul, smul_mulVec, mulVec_sub, sub_mulVec]
  module

/-- **Matrix Leibniz rule** at a lattice point:
`D₊(a v)(j) = a(j + d) *ᵥ D₊ v (j) + (D₊ a)(j) *ᵥ v j`, with the first factor evaluated at the
shifted point. -/
theorem fwdQuot_fieldMulVec_apply (h : ℝ) (d : Fin n → ℤ)
    (a : (Fin n → ℤ) → Matrix (Fin N) (Fin N) ℝ) (v : State n N) (j : Fin n → ℤ) :
    fwdQuot h d (fieldMulVec a v) j =
      a (j + d) *ᵥ fwdQuot h d v j + (h⁻¹ • fwdDiff d a j) *ᵥ v j := by
  rw [fwdQuot_fieldMulVec, Finsupp.add_apply, fieldMulVec_apply, fieldMulVec_apply,
    translate_apply, Pi.smul_apply]

/-! ### Summation by parts -/

/-- Mesh-scaled Euclidean pairing, summed over the support of the first state. -/
noncomputable def gridPairing (h : ℝ) (v : State n N) (w : (Fin n → ℤ) → Fin N → ℝ) : ℝ :=
  h ^ n * v.sum (fun j a ↦ a ⬝ᵥ w j)

/-- The finite sum defining the mesh-scaled pairing. -/
theorem gridPairing_def (h : ℝ) (v : State n N) (w : (Fin n → ℤ) → Fin N → ℝ) :
    gridPairing h v w = h ^ n * v.sum (fun j a ↦ a ⬝ᵥ w j) := by
  rw [gridPairing]

/-- The pairing sums over any finite set of lattice points containing the support of the first
state. -/
theorem gridPairing_eq_sum_of_subset (h : ℝ) (v : State n N) (w : (Fin n → ℤ) → Fin N → ℝ)
    {s : Finset (Fin n → ℤ)} (hs : v.support ⊆ s) :
    gridPairing h v w = h ^ n * ∑ j ∈ s, v j ⬝ᵥ w j := by
  rw [gridPairing_def,
    Finsupp.sum_of_support_subset v hs (fun j a ↦ a ⬝ᵥ w j) fun j _ ↦ zero_dotProduct _]

/-- The pairing of two finitely supported states is symmetric. -/
theorem gridPairing_comm (h : ℝ) (v w : State n N) : gridPairing h v w = gridPairing h w v := by
  classical
  rw [gridPairing_eq_sum_of_subset h v w (Finset.subset_union_left (s₂ := w.support)),
    gridPairing_eq_sum_of_subset h w v (Finset.subset_union_right (s₁ := v.support))]
  simp only [dotProduct_comm (v _)]

/-- A function with finite support can be paired directly with an arbitrary right-hand function. -/
theorem gridPairing_ofSupportFinite (h : ℝ) (v : (Fin n → ℤ) → Fin N → ℝ)
    (hv : (Function.support v).Finite) (w : (Fin n → ℤ) → Fin N → ℝ) :
    gridPairing h (Finsupp.ofSupportFinite v hv) w = h ^ n * ∑ j ∈ hv.toFinset, v j ⬝ᵥ w j := by
  rw [gridPairing_def, Finsupp.sum, Finsupp.ofSupportFinite_support, Finsupp.ofSupportFinite_coe]

/-- The grid pairing is additive in its first argument. -/
theorem gridPairing_add_left (h : ℝ) (v v' : State n N) (w : (Fin n → ℤ) → Fin N → ℝ) :
    gridPairing h (v + v') w = gridPairing h v w + gridPairing h v' w := by
  simp only [gridPairing_def]
  rw [Finsupp.sum_add_index']
  · exact mul_add _ _ _
  · intro j
    exact zero_dotProduct (w j)
  · intro j a b
    exact add_dotProduct a b (w j)

/-- The grid pairing is additive in its second argument. -/
theorem gridPairing_add_right (h : ℝ) (v : State n N) (w w' : (Fin n → ℤ) → Fin N → ℝ) :
    gridPairing h v (w + w') = gridPairing h v w + gridPairing h v w' := by
  simp only [gridPairing_def, Pi.add_apply, dotProduct_add, Finsupp.sum_add, mul_add]

/-- The grid pairing preserves subtraction in its first argument. -/
theorem gridPairing_sub_left (h : ℝ) (v v' : State n N) (w : (Fin n → ℤ) → Fin N → ℝ) :
    gridPairing h (v - v') w = gridPairing h v w - gridPairing h v' w := by
  rw [gridPairing_def, Finsupp.sum_sub_index (fun _ _ _ ↦ sub_dotProduct _ _ _),
    gridPairing_def, gridPairing_def, mul_sub]

/-- The grid pairing preserves subtraction in its second argument. -/
theorem gridPairing_sub_right (h : ℝ) (v : State n N) (w w' : (Fin n → ℤ) → Fin N → ℝ) :
    gridPairing h v (w - w') = gridPairing h v w - gridPairing h v w' := by
  simp only [gridPairing_def, Pi.sub_apply, dotProduct_sub, Finsupp.sum_sub, mul_sub]

/-- The grid pairing preserves scalar multiplication in its first argument. -/
theorem gridPairing_smul_left (h c : ℝ) (v : State n N) (w : (Fin n → ℤ) → Fin N → ℝ) :
    gridPairing h (c • v) w = c * gridPairing h v w := by
  simp only [gridPairing_def]
  rw [Finsupp.sum_smul_index']
  · simp only [smul_dotProduct, smul_eq_mul]
    rw [← Finsupp.mul_sum, mul_left_comm]
  · intro j
    exact zero_dotProduct (w j)

/-- The grid pairing preserves scalar multiplication in its second argument. -/
theorem gridPairing_smul_right (h c : ℝ) (v : State n N) (w : (Fin n → ℤ) → Fin N → ℝ) :
    gridPairing h v (c • w) = c * gridPairing h v w := by
  simp only [gridPairing_def, Pi.smul_apply, dotProduct_smul, smul_eq_mul]
  rw [← Finsupp.mul_sum, mul_left_comm]

/-- The adjoint of a shift is inverse translation of the ordinary right-hand function. -/
theorem gridPairing_shift_left (h : ℝ) (d : Fin n → ℤ) (v : State n N)
    (w : (Fin n → ℤ) → Fin N → ℝ) :
    gridPairing h (shift d v) w = gridPairing h v (translate (-d) w) := by
  simp only [gridPairing_def, shift, Finsupp.domCongr_apply, Finsupp.sum_equivMapDomain]
  simp [sub_eq_add_neg]

/-- Translating a finitely supported test state and the right function preserves the pairing. -/
theorem gridPairing_shift_translate (h : ℝ) (d : Fin n → ℤ) (v : State n N)
    (w : (Fin n → ℤ) → Fin N → ℝ) :
    gridPairing h (shift d v) (translate d w) = gridPairing h v w := by
  rw [gridPairing_shift_left]
  congr 1
  funext j
  simp [add_assoc]

/-- Translating both finitely supported states preserves the pairing. -/
theorem gridPairing_shift_shift (h : ℝ) (d : Fin n → ℤ) (v w : State n N) :
    gridPairing h (shift d v) (shift d w) = gridPairing h v w := by
  rw [gridPairing_shift_left, ← coe_shift, shift_neg_shift]

/-- Pairing a shifted state against a matrix field applied to a second shifted state is pairing
the states against the translated field. -/
theorem gridPairing_shift_fieldMulVec_shift (h : ℝ) (d : Fin n → ℤ)
    (W : (Fin n → ℤ) → Matrix (Fin N) (Fin N) ℝ) (v w : State n N) :
    gridPairing h (shift d v) (fieldMulVec W (shift d w)) =
      gridPairing h v (fieldMulVec (translate (-d) W) w) := by
  rw [gridPairing_shift_left]
  congr 1
  funext y
  simp [neg_add_cancel_right]

/-- Forward summation by parts uses the backward quotient of the right-hand function. -/
theorem gridPairing_fwdQuot_left (h : ℝ) (d : Fin n → ℤ) (v : State n N)
    (w : (Fin n → ℤ) → Fin N → ℝ) :
    gridPairing h (fwdQuot h d v) w = -gridPairing h v (bwdQuotFun h d w) := by
  simp only [fwdQuot, bwdQuotFun, gridPairing_smul_left, gridPairing_smul_right,
    gridPairing_sub_left, gridPairing_sub_right, gridPairing_shift_left]
  ring

/-- Backward summation by parts uses the forward quotient of the right-hand function. -/
theorem gridPairing_bwdQuot_left (h : ℝ) (d : Fin n → ℤ) (v : State n N)
    (w : (Fin n → ℤ) → Fin N → ℝ) :
    gridPairing h (bwdQuot h d v) w = -gridPairing h v (fwdQuotFun h d w) := by
  simp only [bwdQuot, fwdQuotFun_eq_translate, gridPairing_smul_left, gridPairing_smul_right,
    gridPairing_sub_left, gridPairing_sub_right, gridPairing_shift_left, neg_neg]
  ring

/-- Centered summation by parts uses the negative centered quotient of the right-hand function. -/
theorem gridPairing_ctrQuot_left (h : ℝ) (d : Fin n → ℤ) (v : State n N)
    (w : (Fin n → ℤ) → Fin N → ℝ) :
    gridPairing h (ctrQuot h d v) w = -gridPairing h v (ctrQuotFun h d w) := by
  simp only [ctrQuot, ctrQuotFun, gridPairing_smul_left, gridPairing_smul_right,
    gridPairing_sub_left, gridPairing_sub_right, gridPairing_shift_left, neg_neg]
  ring

end TauCeti.SymmetricHyperbolic.LatticeGrid
