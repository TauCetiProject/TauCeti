/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Subgroup.Radical.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Topology.Algebra.Group.Matrix
public import Mathlib.Algebra.Lie.Matrix
public import Mathlib.Algebra.Lie.Nilpotent
import Mathlib.Algebra.Lie.Engel
import TauCeti.LinearAlgebra.FiniteDimensional.Stabilizer
import Mathlib.Algebra.Ring.Action.ConjAct

/-!
# Invariant filtration for the bracket with the solvable radical

Let `I = [𝔥, rad 𝔥]`. We use the upper central series of the defining
module for `I`. The whole subgroup preserves the filtration. Engel's
theorem shows that it reaches the full space.

## References

* Dave Witte Morris, *Ratner’s Theorems on Unipotent Flows*,
  [§4.9](https://arxiv.org/pdf/math/0310402#page=159), Theorem 4.9.17, on triangular form.
-/

public section

open Matrix Filter LieAlgebra Pointwise
open scoped Matrix.Norms.Operator

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Subgroup

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Subgroup (GeneralLinearGroup ι ℝ)}
  {g : GeneralLinearGroup ι ℝ} {v : ι → ℝ} {k : ℕ}

/-- The upper central series of the defining module for the bracket
of the Lie algebra of `H` with its solvable radical. -/
noncomputable def ucsLinearLieSubalgebraBracketRadical
    (H : Subgroup (GeneralLinearGroup ι ℝ)) (k : ℕ) :
    Submodule ℝ (ι → ℝ) :=
  let I := ⁅(⊤ : LieIdeal ℝ H.linearLieSubalgebra), radical ℝ H.linearLieSubalgebra⁆
  ((⊥ : LieSubmodule ℝ I (ι → ℝ)).ucs k).toSubmodule

/-- The filtration begins with the zero space. -/
@[simp] theorem ucsLinearLieSubalgebraBracketRadical_zero
    (H : Subgroup (GeneralLinearGroup ι ℝ)) :
    ucsLinearLieSubalgebraBracketRadical H 0 = ⊥ := by
  simp only [ucsLinearLieSubalgebraBracketRadical, LieSubmodule.ucs_zero,
    LieSubmodule.bot_toSubmodule]

/-- Each matrix in the bracket with the radical lowers the filtration by one step. -/
theorem mem_ucsLinearLieSubalgebraBracketRadical_succ :
    v ∈ ucsLinearLieSubalgebraBracketRadical H (k + 1) ↔
      ∀ x ∈ linearLieSubalgebraBracketRadical H,
        x *ᵥ v ∈ ucsLinearLieSubalgebraBracketRadical H k := by
  simp only [ucsLinearLieSubalgebraBracketRadical, LieSubmodule.ucs_succ,
    LieSubmodule.mem_toSubmodule, LieSubmodule.mem_normalizer]
  -- The ideal acts through its Lie subalgebra. The bracket on vectors is
  -- definitionally multiplication by the underlying matrix in both directions.
  constructor
  · intro h x hx
    obtain ⟨z, hz, rfl⟩ := mem_linearLieSubalgebraBracketRadical_iff.mp hx
    exact h ⟨z, hz⟩
  · intro h x
    exact h x.val.val (mem_linearLieSubalgebraBracketRadical_iff.mpr ⟨x.val, x.property, rfl⟩)

/-- The filtration is increasing. -/
theorem monotone_ucsLinearLieSubalgebraBracketRadical
    (H : Subgroup (GeneralLinearGroup ι ℝ)) :
    Monotone (ucsLinearLieSubalgebraBracketRadical H) := by
  apply monotone_nat_of_le_succ
  intro i
  simp only [ucsLinearLieSubalgebraBracketRadical, LieSubmodule.ucs_succ]
  exact LieSubmodule.le_normalizer _

/-- A matrix whose conjugation preserves the bracket with the radical
preserves every step of the filtration. -/
theorem mulVec_mem_ucsLinearLieSubalgebraBracketRadical_of_conj
    (hg : ∀ x ∈ linearLieSubalgebraBracketRadical H,
      g.val * x * (↑(g⁻¹) : Matrix ι ι ℝ) ∈ linearLieSubalgebraBracketRadical H)
    (hv : v ∈ ucsLinearLieSubalgebraBracketRadical H k) :
    g.val *ᵥ v ∈ ucsLinearLieSubalgebraBracketRadical H k := by
  have hst : ConjAct.toConjAct g ∈ MulAction.stabilizer (ConjAct (GeneralLinearGroup ι ℝ))
      (linearLieSubalgebraBracketRadical H) := by
    rw [Submodule.mem_stabilizer_iff_forall_smul_mem]
    simpa only [ConjAct.units_smul_def, ConjAct.ofConjAct_toConjAct] using hg
  have hi (x : Matrix ι ι ℝ) (hx : x ∈ linearLieSubalgebraBracketRadical H) :
      (↑(g⁻¹) : Matrix ι ι ℝ) * x * g.val ∈ linearLieSubalgebraBracketRadical H := by
    have hm := Submodule.mem_stabilizer_iff_forall_smul_mem.mp
      ((MulAction.stabilizer _ _).inv_mem hst) x hx
    simpa only [ConjAct.units_smul_def, map_inv, ConjAct.ofConjAct_toConjAct, inv_inv] using hm
  induction k generalizing v with
  | zero =>
    rw [ucsLinearLieSubalgebraBracketRadical_zero, Submodule.mem_bot] at hv ⊢
    rw [hv, mulVec_zero]
  | succ k ih =>
    apply mem_ucsLinearLieSubalgebraBracketRadical_succ.mpr
    intro x hx
    have h := ih (mem_ucsLinearLieSubalgebraBracketRadical_succ.mp hv _ (hi x hx))
    simpa only [mulVec_mulVec, mul_assoc, Units.mul_inv_cancel_left] using h

/-- Every element of the subgroup preserves each step of the filtration. -/
theorem mulVec_mem_ucsLinearLieSubalgebraBracketRadical (hg : g ∈ H)
    (hv : v ∈ ucsLinearLieSubalgebraBracketRadical H k) :
    g.val *ᵥ v ∈ ucsLinearLieSubalgebraBracketRadical H k :=
  mulVec_mem_ucsLinearLieSubalgebraBracketRadical_of_conj
    (fun _ hx ↦ conj_mem_linearLieSubalgebraBracketRadical (Subgroup.le_normalizer hg) hx) hv

/-- The filtration reaches the full vector space after finitely many steps. -/
theorem eventually_ucsLinearLieSubalgebraBracketRadical_eq_top
    (H : Subgroup (GeneralLinearGroup ι ℝ)) :
    ∀ᶠ k in atTop, ucsLinearLieSubalgebraBracketRadical H k = ⊤ := by
  let I := ⁅(⊤ : LieIdeal ℝ H.linearLieSubalgebra), radical ℝ H.linearLieSubalgebra⁆
  have hI : LieModule.IsNilpotent I (ι → ℝ) := by
    rw [LieModule.isNilpotent_iff_forall' (R := ℝ)]
    intro x
    exact (radical ℝ H.linearLieSubalgebra).isNilpotent_toEnd_of_mem_lie_solvable
      (ι → ℝ) x.property
  obtain ⟨d, hd⟩ := (LieModule.isNilpotent_iff_exists_ucs_eq_top ℝ).mp hI
  have htop : ucsLinearLieSubalgebraBracketRadical H d = ⊤ :=
    (LieSubmodule.toSubmodule_eq_top _).mpr hd
  filter_upwards [eventually_ge_atTop d] with i hi
  exact eq_top_iff.mpr (htop.ge.trans (monotone_ucsLinearLieSubalgebraBracketRadical H hi))

end Subgroup
