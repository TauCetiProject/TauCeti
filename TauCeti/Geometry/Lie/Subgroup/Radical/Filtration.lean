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
import TauCeti.Algebra.Algebra.Unipotent

/-!
# Invariant filtration for the bracket with the solvable radical

Let `I = [𝔥, rad 𝔥]`. We use the upper central series of the defining
module for `I`. The whole subgroup preserves the filtration. Engel's
theorem shows that it reaches the full space.

## References

* Dave Witte Morris, *Ratner’s Theorems on Unipotent Flows*,
  [§4.9](https://arxiv.org/pdf/math/0310402#page=159), Theorem 4.9.17, on triangular form.
-/

@[expose] public section

open Matrix Filter LieAlgebra
open scoped Matrix.Norms.Operator

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Subgroup

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Subgroup (GeneralLinearGroup ι ℝ)}
  {g : GeneralLinearGroup ι ℝ} {v : ι → ℝ} {k : ℕ}

/-- The upper central series of the defining module for the bracket
of the Lie algebra of `H` with its solvable radical. -/
noncomputable def radicalFiltration (H : Subgroup (GeneralLinearGroup ι ℝ)) (k : ℕ) :
    Submodule ℝ (ι → ℝ) :=
  let I := ⁅(⊤ : LieIdeal ℝ H.linearLieSubalgebra), radical ℝ H.linearLieSubalgebra⁆
  ((⊥ : LieSubmodule ℝ I (ι → ℝ)).ucs k).toSubmodule

/-- The filtration begins with the zero space. -/
@[simp] theorem radicalFiltration_zero (H : Subgroup (GeneralLinearGroup ι ℝ)) :
    radicalFiltration H 0 = ⊥ := rfl

/-- Each matrix in the bracket with the radical lowers the filtration by one step. -/
theorem mem_radicalFiltration_succ :
    v ∈ radicalFiltration H (k + 1) ↔
      ∀ x ∈ linearLieSubalgebraBracketRadical H, x *ᵥ v ∈ radicalFiltration H k := by
  simp only [radicalFiltration, LieSubmodule.ucs_succ, LieSubmodule.mem_toSubmodule,
    LieSubmodule.mem_normalizer]
  constructor
  · intro h x hx
    obtain ⟨z, hz, rfl⟩ := mem_linearLieSubalgebraBracketRadical_iff.mp hx
    exact h ⟨z, hz⟩
  · intro h x
    exact h x.val.val (mem_linearLieSubalgebraBracketRadical_iff.mpr ⟨x.val, x.property, rfl⟩)

/-- The filtration is increasing. -/
theorem monotone_radicalFiltration (H : Subgroup (GeneralLinearGroup ι ℝ)) :
    Monotone (radicalFiltration H) := by
  apply monotone_nat_of_le_succ
  intro i
  simp only [radicalFiltration, LieSubmodule.ucs_succ]
  exact LieSubmodule.le_normalizer _

/-- A matrix whose conjugation preserves the bracket with the radical
preserves every step of the filtration. -/
theorem mulVec_mem_radicalFiltration_of_conj
    (hg : ∀ x ∈ linearLieSubalgebraBracketRadical H,
      g.val * x * g.inv ∈ linearLieSubalgebraBracketRadical H)
    (hv : v ∈ radicalFiltration H k) :
    g.val *ᵥ v ∈ radicalFiltration H k := by
  let f := Units.conjLinear ℝ g
  have hk : LinearMap.ker f = ⊥ := by
    apply LinearMap.ker_eq_bot_of_inverse (g := Units.conjLinear ℝ g⁻¹)
    change Units.conjLinear ℝ g⁻¹ * Units.conjLinear ℝ g = 1
    rw [← map_mul, inv_mul_cancel, map_one]
  have hi (x : Matrix ι ι ℝ) (hx : x ∈ linearLieSubalgebraBracketRadical H) :
      g.inv * x * g.val ∈ linearLieSubalgebraBracketRadical H := by
    have hc := LinearMap.comap_eq_sup_ker_of_disjoint (f := f)
      (p := linearLieSubalgebraBracketRadical H)
      (by simpa only [f, Units.conjLinear_apply] using hg)
      (by rw [hk]; exact disjoint_bot_right)
    rw [hk, sup_bot_eq] at hc
    have hm : Units.conjLinear ℝ g⁻¹ x ∈ (linearLieSubalgebraBracketRadical H).comap f := by
      change (Units.conjLinear ℝ g * Units.conjLinear ℝ g⁻¹) x ∈ linearLieSubalgebraBracketRadical H
      rw [← map_mul, mul_inv_cancel, map_one]
      exact hx
    rw [hc] at hm
    rw [Units.conjLinear_apply] at hm
    exact hm
  induction k generalizing v with
  | zero =>
    rw [radicalFiltration_zero, Submodule.mem_bot] at hv ⊢
    rw [hv, mulVec_zero]
  | succ k ih =>
    apply mem_radicalFiltration_succ.mpr
    intro x hx
    have h := ih (mem_radicalFiltration_succ.mp hv _ (hi x hx))
    rwa [mulVec_mulVec, ← mul_assoc, ← mul_assoc, Units.val_inv, one_mul, ← mulVec_mulVec] at h

/-- Every element of the subgroup preserves each step of the filtration. -/
theorem mulVec_mem_radicalFiltration (hg : g ∈ H) (hv : v ∈ radicalFiltration H k) :
    g.val *ᵥ v ∈ radicalFiltration H k :=
  mulVec_mem_radicalFiltration_of_conj
    (fun _ hx ↦ conj_mem_linearLieSubalgebraBracketRadical (Subgroup.le_normalizer hg) hx) hv

/-- The filtration reaches the full vector space after finitely many steps. -/
theorem eventually_radicalFiltration_eq_top (H : Subgroup (GeneralLinearGroup ι ℝ)) :
    ∀ᶠ k in atTop, radicalFiltration H k = ⊤ := by
  let I := ⁅(⊤ : LieIdeal ℝ H.linearLieSubalgebra), radical ℝ H.linearLieSubalgebra⁆
  have hI : LieModule.IsNilpotent I (ι → ℝ) := by
    rw [LieModule.isNilpotent_iff_forall' (R := ℝ)]
    intro x
    exact (radical ℝ H.linearLieSubalgebra).isNilpotent_toEnd_of_mem_lie_solvable
      (ι → ℝ) x.property
  obtain ⟨d, hd⟩ := (LieModule.isNilpotent_iff_exists_ucs_eq_top ℝ).mp hI
  have htop : radicalFiltration H d = ⊤ := (LieSubmodule.toSubmodule_eq_top _).mpr hd
  filter_upwards [eventually_ge_atTop d] with i hi
  exact eq_top_iff.mpr (htop.ge.trans (monotone_radicalFiltration H hi))

end Subgroup
