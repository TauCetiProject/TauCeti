/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Algebra.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Topology.Algebra.Group.Units
public import TauCeti.Algebra.Algebra.Unipotent
public import TauCeti.LinearAlgebra.Eigenspace.PositiveEigenbasis
public import TauCeti.Topology.Algebra.Group.Connected
import Mathlib.Algebra.Group.Commute.Units
import TauCeti.Analysis.Normed.Algebra.NilpotentExponential.Basic
import TauCeti.Geometry.Lie.Subgroup.Units
import TauCeti.LinearAlgebra.Eigenspace.AlgHom
import TauCeti.LinearAlgebra.Eigenspace.EigenPart.Basic

/-!
# Centrality from a positive eigenbasis for conjugation

Let `s` normalize a closed connected subgroup `H` of the units of a finite-dimensional
real normed algebra. Suppose conjugation by `s` has an eigenbasis with positive eigenvalues.
The unipotent elements of `H` and the elements of `H` that commute with `s` generate `H`.

If `s` belongs to a group with closed identity component, this tests commutation
with a homomorphic image of that component. The homomorphism need not be continuous.

## References

For the application to measure classification, see G. A. Margulis and G. M. Tomanov,
*Invariant measures for actions of unipotent groups over local fields on homogeneous spaces*,
Invent. Math. 116 (1994), §10, pp. 386–387.
-/

public section

open Module.End (PositiveEigenbasis)

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] TauCeti.normedAlgebraRatOfReal

private theorem isNilpotent_of_mem_eigenspace_conjLinear {A ι : Type*} [Ring A] [Algebra ℝ A]
    {s : Aˣ} {X : A} {r : ℝ} (hi : IsIntegral ℝ X)
    (C : PositiveEigenbasis (Units.conjLinear ℝ s) ι)
    (hX : X ∈ Module.End.eigenspace (Units.conjLinear ℝ s) r) (hr : r ≠ 1) :
    IsNilpotent X := by
  by_cases h : X = 0
  · exact ⟨1, (pow_one _).trans h⟩
  have hpos := C.b.pos_of_hasEigenvalue C.apply_basis C.eigenvalue_pos r
    (Module.End.hasEigenvalue_of_hasEigenvector (Module.End.hasEigenvector_iff.mpr ⟨hX, h⟩))
  have hx := Module.End.mem_eigenspace_iff.mp hX
  rw [Units.conjLinear_apply, Units.inv_eq_val_inv, Units.mul_inv_eq_iff_eq_mul,
    smul_mul_assoc] at hx
  exact hi.isAlgebraic.isNilpotent_of_mul_eq_smul_mul (Units.isUnit s)
    (not_isOfFinOrder_of_injective_pow (pow_right_injective₀ hpos hr)) hx

variable {A ι : Type*} [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A]
  {H L : Subgroup Aˣ}

/-- Let `H` be a closed connected subgroup normalized by `s`. Suppose conjugation by `s` has
an eigenbasis with positive eigenvalues. If `L` contains every unipotent element of `H` and
every element of `H` that commutes with `s`, then `H ≤ L`. -/
theorem Subgroup.le_of_positiveEigenbasis_conjLinear {s : Aˣ}
    (hH : IsClosed (H : Set Aˣ)) (hconn : IsPreconnected (H : Set Aˣ))
    (hs : s ∈ Subgroup.normalizer (H : Set Aˣ))
    (C : PositiveEigenbasis (Units.conjLinear ℝ s) ι)
    (hu : ∀ x ∈ H, IsNilpotent (x.val - 1) → x ∈ L)
    (hz : ∀ x ∈ H, Commute s x → x ∈ L) : H ≤ L := by
  have := FiniteDimensional.completeSpace ℝ A
  apply Subgroup.le_of_linearLieSubalgebra_le hH hconn
  rw [← LieSubalgebra.toSubmodule_le_toSubmodule]
  apply Module.End.le_of_forall_mem_eigenspace
    (le_top.trans (C.b.iSup_eigenspace_eq_top C.apply_basis).ge) (by
    intro x hx
    rw [Units.conjLinear_apply]
    exact Subgroup.conj_mem_linearLieSubalgebra_of_mem_normalizer hs hx)
  intro r X hX hweight
  have hm := Subgroup.mem_linearLieSubalgebra_iff_forall_expUnit_smul_mem.mp hX
  refine Subgroup.mem_linearLieSubalgebra_iff_forall_expUnit_smul_mem.mpr fun t ↦ ?_
  by_cases hr : r = 1
  · have hx := Module.End.mem_eigenspace_iff.mp hweight
    rw [hr, one_smul] at hx
    apply hz _ (hm t)
    apply mul_inv_eq_iff_eq_mul.mp
    rw [← TauCeti.expUnit_conjLinear, map_smul, hx]
  · have hn :=
      (isNilpotent_of_mem_eigenspace_conjLinear (IsIntegral.of_finite ℝ X) C hweight hr).smul t
    apply hu _ (hm t)
    rw [TauCeti.expUnit_coe, hn.normedSpace_exp_eq_exp]
    exact hn.isNilpotent_exp_sub_one

/-- Let `π` be a homomorphism on a subgroup `H` with closed identity component.
Suppose `s ∈ H` and conjugation by `s` has an eigenbasis with positive eigenvalues.
If `π s` commutes with `π x` for every unipotent `x` in the identity component of `H`,
then `π s` commutes with `π g` for every `g` in that component. -/
theorem MonoidHom.commute_map_of_positiveEigenbasis_conjLinear {D : Type*} [Monoid D]
    (π : H →* D) {s g : H} (hH : IsClosed (H.ambientConnectedComponentOfOne : Set Aˣ))
    (C : PositiveEigenbasis (Units.conjLinear ℝ s.val) ι)
    (hu : ∀ x : H, x.val ∈ H.ambientConnectedComponentOfOne →
      IsNilpotent (x.val.val - 1) → Commute (π s) (π x))
    (hg : g.val ∈ H.ambientConnectedComponentOfOne) : Commute (π s) (π g) := by
  let φ := π.toHomUnits
  let L := (Subgroup.centralizer {φ s}).comap φ
  have mem (x : H) : x.val ∈ L.map H.subtype ↔ Commute (π s) (π x) := by
    rw [← Subgroup.subtype_apply x, Subgroup.mem_map_iff_mem H.subtype_injective]
    simp only [L, Subgroup.mem_comap, Subgroup.mem_centralizer_singleton_iff,
      ← Commute.units_val_iff, φ, MonoidHom.coe_toHomUnits]
    exact Commute.symm_iff
  apply (mem g).mp
  refine Subgroup.le_of_positiveEigenbasis_conjLinear hH
    H.isPreconnected_ambientConnectedComponentOfOne
    (H.normalizer_le_normalizer_ambientConnectedComponentOfOne
      (Subgroup.le_normalizer s.property)) C ?_ ?_ hg
  · intro x hx h
    let y : H := ⟨x, H.ambientConnectedComponentOfOne_le hx⟩
    exact (mem y).mpr (hu y hx h)
  · intro x hx h
    let y : H := ⟨x, H.ambientConnectedComponentOfOne_le hx⟩
    have hsy : Commute s y := Subtype.ext h.eq
    exact (mem y).mpr (hsy.map π)
