/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Complex.Basic
public import TauCeti.Algebra.Lie.GeneralLinear.KHighest.Basic

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import TauCeti.LinearAlgebra.Eigenspace.JointEigenvector.Exists
import TauCeti.Algebra.Lie.GeneralLinear.DiagonalCartan

/-!
# Existence of a compact highest vector

A nonzero finite-dimensional subspace stable under the compact matrix units contains a
simultaneous diagonal eigenvector of maximal real height. Compact raising operators increase
that height whenever they act nontrivially.

The maximal-height argument follows `New.HCParam.exists_highest_vector` in
`Lib/DiscreteSeries/Rigidity/HighestVectorsAndFiltration` of grh-lean (Apache 2.0,
Copyright 2026 Anthropic, PBC).
-/

public section

namespace TauCeti

open Finset Matrix Module.End

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n M : Type*} [Fintype n] [DecidableEq n] [AddCommGroup M] [Module ℂ M]

omit [DecidableEq n] in
/-- The real part of a weight paired with the integer order labels. -/
def realWeightHeight (l : n → ℤ) (μ : n → ℂ) : ℝ :=
  ∑ i, (l i : ℝ) * (μ i).re

omit [DecidableEq n] in
/-- Real weight height is the sum of the real weight coordinates times the order labels. -/
theorem realWeightHeight_def (l : n → ℤ) (μ : n → ℂ) :
    realWeightHeight l μ = ∑ i, (l i : ℝ) * (μ i).re :=
  (rfl)

/-- A matrix-unit root changes real weight height by the difference of its labels. -/
theorem realWeightHeight_add_root (l : n → ℤ) (μ : n → ℂ) (a b : n) :
    realWeightHeight l (μ + (Pi.single a 1 - Pi.single b 1)) =
      realWeightHeight l μ + ((l a : ℝ) - l b) := by
  simp [realWeightHeight_def, Pi.add_apply, Pi.sub_apply, Complex.add_re, Complex.sub_re,
    mul_add, mul_sub, sum_add_distrib, sum_sub_distrib, Pi.single_apply,
    apply_ite Complex.re, mul_ite]

/-- A nonzero finite-dimensional complex subspace preserved by the compact matrix units contains
a nonzero `K`-highest vector. Its weight may have arbitrary complex coordinates, and the integer
order labels need not be distinct. -/
theorem exists_isKHighest_of_stable {ρ : Matrix n n ℂ →ₗ⁅ℂ⁆ Module.End ℂ M}
    {ε : n → Bool} (l : n → ℤ) (W : Submodule ℂ M) [Module.Finite ℂ W] (hW : W ≠ ⊥)
    (hstable : ∀ a b : n, ε a = ε b → Set.MapsTo (ρ (single a b 1)) (W : Set M) W) :
    ∃ μ : n → ℂ, ∃ v ∈ W, v ≠ 0 ∧ IsKHighest ρ ε l μ v := by
  let D (a : n) := ρ (single a a 1)
  have hD (a b : n) : Commute (D a) (D b) := by
    have hzero : ⁅single a a (1 : ℂ), single b b (1 : ℂ)⁆ = 0 := by
      rw [← diagonal_single, ← diagonal_single, LieRing.of_associative_ring_bracket]
      exact sub_eq_zero.mpr (commute_diagonal _ _).eq
    have he : ⁅ρ (single a a 1), ρ (single b b 1)⁆ = 0 := by
      rw [← ρ.map_lie, hzero, map_zero]
    exact sub_eq_zero.mp he
  let S : Set (n → ℂ) := {μ | ∃ v ∈ W, v ≠ 0 ∧ ∀ a, D a v = μ a • v}
  have hfin : S.Finite := by
    refine (Set.Finite.pi' fun a ↦
      Module.End.finite_hasEigenvalue ((D a).restrict (hstable a a rfl))).subset ?_
    rintro μ ⟨v, hv, hv0, hμ⟩ a
    exact hasEigenvalue_of_hasEigenvector (x := ⟨v, hv⟩)
      ⟨mem_eigenspace_iff.mpr (Subtype.ext (hμ a)), fun h ↦ hv0 (congrArg Subtype.val h)⟩
  have hne : S.Nonempty := by
    have : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr hW
    obtain ⟨μ, v, hv, heig⟩ := exists_jointEigenvector_of_pairwise_commute_of_isAlgClosed
      (fun a ↦ (D a).restrict (hstable a a rfl))
      (fun a b _ ↦ LinearMap.restrict_commute (hD a b) (hstable a a rfl) (hstable b b rfl))
    exact ⟨μ, v, v.property, Submodule.coe_eq_zero.not.mpr hv, fun a ↦
      congrArg Subtype.val (mem_eigenspace_iff.mp (heig a))⟩
  obtain ⟨μ, ⟨v, hv, hv0, hμ⟩, hmax⟩ := S.exists_max_image (realWeightHeight l) hfin hne
  refine ⟨μ, v, hv, hv0, isKHighest_iff.mpr ⟨hμ, fun a b hab hlt ↦ ?_⟩⟩
  by_contra hraise
  let μ' : n → ℂ := μ + (Pi.single a 1 - Pi.single b 1)
  let _ := LieRingModule.compLieHom M ρ
  let _ := LieModule.compLieHom M ρ
  have hm : μ' ∈ S := ⟨_, hstable a b hab hv, hraise,
    lie_single_self_lie_single_eq_smul (R := ℂ) (M := M) (mu := μ) (v := v) hμ a b⟩
  have hle := hmax μ' hm
  rw [realWeightHeight_add_root] at hle
  exact (not_le_of_gt (lt_add_of_pos_right _ (sub_pos.mpr (by exact_mod_cast hlt)))) hle

end TauCeti
