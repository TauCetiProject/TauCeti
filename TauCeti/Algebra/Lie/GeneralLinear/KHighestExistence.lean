/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Complex.Basic
public import TauCeti.Algebra.Lie.GeneralLinear.KHighest

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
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

omit [Fintype n] [DecidableEq n] in
private theorem exists_joint_eigenvector_on (D : n → Module.End ℂ M)
    (hcomm : ∀ a b, Commute (D a) (D b)) (s : Finset n)
    (W : Submodule ℂ M) [Module.Finite ℂ W] (hW : W ≠ ⊥)
    (hstable : ∀ a, Set.MapsTo (D a) (W : Set M) W) :
    ∃ μ : n → ℂ, ∃ v ∈ W, v ≠ 0 ∧ ∀ a ∈ s, D a v = μ a • v := by
  classical
  induction s using Finset.induction_on generalizing W with
  | empty =>
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW
    exact ⟨0, v, hv, hv0, by simp⟩
  | @insert a s ha ih =>
    have : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr hW
    obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue ((D a).restrict (hstable a))
    obtain ⟨w, hw⟩ := hc.exists_hasEigenvector
    let V := W ⊓ (D a).eigenspace c
    have hwV : (w : M) ∈ V :=
      ⟨w.property, mem_eigenspace_iff.mpr (congrArg Subtype.val hw.apply_eq_smul)⟩
    have hV : V ≠ ⊥ := by
      intro he
      have hbot : (w : M) ∈ (⊥ : Submodule ℂ M) := he ▸ hwV
      exact hw.2 (Subtype.ext (by simpa using hbot))
    have : Module.Finite ℂ V :=
      Module.Finite.of_injective (Submodule.inclusion (show V ≤ W from inf_le_left))
        (Submodule.inclusion_injective _)
    have hVstable (b : n) : Set.MapsTo (D b) (V : Set M) V := by
      intro y hy
      refine ⟨hstable b (Submodule.mem_inf.mp hy).1, ?_⟩
      have he : Set.MapsTo (D b) ((D a).eigenspace c : Set M) ((D a).eigenspace c : Set M) := by
        simpa only [genEigenspace_one] using mapsTo_genEigenspace_of_comm (hcomm a b) c 1
      exact he (Submodule.mem_inf.mp hy).2
    obtain ⟨μ, v, hv, hv0, heig⟩ := ih V hV hVstable
    refine ⟨Function.update μ a c, v, (Submodule.mem_inf.mp hv).1, hv0, ?_⟩
    intro b hb
    rcases Finset.mem_insert.mp hb with rfl | hb
    · simpa only [Function.update_self] using
        (mem_eigenspace_iff.mp (Submodule.mem_inf.mp hv).2)
    · rw [Function.update_of_ne (ne_of_mem_of_not_mem hb ha)]
      exact heig b hb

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
    obtain ⟨μ, v, hv, hv0, heig⟩ := exists_joint_eigenvector_on D hD univ W hW
      (fun a ↦ hstable a a rfl)
    exact ⟨μ, v, hv, hv0, fun a ↦ heig a (mem_univ a)⟩
  let height (μ : n → ℂ) : ℝ := ∑ i, (l i : ℝ) * (μ i).re
  obtain ⟨μ, ⟨v, hv, hv0, hμ⟩, hmax⟩ := S.exists_max_image height hfin hne
  refine ⟨μ, v, hv, hv0, isKHighest_iff.mpr ⟨hμ, fun a b hab hlt ↦ ?_⟩⟩
  by_contra hraise
  let μ' : n → ℂ := μ + (Pi.single a 1 - Pi.single b 1)
  have hm : μ' ∈ S := ⟨_, hstable a b hab hv, hraise,
    map_single_self_map_single_eq_smul hμ a b⟩
  have hshift : height μ' = height μ + ((l a : ℝ) - l b) := by
    simp [height, μ', Pi.add_apply, Pi.sub_apply, Complex.add_re, Complex.sub_re,
      mul_add, mul_sub, sum_add_distrib, sum_sub_distrib, Pi.single_apply,
      apply_ite Complex.re, mul_ite]
  have hle := hmax μ' hm
  rw [hshift] at hle
  exact (not_le_of_gt (lt_add_of_pos_right _ (sub_pos.mpr (by exact_mod_cast hlt)))) hle

end TauCeti
