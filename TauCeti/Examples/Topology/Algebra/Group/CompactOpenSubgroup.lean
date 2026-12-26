/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Ultra
public import Mathlib.NumberTheory.Padics.ProperSpace
public import TauCeti.NumberTheory.Padics.GeneralLinearGroup.Integral
public import TauCeti.Topology.Algebra.Group.ContinuousAut.CompactOpenSubgroup
import TauCeti.NumberTheory.HeckeRing.GLn.LowerTriCosets
import TauCeti.NumberTheory.HeckeRing.GLn.Padic.Basic

/-!
# Examples of compact open subgroups

Local models of the levels of a Shimura variety, which are the compact open subgroups of its group
of finite adelic points.

* In `ℚ_p` the subgroups `pⁿ ℤ_p` are compact open. There is an arrow `pᵐ ℤ_p ⟶ pⁿ ℤ_p` in the
  category of compact open subgroups exactly when `n ≤ m`, and the common refinement of `pᵐ ℤ_p` and
  `pⁿ ℤ_p` is the smaller of the two.
* In `ℝ` there is no compact open subgroup: the only open subgroup is `ℝ`, which is not compact.
* Conjugation by `g` is an automorphism of the category of compact open subgroups which in general
  does not fix a given one: for `g = diag(p, 1)` it moves `GL₂(ℤ_p)`.
-/

public section

open CategoryTheory Matrix

namespace TauCeti.Examples.CompactOpenSubgroup

variable (p : ℕ) [Fact p.Prime]

/-- The compact open subgroup `pⁿ ℤ_p` of `ℚ_p`. -/
noncomputable def closedBall (n : ℕ) : CompactOpenAddSubgroup ℚ_[p] where
  __ := IsUltrametricDist.closedBall_openAddSubgroup ℚ_[p] (r := (p : ℝ) ^ (-n : ℤ)) <|
    zpow_pos (mod_cast (Fact.out : p.Prime).pos) _
  isCompact' := isCompact_closedBall 0 _

theorem mem_closedBall {n : ℕ} {x : ℚ_[p]} : x ∈ closedBall p n ↔ ‖x‖ ≤ (p : ℝ) ^ (-n : ℤ) :=
  mem_closedBall_zero_iff

/-- `pᵐ ℤ_p ⊆ pⁿ ℤ_p` exactly when `n ≤ m`. -/
theorem closedBall_le_closedBall_iff {m n : ℕ} : closedBall p m ≤ closedBall p n ↔ n ≤ m := by
  have hp : 1 < (p : ℝ) := mod_cast (Fact.out : p.Prime).one_lt
  refine ⟨fun h ↦ ?_, fun h x hx ↦ (mem_closedBall p).2 <| ((mem_closedBall p).1 hx).trans <|
    zpow_le_zpow_right₀ hp.le (by lia)⟩
  have := (mem_closedBall p).1 (h ((mem_closedBall p).2 (Padic.norm_p_pow m).le))
  rw [Padic.norm_p_pow, zpow_le_zpow_iff_right₀ hp] at this
  lia

-- The inclusions `p² ℤ_p ⟶ p ℤ_p ⟶ ℤ_p` compose to `p² ℤ_p ⟶ ℤ_p`.
example : homOfLE ((closedBall_le_closedBall_iff p).2 one_le_two) ≫
    homOfLE ((closedBall_le_closedBall_iff p).2 zero_le_one) =
      homOfLE ((closedBall_le_closedBall_iff p).2 zero_le_two) :=
  rfl

-- There is no arrow in the opposite direction.
example : IsEmpty (closedBall p 1 ⟶ closedBall p 2) :=
  ⟨fun f ↦ absurd ((closedBall_le_closedBall_iff p).1 (leOfHom f)) (by decide)⟩

-- The common refinement of `p ℤ_p` and `p² ℤ_p` is `p² ℤ_p`.
example : closedBall p 1 ⊓ closedBall p 2 = closedBall p 2 :=
  inf_eq_right.2 ((closedBall_le_closedBall_iff p).2 one_le_two)

/-- The group `ℝ` has no compact open subgroup. -/
theorem isEmpty_compactOpenAddSubgroup_real : IsEmpty (CompactOpenAddSubgroup ℝ) :=
  ⟨fun U ↦ noncompact_univ ℝ <|
    (IsClopen.eq_univ ⟨U.isClosed, U.isOpen⟩ ⟨0, zero_mem U⟩) ▸ U.isCompact⟩

/-- Conjugation by `diag(p, 1)` does not fix the compact open subgroup `GL₂(ℤ_p)` of `GL₂(ℚ_p)`. -/
theorem rightConjEquivalence_functor_obj_ne {π : ℚ_[p]ˣ} (hπ : (π : ℚ_[p]) = p) :
    (CompactOpenSubgroup.rightConjEquivalence (GeneralLinearGroup.diagonal ![π, 1])).functor.obj
      (GLPadicInt.compactOpenSubgroup p) ≠ GLPadicInt.compactOpenSubgroup p := by
  intro h
  -- The integral matrix `w = (1 0; 1 1)` has the conjugate `(1 0; p⁻¹ 1)`.
  let w : GL (Fin 2) ℤ_[p] := transvectionUnit (one_ne_zero : (1 : Fin 2) ≠ 0) 1
  have hw : GeneralLinearGroup.map (algebraMap ℤ_[p] ℚ_[p]) w ∈
      GLPadicInt.compactOpenSubgroup p := by
    rw [GLPadicInt.mem_compactOpenSubgroup]
    exact ⟨w, rfl⟩
  rw [← h, CompactOpenSubgroup.mem_rightConjEquivalence_functor_obj,
    GLPadicInt.mem_compactOpenSubgroup,
    diagGL_mul_map_mul_inv_mem_integralGL_iff (ϖ := (p : ℤ_[p])) (by simp [hπ])] at hw
  exact PadicInt.prime_p.not_dvd_one (by simpa [w] using hw)

end TauCeti.Examples.CompactOpenSubgroup
