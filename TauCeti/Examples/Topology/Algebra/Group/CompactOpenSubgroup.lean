/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.ProperSpace
public import TauCeti.NumberTheory.Padics.GeneralLinearGroup.Integral
public import TauCeti.Topology.Algebra.Group.ContinuousAut.CompactOpenSubgroup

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
  carrier := Metric.closedBall 0 ((p : ℝ) ^ (-n : ℤ))
  add_mem' {x y} hx hy := by
    rw [mem_closedBall_zero_iff] at *
    exact (Padic.nonarchimedean x y).trans (max_le hx hy)
  zero_mem' := by simp
  neg_mem' := by simp
  isOpen' := IsUltrametricDist.isOpen_closedBall 0 <|
    (zpow_pos (mod_cast (Fact.out : p.Prime).pos) _).ne'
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
theorem rightConjEquivalence_functor_obj_ne {g : GL (Fin 2) ℚ_[p]}
    (hg : (g : Matrix (Fin 2) (Fin 2) ℚ_[p]) = !![(p : ℚ_[p]), 0; 0, 1]) :
    (CompactOpenSubgroup.rightConjEquivalence g).functor.obj (GLPadicInt.compactOpenSubgroup p) ≠
      GLPadicInt.compactOpenSubgroup p := by
  have hmem (y : GL (Fin 2) ℚ_[p]) :
      y ∈ GLPadicInt.compactOpenSubgroup p ↔ y ∈ GLPadicInt (Fin 2) p := by
    rw [← CompactOpenSubgroup.mem_toOpenSubgroup, GLPadicInt.toOpenSubgroup_compactOpenSubgroup,
      ← OpenSubgroup.mem_toSubgroup, GLPadicInt.toSubgroup_openSubgroup]
  intro h
  -- The integral matrix `x = (1 0; 1 1)` has the conjugate `y = g x g⁻¹ = (1 0; p⁻¹ 1)`.
  let x : GL (Fin 2) ℚ_[p] := GeneralLinearGroup.mkOfDetNeZero !![1, 0; 1, 1] (by simp)
  have hx : x ∈ GLPadicInt (Fin 2) p := GLPadicInt.mem_iff.2
    ⟨by simp [x, Fin.forall_fin_two, GeneralLinearGroup.mkOfDetNeZero], by
      simp [x, GeneralLinearGroup.mkOfDetNeZero]⟩
  rw [← hmem, ← h, CompactOpenSubgroup.mem_rightConjEquivalence_functor_obj, hmem] at hx
  have hint := (GLPadicInt.mem_iff.1 hx).1 1 0
  -- Compare the entries at `(1, 0)` of `y g = g x`.
  have hy : g * x * g⁻¹ * g = g * x := inv_mul_cancel_right _ _
  generalize g * x * g⁻¹ = y at hy hint
  replace hy : y.val 1 0 * p = 1 := by
    simpa [hg, x, Matrix.mul_apply, GeneralLinearGroup.mkOfDetNeZero] using
      congrArg (fun m : GL (Fin 2) ℚ_[p] ↦ m.val 1 0) hy
  have hn := congrArg norm hy
  rw [norm_mul, norm_one] at hn
  exact ((mul_le_of_le_one_left (norm_nonneg _) hint).trans_lt Padic.norm_p_lt_one).ne hn

end TauCeti.Examples.CompactOpenSubgroup
