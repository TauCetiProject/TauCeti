/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.LinearMap.Index
public import Mathlib.Algebra.Ring.NegOnePow
public import Mathlib.Basic.Real.Basic
public import TauCeti.LinearAlgebra.Determinant.Line
public import TauCeti.LinearAlgebra.FixedSubmodule.Intertwining
public import TauCeti.LinearAlgebra.Orientation.Character
import TauCeti.LinearAlgebra.Determinant.Basic
import TauCeti.LinearAlgebra.Determinant.FiniteOrder

/-!
# Finite-order symmetries of real determinant lines

Suppose a real linear map `f` with finite-dimensional kernel and cokernel intertwines
automorphisms `a` and `b` of finite order. Write `f₀` for the map on their fixed vectors.
Then the induced action on the determinant line of `f` is multiplication by
`(-1) ^ (index f - index f₀)`. In particular it preserves orientations precisely when the
indices have the same parity.

For a cyclic cover, this reduces the orientation question for a generator of the deck group
to two ordinary index computations once the fixed operator is identified with the operator
downstairs. This is the linear algebra in the good-orbit criterion of J. Pardon,
*Contact homology and virtual fundamental cycles*, §2.13, (2.59).

For a finite cyclic group, `LinearMap.orientationCharacter_comp_detLineAction_eq_one_iff`
tests triviality of the whole character on a generator. For groups of odd order,
`LinearMap.orientationLineCongr_detLineAction_of_odd` gives triviality on the orientation
line over any coefficient ring.

The calculation uses `LinearMap.detLineCongr_apply_eq_det_smul` on the kernel and cokernel
and `Matrix.sign_det_aeval` to count the positive real characteristic roots of a finite-order
map with multiplicity.
-/

public section

open Module

namespace LinearMap

section Real

variable {M N : Type*} [AddCommGroup M] [Module ℝ M] [AddCommGroup N] [Module ℝ N]
  (f : M →ₗ[ℝ] N) [FiniteDimensional ℝ (ker f)] [FiniteDimensional ℝ (N ⧸ range f)]
  {a : M ≃ₗ[ℝ] M} {b : N ≃ₗ[ℝ] N} (h : f ∘ₗ a.toLinearMap = b.toLinearMap ∘ₗ f)
  {n : ℕ} (hn : n ≠ 0) (ha : a.toLinearMap ^ n = 1) (hb : b.toLinearMap ^ n = 1)

include hn ha hb in
/-- **Action of a finite-order symmetry on the determinant line.** The scalar is
`-1` raised to the difference between the full index and the index on fixed vectors. -/
theorem detLineCongr_apply_of_pow_eq_one (z : f.detLine) :
    f.detLineCongr a b h z =
      (-1 : ℝˣ) ^ (f.index - (f.restrictFixed h).index) • z := by
  let A := a.toLinearMap.restrict fun _ hx ↦ map_mem_ker_of_comp_eq a.toLinearMap h.symm hx
  let B := (range f).mapQ (range f) b.toLinearMap (range_le_comap_range_of_comp_eq h.symm)
  have hA : A ^ n = 1 := by
    unfold A
    rw [End.pow_restrict]
    ext x
    simp [ha]
  have hB : B ^ n = 1 := by
    unfold B
    rw [← Submodule.mapQ_pow]
    ext y
    simp [hb]
  have hk : (a.ofSubmodules _ _
      (f.map_ker_eq_ker_of_comp_eq a.surjective b.injective h)).toLinearMap = A := by
    ext x
    simp [A]
  have hc : (Submodule.Quotient.equiv _ _ b
      (f.map_range_eq_range_of_comp_eq a.surjective h)).toLinearMap = B := by
    ext y
    simp [B]
  rw [detLineCongr_apply_eq_det_smul]
  congr 1
  apply Units.ext
  simp only [Units.val_mul, Units.val_inv_eq_inv_val, LinearEquiv.coe_det, hk, hc,
    Units.val_zpow_eq_zpow_val, Units.val_neg, Units.val_one]
  have hu : IsUnit (n : ℝ) := (Nat.cast_ne_zero.mpr hn).isUnit
  rw [det_eq_neg_one_zpow_of_pow_eq_one hn hA, det_eq_neg_one_zpow_of_pow_eq_one hn hB]
  rw [← div_eq_mul_inv, ← zpow_sub₀ (by simp)]
  simp only [index_eq_finrank_sub, (f.kerRestrictFixedEquiv h).finrank_eq,
    (f.cokerRestrictFixedEquiv h hu ha hb).finrank_eq]
  congr 1
  exact sub_sub_sub_comm _ _ _ _

include hn ha hb in
/-- The induced action on the two orientations of the determinant line. -/
theorem map_detLineCongr_of_pow_eq_one (o : Module.Ray ℝ f.detLine) :
    Module.Ray.map (f.detLineCongr a b h) o =
      (-1 : ℝˣ) ^ (f.index - (f.restrictFixed h).index) • o := by
  induction o using Module.Ray.ind with
  | h z hz =>
    simp only [Module.Ray.map_apply, detLineCongr_apply_of_pow_eq_one f h hn ha hb,
      smul_rayOfNeZero]

include hn ha hb in
/-- A finite-order symmetry fixes an orientation if and only if the two indices agree
modulo two. Thus the criterion is independent of the chosen orientation. -/
theorem map_detLineCongr_eq_self_iff_even (o : Module.Ray ℝ f.detLine) :
    Module.Ray.map (f.detLineCongr a b h) o = o ↔ Even (f.index - (f.restrictFixed h).index) := by
  rw [map_detLineCongr_of_pow_eq_one f h hn ha hb]
  refine (units_smul_eq_self_iff (R := ℝ) (M := f.detLine) (v := o)).trans ?_
  rw [Units.val_zpow_eq_zpow_val, Units.val_neg, Units.val_one, neg_one_zpow_eq_ite]
  split <;> simp [*]

include hn ha hb in
/-- The integral orientation character of the determinant line is `-1` raised to the
difference of indices. -/
theorem orientationCharacter_detLineCongr_of_pow_eq_one :
    LinearEquiv.orientationCharacter ℝ f.detLine (f.detLineCongr a b h) =
      (f.index - (f.restrictFixed h).index).negOnePow := by
  rw [LinearEquiv.orientationCharacter_apply,
    LinearEquiv.det_eq_pow_of_forall_eq_smul _ _ (f.detLineCongr_apply_of_pow_eq_one h hn ha hb)]
  simp only [finrank_detLine, pow_one, Int.negOnePow_def, neg_one_zpow_eq_ite]
  split <;> simp [Units.mem_posSubgroup]

end Real

section Group

variable {G : Type*} [Group G]

/-- A group of odd order acts trivially on the orientation line of the determinant line,
over any coefficient ring. This includes the deck groups of odd-degree cyclic covers. -/
theorem orientationLineCongr_detLineAction_of_odd {K E F : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [AddCommGroup E] [Module K E] [AddCommGroup F] [Module K F]
    (T : E →ₗ[K] F) {ρ : G →* (E ≃ₗ[K] E)} {σ : G →* (F ≃ₗ[K] F)}
    (h : ∀ g, T ∘ₗ (ρ g).toLinearMap = (σ g).toLinearMap ∘ₗ T)
    (hG : Odd (Nat.card G)) (g : G) {S : Type*} [Ring S]
    (x : TauCeti.orientationLine S K T.detLine (Fin 1)) :
    LinearEquiv.orientationLineCongr (𝕜 := K) (M := T.detLine) (N := T.detLine)
      (ι := Fin 1) (T.detLineAction h g) S x = x := by
  exact (T.detLineAction h).orientationLineCongr_apply_of_odd (K := K) (V := T.detLine) (R := S) hG
    ((Fintype.card_fin 1).trans T.finrank_detLine.symm) g x

/-- **Cyclic orientation criterion.** The character on a finite cyclic group is trivial
exactly when the full index and the index fixed by a generator have the same parity. -/
theorem orientationCharacter_comp_detLineAction_eq_one_iff [Finite G] {E F : Type*}
    [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F] (T : E →ₗ[ℝ] F)
    [FiniteDimensional ℝ (ker T)] [FiniteDimensional ℝ (F ⧸ range T)]
    {ρ : G →* (E ≃ₗ[ℝ] E)} {σ : G →* (F ≃ₗ[ℝ] F)}
    (h : ∀ g, T ∘ₗ (ρ g).toLinearMap = (σ g).toLinearMap ∘ₗ T)
    {g : G} (hg : Subgroup.zpowers g = ⊤) :
    (LinearEquiv.orientationCharacter ℝ T.detLine).comp (T.detLineAction h) = 1 ↔
      Even (T.index - (T.restrictFixed (h g)).index) := by
  rw [← MonoidHom.ker_eq_top_iff, ← top_le_iff, ← hg, Subgroup.zpowers_le, MonoidHom.mem_ker,
    MonoidHom.comp_apply, detLineAction_apply]
  rw [orientationCharacter_detLineCongr_of_pow_eq_one T (h g) (Nat.card_pos (α := G)).ne',
    Int.negOnePow_eq_one_iff]
  all_goals
    rw [← LinearEquiv.automorphismGroup.toLinearMapMonoidHom_apply]
    simp only [← map_pow, pow_card_eq_one', map_one]

end Group

end LinearMap
