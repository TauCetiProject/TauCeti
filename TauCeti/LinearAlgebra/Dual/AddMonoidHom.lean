/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Algebra.Module.Hom
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.ToLin
import TauCeti.Algebra.Group.Hom.Rational
import TauCeti.Algebra.Module.Torsion.Free.Quotient
import TauCeti.Algebra.Module.Torsion.Int

/-!
# Additive maps from a finitely generated group to a field or to the integers

Let `X` be a finitely generated abelian group and `K` an ordered field. A finite family `ω` that
generates `X` gives the positive definite form `(μ, y) ↦ ∑ j, μ (ω j) * y (ω j)` on the
finite-dimensional space of additive maps `X →+ K`. So every linear form on `X →+ K` is the pairing
with some `μ` (`AddMonoidHom.exists_forall_sum_mul_apply_eq`).

For `K = ℚ` one can clear denominators. The additive maps `X →+ ℤ` detect the elements of `X` up to
torsion (`TauCeti.Module.Dual.ker_eval_eq_torsion`), so every element of `X` has a nonzero multiple
of the form `∑ j, ξ (ω j) • ω j` with `ξ : X →+ ℤ`
(`TauCeti.exists_nsmul_eq_sum_apply_zsmul`).
-/

public section

open Module

/-- **The form `∑ j, μ (ω j) * y (ω j)` of a generating family is nondegenerate.** Let `ω` be a
finite family that generates the abelian group `X`. Every linear form `f` on the space of additive
maps `X →+ K` is the pairing `y ↦ ∑ j, μ (ω j) * y (ω j)` with some `μ : X →+ K`. -/
theorem AddMonoidHom.exists_forall_sum_mul_apply_eq {K X J : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [AddCommGroup X] [Fintype J] {ω : J → X}
    (hω : AddSubgroup.closure (Set.range ω) = ⊤) (f : Dual K (X →+ K)) :
    ∃ μ : X →+ K, ∀ y : X →+ K, ∑ j, μ (ω j) * y (ω j) = f y := by
  -- Evaluation at the family embeds `X →+ K` in a coordinate space, whose dot product induces the
  -- form.
  let ev : (X →+ K) →ₗ[K] J → K :=
    { toFun := fun μ j ↦ μ (ω j), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hev_apply (μ : X →+ K) (j : J) : ev μ j = μ (ω j) := by simp [ev]
  have hev : Function.Injective ev := fun μ μ' hμ ↦ AddMonoidHom.eq_of_eqOn_dense hω <| by
    rintro _ ⟨j, rfl⟩
    rw [← hev_apply, hμ, hev_apply]
  have : FiniteDimensional K (X →+ K) := FiniteDimensional.of_injective ev hev
  let B : (X →+ K) →ₗ[K] Dual K (X →+ K) := (dotProductBilin K K).compl₁₂ ev ev
  have hB_apply (μ y : X →+ K) : B μ y = ev μ ⬝ᵥ ev y := by
    rw [LinearMap.compl₁₂_apply, dotProductBilin_apply_apply]
  have hB : Function.Injective B := (injective_iff_map_eq_zero B).mpr fun μ hμ ↦
    (map_eq_zero_iff ev hev).mp <| dotProduct_self_eq_zero.mp <| by
      rw [← hB_apply, hμ, LinearMap.zero_apply]
  obtain ⟨μ, rfl⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (Subspace.dual_finrank_eq (K := K) (V := X →+ K)).symm).mp hB f
  exact ⟨μ, fun y ↦ by simp only [hB_apply, dotProduct, hev_apply]⟩

/-- **An integral form of `AddMonoidHom.exists_forall_sum_mul_apply_eq`.** Let `ω` be a finite
family that generates the abelian group `X`. Every element `x` of `X` has a nonzero multiple of the
form `∑ j, ξ (ω j) • ω j` for an additive map `ξ : X →+ ℤ`. -/
theorem TauCeti.exists_nsmul_eq_sum_apply_zsmul {X J : Type*} [AddCommGroup X] [Fintype J]
    {ω : J → X} (hω : AddSubgroup.closure (Set.range ω) = ⊤) (x : X) :
    ∃ (n : ℕ) (ξ : X →+ ℤ), n ≠ 0 ∧ n • x = ∑ j, ξ (ω j) • ω j := by
  have : IsAddFG X :=
    AddGroup.isAddFG_iff.mpr ⟨(Set.finite_range ω).toFinset, by simpa using hω⟩
  have : Module.Finite ℤ X := Module.Finite.iff_addGroup_fg.mpr ‹_›
  -- Evaluation at `x` is the pairing with some `μ : X →+ ℚ`; clear the denominators of `μ`.
  obtain ⟨μ, hμ⟩ := AddMonoidHom.exists_forall_sum_mul_apply_eq (K := ℚ) hω
    { toFun := fun y ↦ y x, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  obtain ⟨m, ξ, hm, hξ⟩ := μ.exists_pos_nat_mul_eq_intCast
  have h : IsOfFinAddOrder (m • x - ∑ j, ξ (ω j) • ω j) := by
    -- The linear maps `X → ℤ` detect the torsion of `X`.
    rw [← mem_torsion_int_iff, ← Module.Dual.ker_eval_eq_torsion ℤ X, LinearMap.mem_ker]
    refine LinearMap.ext fun f ↦ ?_
    have h₁ : ∑ j, μ (ω j) * (f (ω j) : ℚ) = f x := by
      simpa using hμ ((Int.castAddHom ℚ).comp f.toAddMonoidHom)
    rw [Dual.eval_apply, LinearMap.zero_apply, map_sub, sub_eq_zero, ← Int.cast_inj (α := ℚ)]
    simp only [map_nsmul, map_sum, map_zsmul, nsmul_eq_mul, zsmul_eq_mul, Int.cast_mul,
      Int.cast_sum, Int.cast_natCast, Int.cast_id, ← hξ, ← h₁, Finset.mul_sum, mul_assoc]
  obtain ⟨n, hn, h⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp h
  refine ⟨n * m, n • ξ, (Nat.mul_pos hn hm).ne', ?_⟩
  rw [nsmul_sub, sub_eq_zero, ← mul_nsmul'] at h
  simp [h, Finset.smul_sum, mul_smul]
