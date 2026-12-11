/-
Copyright (c) 2026 Mei contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Geometry.Toric.Algebraic.Lattice.Basic
import Mathlib.Algebra.Module.LinearMap.DivisionRing
import TauCeti.LinearAlgebra.Dual.Lemmas

/-!
# The integral dual lattice

The real extensions of integral characters form an actual integral lattice in the real dual
space: `TauCeti.Toric.IsIntegralLattice.realCharacter` is the lattice map of the dual. Evaluation
at a lattice vector `i n` is then the real extension, for the dual lattice, of integral evaluation
at `n`, and every integral character of the integral characters is such an evaluation
(`TauCeti.Toric.IsIntegralLattice.exists_eval_eq`). This is the double-dual compatibility used to
pass between a cone and its dual cone in lattice terms.

## Attribution

Adapted from `Mei/Geometry/Toric/Algebraic/DualLattice.lean` in Mei at commit
`3d2e9c869ee44c41ae9c7b5c6e2042898430d0ca`, keeping only the algebraic dual. Original copyright
and author credit are retained.

Source: https://github.com/yuma-mizuno-lean/Mei/blob/3d2e9c869ee44c41ae9c7b5c6e2042898430d0ca/Mei/Geometry/Toric/Algebraic/DualLattice.lean
-/

public section

namespace TauCeti.Toric.IsIntegralLattice

variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}

/-- The real extensions of integral characters form an integral lattice in the real dual space. -/
theorem dual (h : IsIntegralLattice i) : IsIntegralLattice h.realCharacter := by
  let _ := h.free
  let _ := h.finite
  have hd : IsIntegralLattice h.isBaseChange.toDual.toAddMonoidHom :=
    ⟨inferInstance, inferInstance, h.isBaseChange.dual⟩
  exact (isIntegralLattice_congr (addMonoidHomLequivInt ℤ).symm.toAddEquiv
    (LinearEquiv.refl ℝ _) fun φ => h.eq_realCharacter fun n => by
      simpa using h.isBaseChange.toDual_comp_apply φ n).mp hd

/-- The signs on the ambient space determine a primitive integral character. -/
theorem eq_of_isPrimitive_of_sign_realCharacter_eq (h : IsIntegralLattice i)
    {m n : N →+ ℤ} (hm : IsPrimitive m) (hn : IsPrimitive n)
    (hs : ∀ v, SignType.sign (h.realCharacter m v) = SignType.sign (h.realCharacter n v)) :
    m = n := by
  have hm₀ : h.realCharacter m ≠ 0 := fun he => hm.ne_zero
    (h.realCharacter_injective (he.trans (map_zero _).symm))
  obtain ⟨x, hx⟩ := (LinearMap.surjective_iff_ne_zero.mpr hm₀) 1
  have hnonneg (v : V) (hv : 0 ≤ h.realCharacter m v) : 0 ≤ h.realCharacter n v := by
    rw [← sign_nonneg_iff, ← hs, sign_nonneg_iff]
    exact hv
  refine (h.dual.eq_of_isPrimitive_of_eq_smul hm hn (hnonneg x (hx.symm ▸ zero_le_one)) ?_).symm
  ext v
  exact Module.Dual.apply_eq_mul_apply_of_nonneg _ _ hx hnonneg v

/-- Under the dual lattice, integral evaluation at `n` extends to real evaluation at `i n`. -/
@[simp]
theorem dual_realCharacter_eval (h : IsIntegralLattice i) (n : N) :
    h.dual.realCharacter (AddMonoidHom.eval n) = Module.Dual.eval ℝ V (i n) := by
  symm
  apply h.dual.eq_realCharacter
  intro m
  simp

/-- Every integral character of the integral characters of `N` is integral evaluation at a lattice
vector: a free finitely generated abelian group is reflexive. -/
theorem exists_eval_eq (h : IsIntegralLattice i) (φ : (N →+ ℤ) →+ ℤ) :
    ∃ n : N, AddMonoidHom.eval n = φ := by
  let _ := h.free
  let _ := h.finite
  let φ' : Module.Dual ℤ (Module.Dual ℤ N) :=
    φ.toIntLinearMap ∘ₗ (addMonoidHomLequivInt (A := N) (B := ℤ) ℤ).symm.toLinearMap
  refine ⟨(Module.evalEquiv ℤ N).symm φ', AddMonoidHom.ext fun m ↦ ?_⟩
  rw [AddMonoidHom.eval_apply_apply, ← AddMonoidHom.coe_toIntLinearMap,
    Module.apply_evalEquiv_symm_apply]
  -- `φ' m.toIntLinearMap` unfolds to `φ m.toIntLinearMap.toAddMonoidHom`, through
  -- `(addMonoidHomLequivInt ℤ).symm`, which sends a `ℤ`-linear map to its underlying additive
  -- map, and `AddMonoidHom.toIntLinearMap`, which keeps the same function: both are `φ m`.
  rfl

end TauCeti.Toric.IsIntegralLattice
