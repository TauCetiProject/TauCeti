/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.Algebra.Ring.Rat
public import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.RingTheory.Localization.Finiteness
import Mathlib.RingTheory.Localization.FractionRing
import TauCeti.Algebra.Module.LocalizedModule.Submodule

/-!
# Rational spans of additive subgroups

An element of a `ℚ`-module lies in the rational span of an additive subgroup `Q` exactly when some
positive integer multiple of it lies in `Q`. This denominator-clearing result is used to pass
from rational spans back to integer lattices.

In the same way, for an additive subgroup `Q` of a commutative ring `A`, the image of `x` in `A ⊗ ℚ`
lies in the rational span of the image of `Q` exactly when some positive integer multiple of `x`
lies in `Q`. Here `A` can have torsion, so `A` need not embed in `A ⊗ ℚ`.
-/

public section

open scoped TensorProduct

namespace AddSubgroup

/-- An element `x` of a `ℚ`-module lies in the rational span of an additive subgroup `Q` exactly
when `n • x ∈ Q` for some positive integer `n`. -/
theorem mem_rat_span_iff_exists_nsmul_mem {V : Type*} [AddCommGroup V]
    [Module ℚ V] (Q : AddSubgroup V) {x : V} :
    x ∈ Submodule.span ℚ (Q : Set V) ↔ ∃ n : ℕ, 0 < n ∧ n • x ∈ Q := by
  refine ⟨fun hx => ?_, fun ⟨n, hn, hnx⟩ => ?_⟩
  · obtain ⟨⟨t, ht⟩, htx⟩ :=
      multiple_mem_span_of_mem_localization_span (Submonoid.pos ℤ) ℚ _ x hx
    rw [Submonoid.mem_pos] at ht
    lift t to ℕ using ht.le
    refine ⟨t, by omega, ?_⟩
    rwa [← Q.coe_toIntSubmodule, Submodule.span_eq, Submonoid.smul_def, natCast_zsmul] at htx
  · have := Submodule.smul_mem _ (n⁻¹ : ℚ) (Submodule.subset_span (R := ℚ) hnx)
    rwa [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, inv_mul_cancel₀ (by positivity), one_smul] at this

attribute [local instance] Algebra.TensorProduct.rightAlgebra in
/-- Let `Q` be an additive subgroup of a commutative ring `A`. The image of `x` in `A ⊗ ℚ` lies in
the rational span of the image of `Q` exactly when `n • x ∈ Q` for some positive integer `n`. -/
theorem tmul_one_mem_rat_span_iff_exists_nsmul_mem {A : Type*} [CommRing A] (Q : AddSubgroup A)
    {x : A} : x ⊗ₜ[ℤ] (1 : ℚ) ∈ Submodule.span ℚ ((· ⊗ₜ[ℤ] (1 : ℚ)) '' (Q : Set A)) ↔
      ∃ n : ℕ, 0 < n ∧ n • x ∈ Q := by
  -- `A ⊗ ℚ` is the localization of the abelian group `A` at the positive integers.
  have h := Submodule.map_mem_span_image_iff ℚ Q.toIntSubmodule (.pos ℤ)
    (IsScalarTower.toAlgHom ℤ A (A ⊗[ℤ] ℚ)).toLinearMap (m := x)
  simp only [AlgHom.toLinearMap_apply, IsScalarTower.toAlgHom_apply,
    Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self_apply,
    ← SetLike.mem_coe (p := Q.toIntSubmodule), coe_toIntSubmodule] at h
  refine h.trans ⟨fun ⟨⟨m, hm⟩, h⟩ ↦ ?_, fun ⟨n, hn, h⟩ ↦
    ⟨⟨n, Submonoid.mem_pos.2 (Int.natCast_pos.2 hn)⟩, by simpa using h⟩⟩
  lift m to ℕ using hm.le
  exact ⟨m, by simpa using Submonoid.mem_pos.1 hm, by simpa using h⟩

end AddSubgroup
