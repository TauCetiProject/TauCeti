/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.LocalizedModule.Basic
public import Mathlib.Algebra.Order.GroupWithZero.Submonoid
public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Algebra.Ring.Rat
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Localization.FractionRing
import TauCeti.Algebra.Module.LocalizedModule.Submodule

/-!
# Rational spans of additive subgroups

An element of a `ℚ`-module lies in the rational span of an additive subgroup `Q` exactly when some
positive integer multiple of it lies in `Q`. This denominator-clearing result is used to pass
from rational spans back to integer lattices.

More generally, let `f : M → V` be the localization of an abelian group `M` at the positive
integers. The image of `x` lies in the rational span of the image of `Q ≤ M` exactly when some
positive integer multiple of `x` lies in `Q`. Here `M` can have torsion. The main example is the map
`M → M ⊗ ℚ`, `x ↦ x ⊗ 1`.
-/

public section

namespace AddSubgroup

/-- Let `f : M → V` be a localization of an abelian group at the positive integers, for instance
`M → M ⊗ ℚ`. The image of `x` lies in the rational span of the image of an additive subgroup `Q`
exactly when `n • x ∈ Q` for some positive integer `n`. -/
theorem map_mem_rat_span_image_iff_exists_nsmul_mem {M V : Type*} [AddCommGroup M]
    [AddCommGroup V] [Module ℚ V] (f : M →ₗ[ℤ] V) [IsLocalizedModule (.pos ℤ) f]
    (Q : AddSubgroup M) {x : M} :
    f x ∈ Submodule.span ℚ (f '' (Q : Set M)) ↔ ∃ n : ℕ, 0 < n ∧ n • x ∈ Q := by
  rw [← Q.coe_toIntSubmodule, Submodule.map_mem_span_image_iff ℚ Q.toIntSubmodule (.pos ℤ) f]
  simp only [← SetLike.mem_coe (p := Q.toIntSubmodule), coe_toIntSubmodule, SetLike.mem_coe]
  refine ⟨fun ⟨⟨m, hm⟩, h⟩ ↦ ?_, fun ⟨n, hn, h⟩ ↦
    ⟨⟨n, Submonoid.mem_pos.2 (Int.natCast_pos.2 hn)⟩, by simpa using h⟩⟩
  lift m to ℕ using hm.le
  exact ⟨m, by simpa using Submonoid.mem_pos.1 hm, by simpa using h⟩

open scoped TensorProduct in
/-- For an abelian group `M`, the element `x ⊗ 1` of `M ⊗ ℚ` lies in the rational span of the image
of an additive subgroup `Q` exactly when `n • x ∈ Q` for some positive integer `n`. -/
theorem tmul_one_mem_rat_span_image_iff_exists_nsmul_mem {M : Type*} [AddCommGroup M]
    [Module ℚ (M ⊗[ℤ] ℚ)] (Q : AddSubgroup M) {x : M} :
    x ⊗ₜ[ℤ] (1 : ℚ) ∈ Submodule.span ℚ ((· ⊗ₜ[ℤ] (1 : ℚ)) '' (Q : Set M)) ↔
      ∃ n : ℕ, 0 < n ∧ n • x ∈ Q := by
  have h : (TensorProduct.comm ℤ ℚ M).toLinearMap ∘ₗ TensorProduct.mk ℤ ℚ M 1 =
      (TensorProduct.mk ℤ M ℚ).flip 1 := LinearMap.ext fun x ↦ by simp
  have : IsLocalizedModule (.pos ℤ) ((TensorProduct.mk ℤ M ℚ).flip 1) :=
    h ▸ IsLocalizedModule.of_linearEquiv _ _ _
  exact Q.map_mem_rat_span_image_iff_exists_nsmul_mem ((TensorProduct.mk ℤ M ℚ).flip 1)

/-- An element `x` of a `ℚ`-module lies in the rational span of an additive subgroup `Q` exactly
when `n • x ∈ Q` for some positive integer `n`. -/
theorem mem_rat_span_iff_exists_nsmul_mem {V : Type*} [AddCommGroup V]
    [Module ℚ V] (Q : AddSubgroup V) {x : V} :
    x ∈ Submodule.span ℚ (Q : Set V) ↔ ∃ n : ℕ, 0 < n ∧ n • x ∈ Q := by
  have := isLocalizedModule_id (.pos ℤ) V ℚ
  simpa using map_mem_rat_span_image_iff_exists_nsmul_mem (.id : V →ₗ[ℤ] V) Q (x := x)

end AddSubgroup
