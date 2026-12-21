/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.NatInt
public import Mathlib.Algebra.Group.Subgroup.Map
import Mathlib.Algebra.GCDMonoid.Nat
public import Mathlib.Algebra.Module.Submodule.Pointwise
public import Mathlib.Algebra.Module.Submodule.Defs
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.RingTheory.Int.Basic

/-!
# Integer multiples of a vector in a subgroup

For a `ℤ`-submodule `L` of an additive group and a vector `x`, the integers `a` with `a • x ∈ L`
form an ideal of `ℤ`, hence are the multiples of a single natural number `d`. For instance, the
vectors of a sublattice of `ℤ^m` supported on one coordinate are the multiples of `d • eᵢ`.

## Main results

* `Submodule.exists_smul_mem_iff_dvd`: `a • x ∈ L` exactly when `d ∣ a`, for some `d : ℕ`.

* `Submodule.mem_zsmul_top_additive_iff` identifies integer multiples with group powers.
-/

public section

open scoped Pointwise

namespace Submodule

/-- For a `ℤ`-submodule `L` and a vector `x`, there is `d : ℕ` such that `a • x ∈ L` exactly when
`d` divides `a`. -/
theorem exists_smul_mem_iff_dvd {M : Type*} [AddCommGroup M] (L : Submodule ℤ M) (x : M) :
    ∃ d : ℕ, ∀ a : ℤ, a • x ∈ L ↔ (d : ℤ) ∣ a := by
  let I : Ideal ℤ := L.comap (LinearMap.toSpanSingleton ℤ M x)
  refine ⟨(IsPrincipal.generator I).natAbs, fun a ↦ ?_⟩
  rw [Int.natAbs_dvd, ← IsPrincipal.mem_iff_generator_dvd]
  simp [I]

/-- The subgroup of powers by the absolute value of an integer corresponds to the submodule of
its scalar multiples under the additive type tag. -/
theorem mem_zsmul_top_additive_iff {G : Type*} [CommGroup G] {a : ℤ} {x : Additive G} :
    x ∈ a • (⊤ : Submodule ℤ (Additive G)) ↔ x.toMul ∈ (powMonoidHom a.natAbs : G →* G).range := by
  obtain ⟨u, hu, habs⟩ := Int.exists_unit_of_abs a
  have hsmul : (a.natAbs : ℤ) • (⊤ : Submodule ℤ (Additive G)) = a • ⊤ := by
    rw [habs, mul_smul, Submodule.smul_eq_self_of_isUnit hu]
  rw [← hsmul, Submodule.mem_smul_pointwise_iff_exists, MonoidHom.mem_range]
  refine ⟨fun ⟨y, _, hy⟩ ↦ ⟨y.toMul, ?_⟩, fun ⟨g, hg⟩ ↦ ⟨Additive.ofMul g, trivial, ?_⟩⟩
  · rw [powMonoidHom_apply, ← zpow_natCast, ← toMul_zsmul, hy]
  · apply Additive.toMul.injective
    rw [toMul_zsmul, zpow_natCast]
    exact hg

end Submodule
